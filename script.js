const $ = (id) => document.getElementById(id);
const map = L.map('map').setView([35.6812, 139.7671], 5);

// APIキー不要のOpenStreetMapタイル。公式ポリシーに従い単一ホストを使用します。
const tileLayer = L.tileLayer('https://tile.openstreetmap.org/{z}/{x}/{y}.png', {
  maxZoom: 19,
  keepBuffer: 0,
  updateWhenIdle: true,
  attribution:
    '&copy; <a href="https://www.openstreetmap.org/copyright" target="_blank" rel="noopener">OpenStreetMap</a> contributors',
});

let all = [];
let filtered = [];
let routeLayers = [];
let marker = null;
let playing = false;
let raf = null;
let lastTick = 0;
let elapsed = 0;
let totalDuration = 0;
let followInitialized = false;
let tilesAdded = false;

const placeCache = new Map();
let activePlaceKey = '';
let lastPlaceRequestKey = '';
let pendingPlace = null;
let placeLookupTimer = null;
let lastPlaceRequestAt = 0;
let placeLookupActive = false;

const colors = {
  WALKING: '#57c785',
  IN_VEHICLE: '#55a8ff',
  CYCLING: '#f5c451',
  RUNNING: '#e98ac5',
  IN_TRAIN: '#b89aff',
  IN_BUS: '#ff9b62',
  AIRPLANE: '#7de3e0',
  ESTIMATED: '#b8c1ce',
};

function dateOf(value) {
  if (!value) return null;

  const date = new Date(value);
  return Number.isNaN(+date) ? null : date;
}

function coord(point) {
  if (!point) return null;

  if (typeof point === 'string') {
    const match = point.match(
      /(-?\d+(?:\.\d+)?)\s*°?\s*[,， ]\s*(-?\d+(?:\.\d+)?)\s*°?/,
    );
    if (match) {
      const latitude = Number(match[1]);
      const longitude = Number(match[2]);
      return valid(latitude, longitude) ? [latitude, longitude] : null;
    }
    return null;
  }

  if (Array.isArray(point) && point.length >= 2) {
    const latitude = +point[0];
    const longitude = +point[1];
    return valid(latitude, longitude) ? [latitude, longitude] : null;
  }

  let latitude =
    point.latitudeE7 != null
      ? Number(point.latitudeE7) / 1e7
      : Number(point.latitude ?? point.lat);
  let longitude =
    point.longitudeE7 != null
      ? Number(point.longitudeE7) / 1e7
      : Number(point.longitude ?? point.lng ?? point.lon);

  if (point.latLng) {
    const match = String(point.latLng).match(
      /(-?\d+(?:\.\d+)?)[, ]+(-?\d+(?:\.\d+)?)/,
    );
    if (match) {
      latitude = +match[1];
      longitude = +match[2];
    }
  }

  return valid(latitude, longitude) ? [latitude, longitude] : null;
}

function valid(latitude, longitude) {
  return (
    Number.isFinite(latitude) &&
    Number.isFinite(longitude) &&
    Math.abs(latitude) <= 90 &&
    Math.abs(longitude) <= 180
  );
}

function extract(root) {
  const out = [];

  function add(start, end, path, mode, distance) {
    const startDate = dateOf(start);
    const endDate = dateOf(end);
    const points = (path || []).filter(Boolean);

    if (points.length < 2) return;
    if (startDate && endDate && endDate < startDate) return;

    out.push({
      start: startDate || new Date(0),
      end: endDate || startDate || new Date(0),
      points,
      mode: mode || 'UNKNOWN',
      distance: Number(distance) || 0,
    });
  }

  // 新しいGoogle Timeline形式
  const semanticSegments =
    root.semanticSegments || root.timeline?.semanticSegments;
  if (Array.isArray(semanticSegments)) {
    for (const segment of semanticSegments) {
      const activity =
        segment.activity || segment.activitySegment || segment;
      const start =
        segment.startTime || segment.start_time || activity.startTime;
      const end = segment.endTime || segment.end_time || activity.endTime;
      let points = [];
      const timelinePath = segment.timelinePath || activity.timelinePath;

      if (Array.isArray(timelinePath)) {
        points = timelinePath
          .map((waypoint) => coord(waypoint.point || waypoint))
          .filter(Boolean);
      }

      const waypoints =
        activity.waypointPath?.waypoints ||
        activity.waypoints ||
        segment.waypointPath?.waypoints;

      if (!points.length && Array.isArray(waypoints)) {
        points = waypoints
          .map((waypoint) => coord(waypoint.point || waypoint))
          .filter(Boolean);
      }

      const startLocation = coord(
        activity.startLocation || segment.startLocation,
      );
      const endLocation = coord(activity.endLocation || segment.endLocation);

      if (!points.length) {
        if (startLocation) points.push(startLocation);
        if (endLocation) points.push(endLocation);
      } else {
        const firstPoint = points[0];
        const lastPoint = points.at(-1);

        if (
          startLocation &&
          Math.hypot(
            firstPoint[0] - startLocation[0],
            firstPoint[1] - startLocation[1],
          ) > 0.0001
        ) {
          points.unshift(startLocation);
        }
        if (
          endLocation &&
          Math.hypot(
            lastPoint[0] - endLocation[0],
            lastPoint[1] - endLocation[1],
          ) > 0.0001
        ) {
          points.push(endLocation);
        }
      }

      const mode =
        activity.activityType ||
        activity.topCandidate?.type ||
        segment.activityType ||
        'UNKNOWN';
      const distance =
        activity.distanceMeters ??
        activity.distance ??
        segment.distanceMeters ??
        0;
      add(start, end, points, mode, distance);
    }
  }

  // 旧Takeout形式
  const objects = root.timelineObjects || root.timeline_objects;
  if (Array.isArray(objects)) {
    for (const object of objects) {
      const activity =
        object.activitySegment || object.activity_segment;
      if (!activity) continue;

      let points = [];
      if (Array.isArray(activity.simplifiedRawPath?.points)) {
        points = activity.simplifiedRawPath.points
          .map((point) => coord(point))
          .filter(Boolean);
      }
      if (
        !points.length &&
        Array.isArray(activity.waypointPath?.waypoints)
      ) {
        points = activity.waypointPath.waypoints
          .map((point) => coord(point))
          .filter(Boolean);
      }

      const startLocation = coord(activity.startLocation);
      const endLocation = coord(activity.endLocation);
      if (!points.length) {
        if (startLocation) points.push(startLocation);
        if (endLocation) points.push(endLocation);
      }

      add(
        activity.duration?.startTimestamp || activity.startTime,
        activity.duration?.endTimestamp || activity.endTime,
        points,
        activity.activityType,
        activity.distance,
      );
    }
  }

  // 生の位置情報ポイント
  if (!out.length) {
    const locations =
      root.locations || root.rawSignals || root.timeline?.locations;
    if (Array.isArray(locations)) {
      const points = locations
        .map((location) => ({
          point: coord(location),
          time: dateOf(
            location.timestamp || location.timestampMs || location.time,
          ),
        }))
        .filter((item) => item.point && item.time)
        .sort((a, b) => a.time - b.time);

      for (let index = 1; index < points.length; index++) {
        add(
          points[index - 1].time,
          points[index].time,
          [points[index - 1].point, points[index].point],
          'UNKNOWN',
          0,
        );
      }
    }
  }

  return out.sort((a, b) => a.start - b.start);
}
function distanceMeters(a,b) {
  const radians = Math.PI / 180;
  const latitude1 = a[0] * radians;
  const latitude2 = b[0] * radians;
  const latitudeDelta = (b[0] - a[0]) * radians;
  const longitudeDelta = (b[1] - a[1]) * radians;
  const haversine = Math.max(
    0,
    Math.min(
      1,
      Math.sin(latitudeDelta / 2) ** 2 +
        Math.cos(latitude1) *
          Math.cos(latitude2) *
          Math.sin(longitudeDelta / 2) ** 2,
    ),
  );

  return (
    6371000 *
    2 *
    Math.atan2(Math.sqrt(haversine), Math.sqrt(1 - haversine))
  );
}

function interpolateGreatCircle(start, end, steps = 20) {
  const radians = Math.PI / 180;
  const toVector = (point) => {
    const latitude = point[0] * radians;
    const longitude = point[1] * radians;

    return [
      Math.cos(latitude) * Math.cos(longitude),
      Math.cos(latitude) * Math.sin(longitude),
      Math.sin(latitude),
    ];
  };

  const startVector = toVector(start);
  const endVector = toVector(end);
  const dotProduct = Math.max(
    -1,
    Math.min(
      1,
      startVector[0] * endVector[0] +
        startVector[1] * endVector[1] +
        startVector[2] * endVector[2],
    ),
  );
  const angle = Math.acos(dotProduct);
  const sinAngle = Math.sin(angle);
  const points = [];

  for (let index = 0; index <= steps; index++) {
    const fraction = index / steps;
    let vector;

    if (angle < 1e-6 || Math.abs(sinAngle) < 1e-6) {
      vector = startVector.map(
        (value, vectorIndex) =>
          value +
          (endVector[vectorIndex] - value) * fraction,
      );
    } else {
      const startWeight =
        Math.sin((1 - fraction) * angle) / sinAngle;
      const endWeight = Math.sin(fraction * angle) / sinAngle;
      vector = startVector.map(
        (value, vectorIndex) =>
          value * startWeight + endVector[vectorIndex] * endWeight,
      );
    }

    points.push([
      Math.atan2(vector[2], Math.hypot(vector[0], vector[1])) / radians,
      Math.atan2(vector[1], vector[0]) / radians,
    ]);
  }

  return points;
}

function fillGaps(segments) {
  const result = [];

  for (let index = 0; index < segments.length; index++) {
    const current = segments[index];
    result.push(current);

    const next = segments[index + 1];
    if (!next || next.start <= current.end) continue;

    const startPoint = current.points.at(-1);
    const endPoint = next.points[0];
    const distance = distanceMeters(startPoint, endPoint);
    if (distance < 500) continue;

    const gapMs = next.start - current.end;
    const speedKmh = distance / (gapMs / 3600000) / 1000;
    const isFlight =
      distance >= 300000 &&
      gapMs >= 30 * 60000 &&
      gapMs <= 12 * 3600000 &&
      speedKmh >= 250 &&
      speedKmh <= 1200;

    result.push({
      start: current.end,
      end: next.start,
      points: interpolateGreatCircle(startPoint, endPoint),
      mode: isFlight ? 'AIRPLANE' : 'ESTIMATED',
      distance,
      estimated: true,
    });
  }

  return result.sort((a, b) => a.start - b.start);
}

function modeLabel(mode) {
  return (
    {
      AIRPLANE: '航空機（推定）',
      ESTIMATED: '推定区間',
    }[mode] || mode
  );
}

function schedulePlaceLookup() {
  if (placeLookupTimer || placeLookupActive || !pendingPlace) return;

  const delay = Math.max(0, 1100 - (Date.now() - lastPlaceRequestAt));
  placeLookupTimer = setTimeout(lookupPlace, delay);
}

async function lookupPlace() {
  placeLookupTimer = null;
  if (placeLookupActive || !pendingPlace) return;

  const place = pendingPlace;
  pendingPlace = null;
  if (place.key !== activePlaceKey) return;

  placeLookupActive = true;
  lastPlaceRequestAt = Date.now();
  lastPlaceRequestKey = place.key;

  try {
    const url = new URL('https://nominatim.openstreetmap.org/reverse');
    url.search = new URLSearchParams({
      format: 'jsonv2',
      lat: String(place.lat),
      lon: String(place.lng),
      zoom: '16',
      'accept-language': 'ja',
    });
    const response = await fetch(url);
    if (!response.ok) throw new Error('HTTP ' + response.status);

    const data = await response.json();
    const name = data.name || data.display_name || '地名が見つかりません';
    placeCache.set(place.key,name);
    if (activePlaceKey === place.key) {
      $('placeName').textContent = '地名：' + name;
    }
  } catch (err) {
    if (activePlaceKey === place.key) {
      $('placeName').textContent =
        '地名を取得できません（接続を確認してください）';
    }
  } finally {
    placeLookupActive = false;
    schedulePlaceLookup();
  }
}

function updateLocation(point) {
  $('coordinates').textContent = `緯度 ${point[0].toFixed(5)} · 経度 ${point[1].toFixed(5)}`;

  const lat = Math.round(point[0] * 1000) / 1000;
  const lng = Math.round(point[1] * 1000) / 1000;
  const key = `${lat.toFixed(3)},${lng.toFixed(3)}`;
  activePlaceKey = key;

  if (placeCache.has(key)) {
    pendingPlace = null;
    $('placeName').textContent = '地名：' + placeCache.get(key);
    return;
  }

  if (key === lastPlaceRequestKey) return;
  $('placeName').textContent = '地名を検索中…';
  pendingPlace = { key, lat, lng };
  schedulePlaceLookup();
}

function clearLocation() {
  activePlaceKey = '';
  pendingPlace = null;

  if (placeLookupTimer) {
    clearTimeout(placeLookupTimer);
    placeLookupTimer = null;
  }

  $('coordinates').textContent = '緯度・経度：—';
  $('placeName').textContent = '地名：—';
}

function fmt(d) {
  return d && d.getTime() !== 0 ? d.toLocaleString('ja-JP') : '時刻不明';
}

function distText(meters) {
  return meters >= 1000
    ? (meters / 1000).toFixed(1) + ' km'
    : Math.round(meters) + ' m';
}

function clearMap() {
  routeLayers.forEach((layer) => map.removeLayer(layer));
  routeLayers = [];

  if (marker) {
    map.removeLayer(marker);
    marker = null;
  }
}
function render() {
  pause();
  clearMap();
  followInitialized = false;

  const mode = $('mode').value;
  filtered = all.filter((segment) => mode === 'all' || segment.mode === mode);

  if (!filtered.length) {
    $('status').textContent = '選択条件に一致する移動区間がありません。';
    $('count').textContent = '0';
    $('distance').textContent = '—';
    $('rangeInfo').textContent = '期間：—';
    $('segments').textContent = '表示できる移動区間がありません。';
    $('slider').disabled = true;
    $('play').disabled = true;
    $('reset').disabled = true;
    $('backDay').disabled = true;
    $('forwardDay').disabled = true;
    $('time').textContent = '—';
    $('progress').textContent = '0%';
    clearLocation();
    return;
  }

  filtered.forEach((segment) => {
    const line = L.polyline(segment.points, {
      color: colors[segment.mode] || '#70b8ff',
      weight: 4,
      opacity: 0.7,
      dashArray: segment.estimated ? '8 7' : null,
    }).addTo(map);
    routeLayers.push(line);
  });

  const sum = filtered.reduce(
    (total, segment) => total + segment.distance,
    0,
  );
  $('count').textContent = filtered.length.toLocaleString();
  $('distance').textContent = sum ? distText(sum) : '記録なし';
  $('rangeInfo').textContent =
    '期間：' + fmt(filtered[0].start) + ' ～ ' + fmt(filtered.at(-1).end);
  $('segments').innerHTML =
    filtered
      .slice(0, 100)
      .map(
        (segment, index) =>
          `<div class="segment"><b>${index + 1}. ${escapeHtml(modeLabel(segment.mode))}</b><br>${fmt(segment.start)} → ${fmt(segment.end)}<br>${segment.points.length}地点${segment.estimated ? ' · ' + distText(segment.distance) + '（推定）' : ''}</div>`,
      )
      .join('') +
    (filtered.length > 100
      ? `<div class="note">ほか ${filtered.length - 100} 区間</div>`
      : '');

  const start = filtered[0].start.getTime();
  const end = filtered.at(-1).end.getTime();
  totalDuration = Math.max(1, end - start);
  elapsed = 0;
  $('slider').disabled = false;
  $('slider').value = 0;
  $('play').disabled = false;
  $('reset').disabled = false;
  $('backDay').disabled = false;
  $('forwardDay').disabled = false;
  marker = L.circleMarker(filtered[0].points[0], {
    radius: 8,
    color: '#fff',
    weight: 2,
    fillColor: '#ff5b5b',
    fillOpacity: 1,
  }).addTo(map);
  updateAt(0);

  if (!tilesAdded) {
    tileLayer.addTo(map);
    tilesAdded = true;
  }

  const estimatedCount = filtered.filter(
    (segment) => segment.estimated,
  ).length;
  $('status').innerHTML = `<span class="success">${filtered.length}件の移動区間を読み込みました。（推定 ${estimatedCount}件）</span>`;
}

function escapeHtml(value) {
  const entities = {
    '&': '&amp;',
    '<': '&lt;',
    '>': '&gt;',
    '"': '&quot;',
    "'": '&#39;',
  };

  return String(value).replace(/[&<>"']/g, (character) => entities[character]);
}

function updateAt(ms) {
  if (!filtered.length || !marker) return;

  const first = filtered[0].start.getTime();
  const time = first + ms;
  let current = null;

  for (const segment of filtered) {
    if (
      time >= segment.start.getTime() &&
      time <= segment.end.getTime()
    ) {
      current = segment;
      break;
    }
    if (time < segment.start.getTime()) break;
  }

  if (!current) {
    current =
      filtered.find((segment) => segment.start.getTime() >= time) ||
      filtered.at(-1);
  }

  if (current) {
    const duration = Math.max(1, current.end - current.start);
    const fraction = Math.max(
      0,
      Math.min(1, (time - current.start) / duration),
    );
    const lastPointIndex = current.points.length - 1;
    const scaledIndex = fraction * lastPointIndex;
    const pointIndex = Math.min(
      lastPointIndex - 1,
      Math.floor(scaledIndex),
    );
    const pointFraction = Math.max(0, scaledIndex - pointIndex);
    const point =
      current.points.length === 1
        ? current.points[0]
        : [
            current.points[pointIndex][0] +
              (current.points[pointIndex + 1][0] -
                current.points[pointIndex][0]) *
                pointFraction,
            current.points[pointIndex][1] +
              (current.points[pointIndex + 1][1] -
                current.points[pointIndex][1]) *
                pointFraction,
          ];

    marker.setLatLng(point);
    updateLocation(point);
    if (!followInitialized) {
      map.setView(point, Math.min(14, Math.max(map.getZoom(), 13)), {
        animate: false,
      });
      followInitialized = true;
    } else {
      map.panInside(point, { padding: [80, 80], animate: false });
    }

    $('time').textContent =
      fmt(new Date(time)) + ' · ' + modeLabel(current.mode);
  }

  const percentage = Math.min(100, (ms / totalDuration) * 100);
  $('slider').value = Math.round(percentage * 10);
  $('progress').textContent = Math.round(percentage) + '%';
}

function seekTo(ms) {
  pause();
  elapsed = Math.max(0, Math.min(totalDuration, ms));
  updateAt(elapsed);
}

function skipDay(days) {
  if (!filtered.length) return;
  seekTo(elapsed + days * 24 * 60 * 60 * 1000);
}

function pause() {
  playing = false;
  if (raf) cancelAnimationFrame(raf);
  raf = null;
  $('play').textContent = '▶ 再生';
}

function tick(now) {
  if (!playing) return;
  if (!lastTick) lastTick = now;

  const delta = now - lastTick;
  lastTick = now;

  elapsed += delta * Number($('speed').value);
  if (elapsed >= totalDuration) {
    elapsed = totalDuration;
    updateAt(elapsed);
    pause();
    return;
  }
  updateAt(elapsed);
  raf = requestAnimationFrame(tick);
}

$('play').onclick = () => {
  if (!filtered.length) return;
  if (playing) {
    pause();
    return;
  }

  if (elapsed >= totalDuration) elapsed = 0;
  playing = true;
  lastTick = 0;
  $('play').textContent = 'Ⅱ 一時停止';
  raf = requestAnimationFrame(tick);
};

$('reset').onclick = () => seekTo(0);
$('backDay').onclick = () => skipDay(-1);
$('forwardDay').onclick = () => skipDay(1);

$('slider').oninput = () => {
  seekTo((Number($('slider').value) / 1000) * totalDuration);
};

$('speed').onchange = () => {
  lastTick = 0;
};

$('mode').onchange = () => render();

$('file').onchange = async e => {
  const file = e.target.files[0];
  if (!file) return;

  try {
    const root = JSON.parse(await file.text());
    all = fillGaps(extract(root));
    if (!all.length) {
      throw new Error(
        '移動経路を含むデータを見つけられませんでした。Google Maps TimelineのJSON形式か確認してください。',
      );
    }
    render();
  } catch (err) {
    $('status').innerHTML =
      '<span class="error">' +
      escapeHtml(err.message || err) +
      '</span>';
    all = [];
    filtered = [];
    pause();
    clearMap();
    clearLocation();
    $('count').textContent = '0';
    $('distance').textContent = '—';
    $('slider').disabled = true;
    $('play').disabled = true;
    $('reset').disabled = true;
    $('backDay').disabled = true;
    $('forwardDay').disabled = true;
  }
};
