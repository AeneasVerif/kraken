/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 */
(function (global) {
  "use strict";

  const DEG2RAD = Math.PI / 180;

  function clamp(v, lo, hi) {
    return v < lo ? lo : v > hi ? hi : v;
  }

  function vec3Sub(a, b) {
    return [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
  }

  function vec3Cross(a, b) {
    return [
      a[1] * b[2] - a[2] * b[1],
      a[2] * b[0] - a[0] * b[2],
      a[0] * b[1] - a[1] * b[0],
    ];
  }

  function vec3Dot(a, b) {
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
  }

  function vec3Normalize(v) {
    const len = Math.hypot(v[0], v[1], v[2]);
    if (len < 1e-12) {
      return [0, 0, 1];
    }
    return [v[0] / len, v[1] / len, v[2] / len];
  }

  function mat4Perspective(fovRad, aspect, near, far) {
    const f = 1.0 / Math.tan(fovRad * 0.5);
    const nf = 1.0 / (near - far);
    return new Float32Array([
      f / aspect, 0, 0, 0,
      0, f, 0, 0,
      0, 0, (far + near) * nf, -1,
      0, 0, 2 * far * near * nf, 0,
    ]);
  }

  function mat4LookAt(eye, target, up) {
    const f = vec3Normalize(vec3Sub(target, eye));
    let s = vec3Cross(f, up);
    if (Math.hypot(s[0], s[1], s[2]) < 1e-9) {
      s = vec3Cross(f, [0, 1, 0]);
    }
    s = vec3Normalize(s);
    const u = vec3Cross(s, f);
    return new Float32Array([
      s[0], u[0], -f[0], 0,
      s[1], u[1], -f[1], 0,
      s[2], u[2], -f[2], 0,
      -vec3Dot(s, eye), -vec3Dot(u, eye), vec3Dot(f, eye), 1,
    ]);
  }

  function mat4Multiply(a, b) {
    const out = new Float32Array(16);
    for (let col = 0; col < 4; col += 1) {
      const b0 = b[col * 4];
      const b1 = b[col * 4 + 1];
      const b2 = b[col * 4 + 2];
      const b3 = b[col * 4 + 3];
      out[col * 4] = a[0] * b0 + a[4] * b1 + a[8] * b2 + a[12] * b3;
      out[col * 4 + 1] = a[1] * b0 + a[5] * b1 + a[9] * b2 + a[13] * b3;
      out[col * 4 + 2] = a[2] * b0 + a[6] * b1 + a[10] * b2 + a[14] * b3;
      out[col * 4 + 3] = a[3] * b0 + a[7] * b1 + a[11] * b2 + a[15] * b3;
    }
    return out;
  }

  function hslToRgb(h, s, l) {
    const c = (1 - Math.abs(2 * l - 1)) * s;
    const hp = ((h % 360) + 360) % 360 / 60;
    const x = c * (1 - Math.abs((hp % 2) - 1));
    let r = 0;
    let g = 0;
    let b = 0;
    if (hp < 1) {
      r = c;
      g = x;
    } else if (hp < 2) {
      r = x;
      g = c;
    } else if (hp < 3) {
      g = c;
      b = x;
    } else if (hp < 4) {
      g = x;
      b = c;
    } else if (hp < 5) {
      r = x;
      b = c;
    } else {
      r = c;
      b = x;
    }
    const m = l - c * 0.5;
    return [r + m, g + m, b + m];
  }

  function faceIdToRgb(faceId) {
    // Muted precision CAD palette (steel blues, teals, anodized slates, warm titanium)
    const palette = [
      [0.54, 0.68, 0.80],
      [0.44, 0.66, 0.72],
      [0.62, 0.70, 0.78],
      [0.48, 0.62, 0.76],
      [0.56, 0.72, 0.68],
      [0.68, 0.72, 0.76],
      [0.50, 0.60, 0.70],
      [0.64, 0.68, 0.64],
      [0.42, 0.60, 0.68],
      [0.60, 0.66, 0.74],
      [0.52, 0.70, 0.76],
      [0.66, 0.69, 0.72],
    ];
    const id = Math.abs(faceId | 0);
    if (id < palette.length) {
      return palette[id];
    }
    // Deterministic fallback staying within cool industrial blue-teal-slate spectrum
    const hue = 175 + ((id * 47) % 65);
    const sat = 0.24 + ((id * 13) % 16) * 0.01;
    const lig = 0.52 + ((id * 19) % 18) * 0.01;
    return hslToRgb(hue, sat, lig);
  }

  function niceGridStep(span) {
    const raw = Math.max(span, 1e-3) / 10;
    const mag = Math.pow(10, Math.floor(Math.log10(raw)));
    const norm = raw / mag;
    if (norm < 1.5) return mag;
    if (norm < 3.5) return 2 * mag;
    if (norm < 7.5) return 5 * mag;
    return 10 * mag;
  }

  function buildGridAndAxes(bbox) {
    const xmin = bbox ? bbox[0] : -20;
    const ymin = bbox ? bbox[1] : -20;
    const zmin = bbox ? bbox[2] : 0;
    const xmax = bbox ? bbox[3] : 20;
    const ymax = bbox ? bbox[4] : 20;
    const zmax = bbox ? bbox[5] : 20;

    const cx = 0.5 * (xmin + xmax);
    const cy = 0.5 * (ymin + ymax);
    const span = Math.max(xmax - xmin, ymax - ymin, zmax - zmin, 10);
    const step = niceGridStep(span);
    const half = Math.ceil((span * 0.95) / step) * step;
    const gx0 = Math.floor((cx - half) / step) * step;
    const gx1 = Math.ceil((cx + half) / step) * step;
    const gy0 = Math.floor((cy - half) / step) * step;
    const gy1 = Math.ceil((cy + half) / step) * step;
    const zPlane = zmin - span * 0.002;

    const verts = [];
    const cols = [];
    function pushLine(x0, y0, z0, x1, y1, z1, r, g, b) {
      verts.push(x0, y0, z0, x1, y1, z1);
      cols.push(r, g, b, r, g, b);
    }

    const maxLines = 80;
    let count = 0;
    for (let x = gx0; x <= gx1 + step * 0.25 && count < maxLines; x += step) {
      const major = Math.abs(x) < step * 0.05;
      const c = major ? [0.28, 0.36, 0.46] : [0.16, 0.21, 0.28];
      pushLine(x, gy0, zPlane, x, gy1, zPlane, c[0], c[1], c[2]);
      count += 1;
    }
    count = 0;
    for (let y = gy0; y <= gy1 + step * 0.25 && count < maxLines; y += step) {
      const major = Math.abs(y) < step * 0.05;
      const c = major ? [0.28, 0.36, 0.46] : [0.16, 0.21, 0.28];
      pushLine(gx0, y, zPlane, gx1, y, zPlane, c[0], c[1], c[2]);
      count += 1;
    }

    // World origin RGB XYZ axes
    const axisLen = Math.max(span * 0.45, step * 2);
    pushLine(0, 0, 0, axisLen, 0, 0, 0.95, 0.36, 0.36);
    pushLine(0, 0, 0, 0, axisLen, 0, 0.30, 0.86, 0.48);
    pushLine(0, 0, 0, 0, 0, axisLen, 0.36, 0.65, 0.98);

    return {
      positions: new Float32Array(verts),
      colors: new Float32Array(cols),
      vertexCount: verts.length / 3,
    };
  }

  function processMeshBuffers(mesh) {
    const pos = mesh.positions || [];
    const nrm = mesh.normals || [];
    const fids = mesh.face_ids || [];
    const nTris = Math.min(
      mesh.n_tris | 0,
      Math.floor(pos.length / 9)
    );

    const triPositions = new Float32Array(nTris * 9);
    const triNormals = new Float32Array(nTris * 9);
    const triColors = new Float32Array(nTris * 9);
    const wireVerts = new Float32Array(nTris * 18);

    const edgeMap = new Map();
    const bbox = mesh.bbox && mesh.bbox.length === 6 ? mesh.bbox : null;
    const span = bbox
      ? Math.max(bbox[3] - bbox[0], bbox[4] - bbox[1], bbox[5] - bbox[2], 1.0)
      : 10.0;
    const quantScale = 2000.0 / span;

    function vKey(x, y, z) {
      return (
        Math.round(x * quantScale) +
        "," +
        Math.round(y * quantScale) +
        "," +
        Math.round(z * quantScale)
      );
    }

    function recordEdge(ax, ay, az, bx, by, bz, faceId, nx, ny, nz) {
      const ka = vKey(ax, ay, az);
      const kb = vKey(bx, by, bz);
      const key = ka < kb ? ka + "|" + kb : kb + "|" + ka;
      const prev = edgeMap.get(key);
      if (!prev) {
        edgeMap.set(key, {
          ax, ay, az, bx, by, bz,
          faceId, nx, ny, nz,
          isFeature: false,
          count: 1,
        });
      } else {
        prev.count += 1;
        const dot = prev.nx * nx + prev.ny * ny + prev.nz * nz;
        if (prev.faceId !== faceId || dot < 0.92) {
          prev.isFeature = true;
        }
      }
    }

    for (let t = 0; t < nTris; t += 1) {
      const pOff = t * 9;
      const x0 = pos[pOff];
      const y0 = pos[pOff + 1];
      const z0 = pos[pOff + 2];
      const x1 = pos[pOff + 3];
      const y1 = pos[pOff + 4];
      const z1 = pos[pOff + 5];
      const x2 = pos[pOff + 6];
      const y2 = pos[pOff + 7];
      const z2 = pos[pOff + 8];

      triPositions[pOff] = x0;
      triPositions[pOff + 1] = y0;
      triPositions[pOff + 2] = z0;
      triPositions[pOff + 3] = x1;
      triPositions[pOff + 4] = y1;
      triPositions[pOff + 5] = z1;
      triPositions[pOff + 6] = x2;
      triPositions[pOff + 7] = y2;
      triPositions[pOff + 8] = z2;

      // Fallback flat normal if provided normals are zero or missing
      const e1 = [x1 - x0, y1 - y0, z1 - z0];
      const e2 = [x2 - x0, y2 - y0, z2 - z0];
      const fn = vec3Normalize(vec3Cross(e1, e2));

      for (let v = 0; v < 3; v += 1) {
        const idx = pOff + v * 3;
        const nx = nrm.length >= idx + 3 ? nrm[idx] : fn[0];
        const ny = nrm.length >= idx + 3 ? nrm[idx + 1] : fn[1];
        const nz = nrm.length >= idx + 3 ? nrm[idx + 2] : fn[2];
        const nLen = Math.hypot(nx, ny, nz);
        if (nLen > 1e-8) {
          triNormals[idx] = nx / nLen;
          triNormals[idx + 1] = ny / nLen;
          triNormals[idx + 2] = nz / nLen;
        } else {
          triNormals[idx] = fn[0];
          triNormals[idx + 1] = fn[1];
          triNormals[idx + 2] = fn[2];
        }
      }

      const fid = fids.length > t ? fids[t] : 0;
      const rgb = faceIdToRgb(fid);
      for (let v = 0; v < 3; v += 1) {
        const idx = pOff + v * 3;
        triColors[idx] = rgb[0];
        triColors[idx + 1] = rgb[1];
        triColors[idx + 2] = rgb[2];
      }

      const wOff = t * 18;
      wireVerts[wOff] = x0;
      wireVerts[wOff + 1] = y0;
      wireVerts[wOff + 2] = z0;
      wireVerts[wOff + 3] = x1;
      wireVerts[wOff + 4] = y1;
      wireVerts[wOff + 5] = z1;

      wireVerts[wOff + 6] = x1;
      wireVerts[wOff + 7] = y1;
      wireVerts[wOff + 8] = z1;
      wireVerts[wOff + 9] = x2;
      wireVerts[wOff + 10] = y2;
      wireVerts[wOff + 11] = z2;

      wireVerts[wOff + 12] = x2;
      wireVerts[wOff + 13] = y2;
      wireVerts[wOff + 14] = z2;
      wireVerts[wOff + 15] = x0;
      wireVerts[wOff + 16] = y0;
      wireVerts[wOff + 17] = z0;

      recordEdge(x0, y0, z0, x1, y1, z1, fid, fn[0], fn[1], fn[2]);
      recordEdge(x1, y1, z1, x2, y2, z2, fid, fn[0], fn[1], fn[2]);
      recordEdge(x2, y2, z2, x0, y0, z0, fid, fn[0], fn[1], fn[2]);
    }

    const featList = [];
    edgeMap.forEach(function (entry) {
      if (entry.isFeature || entry.count === 1) {
        featList.push(
          entry.ax, entry.ay, entry.az,
          entry.bx, entry.by, entry.bz
        );
      }
    });

    return {
      nTris,
      triPositions,
      triNormals,
      triColors,
      wirePositions: wireVerts,
      wireVertexCount: nTris * 6,
      featurePositions: new Float32Array(featList),
      featureVertexCount: featList.length / 3,
      bbox: bbox || [-10, -10, 0, 10, 10, 10],
    };
  }

  class OrbitCamera {
    constructor(canvas, onUpdate) {
      this.canvas = canvas;
      this.onUpdate = onUpdate;
      this.target = [15, 10, 5];
      this.yaw = -52 * DEG2RAD;
      this.pitch = 28 * DEG2RAD;
      this.distance = 75;
      this.fovRad = 38 * DEG2RAD;
      this.bbox = [-20, -20, 0, 20, 20, 20];
      this._anim = null;
      this._dragMode = null;
      this._lastX = 0;
      this._lastY = 0;
      this._pointers = new Map();
      this._lastPinchDist = 0;
      this._bindEvents();
    }

    getEye() {
      const cp = Math.cos(this.pitch);
      return [
        this.target[0] + this.distance * cp * Math.cos(this.yaw),
        this.target[1] + this.distance * cp * Math.sin(this.yaw),
        this.target[2] + this.distance * Math.sin(this.pitch),
      ];
    }

    getMatrices(width, height) {
      const aspect = Math.max(width, 1) / Math.max(height, 1);
      const near = Math.max(this.distance * 0.002, 1e-4);
      const far = Math.max(this.distance * 80, 2500);
      const eye = this.getEye();
      const view = mat4LookAt(eye, this.target, [0, 0, 1]);
      const proj = mat4Perspective(this.fovRad, aspect, near, far);
      const vp = mat4Multiply(proj, view);
      return { eye, view, proj, vp };
    }

    frameBBox(bbox, immediate) {
      if (!bbox || bbox.length !== 6) return;
      this.bbox = bbox.slice();
      const cx = 0.5 * (bbox[0] + bbox[3]);
      const cy = 0.5 * (bbox[1] + bbox[4]);
      const cz = 0.5 * (bbox[2] + bbox[5]);
      const dx = bbox[3] - bbox[0];
      const dy = bbox[4] - bbox[1];
      const dz = bbox[5] - bbox[2];
      const radius = Math.max(0.5 * Math.hypot(dx, dy, dz), 4.0);
      const dist = (radius / Math.sin(this.fovRad * 0.5)) * 1.18;
      this._animateTo([cx, cy, cz], -52 * DEG2RAD, 28 * DEG2RAD, dist, Boolean(immediate));
    }

    setPresetView(name) {
      const bbox = this.bbox;
      const cx = 0.5 * (bbox[0] + bbox[3]);
      const cy = 0.5 * (bbox[1] + bbox[4]);
      const cz = 0.5 * (bbox[2] + bbox[5]);
      const dx = bbox[3] - bbox[0];
      const dy = bbox[4] - bbox[1];
      const dz = bbox[5] - bbox[2];
      const radius = Math.max(0.5 * Math.hypot(dx, dy, dz), 4.0);
      const dist = (radius / Math.sin(this.fovRad * 0.5)) * 1.18;

      if (name === "front") {
        this._animateTo([cx, cy, cz], -90 * DEG2RAD, 2 * DEG2RAD, dist, false);
      } else if (name === "top") {
        this._animateTo([cx, cy, cz], -90 * DEG2RAD, 88 * DEG2RAD, dist, false);
      } else {
        this._animateTo([cx, cy, cz], -52 * DEG2RAD, 28 * DEG2RAD, dist, false);
      }
    }

    _animateTo(target, yaw, pitch, distance, immediate) {
      if (this._anim) {
        cancelAnimationFrame(this._anim);
        this._anim = null;
      }
      if (immediate) {
        this.target = target.slice();
        this.yaw = yaw;
        this.pitch = clamp(pitch, -1.54, 1.54);
        this.distance = Math.max(distance, 1e-3);
        this.onUpdate();
        return;
      }
      const start = performance.now();
      const duration = 220;
      const fromTarget = this.target.slice();
      const fromYaw = this.yaw;
      const fromPitch = this.pitch;
      const fromDist = this.distance;
      const self = this;

      function step(now) {
        const t = clamp((now - start) / duration, 0, 1);
        const ease = 1 - Math.pow(1 - t, 3);
        self.target = [
          fromTarget[0] + (target[0] - fromTarget[0]) * ease,
          fromTarget[1] + (target[1] - fromTarget[1]) * ease,
          fromTarget[2] + (target[2] - fromTarget[2]) * ease,
        ];
        self.yaw = fromYaw + (yaw - fromYaw) * ease;
        self.pitch = clamp(fromPitch + (pitch - fromPitch) * ease, -1.54, 1.54);
        self.distance = Math.max(fromDist + (distance - fromDist) * ease, 1e-3);
        self.onUpdate();
        if (t < 1) {
          self._anim = requestAnimationFrame(step);
        } else {
          self._anim = null;
        }
      }
      this._anim = requestAnimationFrame(step);
    }

    _panByPixels(dx, dy) {
      const eye = this.getEye();
      const forward = vec3Normalize(vec3Sub(this.target, eye));
      let right = vec3Cross(forward, [0, 0, 1]);
      if (Math.hypot(right[0], right[1], right[2]) < 1e-8) {
        right = vec3Cross(forward, [0, 1, 0]);
      }
      right = vec3Normalize(right);
      const up = vec3Cross(right, forward);
      const h = Math.max(this.canvas.clientHeight, 1);
      const worldPerPx = (2 * this.distance * Math.tan(this.fovRad * 0.5)) / h;
      this.target[0] += (-dx * right[0] + dy * up[0]) * worldPerPx;
      this.target[1] += (-dx * right[1] + dy * up[1]) * worldPerPx;
      this.target[2] += (-dx * right[2] + dy * up[2]) * worldPerPx;
    }

    _bindEvents() {
      this._onContextMenu = function (ev) {
        ev.preventDefault();
      };

      this._onPointerDown = (ev) => {
        if (this._anim) {
          cancelAnimationFrame(this._anim);
          this._anim = null;
        }
        this.canvas.setPointerCapture(ev.pointerId);
        this._pointers.set(ev.pointerId, { x: ev.clientX, y: ev.clientY });
        if (this._pointers.size === 1) {
          const isPan = ev.button === 2 || ev.button === 1 || ev.shiftKey;
          this._dragMode = isPan ? "pan" : "orbit";
          this._lastX = ev.clientX;
          this._lastY = ev.clientY;
        } else if (this._pointers.size === 2) {
          const pts = Array.from(this._pointers.values());
          this._lastPinchDist = Math.hypot(pts[1].x - pts[0].x, pts[1].y - pts[0].y);
          this._dragMode = "pinch";
        }
      };

      this._onPointerMove = (ev) => {
        if (!this._pointers.has(ev.pointerId)) return;
        this._pointers.set(ev.pointerId, { x: ev.clientX, y: ev.clientY });

        if (this._pointers.size === 2 && this._dragMode === "pinch") {
          const pts = Array.from(this._pointers.values());
          const dist = Math.hypot(pts[1].x - pts[0].x, pts[1].y - pts[0].y);
          if (this._lastPinchDist > 1 && dist > 1) {
            const scale = this._lastPinchDist / dist;
            this.distance = clamp(this.distance * scale, 1e-4, 1e5);
            this.onUpdate();
          }
          this._lastPinchDist = dist;
          return;
        }

        const dx = ev.clientX - this._lastX;
        const dy = ev.clientY - this._lastY;
        this._lastX = ev.clientX;
        this._lastY = ev.clientY;

        if (this._dragMode === "orbit") {
          this.yaw -= dx * 0.0075;
          this.pitch = clamp(this.pitch + dy * 0.0075, -1.54, 1.54);
          this.onUpdate();
        } else if (this._dragMode === "pan") {
          this._panByPixels(dx, dy);
          this.onUpdate();
        }
      };

      this._onPointerUp = (ev) => {
        this._pointers.delete(ev.pointerId);
        if (this._pointers.size === 0) {
          this._dragMode = null;
        }
      };

      this._onWheel = (ev) => {
        ev.preventDefault();
        if (this._anim) {
          cancelAnimationFrame(this._anim);
          this._anim = null;
        }
        const factor = Math.exp(ev.deltaY * 0.0012);
        this.distance = clamp(this.distance * factor, 1e-4, 1e5);
        this.onUpdate();
      };

      this.canvas.addEventListener("contextmenu", this._onContextMenu);
      this.canvas.addEventListener("pointerdown", this._onPointerDown);
      this.canvas.addEventListener("pointermove", this._onPointerMove);
      this.canvas.addEventListener("pointerup", this._onPointerUp);
      this.canvas.addEventListener("pointercancel", this._onPointerUp);
      this.canvas.addEventListener("wheel", this._onWheel, { passive: false });
    }

    dispose() {
      if (this._anim) cancelAnimationFrame(this._anim);
      this.canvas.removeEventListener("contextmenu", this._onContextMenu);
      this.canvas.removeEventListener("pointerdown", this._onPointerDown);
      this.canvas.removeEventListener("pointermove", this._onPointerMove);
      this.canvas.removeEventListener("pointerup", this._onPointerUp);
      this.canvas.removeEventListener("pointercancel", this._onPointerUp);
      this.canvas.removeEventListener("wheel", this._onWheel);
    }
  }

  class WebGLCadRenderer {
    constructor(canvas, gl) {
      this.canvas = canvas;
      this.gl = gl;
      this.mode = "WebGL 1.0";
      this.options = {
        solid: true,
        wireframe: false,
        faceColors: true,
        grid: true,
      };
      this.meshData = null;
      this.gridData = buildGridAndAxes([-20, -20, 0, 20, 20, 20]);
      this.camera = new OrbitCamera(canvas, () => this.render());
      this._initShaders();
      this._initBuffers();
      this._uploadGrid();
      this.resize();
    }

    _compileShader(type, source) {
      const gl = this.gl;
      const sh = gl.createShader(type);
      gl.shaderSource(sh, source);
      gl.compileShader(sh);
      if (!gl.getShaderParameter(sh, gl.COMPILE_STATUS)) {
        const msg = gl.getShaderInfoLog(sh) || "shader compile failed";
        gl.deleteShader(sh);
        throw new Error(msg);
      }
      return sh;
    }

    _linkProgram(vsSrc, fsSrc) {
      const gl = this.gl;
      const vs = this._compileShader(gl.VERTEX_SHADER, vsSrc);
      const fs = this._compileShader(gl.FRAGMENT_SHADER, fsSrc);
      const prog = gl.createProgram();
      gl.attachShader(prog, vs);
      gl.attachShader(prog, fs);
      gl.linkProgram(prog);
      gl.deleteShader(vs);
      gl.deleteShader(fs);
      if (!gl.getProgramParameter(prog, gl.LINK_STATUS)) {
        const msg = gl.getProgramInfoLog(prog) || "program link failed";
        gl.deleteProgram(prog);
        throw new Error(msg);
      }
      return prog;
    }

    _initShaders() {
      const solidVs = [
        "attribute vec3 aPos;",
        "attribute vec3 aNormal;",
        "attribute vec3 aColor;",
        "uniform mat4 uViewProj;",
        "varying vec3 vNormal;",
        "varying vec3 vWorldPos;",
        "varying vec3 vColor;",
        "void main() {",
        "  vWorldPos = aPos;",
        "  vNormal = aNormal;",
        "  vColor = aColor;",
        "  gl_Position = uViewProj * vec4(aPos, 1.0);",
        "}",
      ].join("\n");

      const solidFs = [
        "precision mediump float;",
        "varying vec3 vNormal;",
        "varying vec3 vWorldPos;",
        "varying vec3 vColor;",
        "uniform vec3 uEyePos;",
        "uniform float uUseFaceColors;",
        "void main() {",
        "  vec3 n = normalize(vNormal);",
        "  if (!gl_FrontFacing) { n = -n; }",
        "  vec3 base = mix(vec3(0.64, 0.72, 0.80), vColor, uUseFaceColors);",
        "  vec3 viewDir = normalize(uEyePos - vWorldPos);",
        "  vec3 keyDir = normalize(vec3(0.55, -0.45, 0.70));",
        "  vec3 fillDir = normalize(vec3(-0.60, 0.65, 0.35));",
        "  vec3 rimDir = normalize(vec3(-0.25, -0.80, 0.50));",
        "  float keyDiff = max(dot(n, keyDir), 0.0);",
        "  float fillDiff = max(dot(n, fillDir), 0.0);",
        "  float hemi = 0.5 + 0.5 * n.z;",
        "  vec3 ambient = mix(vec3(0.14, 0.17, 0.22), vec3(0.28, 0.33, 0.40), hemi);",
        "  vec3 halfKey = normalize(keyDir + viewDir);",
        "  float spec = pow(max(dot(n, halfKey), 0.0), 42.0) * 0.32;",
        "  float rim = pow(1.0 - max(dot(n, viewDir), 0.0), 3.0) * max(dot(n, rimDir), 0.0) * 0.18;",
        "  vec3 lit = base * (ambient + keyDiff * 0.72 * vec3(1.0, 0.98, 0.95) + fillDiff * 0.30 * vec3(0.75, 0.88, 1.0)) + vec3(spec + rim);",
        "  gl_FragColor = vec4(lit, 1.0);",
        "}",
      ].join("\n");

      const lineVs = [
        "attribute vec3 aPos;",
        "attribute vec3 aColor;",
        "uniform mat4 uViewProj;",
        "varying vec3 vColor;",
        "void main() {",
        "  vColor = aColor;",
        "  gl_Position = uViewProj * vec4(aPos, 1.0);",
        "}",
      ].join("\n");

      const lineFs = [
        "precision mediump float;",
        "varying vec3 vColor;",
        "uniform vec4 uFlatColor;",
        "uniform float uUseFlatColor;",
        "void main() {",
        "  vec4 col = mix(vec4(vColor, 1.0), uFlatColor, uUseFlatColor);",
        "  gl_FragColor = col;",
        "}",
      ].join("\n");

      const gl = this.gl;
      this.solidProg = this._linkProgram(solidVs, solidFs);
      this.solidLoc = {
        aPos: gl.getAttribLocation(this.solidProg, "aPos"),
        aNormal: gl.getAttribLocation(this.solidProg, "aNormal"),
        aColor: gl.getAttribLocation(this.solidProg, "aColor"),
        uViewProj: gl.getUniformLocation(this.solidProg, "uViewProj"),
        uEyePos: gl.getUniformLocation(this.solidProg, "uEyePos"),
        uUseFaceColors: gl.getUniformLocation(this.solidProg, "uUseFaceColors"),
      };

      this.lineProg = this._linkProgram(lineVs, lineFs);
      this.lineLoc = {
        aPos: gl.getAttribLocation(this.lineProg, "aPos"),
        aColor: gl.getAttribLocation(this.lineProg, "aColor"),
        uViewProj: gl.getUniformLocation(this.lineProg, "uViewProj"),
        uFlatColor: gl.getUniformLocation(this.lineProg, "uFlatColor"),
        uUseFlatColor: gl.getUniformLocation(this.lineProg, "uUseFlatColor"),
      };
    }

    _initBuffers() {
      const gl = this.gl;
      this.buf = {
        triPos: gl.createBuffer(),
        triNrm: gl.createBuffer(),
        triCol: gl.createBuffer(),
        wirePos: gl.createBuffer(),
        featPos: gl.createBuffer(),
        gridPos: gl.createBuffer(),
        gridCol: gl.createBuffer(),
      };
    }

    _uploadGrid() {
      const gl = this.gl;
      gl.bindBuffer(gl.ARRAY_BUFFER, this.buf.gridPos);
      gl.bufferData(gl.ARRAY_BUFFER, this.gridData.positions, gl.STATIC_DRAW);
      gl.bindBuffer(gl.ARRAY_BUFFER, this.buf.gridCol);
      gl.bufferData(gl.ARRAY_BUFFER, this.gridData.colors, gl.STATIC_DRAW);
    }

    setMesh(mesh, frameCamera) {
      const gl = this.gl;
      this.meshData = processMeshBuffers(mesh);
      gl.bindBuffer(gl.ARRAY_BUFFER, this.buf.triPos);
      gl.bufferData(gl.ARRAY_BUFFER, this.meshData.triPositions, gl.STATIC_DRAW);
      gl.bindBuffer(gl.ARRAY_BUFFER, this.buf.triNrm);
      gl.bufferData(gl.ARRAY_BUFFER, this.meshData.triNormals, gl.STATIC_DRAW);
      gl.bindBuffer(gl.ARRAY_BUFFER, this.buf.triCol);
      gl.bufferData(gl.ARRAY_BUFFER, this.meshData.triColors, gl.STATIC_DRAW);
      gl.bindBuffer(gl.ARRAY_BUFFER, this.buf.wirePos);
      gl.bufferData(gl.ARRAY_BUFFER, this.meshData.wirePositions, gl.STATIC_DRAW);
      gl.bindBuffer(gl.ARRAY_BUFFER, this.buf.featPos);
      gl.bufferData(gl.ARRAY_BUFFER, this.meshData.featurePositions, gl.STATIC_DRAW);

      this.gridData = buildGridAndAxes(this.meshData.bbox);
      this._uploadGrid();

      if (frameCamera) {
        this.camera.frameBBox(this.meshData.bbox, true);
      } else {
        this.camera.bbox = this.meshData.bbox.slice();
        this.render();
      }
    }

    clearMesh() {
      this.meshData = null;
      this.render();
    }

    setOptions(opts) {
      Object.assign(this.options, opts);
      this.render();
    }

    setView(name) {
      this.camera.setPresetView(name);
    }

    resetCamera() {
      this.camera.frameBBox(this.camera.bbox, false);
    }

    resize() {
      const dpr = Math.min(window.devicePixelRatio || 1, 2);
      const w = Math.max(Math.floor(this.canvas.clientWidth * dpr), 1);
      const h = Math.max(Math.floor(this.canvas.clientHeight * dpr), 1);
      if (this.canvas.width !== w || this.canvas.height !== h) {
        this.canvas.width = w;
        this.canvas.height = h;
      }
      this.gl.viewport(0, 0, w, h);
      this.render();
    }

    render() {
      const gl = this.gl;
      const w = this.canvas.width;
      const h = this.canvas.height;
      if (w < 1 || h < 1) return;

      gl.clearColor(0.055, 0.075, 0.105, 1.0);
      gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
      gl.enable(gl.DEPTH_TEST);
      gl.depthFunc(gl.LEQUAL);
      gl.disable(gl.CULL_FACE);
      gl.enable(gl.BLEND);
      gl.blendFunc(gl.SRC_ALPHA, gl.ONE_MINUS_SRC_ALPHA);

      const { eye, vp } = this.camera.getMatrices(w, h);

      if (this.options.grid && this.gridData.vertexCount > 0) {
        gl.useProgram(this.lineProg);
        gl.uniformMatrix4fv(this.lineLoc.uViewProj, false, vp);
        gl.uniform1f(this.lineLoc.uUseFlatColor, 0.0);
        gl.uniform4f(this.lineLoc.uFlatColor, 1, 1, 1, 1);

        gl.bindBuffer(gl.ARRAY_BUFFER, this.buf.gridPos);
        gl.enableVertexAttribArray(this.lineLoc.aPos);
        gl.vertexAttribPointer(this.lineLoc.aPos, 3, gl.FLOAT, false, 0, 0);

        gl.bindBuffer(gl.ARRAY_BUFFER, this.buf.gridCol);
        gl.enableVertexAttribArray(this.lineLoc.aColor);
        gl.vertexAttribPointer(this.lineLoc.aColor, 3, gl.FLOAT, false, 0, 0);

        gl.drawArrays(gl.LINES, 0, this.gridData.vertexCount);
      }

      if (!this.meshData || this.meshData.nTris === 0) return;

      if (this.options.solid) {
        gl.enable(gl.POLYGON_OFFSET_FILL);
        gl.polygonOffset(1.0, 1.0);

        gl.useProgram(this.solidProg);
        gl.uniformMatrix4fv(this.solidLoc.uViewProj, false, vp);
        gl.uniform3f(this.solidLoc.uEyePos, eye[0], eye[1], eye[2]);
        gl.uniform1f(
          this.solidLoc.uUseFaceColors,
          this.options.faceColors ? 1.0 : 0.0
        );

        gl.bindBuffer(gl.ARRAY_BUFFER, this.buf.triPos);
        gl.enableVertexAttribArray(this.solidLoc.aPos);
        gl.vertexAttribPointer(this.solidLoc.aPos, 3, gl.FLOAT, false, 0, 0);

        gl.bindBuffer(gl.ARRAY_BUFFER, this.buf.triNrm);
        gl.enableVertexAttribArray(this.solidLoc.aNormal);
        gl.vertexAttribPointer(this.solidLoc.aNormal, 3, gl.FLOAT, false, 0, 0);

        gl.bindBuffer(gl.ARRAY_BUFFER, this.buf.triCol);
        gl.enableVertexAttribArray(this.solidLoc.aColor);
        gl.vertexAttribPointer(this.solidLoc.aColor, 3, gl.FLOAT, false, 0, 0);

        gl.drawArrays(gl.TRIANGLES, 0, this.meshData.nTris * 3);
        gl.disable(gl.POLYGON_OFFSET_FILL);

        // Crisp CAD feature/crease edges on solid
        if (this.meshData.featureVertexCount > 0) {
          gl.useProgram(this.lineProg);
          gl.uniformMatrix4fv(this.lineLoc.uViewProj, false, vp);
          gl.uniform1f(this.lineLoc.uUseFlatColor, 1.0);
          gl.uniform4f(this.lineLoc.uFlatColor, 0.07, 0.11, 0.16, 0.78);

          gl.bindBuffer(gl.ARRAY_BUFFER, this.buf.featPos);
          gl.enableVertexAttribArray(this.lineLoc.aPos);
          gl.vertexAttribPointer(this.lineLoc.aPos, 3, gl.FLOAT, false, 0, 0);
          gl.disableVertexAttribArray(this.lineLoc.aColor);
          gl.vertexAttrib3f(this.lineLoc.aColor, 0.07, 0.11, 0.16);

          gl.drawArrays(gl.LINES, 0, this.meshData.featureVertexCount);
        }
      }

      if (this.options.wireframe && this.meshData.wireVertexCount > 0) {
        gl.useProgram(this.lineProg);
        gl.uniformMatrix4fv(this.lineLoc.uViewProj, false, vp);
        gl.uniform1f(this.lineLoc.uUseFlatColor, 1.0);
        if (this.options.solid) {
          gl.uniform4f(this.lineLoc.uFlatColor, 0.22, 0.74, 0.97, 0.34);
        } else {
          gl.uniform4f(this.lineLoc.uFlatColor, 0.36, 0.80, 0.98, 0.85);
        }

        gl.bindBuffer(gl.ARRAY_BUFFER, this.buf.wirePos);
        gl.enableVertexAttribArray(this.lineLoc.aPos);
        gl.vertexAttribPointer(this.lineLoc.aPos, 3, gl.FLOAT, false, 0, 0);
        gl.disableVertexAttribArray(this.lineLoc.aColor);
        gl.vertexAttrib3f(this.lineLoc.aColor, 0.36, 0.80, 0.98);

        gl.drawArrays(gl.LINES, 0, this.meshData.wireVertexCount);
      }
    }

    getMode() {
      return this.mode;
    }

    dispose() {
      this.camera.dispose();
    }
  }

  class Canvas2DCadRenderer {
    constructor(canvas) {
      this.canvas = canvas;
      this.ctx = canvas.getContext("2d");
      this.mode = "Canvas 2D";
      this.options = {
        solid: true,
        wireframe: false,
        faceColors: true,
        grid: true,
      };
      this.meshData = null;
      this.gridData = buildGridAndAxes([-20, -20, 0, 20, 20, 20]);
      this.camera = new OrbitCamera(canvas, () => this.render());
      this.resize();
    }

    setMesh(mesh, frameCamera) {
      this.meshData = processMeshBuffers(mesh);
      this.gridData = buildGridAndAxes(this.meshData.bbox);
      if (frameCamera) {
        this.camera.frameBBox(this.meshData.bbox, true);
      } else {
        this.camera.bbox = this.meshData.bbox.slice();
        this.render();
      }
    }

    clearMesh() {
      this.meshData = null;
      this.render();
    }

    setOptions(opts) {
      Object.assign(this.options, opts);
      this.render();
    }

    setView(name) {
      this.camera.setPresetView(name);
    }

    resetCamera() {
      this.camera.frameBBox(this.camera.bbox, false);
    }

    resize() {
      const dpr = Math.min(window.devicePixelRatio || 1, 2);
      const w = Math.max(Math.floor(this.canvas.clientWidth * dpr), 1);
      const h = Math.max(Math.floor(this.canvas.clientHeight * dpr), 1);
      if (this.canvas.width !== w || this.canvas.height !== h) {
        this.canvas.width = w;
        this.canvas.height = h;
      }
      this.render();
    }

    _project(x, y, z, vp, w, h) {
      const cx = vp[0] * x + vp[4] * y + vp[8] * z + vp[12];
      const cy = vp[1] * x + vp[5] * y + vp[9] * z + vp[13];
      const cz = vp[2] * x + vp[6] * y + vp[10] * z + vp[14];
      const cw = vp[3] * x + vp[7] * y + vp[11] * z + vp[15];
      if (cw <= 1e-5) return null;
      return [
        (cx / cw * 0.5 + 0.5) * w,
        (0.5 - cy / cw * 0.5) * h,
        cz / cw,
      ];
    }

    render() {
      const ctx = this.ctx;
      if (!ctx) return;
      const w = this.canvas.width;
      const h = this.canvas.height;
      ctx.fillStyle = "#0e131b";
      ctx.fillRect(0, 0, w, h);

      const { vp } = this.camera.getMatrices(w, h);

      if (this.options.grid && this.gridData) {
        const p = this.gridData.positions;
        const c = this.gridData.colors;
        ctx.lineWidth = 1;
        for (let i = 0; i < this.gridData.vertexCount; i += 2) {
          const o = i * 3;
          const a = this._project(p[o], p[o + 1], p[o + 2], vp, w, h);
          const b = this._project(p[o + 3], p[o + 4], p[o + 5], vp, w, h);
          if (!a || !b) continue;
          ctx.strokeStyle =
            "rgb(" +
            Math.round(c[o] * 255) + "," +
            Math.round(c[o + 1] * 255) + "," +
            Math.round(c[o + 2] * 255) + ")";
          ctx.beginPath();
          ctx.moveTo(a[0], a[1]);
          ctx.lineTo(b[0], b[1]);
          ctx.stroke();
        }
      }

      if (!this.meshData || this.meshData.nTris === 0) return;

      const pos = this.meshData.triPositions;
      const nrm = this.meshData.triNormals;
      const col = this.meshData.triColors;
      const tris = [];
      const keyDir = vec3Normalize([0.55, -0.45, 0.7]);

      for (let t = 0; t < this.meshData.nTris; t += 1) {
        const o = t * 9;
        const p0 = this._project(pos[o], pos[o + 1], pos[o + 2], vp, w, h);
        const p1 = this._project(pos[o + 3], pos[o + 4], pos[o + 5], vp, w, h);
        const p2 = this._project(pos[o + 6], pos[o + 7], pos[o + 8], vp, w, h);
        if (!p0 || !p1 || !p2) continue;

        const depth = (p0[2] + p1[2] + p2[2]) / 3;
        const lum = 0.34 + 0.66 * Math.abs(
          nrm[o] * keyDir[0] + nrm[o + 1] * keyDir[1] + nrm[o + 2] * keyDir[2]
        );
        const br = this.options.faceColors ? col[o] : 0.64;
        const bg = this.options.faceColors ? col[o + 1] : 0.72;
        const bb = this.options.faceColors ? col[o + 2] : 0.80;
        tris.push({
          p0, p1, p2, depth,
          fill:
            "rgb(" +
            Math.round(clamp(br * lum, 0, 1) * 255) + "," +
            Math.round(clamp(bg * lum, 0, 1) * 255) + "," +
            Math.round(clamp(bb * lum, 0, 1) * 255) + ")",
        });
      }

      tris.sort(function (a, b) {
        return b.depth - a.depth;
      });

      for (let i = 0; i < tris.length; i += 1) {
        const tr = tris[i];
        ctx.beginPath();
        ctx.moveTo(tr.p0[0], tr.p0[1]);
        ctx.lineTo(tr.p1[0], tr.p1[1]);
        ctx.lineTo(tr.p2[0], tr.p2[1]);
        ctx.closePath();
        if (this.options.solid) {
          ctx.fillStyle = tr.fill;
          ctx.fill();
        }
        if (this.options.wireframe) {
          ctx.strokeStyle = this.options.solid
            ? "rgba(56, 189, 248, 0.35)"
            : "rgba(56, 189, 248, 0.85)";
          ctx.lineWidth = 0.9;
          ctx.stroke();
        }
      }
    }

    getMode() {
      return this.mode;
    }

    dispose() {
      this.camera.dispose();
    }
  }

  class ThreeAdapter {
    constructor(canvas, THREE) {
      this.canvas = canvas;
      this.THREE = THREE;
      this.mode = "Three.js";
      this.options = {
        solid: true,
        wireframe: false,
        faceColors: true,
        grid: true,
      };
      this.renderer = new THREE.WebGLRenderer({ canvas, antialias: true });
      this.renderer.setClearColor(0x0e131b, 1);
      this.scene = new THREE.Scene();
      this.threeCam = new THREE.PerspectiveCamera(38, 1, 0.01, 5000);
      this.threeCam.up.set(0, 0, 1);

      const hemi = new THREE.HemisphereLight(0xdbeafe, 0x1e293b, 0.85);
      hemi.position.set(0, 0, 100);
      this.scene.add(hemi);
      const key = new THREE.DirectionalLight(0xffffff, 0.9);
      key.position.set(55, -45, 70);
      this.scene.add(key);

      this.gridGroup = new THREE.Group();
      this.meshGroup = new THREE.Group();
      this.scene.add(this.gridGroup);
      this.scene.add(this.meshGroup);

      this.camera = new OrbitCamera(canvas, () => this.render());
      this.resize();
    }

    setMesh(mesh, frameCamera) {
      const THREE = this.THREE;
      const data = processMeshBuffers(mesh);
      this.meshGroup.clear();

      const geom = new THREE.BufferGeometry();
      geom.setAttribute("position", new THREE.BufferAttribute(data.triPositions, 3));
      geom.setAttribute("normal", new THREE.BufferAttribute(data.triNormals, 3));
      geom.setAttribute("color", new THREE.BufferAttribute(data.triColors, 3));

      this.solidMat = new THREE.MeshPhongMaterial({
        color: this.options.faceColors ? 0xffffff : 0xa3b8cc,
        vertexColors: this.options.faceColors,
        shininess: 48,
        side: THREE.DoubleSide,
        polygonOffset: true,
        polygonOffsetFactor: 1,
        polygonOffsetUnits: 1,
      });
      this.solidMesh = new THREE.Mesh(geom, this.solidMat);
      this.solidMesh.visible = this.options.solid;
      this.meshGroup.add(this.solidMesh);

      const wireGeom = new THREE.BufferGeometry();
      wireGeom.setAttribute("position", new THREE.BufferAttribute(data.wirePositions, 3));
      this.wireLines = new THREE.LineSegments(
        wireGeom,
        new THREE.LineBasicMaterial({ color: 0x38bdf8, transparent: true, opacity: 0.45 })
      );
      this.wireLines.visible = this.options.wireframe;
      this.meshGroup.add(this.wireLines);

      this.gridGroup.clear();
      const gridData = buildGridAndAxes(data.bbox);
      const gridGeom = new THREE.BufferGeometry();
      gridGeom.setAttribute("position", new THREE.BufferAttribute(gridData.positions, 3));
      gridGeom.setAttribute("color", new THREE.BufferAttribute(gridData.colors, 3));
      this.gridGroup.add(
        new THREE.LineSegments(
          gridGeom,
          new THREE.LineBasicMaterial({ vertexColors: true })
        )
      );
      this.gridGroup.visible = this.options.grid;

      if (frameCamera) {
        this.camera.frameBBox(data.bbox, true);
      } else {
        this.camera.bbox = data.bbox.slice();
        this.render();
      }
    }

    clearMesh() {
      this.meshGroup.clear();
      this.render();
    }

    setOptions(opts) {
      Object.assign(this.options, opts);
      if (this.solidMesh) this.solidMesh.visible = this.options.solid;
      if (this.wireLines) this.wireLines.visible = this.options.wireframe;
      if (this.solidMat) {
        this.solidMat.vertexColors = this.options.faceColors;
        this.solidMat.color.setHex(this.options.faceColors ? 0xffffff : 0xa3b8cc);
        this.solidMat.needsUpdate = true;
      }
      this.gridGroup.visible = this.options.grid;
      this.render();
    }

    setView(name) {
      this.camera.setPresetView(name);
    }

    resetCamera() {
      this.camera.frameBBox(this.camera.bbox, false);
    }

    resize() {
      const w = Math.max(this.canvas.clientWidth, 1);
      const h = Math.max(this.canvas.clientHeight, 1);
      this.renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));
      this.renderer.setSize(w, h, false);
      this.threeCam.aspect = w / h;
      this.threeCam.updateProjectionMatrix();
      this.render();
    }

    render() {
      const eye = this.camera.getEye();
      this.threeCam.position.set(eye[0], eye[1], eye[2]);
      this.threeCam.lookAt(
        this.camera.target[0],
        this.camera.target[1],
        this.camera.target[2]
      );
      this.threeCam.near = Math.max(this.camera.distance * 0.002, 1e-4);
      this.threeCam.far = Math.max(this.camera.distance * 80, 2500);
      this.threeCam.updateProjectionMatrix();
      this.renderer.render(this.scene, this.threeCam);
    }

    getMode() {
      return this.mode;
    }

    dispose() {
      this.camera.dispose();
      this.renderer.dispose();
    }
  }

  function createRenderer(canvas, opts) {
    const preferThree = !(opts && opts.preferThree === false);
    if (preferThree && global.THREE && typeof global.THREE.WebGLRenderer === "function") {
      try {
        return new ThreeAdapter(canvas, global.THREE);
      } catch (_err) {
        // Fall through to native WebGL 1.0 renderer
      }
    }

    try {
      const gl =
        canvas.getContext("webgl", { antialias: true, alpha: false }) ||
        canvas.getContext("experimental-webgl", { antialias: true, alpha: false });
      if (gl) {
        return new WebGLCadRenderer(canvas, gl);
      }
    } catch (_err) {
      // Fall through to Canvas 2D renderer
    }

    return new Canvas2DCadRenderer(canvas);
  }

  global.LeanQbeRenderer = {
    create: createRenderer,
    WebGLCadRenderer,
    Canvas2DCadRenderer,
    ThreeAdapter,
  };
})(window);
