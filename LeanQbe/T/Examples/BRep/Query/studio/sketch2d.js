/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 */
(function (global) {
  "use strict";

  function cloneJson(obj) {
    return JSON.parse(JSON.stringify(obj));
  }

  function nextId(prefix, list) {
    const used = new Set();
    for (let i = 0; i < list.length; i += 1) {
      if (list[i] && list[i].id) used.add(list[i].id);
    }
    let k = 0;
    while (used.has(prefix + k)) k += 1;
    return prefix + k;
  }

  function parseApprox(v, pVal) {
    if (typeof v === "number") return Number.isFinite(v) ? v : 0;
    const s = String(v == null ? "0" : v).trim();
    if (s === "p") return Number.isFinite(pVal) ? pVal : 10;
    const slash = s.indexOf("/");
    if (slash > 0 && s.indexOf("/", slash + 1) === -1) {
      const a = Number(s.slice(0, slash));
      const b = Number(s.slice(slash + 1));
      if (Number.isFinite(a) && Number.isFinite(b) && b !== 0) return a / b;
    }
    const n = Number(s);
    return Number.isFinite(n) ? n : 0;
  }

  function computeLocalDof(sketch) {
    const pts = Array.isArray(sketch.points) ? sketch.points : [];
    const circles = Array.isArray(sketch.circles) ? sketch.circles : [];
    const cs = Array.isArray(sketch.constraints) ? sketch.constraints : [];
    let nVars = 0;
    for (let i = 0; i < pts.length; i += 1) {
      const pt = pts[i];
      if (!pt.fixed && !pt.fixed_x) nVars += 1;
      if (!pt.fixed && !pt.fixed_y) nVars += 1;
    }
    for (let i = 0; i < circles.length; i += 1) {
      if (!circles[i].fixed_r) nVars += 1;
    }
    let nEqs = 0;
    let nIneqs = 0;
    for (let i = 0; i < cs.length; i += 1) {
      const t = String(cs[i].type || "").toLowerCase();
      if (t === "coincident") {
        nEqs += 2;
      } else if (
        t === "fixed_x" ||
        t === "fixed_y" ||
        t === "horizontal" ||
        t === "vertical" ||
        t === "distance" ||
        t === "perpendicular" ||
        t === "parallel" ||
        t === "point_on_line" ||
        t === "point_on_circle" ||
        t === "radius" ||
        t === "tangent"
      ) {
        nEqs += 1;
      } else {
        nIneqs += 1;
      }
    }
    const dof = nVars - nEqs;
    return {
      n_vars_raw: nVars,
      n_eqs_raw: nEqs,
      n_ineqs: nIneqs,
      dof: dof,
      status: dof > 0 ? "underconstrained" : dof === 0 ? "well_constrained" : "overconstrained",
    };
  }

  function createSketch2D(opts) {
    const canvas = opts.canvas;
    const ctx = canvas.getContext("2d");
    const onSolveResult = opts.onSolveResult || function () {};
    const onToast = opts.onToast || function () {};
    const onSketchChanged = opts.onSketchChanged || function () {};

    const ui = opts.dom || {};

    const st = {
      templates: [],
      sketch: null,
      solvedPoints: null,
      solvedCircles: null,
      lastDof: null,
      lastRur: null,
      tool: "select",
      selectedPoints: [],
      selectedLines: [],
      selectedCircles: [],
      polyDraft: [],
      draggingPtId: null,
      panning: false,
      panLast: null,
      cam: { cx: 10, cy: 8, scale: 9.0 },
      solveAbort: null,
      solveTimer: null,
      branchMode: "strict",
    };

    function worldToScreen(wx, wy) {
      const w = canvas.clientWidth || 400;
      const h = canvas.clientHeight || 300;
      return {
        x: w * 0.5 + (wx - st.cam.cx) * st.cam.scale,
        y: h * 0.5 - (wy - st.cam.cy) * st.cam.scale,
      };
    }

    function screenToWorld(sx, sy) {
      const w = canvas.clientWidth || 400;
      const h = canvas.clientHeight || 300;
      return {
        x: st.cam.cx + (sx - w * 0.5) / st.cam.scale,
        y: st.cam.cy - (sy - h * 0.5) / st.cam.scale,
      };
    }

    function getPointCoords(pid) {
      if (st.solvedPoints && st.solvedPoints[pid]) {
        return { x: Number(st.solvedPoints[pid].x), y: Number(st.solvedPoints[pid].y) };
      }
      if (!st.sketch) return { x: 0, y: 0 };
      const pVal = parseApprox(st.sketch.param_value, 10);
      const pts = st.sketch.points || [];
      for (let i = 0; i < pts.length; i += 1) {
        if (pts[i].id === pid) {
          return { x: parseApprox(pts[i].x, pVal), y: parseApprox(pts[i].y, pVal) };
        }
      }
      return { x: 0, y: 0 };
    }

    function getCircleRadius(cid) {
      if (st.solvedCircles && st.solvedCircles[cid]) {
        return Number(st.solvedCircles[cid].r);
      }
      if (!st.sketch) return 1;
      const pVal = parseApprox(st.sketch.param_value, 10);
      const cs = st.sketch.circles || [];
      for (let i = 0; i < cs.length; i += 1) {
        if (cs[i].id === cid) return Math.max(0.1, parseApprox(cs[i].r, pVal));
      }
      return 1;
    }

    function fitView() {
      if (!st.sketch || !Array.isArray(st.sketch.points) || st.sketch.points.length === 0) {
        st.cam = { cx: 10, cy: 8, scale: 9.0 };
        render();
        return;
      }
      let minX = Infinity;
      let maxX = -Infinity;
      let minY = Infinity;
      let maxY = -Infinity;
      for (let i = 0; i < st.sketch.points.length; i += 1) {
        const pt = getPointCoords(st.sketch.points[i].id);
        if (pt.x < minX) minX = pt.x;
        if (pt.x > maxX) maxX = pt.x;
        if (pt.y < minY) minY = pt.y;
        if (pt.y > maxY) maxY = pt.y;
      }
      const circles = st.sketch.circles || [];
      for (let i = 0; i < circles.length; i += 1) {
        const c = getPointCoords(circles[i].center);
        const r = getCircleRadius(circles[i].id);
        if (c.x - r < minX) minX = c.x - r;
        if (c.x + r > maxX) maxX = c.x + r;
        if (c.y - r < minY) minY = c.y - r;
        if (c.y + r > maxY) maxY = c.y + r;
      }
      const w = Math.max(canvas.clientWidth || 400, 120);
      const h = Math.max(canvas.clientHeight || 300, 120);
      const spanX = Math.max(maxX - minX, 6);
      const spanY = Math.max(maxY - minY, 6);
      st.cam.cx = 0.5 * (minX + maxX);
      st.cam.cy = 0.5 * (minY + maxY);
      st.cam.scale = Math.max(2.0, Math.min(40.0, Math.min((w * 0.72) / spanX, (h * 0.72) / spanY)));
      render();
    }

    function resize() {
      const rect = canvas.getBoundingClientRect();
      const dpr = Math.min(global.devicePixelRatio || 1, 2);
      const w = Math.max(Math.round(rect.width), 200);
      const h = Math.max(Math.round(rect.height), 160);
      if (canvas.width !== Math.round(w * dpr) || canvas.height !== Math.round(h * dpr)) {
        canvas.width = Math.round(w * dpr);
        canvas.height = Math.round(h * dpr);
      }
      ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
      render();
    }

    function render() {
      const w = canvas.clientWidth || 400;
      const h = canvas.clientHeight || 300;
      ctx.clearRect(0, 0, w, h);

      // Background
      ctx.fillStyle = "#0b1017";
      ctx.fillRect(0, 0, w, h);

      // Adaptive grid
      const stepWorld = st.cam.scale > 20 ? 1 : st.cam.scale > 8 ? 2 : 5;
      const tl = screenToWorld(0, 0);
      const br = screenToWorld(w, h);
      const gx0 = Math.floor(tl.x / stepWorld) * stepWorld;
      const gx1 = Math.ceil(br.x / stepWorld) * stepWorld;
      const gy0 = Math.floor(br.y / stepWorld) * stepWorld;
      const gy1 = Math.ceil(tl.y / stepWorld) * stepWorld;

      ctx.strokeStyle = "rgba(51, 67, 88, 0.32)";
      ctx.lineWidth = 1;
      ctx.beginPath();
      for (let x = gx0; x <= gx1; x += stepWorld) {
        const s = worldToScreen(x, 0);
        ctx.moveTo(s.x, 0);
        ctx.lineTo(s.x, h);
      }
      for (let y = gy0; y <= gy1; y += stepWorld) {
        const s = worldToScreen(0, y);
        ctx.moveTo(0, s.y);
        ctx.lineTo(w, s.y);
      }
      ctx.stroke();

      // Origin axes
      const o = worldToScreen(0, 0);
      ctx.strokeStyle = "rgba(248, 113, 113, 0.45)";
      ctx.lineWidth = 1.2;
      ctx.beginPath();
      ctx.moveTo(0, o.y);
      ctx.lineTo(w, o.y);
      ctx.stroke();

      ctx.strokeStyle = "rgba(74, 222, 128, 0.45)";
      ctx.beginPath();
      ctx.moveTo(o.x, 0);
      ctx.lineTo(o.x, h);
      ctx.stroke();

      if (!st.sketch) return;

      // Polygons (filled profiles)
      const polys = st.sketch.polygons || [];
      for (let i = 0; i < polys.length; i += 1) {
        const poly = polys[i];
        const vs = poly.vertices || [];
        if (vs.length < 3) continue;
        ctx.beginPath();
        for (let j = 0; j < vs.length; j += 1) {
          const p = getPointCoords(vs[j]);
          const sp = worldToScreen(p.x, p.y);
          if (j === 0) ctx.moveTo(sp.x, sp.y);
          else ctx.lineTo(sp.x, sp.y);
        }
        ctx.closePath();
        ctx.fillStyle =
          poly.role === "cut"
            ? "rgba(239, 68, 68, 0.14)"
            : "rgba(56, 189, 248, 0.13)";
        ctx.fill();
        ctx.strokeStyle =
          poly.role === "cut"
            ? "rgba(248, 113, 113, 0.65)"
            : "rgba(56, 189, 248, 0.6)";
        ctx.lineWidth = 1.5;
        ctx.stroke();
      }

      // Lines
      const lines = st.sketch.lines || [];
      for (let i = 0; i < lines.length; i += 1) {
        const ln = lines[i];
        const a = getPointCoords(ln.p1);
        const b = getPointCoords(ln.p2);
        const sa = worldToScreen(a.x, a.y);
        const sb = worldToScreen(b.x, b.y);
        const isSel = st.selectedLines.indexOf(ln.id) !== -1;
        ctx.strokeStyle = isSel ? "#fbbf24" : "#7dd3fc";
        ctx.lineWidth = isSel ? 3.0 : 2.0;
        ctx.beginPath();
        ctx.moveTo(sa.x, sa.y);
        ctx.lineTo(sb.x, sb.y);
        ctx.stroke();

        // Line label at midpoint
        const mx = 0.5 * (sa.x + sb.x);
        const my = 0.5 * (sa.y + sb.y);
        ctx.fillStyle = isSel ? "#fde68a" : "#9fb0c6";
        ctx.font = "10px ui-monospace, monospace";
        ctx.fillText(ln.id, mx + 4, my - 4);
      }

      // Circles
      const circles = st.sketch.circles || [];
      for (let i = 0; i < circles.length; i += 1) {
        const c = circles[i];
        const ctr = getPointCoords(c.center);
        const r = getCircleRadius(c.id);
        const sc = worldToScreen(ctr.x, ctr.y);
        const sr = Math.max(2, r * st.cam.scale);
        const isSel = st.selectedCircles.indexOf(c.id) !== -1;
        ctx.beginPath();
        ctx.arc(sc.x, sc.y, sr, 0, Math.PI * 2);
        if (c.role === "construction") {
          ctx.setLineDash([5, 4]);
          ctx.strokeStyle = isSel ? "#fbbf24" : "#94a3b8";
          ctx.fillStyle = "rgba(148, 163, 184, 0.05)";
        } else if (c.role === "cut") {
          ctx.setLineDash([]);
          ctx.strokeStyle = isSel ? "#fbbf24" : "#f87171";
          ctx.fillStyle = "rgba(239, 68, 68, 0.14)";
        } else {
          ctx.setLineDash([]);
          ctx.strokeStyle = isSel ? "#fbbf24" : "#34d399";
          ctx.fillStyle = "rgba(34, 197, 94, 0.14)";
        }
        ctx.fill();
        ctx.lineWidth = isSel ? 2.8 : 2.0;
        ctx.stroke();
        ctx.setLineDash([]);

        ctx.fillStyle = isSel ? "#fde68a" : "#cbd5e1";
        ctx.font = "10.5px ui-monospace, monospace";
        ctx.fillText(c.id + " (r=" + r.toFixed(2) + ")", sc.x + sr * 0.45, sc.y - sr * 0.45);
      }

      // Draft polygon preview
      if (st.polyDraft.length > 0) {
        ctx.strokeStyle = "#f59e0b";
        ctx.setLineDash([4, 3]);
        ctx.lineWidth = 2;
        ctx.beginPath();
        for (let i = 0; i < st.polyDraft.length; i += 1) {
          const p = getPointCoords(st.polyDraft[i]);
          const sp = worldToScreen(p.x, p.y);
          if (i === 0) ctx.moveTo(sp.x, sp.y);
          else ctx.lineTo(sp.x, sp.y);
        }
        ctx.stroke();
        ctx.setLineDash([]);
      }

      // Constraint badges along edges
      const cs = st.sketch.constraints || [];
      ctx.font = "10px ui-monospace, monospace";
      for (let i = 0; i < cs.length; i += 1) {
        const c = cs[i];
        if (c.type === "distance" && c.p1 && c.p2) {
          const a = getPointCoords(c.p1);
          const b = getPointCoords(c.p2);
          const sa = worldToScreen(a.x, a.y);
          const sb = worldToScreen(b.x, b.y);
          const mx = 0.5 * (sa.x + sb.x);
          const my = 0.5 * (sa.y + sb.y);
          const txt = "d=" + String(c.value);
          const tw = ctx.measureText(txt).width + 8;
          ctx.fillStyle = "rgba(15, 23, 42, 0.88)";
          ctx.fillRect(mx - tw * 0.5, my + 4, tw, 15);
          ctx.strokeStyle = "rgba(245, 158, 11, 0.7)";
          ctx.lineWidth = 1;
          ctx.strokeRect(mx - tw * 0.5, my + 4, tw, 15);
          ctx.fillStyle = "#fbbf24";
          ctx.fillText(txt, mx - tw * 0.5 + 4, my + 15);
        }
      }

      // Points
      const pts = st.sketch.points || [];
      for (let i = 0; i < pts.length; i += 1) {
        const pt = pts[i];
        const p = getPointCoords(pt.id);
        const sp = worldToScreen(p.x, p.y);
        const isSel = st.selectedPoints.indexOf(pt.id) !== -1;
        const isFixed = Boolean(pt.fixed);

        ctx.beginPath();
        ctx.arc(sp.x, sp.y, isSel ? 6.5 : 5.0, 0, Math.PI * 2);
        ctx.fillStyle = isSel ? "#fbbf24" : isFixed ? "#22c55e" : "#38bdf8";
        ctx.fill();
        ctx.strokeStyle = "#0b0f14";
        ctx.lineWidth = 1.6;
        ctx.stroke();

        ctx.fillStyle = isSel ? "#fde68a" : "#e6edf6";
        ctx.font = "11px ui-monospace, monospace";
        const tag = pt.id + (isFixed ? " [F]" : "");
        ctx.fillText(tag, sp.x + 8, sp.y - 6);
      }
    }

    function hitPoint(sx, sy) {
      if (!st.sketch) return null;
      const pts = st.sketch.points || [];
      let best = null;
      let bestD2 = 14 * 14;
      for (let i = 0; i < pts.length; i += 1) {
        const p = getPointCoords(pts[i].id);
        const sp = worldToScreen(p.x, p.y);
        const d2 = (sp.x - sx) * (sp.x - sx) + (sp.y - sy) * (sp.y - sy);
        if (d2 < bestD2) {
          bestD2 = d2;
          best = pts[i].id;
        }
      }
      return best;
    }

    function hitLine(sx, sy) {
      if (!st.sketch) return null;
      const lines = st.sketch.lines || [];
      let best = null;
      let bestD = 9;
      for (let i = 0; i < lines.length; i += 1) {
        const a = getPointCoords(lines[i].p1);
        const b = getPointCoords(lines[i].p2);
        const sa = worldToScreen(a.x, a.y);
        const sb = worldToScreen(b.x, b.y);
        const dx = sb.x - sa.x;
        const dy = sb.y - sa.y;
        const l2 = dx * dx + dy * dy;
        if (l2 < 1) continue;
        let t = ((sx - sa.x) * dx + (sy - sa.y) * dy) / l2;
        t = Math.max(0, Math.min(1, t));
        const px = sa.x + t * dx;
        const py = sa.y + t * dy;
        const dist = Math.hypot(sx - px, sy - py);
        if (dist < bestD) {
          bestD = dist;
          best = lines[i].id;
        }
      }
      return best;
    }

    function hitCircle(sx, sy) {
      if (!st.sketch) return null;
      const cs = st.sketch.circles || [];
      let best = null;
      let bestD = 10;
      for (let i = 0; i < cs.length; i += 1) {
        const ctr = getPointCoords(cs[i].center);
        const sc = worldToScreen(ctr.x, ctr.y);
        const sr = getCircleRadius(cs[i].id) * st.cam.scale;
        const dist = Math.abs(Math.hypot(sx - sc.x, sy - sc.y) - sr);
        if (dist < bestD) {
          bestD = dist;
          best = cs[i].id;
        }
      }
      return best;
    }

    function updateDofUi(dofObj, rurCert, solverEngine) {
      const d = dofObj || (st.sketch ? computeLocalDof(st.sketch) : null);
      if (!d) return;
      if (ui.dofBadge) {
        const status = d.status || "well_constrained";
        const sign = d.dof > 0 ? "+" + d.dof : String(d.dof);
        ui.dofBadge.textContent = "DOF: " + sign + " (" + status.replace(/_/g, " ") + ")";
        ui.dofBadge.className =
          "dof-pill " +
          (status === "well_constrained" || status === "consistent_overconstrained"
            ? "dof-ok"
            : status === "underconstrained"
              ? "dof-warn"
              : "dof-err");
      }
      if (ui.rurBadge) {
        if (rurCert === true) {
          ui.rurBadge.textContent =
            solverEngine === "exact_rational" ? "Exact Q Cert: PASS" : "FLINT RUR: PASS";
          ui.rurBadge.className = "cert-inline cert-pass";
        } else if (rurCert === false) {
          ui.rurBadge.textContent = "Solver: Uncertified";
          ui.rurBadge.className = "cert-inline cert-fail";
        } else {
          ui.rurBadge.textContent = "Ready to Solve";
          ui.rurBadge.className = "cert-inline";
        }
      }
    }

    function renderEntityLists() {
      if (!st.sketch) return;
      if (ui.z0Input && st.sketch.extrude) ui.z0Input.value = String(st.sketch.extrude.z0 || "0");
      if (ui.z1Input && st.sketch.extrude) ui.z1Input.value = String(st.sketch.extrude.z1 || "8");

      if (ui.pointsList) {
        ui.pointsList.textContent = "";
        const pts = st.sketch.points || [];
        for (let i = 0; i < pts.length; i += 1) {
          const pt = pts[i];
          const row = document.createElement("div");
          row.className = "sketch-item";

          const idBtn = document.createElement("button");
          idBtn.type = "button";
          idBtn.className =
            "sketch-id-btn" + (st.selectedPoints.indexOf(pt.id) !== -1 ? " active" : "");
          idBtn.textContent = pt.id;
          idBtn.addEventListener("click", function () {
            toggleSelectPoint(pt.id);
          });

          const xIn = document.createElement("input");
          xIn.type = "text";
          xIn.className = "sketch-mini-input";
          xIn.value = String(pt.x);
          xIn.title = pt.id + ".x";
          xIn.addEventListener("change", function () {
            pt.x = xIn.value.trim() || "0";
            st.solvedPoints = null;
            updateDofUi(computeLocalDof(st.sketch), null, null);
            render();
            scheduleSolve(false);
          });

          const yIn = document.createElement("input");
          yIn.type = "text";
          yIn.className = "sketch-mini-input";
          yIn.value = String(pt.y);
          yIn.title = pt.id + ".y";
          yIn.addEventListener("change", function () {
            pt.y = yIn.value.trim() || "0";
            st.solvedPoints = null;
            updateDofUi(computeLocalDof(st.sketch), null, null);
            render();
            scheduleSolve(false);
          });

          const fixBtn = document.createElement("button");
          fixBtn.type = "button";
          fixBtn.className = "sketch-tag-btn" + (pt.fixed ? " fixed-on" : "");
          fixBtn.textContent = pt.fixed ? "FIX" : "FREE";
          fixBtn.addEventListener("click", function () {
            pt.fixed = !pt.fixed;
            st.solvedPoints = null;
            renderEntityLists();
            updateDofUi(computeLocalDof(st.sketch), null, null);
            render();
            scheduleSolve(false);
          });

          row.appendChild(idBtn);
          row.appendChild(xIn);
          row.appendChild(yIn);
          row.appendChild(fixBtn);
          ui.pointsList.appendChild(row);
        }
      }

      if (ui.constraintsList) {
        ui.constraintsList.textContent = "";
        const cs = st.sketch.constraints || [];
        for (let i = 0; i < cs.length; i += 1) {
          const c = cs[i];
          const idx = i;
          const row = document.createElement("div");
          row.className = "sketch-item";

          const lbl = document.createElement("span");
          lbl.className = "sketch-c-label mono";
          lbl.textContent = formatConstraintLabel(c);

          const delBtn = document.createElement("button");
          delBtn.type = "button";
          delBtn.className = "sketch-del-btn";
          delBtn.textContent = "\u00d7";
          delBtn.title = "Remove constraint";
          delBtn.addEventListener("click", function () {
            st.sketch.constraints.splice(idx, 1);
            st.solvedPoints = null;
            renderEntityLists();
            updateDofUi(computeLocalDof(st.sketch), null, null);
            render();
            scheduleSolve(false);
          });

          row.appendChild(lbl);
          if (c.value !== undefined) {
            const vIn = document.createElement("input");
            vIn.type = "text";
            vIn.className = "sketch-mini-input";
            vIn.value = String(c.value);
            vIn.addEventListener("change", function () {
              c.value = vIn.value.trim() || "1";
              st.solvedPoints = null;
              render();
              scheduleSolve(false);
            });
            row.appendChild(vIn);
          }
          row.appendChild(delBtn);
          ui.constraintsList.appendChild(row);
        }
      }

      updateSelectionLabel();
    }

    function formatConstraintLabel(c) {
      const t = c.type || "?";
      if (t === "distance") return "dist(" + c.p1 + "," + c.p2 + ")=";
      if (t === "coincident") return "coinc(" + c.p1 + "," + c.p2 + ")";
      if (t === "horizontal") return "horiz(" + (c.line || c.p1 + "," + c.p2) + ")";
      if (t === "vertical") return "vert(" + (c.line || c.p1 + "," + c.p2) + ")";
      if (t === "perpendicular") return "perp(" + (c.line1 || c.p1) + "," + (c.line2 || c.p3) + ")";
      if (t === "tangent") return "tan(" + c.circle + "," + c.target + ")";
      if (t === "radius") return "rad(" + c.circle + ")=";
      if (t === "fixed_x") return "fixX(" + c.point + ")=";
      if (t === "fixed_y") return "fixY(" + c.point + ")=";
      if (t === "y_gt" || t === "x_gt" || t === "y_lt" || t === "x_lt") return t + "(" + c.point + ") ";
      if (t === "r_gt") return "r(" + c.circle + ")>";
      if (t === "param_gt" || t === "param_lt") return t + " ";
      return t;
    }

    function updateSelectionLabel() {
      if (!ui.selectionLabel) return;
      const parts = [];
      if (st.selectedPoints.length) parts.push("Pts: " + st.selectedPoints.join(","));
      if (st.selectedLines.length) parts.push("Lines: " + st.selectedLines.join(","));
      if (st.selectedCircles.length) parts.push("Circles: " + st.selectedCircles.join(","));
      ui.selectionLabel.textContent = parts.length ? parts.join(" | ") : "Click entities to select";
    }

    function toggleSelectPoint(pid) {
      const idx = st.selectedPoints.indexOf(pid);
      if (idx === -1) {
        st.selectedPoints.push(pid);
        if (st.selectedPoints.length > 2) st.selectedPoints.shift();
      } else {
        st.selectedPoints.splice(idx, 1);
      }
      renderEntityLists();
      render();
    }

    function setTool(toolName) {
      st.tool = toolName;
      st.polyDraft = [];
      if (ui.toolButtons) {
        const keys = Object.keys(ui.toolButtons);
        for (let i = 0; i < keys.length; i += 1) {
          const k = keys[i];
          const btn = ui.toolButtons[k];
          if (btn) btn.classList.toggle("active", k === toolName);
        }
      }
      render();
    }

    function addConstraintFromSelection(kind) {
      if (!st.sketch) return;
      const valText = ui.constraintValInput ? ui.constraintValInput.value.trim() : "10";
      const val = valText || "10";

      if (kind === "distance") {
        if (st.selectedPoints.length < 2) {
          onToast("Select 2 points first for Distance constraint.", true);
          return;
        }
        st.sketch.constraints.push({
          type: "distance",
          p1: st.selectedPoints[0],
          p2: st.selectedPoints[1],
          value: val,
        });
      } else if (kind === "coincident") {
        if (st.selectedPoints.length < 2) {
          onToast("Select 2 points first for Coincident constraint.", true);
          return;
        }
        st.sketch.constraints.push({
          type: "coincident",
          p1: st.selectedPoints[0],
          p2: st.selectedPoints[1],
        });
      } else if (kind === "horizontal" || kind === "vertical") {
        if (st.selectedLines.length >= 1) {
          st.sketch.constraints.push({ type: kind, line: st.selectedLines[0] });
        } else if (st.selectedPoints.length >= 2) {
          st.sketch.constraints.push({
            type: kind,
            p1: st.selectedPoints[0],
            p2: st.selectedPoints[1],
          });
        } else {
          onToast("Select 1 line or 2 points for " + kind + " constraint.", true);
          return;
        }
      } else if (kind === "perpendicular") {
        if (st.selectedLines.length < 2) {
          onToast("Select 2 lines first for Perpendicular constraint.", true);
          return;
        }
        st.sketch.constraints.push({
          type: "perpendicular",
          line1: st.selectedLines[0],
          line2: st.selectedLines[1],
        });
      } else if (kind === "radius") {
        if (st.selectedCircles.length < 1) {
          onToast("Select 1 circle first for Radius constraint.", true);
          return;
        }
        st.sketch.constraints.push({
          type: "radius",
          circle: st.selectedCircles[0],
          value: val,
        });
      } else if (kind === "tangent") {
        if (st.selectedCircles.length >= 2) {
          st.sketch.constraints.push({
            type: "tangent",
            circle: st.selectedCircles[0],
            target: st.selectedCircles[1],
            target_kind: "circle",
            mode: "external",
          });
        } else if (st.selectedCircles.length === 1 && st.selectedLines.length >= 1) {
          st.sketch.constraints.push({
            type: "tangent",
            circle: st.selectedCircles[0],
            target: st.selectedLines[0],
            target_kind: "line",
          });
        } else {
          onToast("Select 2 circles (or 1 circle + 1 line) for Tangent constraint.", true);
          return;
        }
      } else if (kind === "y_gt") {
        if (st.selectedPoints.length < 1) {
          onToast("Select 1 point first for Y > guard.", true);
          return;
        }
        st.sketch.constraints.push({
          type: "y_gt",
          point: st.selectedPoints[0],
          value: val || "0",
        });
      }

      st.solvedPoints = null;
      renderEntityLists();
      updateDofUi(computeLocalDof(st.sketch), null, null);
      render();
      scheduleSolve(false);
    }

    function scheduleSolve(frameCamera) {
      if (st.solveTimer) {
        clearTimeout(st.solveTimer);
        st.solveTimer = null;
      }
      st.solveTimer = setTimeout(function () {
        st.solveTimer = null;
        solveNow(frameCamera);
      }, 60);
    }

    async function solveNow(frameCamera, pOverride) {
      if (!st.sketch) return;
      if (pOverride != null) {
        st.sketch.param_value = String(pOverride);
      }
      if (st.solveAbort) st.solveAbort.abort();
      const ctrl = new AbortController();
      st.solveAbort = ctrl;

      try {
        const resp = await fetch("/api/author/sketch", {
          method: "POST",
          signal: ctrl.signal,
          headers: { "Content-Type": "application/json", Accept: "application/json" },
          body: JSON.stringify({
            sketch: st.sketch,
            p: st.sketch.param_value,
            branch_mode: st.branchMode,
            segs: opts.getSegs ? opts.getSegs() : 16,
            include_valid_range: true,
          }),
        });
        const data = await resp.json();
        if (ctrl.signal.aborted) return;

        st.lastDof = data.dof || computeLocalDof(st.sketch);
        st.lastRur = data.rur_certified;
        if (data.valid && data.solved_points) {
          st.solvedPoints = data.solved_points;
          st.solvedCircles = data.solved_circles || null;
        } else {
          st.solvedPoints = null;
          st.solvedCircles = null;
        }
        updateDofUi(st.lastDof, data.rur_certified, data.solver_engine);
        render();
        onSolveResult(data, Boolean(frameCamera), st.sketch);
      } catch (err) {
        if (err && err.name === "AbortError") return;
        onToast("Failed reaching /api/author/sketch", true);
      }
    }

    function loadTemplateById(tplId) {
      for (let i = 0; i < st.templates.length; i += 1) {
        if (st.templates[i].id === tplId) {
          st.sketch = cloneJson(st.templates[i].sketch);
          st.solvedPoints = null;
          st.solvedCircles = null;
          st.selectedPoints = [];
          st.selectedLines = [];
          st.selectedCircles = [];
          st.polyDraft = [];
          renderEntityLists();
          updateDofUi(computeLocalDof(st.sketch), null, null);
          fitView();
          onSketchChanged(st.sketch);
          solveNow(true);
          return;
        }
      }
    }

    function setTemplates(tplList) {
      st.templates = Array.isArray(tplList) ? tplList : [];
      if (ui.templateSelect) {
        ui.templateSelect.textContent = "";
        for (let i = 0; i < st.templates.length; i += 1) {
          const opt = document.createElement("option");
          opt.value = st.templates[i].id;
          opt.textContent = st.templates[i].name;
          ui.templateSelect.appendChild(opt);
        }
      }
      if (st.templates.length > 0 && !st.sketch) {
        loadTemplateById(st.templates[0].id);
      }
    }

    // Canvas pointer interactions
    canvas.addEventListener("pointerdown", function (ev) {
      const rect = canvas.getBoundingClientRect();
      const sx = ev.clientX - rect.left;
      const sy = ev.clientY - rect.top;
      const wpt = screenToWorld(sx, sy);

      if (ev.button === 2 || ev.shiftKey) {
        st.panning = true;
        st.panLast = { x: sx, y: sy };
        canvas.setPointerCapture(ev.pointerId);
        return;
      }

      if (!st.sketch) return;

      if (st.tool === "point") {
        const pid = nextId("p", st.sketch.points);
        const rx = Math.round(wpt.x * 2) / 2;
        const ry = Math.round(wpt.y * 2) / 2;
        st.sketch.points.push({ id: pid, x: String(rx), y: String(ry), fixed: false });
        st.selectedPoints = [pid];
        st.solvedPoints = null;
        renderEntityLists();
        updateDofUi(computeLocalDof(st.sketch), null, null);
        render();
        return;
      }

      const hp = hitPoint(sx, sy);
      if (st.tool === "line") {
        if (!hp) return;
        toggleSelectPoint(hp);
        if (st.selectedPoints.length === 2 && st.selectedPoints[0] !== st.selectedPoints[1]) {
          const lid = nextId("l", st.sketch.lines);
          st.sketch.lines.push({ id: lid, p1: st.selectedPoints[0], p2: st.selectedPoints[1] });
          st.selectedLines = [lid];
          st.selectedPoints = [];
          renderEntityLists();
          render();
        }
        return;
      }

      if (st.tool === "circle") {
        if (!hp) {
          onToast("Click an existing point as circle center.", true);
          return;
        }
        const cid = nextId("c", st.sketch.circles);
        const rVal = (ui.constraintValInput && ui.constraintValInput.value.trim()) || "3";
        st.sketch.circles.push({
          id: cid,
          center: hp,
          r: rVal,
          fixed_r: true,
          role: "cut",
        });
        st.selectedCircles = [cid];
        st.solvedPoints = null;
        renderEntityLists();
        updateDofUi(computeLocalDof(st.sketch), null, null);
        render();
        scheduleSolve(false);
        return;
      }

      if (st.tool === "polygon") {
        if (!hp) return;
        if (st.polyDraft.length >= 3 && st.polyDraft[0] === hp) {
          const pid = nextId("poly", st.sketch.polygons);
          st.sketch.polygons.push({
            id: pid,
            vertices: st.polyDraft.slice(),
            role: "extrude",
          });
          st.polyDraft = [];
          render();
          scheduleSolve(false);
          onToast("Closed polygon " + pid, false);
        } else if (st.polyDraft.indexOf(hp) === -1) {
          st.polyDraft.push(hp);
          render();
        }
        return;
      }

      // Select / Drag tool
      if (hp) {
        toggleSelectPoint(hp);
        const ptObj = st.sketch.points.find(function (p) {
          return p.id === hp;
        });
        if (ptObj && !ptObj.fixed) {
          st.draggingPtId = hp;
          canvas.setPointerCapture(ev.pointerId);
        }
        return;
      }
      const hc = hitCircle(sx, sy);
      if (hc) {
        const idx = st.selectedCircles.indexOf(hc);
        if (idx === -1) {
          st.selectedCircles.push(hc);
          if (st.selectedCircles.length > 2) st.selectedCircles.shift();
        } else {
          st.selectedCircles.splice(idx, 1);
        }
        updateSelectionLabel();
        render();
        return;
      }
      const hl = hitLine(sx, sy);
      if (hl) {
        const idx = st.selectedLines.indexOf(hl);
        if (idx === -1) {
          st.selectedLines.push(hl);
          if (st.selectedLines.length > 2) st.selectedLines.shift();
        } else {
          st.selectedLines.splice(idx, 1);
        }
        updateSelectionLabel();
        render();
        return;
      }

      st.selectedPoints = [];
      st.selectedLines = [];
      st.selectedCircles = [];
      updateSelectionLabel();
      render();
    });

    canvas.addEventListener("pointermove", function (ev) {
      const rect = canvas.getBoundingClientRect();
      const sx = ev.clientX - rect.left;
      const sy = ev.clientY - rect.top;

      if (st.panning && st.panLast) {
        const dx = sx - st.panLast.x;
        const dy = sy - st.panLast.y;
        st.cam.cx -= dx / st.cam.scale;
        st.cam.cy += dy / st.cam.scale;
        st.panLast = { x: sx, y: sy };
        render();
        return;
      }
      if (st.draggingPtId && st.sketch) {
        const wpt = screenToWorld(sx, sy);
        const rx = Math.round(wpt.x * 2) / 2;
        const ry = Math.round(wpt.y * 2) / 2;
        const ptObj = st.sketch.points.find(function (p) {
          return p.id === st.draggingPtId;
        });
        if (ptObj) {
          ptObj.x = String(rx);
          ptObj.y = String(ry);
          st.solvedPoints = null;
          render();
        }
      }
    });

    canvas.addEventListener("pointerup", function () {
      if (st.draggingPtId) {
        st.draggingPtId = null;
        renderEntityLists();
        scheduleSolve(false);
      }
      st.panning = false;
      st.panLast = null;
    });

    canvas.addEventListener("wheel", function (ev) {
      ev.preventDefault();
      const factor = ev.deltaY < 0 ? 1.12 : 0.89;
      st.cam.scale = Math.max(1.5, Math.min(60, st.cam.scale * factor));
      render();
    });

    canvas.addEventListener("contextmenu", function (ev) {
      ev.preventDefault();
    });

    if (ui.z0Input) {
      ui.z0Input.addEventListener("change", function () {
        if (!st.sketch) return;
        st.sketch.extrude = st.sketch.extrude || { z0: "0", z1: "8" };
        st.sketch.extrude.z0 = ui.z0Input.value.trim() || "0";
        scheduleSolve(false);
      });
    }
    if (ui.z1Input) {
      ui.z1Input.addEventListener("change", function () {
        if (!st.sketch) return;
        st.sketch.extrude = st.sketch.extrude || { z0: "0", z1: "8" };
        st.sketch.extrude.z1 = ui.z1Input.value.trim() || "8";
        scheduleSolve(false);
      });
    }
    if (ui.templateSelect) {
      ui.templateSelect.addEventListener("change", function () {
        loadTemplateById(ui.templateSelect.value);
      });
    }
    if (ui.branchModeSelect) {
      ui.branchModeSelect.addEventListener("change", function () {
        st.branchMode = ui.branchModeSelect.value === "nearest" ? "nearest" : "strict";
        solveNow(false);
      });
    }

    return {
      setTemplates: setTemplates,
      loadTemplateById: loadTemplateById,
      setTool: setTool,
      addConstraint: addConstraintFromSelection,
      solveNow: solveNow,
      fitView: fitView,
      resize: resize,
      render: render,
      getSketchPayload: function () {
        return {
          sketch: st.sketch ? cloneJson(st.sketch) : null,
          p: st.sketch ? st.sketch.param_value : "10",
          branch_mode: st.branchMode,
        };
      },
      getSketch: function () {
        return st.sketch;
      },
    };
  }

  global.LeanQbeSketch2D = {
    create: createSketch2D,
    computeLocalDof: computeLocalDof,
  };
})(window);
