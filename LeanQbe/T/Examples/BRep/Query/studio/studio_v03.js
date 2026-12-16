/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 LeanQbe Contributors
 *
 * Studio v0.3 Controller for:
 *   - Mode 3: Certified DOF=1 Interactive Mechanism Drag (verified x86-64 SLVS2)
 *             & Exact Algebraic KKT Bracket Optimization + 1-click AP214 STEP
 *   - Mode 4: Interactive 2D Constraint Sketcher & Safe AST-Only Live CAD Editor
 *
 * Safe DOM construction only (textContent/createElement), zero dynamic code execution,
 * zero external CDN dependencies.
 */
(function (global) {
  "use strict";

  function byId(id) {
    return document.getElementById(id);
  }

  function clearChildren(el) {
    if (!el) return;
    while (el.firstChild) el.removeChild(el.firstChild);
  }

  function elText(tag, className, text) {
    const node = document.createElement(tag);
    if (className) node.className = className;
    node.textContent = String(text);
    return node;
  }

  function downloadBlob(blob, filename) {
    const url = URL.createObjectURL(blob);
    const a = document.createElement("a");
    a.href = url;
    a.download = filename;
    document.body.appendChild(a);
    a.click();
    document.body.removeChild(a);
    setTimeout(function () { URL.revokeObjectURL(url); }, 1000);
  }

  async function postJson(url, payload) {
    const resp = await fetch(url, {
      method: "POST",
      headers: { "Content-Type": "application/json", Accept: "application/json" },
      body: JSON.stringify(payload),
    });
    const data = await resp.json();
    return { status: resp.status, ok: resp.ok, data: data };
  }

  async function postStepDownload(url, payload, fallbackName) {
    const host = global.StudioV03Host;
    const resp = await fetch(url, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify(payload),
    });
    if (!resp.ok) {
      let msg = "STEP export failed (HTTP " + resp.status + ")";
      try {
        const errData = await resp.json();
        if (errData && errData.error) msg = String(errData.error);
      } catch (_e) {
        // keep default message
      }
      if (host) host.showToast(msg, true);
      return;
    }
    const disp = resp.headers.get("Content-Disposition") || "";
    const match = disp.match(/filename="([^"]+)"/);
    const fname = match ? match[1] : fallbackName;
    const blob = await resp.blob();
    downloadBlob(blob, fname);
    if (host) host.showToast("Exported certified watertight AP214 STEP: " + fname, false);
  }

  const v03State = {
    activeTab: "1d",
    authorSub: "sketch",
    mechanisms: [],
    activeMech: null,
    dragPose: [],
    dragGeom: null,
    draggingJoint: null,
    dragBusy: false,
    kktProblems: [],
    activeKktId: null,
    sketchTemplates: [],
    scriptTemplates: [],
    sketchCtrl: null,
    loaded: false,
  };

  function hideV03Panes() {
    ["drag-kkt-pane", "author-sketch-pane", "author-script-pane"].forEach(function (id) {
      const node = byId(id);
      if (node) node.classList.add("hidden");
    });
    ["btn-mode-drag", "btn-mode-author"].forEach(function (id) {
      const btn = byId(id);
      if (btn) {
        btn.classList.remove("active");
        btn.setAttribute("aria-pressed", "false");
      }
    });
  }

  function showMode3DragKkt() {
    const host = global.StudioV03Host;
    hideV03Panes();
    v03State.activeTab = "drag";
    if (host) host.setExternalMode("drag");
    const pane = byId("drag-kkt-pane");
    if (pane) pane.classList.remove("hidden");
    const btn = byId("btn-mode-drag");
    if (btn) {
      btn.classList.add("active");
      btn.setAttribute("aria-pressed", "true");
    }
    ensureV03Loaded().then(function () {
      renderDragCanvas();
    });
  }

  function showMode4Author(subMode) {
    const host = global.StudioV03Host;
    hideV03Panes();
    v03State.activeTab = "author";
    v03State.authorSub = subMode || v03State.authorSub || "sketch";
    if (host) host.setExternalMode("author");
    const btn = byId("btn-mode-author");
    if (btn) {
      btn.classList.add("active");
      btn.setAttribute("aria-pressed", "true");
    }
    const skPane = byId("author-sketch-pane");
    const scPane = byId("author-script-pane");
    if (v03State.authorSub === "script") {
      if (scPane) scPane.classList.remove("hidden");
    } else {
      if (skPane) skPane.classList.remove("hidden");
    }
    ensureV03Loaded().then(function () {
      if (v03State.authorSub === "sketch" && v03State.sketchCtrl) {
        v03State.sketchCtrl.resize();
        v03State.sketchCtrl.render();
        v03State.sketchCtrl.solveNow(true);
      }
    });
  }

  /* ---- Mode 3: Certified DOF=1 Drag Canvas & KKT Optimizer ---- */

  function worldToCanvas(x, y, vb, w, h) {
    const vx = vb[0], vy = vb[1], vw = vb[2], vh = vb[3];
    const scale = Math.min((w - 28) / vw, (h - 28) / vh);
    const ox = (w - vw * scale) * 0.5;
    const oy = (h - vh * scale) * 0.5;
    return [ox + (x - vx) * scale, h - (oy + (y - vy) * scale), scale];
  }

  function canvasToWorld(px, py, vb, w, h) {
    const vx = vb[0], vy = vb[1], vw = vb[2], vh = vb[3];
    const scale = Math.min((w - 28) / vw, (h - 28) / vh);
    const ox = (w - vw * scale) * 0.5;
    const oy = (h - vh * scale) * 0.5;
    return [vx + (px - ox) / scale, vy + ((h - py) - oy) / scale];
  }

  function renderDragCanvas() {
    const canvas = byId("drag-canvas");
    if (!canvas || !v03State.dragGeom) return;
    const rect = canvas.getBoundingClientRect();
    const w = Math.max(240, Math.floor(rect.width || 420));
    const h = Math.max(180, Math.floor(rect.height || 260));
    if (canvas.width !== w || canvas.height !== h) {
      canvas.width = w;
      canvas.height = h;
    }
    const ctx = canvas.getContext("2d");
    if (!ctx) return;
    ctx.clearRect(0, 0, w, h);
    ctx.fillStyle = "#0b1220";
    ctx.fillRect(0, 0, w, h);

    const g = v03State.dragGeom;
    const vb = g.view_box || [-6, -6, 24, 16];
    const jmap = {};
    (g.joints || []).forEach(function (j) { jmap[j.id] = j; });

    // Subtle grid axes
    ctx.strokeStyle = "#1e293b";
    ctx.lineWidth = 1;
    const o0 = worldToCanvas(0, 0, vb, w, h);
    ctx.beginPath();
    ctx.moveTo(0, o0[1]); ctx.lineTo(w, o0[1]);
    ctx.moveTo(o0[0], 0); ctx.lineTo(o0[0], h);
    ctx.stroke();

    // Links
    ctx.strokeStyle = "#38bdf8";
    ctx.lineWidth = 3;
    (g.links || []).forEach(function (lk) {
      const a = jmap[lk.from], b = jmap[lk.to];
      if (!a || !b) return;
      const pa = worldToCanvas(a.x, a.y, vb, w, h);
      const pb = worldToCanvas(b.x, b.y, vb, w, h);
      ctx.beginPath();
      ctx.moveTo(pa[0], pa[1]);
      ctx.lineTo(pb[0], pb[1]);
      ctx.stroke();
    });

    // Joints
    (g.joints || []).forEach(function (j) {
      const p = worldToCanvas(j.x, j.y, vb, w, h);
      ctx.beginPath();
      ctx.arc(p[0], p[1], j.fixed ? 5 : 7, 0, Math.PI * 2);
      ctx.fillStyle = j.fixed ? "#94a3b8" : "#22c55e";
      ctx.fill();
      ctx.strokeStyle = "#0f172a";
      ctx.lineWidth = 2;
      ctx.stroke();
      ctx.fillStyle = "#e2e8f0";
      ctx.font = "11px monospace";
      ctx.fillText(j.id, p[0] + 9, p[1] - 6);
    });
  }

  function updateDragMetrics(res) {
    const badge = byId("drag-cert-badge");
    const stEl = byId("drag-status-val");
    const kapEl = byId("drag-kappa-val");
    const resEl = byId("drag-res-val");
    const poseEl = byId("drag-pose-val");
    const ok = Boolean(res && res.certified);
    if (badge) {
      badge.textContent = ok ? ("SLVS" + (res.wire_version || 2) + " PASS") : "REJECTED";
      badge.className = ok ? "cert-pill cert-pass" : "cert-pill cert-fail";
    }
    if (stEl) stEl.textContent = (res.status_name || "-") + " / DOF=" + String(res.dof);
    if (kapEl) kapEl.textContent = typeof res.kappa_inf === "number" ? res.kappa_inf.toExponential(2) : "-";
    if (resEl) resEl.textContent = typeof res.max_abs_res === "number" ? res.max_abs_res.toExponential(2) : "-";
    if (poseEl && Array.isArray(res.pose)) {
      poseEl.textContent = "(" + res.pose.map(function (v) { return Number(v).toFixed(3); }).join(", ") + ")";
    }
  }

  function selectMechanism(mechId) {
    const m = v03State.mechanisms.find(function (x) { return x.id === mechId; }) || v03State.mechanisms[0];
    if (!m) return;
    v03State.activeMech = m;
    v03State.dragPose = m.init_pose.slice();
    v03State.dragGeom = m.geometry;
    const hud = byId("drag-hud");
    if (hud) hud.textContent = m.engine + " · DOF=" + m.dof + " · drag green joint";
    renderDragCanvas();
    sendDragStep(v03State.dragPose);
  }

  async function sendDragStep(targetPose) {
    if (!v03State.activeMech || v03State.dragBusy) return;
    v03State.dragBusy = true;
    try {
      const out = await postJson("/api/drag/step", {
        mechanism_id: v03State.activeMech.id,
        current_pose: v03State.dragPose,
        target_pose: targetPose,
        weights: v03State.activeMech.weights,
        strict: false,
      });
      if (out.ok && out.data) {
        if (out.data.certified && Array.isArray(out.data.pose)) {
          v03State.dragPose = out.data.pose.slice();
          v03State.dragGeom = out.data.geometry || v03State.dragGeom;
          renderDragCanvas();
        }
        updateDragMetrics(out.data);
      }
    } finally {
      v03State.dragBusy = false;
    }
  }

  function bindDragCanvasEvents() {
    const canvas = byId("drag-canvas");
    if (!canvas) return;
    canvas.addEventListener("pointerdown", function (ev) {
      if (!v03State.activeMech || !v03State.dragGeom) return;
      const rect = canvas.getBoundingClientRect();
      const px = ev.clientX - rect.left;
      const py = ev.clientY - rect.top;
      const vb = v03State.dragGeom.view_box || [-6, -6, 24, 16];
      let best = null, bestD = 24;
      (v03State.dragGeom.joints || []).forEach(function (j) {
        if (j.fixed) return;
        const p = worldToCanvas(j.x, j.y, vb, canvas.width, canvas.height);
        const d = Math.hypot(p[0] - px, p[1] - py);
        if (d < bestD) { bestD = d; best = j.id; }
      });
      v03State.draggingJoint = best;
      if (best && canvas.setPointerCapture) canvas.setPointerCapture(ev.pointerId);
    });
    canvas.addEventListener("pointermove", function (ev) {
      if (!v03State.draggingJoint || !v03State.activeMech || !v03State.dragGeom) return;
      const rect = canvas.getBoundingClientRect();
      const px = ev.clientX - rect.left;
      const py = ev.clientY - rect.top;
      const vb = v03State.dragGeom.view_box || [-6, -6, 24, 16];
      const wpt = canvasToWorld(px, py, vb, canvas.width, canvas.height);
      const id = v03State.activeMech.id;
      const target = v03State.dragPose.slice();
      if (id === "crank_slider_trig") {
        target[0] = Math.atan2(wpt[1], wpt[0]);
      } else if (id === "fourbar_linkage") {
        target[0] = wpt[0];
        target[1] = wpt[1];
      } else if (id === "sliding_bracket") {
        target[0] = wpt[0];
        target[1] = wpt[1];
      }
      sendDragStep(target);
    });
    const endDrag = function () { v03State.draggingJoint = null; };
    canvas.addEventListener("pointerup", endDrag);
    canvas.addEventListener("pointercancel", endDrag);
  }

  async function runKktProblem() {
    const sel = byId("kkt-prob-select");
    if (!sel || !sel.value) return;
    v03State.activeKktId = sel.value;
    const host = global.StudioV03Host;
    const segs = host ? host.getSegs() : 16;
    const out = await postJson("/api/kkt/optimize", { problem_id: sel.value, segs: segs });
    if (!out.ok || !out.data || !out.data.valid) {
      if (host) host.showToast((out.data && out.data.error) || "KKT solve failed", true);
      return;
    }
    const d = out.data;
    const opt = d.optimum || {};
    const objEl = byId("kkt-obj-val");
    const priEl = byId("kkt-primal-val");
    const fldEl = byId("kkt-field-val");
    const cndEl = byId("kkt-cands-val");
    if (objEl) objEl.textContent = typeof opt.obj_approx === "number" ? opt.obj_approx.toFixed(6) : "-";
    if (priEl && Array.isArray(opt.primal_approx)) {
      priEl.textContent = "(" + opt.primal_approx.map(function (v) { return Number(v).toFixed(4); }).join(", ") + ")";
    }
    if (fldEl) {
      const aset = Array.isArray(opt.active_set) ? opt.active_set.join(",") : "";
      const deg = d.invariants ? d.invariants.field_degree : 1;
      fldEl.textContent = "act=[" + aset + "] / deg " + deg;
    }
    if (cndEl) cndEl.textContent = String(d.n_candidates || 0) + " (100% RUR)";
    if (host) {
      const prob = v03State.kktProblems.find(function (p) { return p.id === sel.value; });
      host.renderMeshPayload(
        d.mesh,
        d.invariants,
        prob ? prob.name : sel.value,
        prob ? prob.description : "Exact KKT optimal bracket",
        d.elapsed_ms
      );
      host.showToast("Exact KKT global optimum certified & rendered!", false);
    }
  }

  /* ---- Mode 4: 2D Constraint Sketcher & Safe AST Live CAD Editor ---- */

  function handleSketchSolveResult(d, _frameCamera, sk) {
    if (v03State.activeTab !== "author" || v03State.authorSub !== "sketch") return;
    const host = global.StudioV03Host;
    if (!d || !d.valid) {
      const errMsg = (d && d.error) || "Sketch rejected";
      if (host) host.showInvalid("sketch2d", errMsg);
      return;
    }
    if (host) {
      host.renderMeshPayload(
        d.mesh,
        d.invariants,
        (sk && sk.name) || "2D Constraint Sketch",
        "Solved live via FLINT RUR + extruded exact B-Rep",
        d.build_ms
      );
    }
  }

  function solveCurrentSketch() {
    if (!v03State.sketchCtrl) return;
    const paramInput = byId("sk-param-input");
    const pv = paramInput ? paramInput.value.trim() : "";
    v03State.sketchCtrl.solveNow(true, pv || null);
  }

  async function runAstScript() {
    const codeEl = byId("script-code-input");
    const diagList = byId("script-diagnostics-list");
    const diagStatus = byId("script-diag-status");
    const host = global.StudioV03Host;
    if (!codeEl) return;
    const out = await postJson("/api/author/eval", {
      code: codeEl.value,
      segs: host ? host.getSegs() : 16,
    });
    clearChildren(diagList);
    const d = out.data || {};
    const diags = Array.isArray(d.diagnostics) ? d.diagnostics : [];
    if (diags.length === 0 && !d.valid && d.error) {
      diags.push({ line: 1, col: 1, kind: d.error_kind || "error", message: d.error });
    }
    if (diags.length === 0) {
      diagList.appendChild(elText("div", "diag-ok", "AST whitelist passed · 0 errors · exact B-Rep certified."));
    } else {
      diags.forEach(function (dg) {
        const line = "L" + String(dg.line || 1) + ":" + String(dg.col || 1) + " [" + String(dg.kind || "err") + "] " + String(dg.message || "");
        diagList.appendChild(elText("div", "diag-err", line));
      });
    }
    if (diagStatus) {
      diagStatus.textContent = d.valid ? ("OK (" + Number(d.build_ms || 0).toFixed(1) + " ms)") : (d.error_kind || "Error");
    }
    if (!out.ok || !d.valid) {
      if (host) host.showInvalid("AST script", d.error || "Script rejected fail-closed");
      return;
    }
    if (host) {
      host.renderMeshPayload(d.mesh, d.invariants, "AST-Sandboxed CAD Script", "Evaluated with strict AST whitelist (0 exec/eval)", d.build_ms);
    }
  }

  async function ensureV03Loaded() {
    if (v03State.loaded) return;
    v03State.loaded = true;
    try {
      const [mResp, kResp, tResp] = await Promise.all([
        fetch("/api/drag/mechanisms", { headers: { Accept: "application/json" } }),
        fetch("/api/kkt/problems", { headers: { Accept: "application/json" } }),
        fetch("/api/author/templates", { headers: { Accept: "application/json" } }),
      ]);
      if (mResp.ok) {
        const md = await mResp.json();
        v03State.mechanisms = Array.isArray(md.mechanisms) ? md.mechanisms : [];
        const msel = byId("drag-mech-select");
        clearChildren(msel);
        v03State.mechanisms.forEach(function (m) {
          const opt = document.createElement("option");
          opt.value = m.id;
          opt.textContent = m.name;
          msel.appendChild(opt);
        });
        if (v03State.mechanisms.length > 0) selectMechanism(v03State.mechanisms[0].id);
      }
      if (kResp.ok) {
        const kd = await kResp.json();
        v03State.kktProblems = Array.isArray(kd.problems) ? kd.problems : [];
        const ksel = byId("kkt-prob-select");
        clearChildren(ksel);
        v03State.kktProblems.forEach(function (p) {
          const opt = document.createElement("option");
          opt.value = p.id;
          opt.textContent = p.name;
          ksel.appendChild(opt);
        });
        if (v03State.kktProblems.length > 0) {
          const desc = byId("kkt-desc");
          if (desc) desc.textContent = v03State.kktProblems[0].description;
        }
      }
      if (tResp.ok) {
        const td = await tResp.json();
        v03State.sketchTemplates = Array.isArray(td.sketches) ? td.sketches : [];
        v03State.scriptTemplates = Array.isArray(td.scripts) ? td.scripts : [];
        const scSel = byId("script-template-select");
        clearChildren(scSel);
        v03State.scriptTemplates.forEach(function (t) {
          const opt = document.createElement("option");
          opt.value = t.id;
          opt.textContent = t.name;
          scSel.appendChild(opt);
        });
        const skCanvas = byId("sketch2d-canvas");
        const host = global.StudioV03Host;
        if (skCanvas && global.LeanQbeSketch2D && !v03State.sketchCtrl) {
          v03State.sketchCtrl = global.LeanQbeSketch2D.create({
            canvas: skCanvas,
            getSegs: function () {
              return host ? host.getSegs() : 16;
            },
            onToast: function (msg, isErr) {
              if (host) host.showToast(msg, isErr);
            },
            onSketchChanged: function (sk) {
              const pIn = byId("sk-param-input");
              if (pIn && sk && sk.param_value !== undefined) {
                pIn.value = String(sk.param_value);
              }
            },
            onSolveResult: handleSketchSolveResult,
            dom: {
              templateSelect: byId("sketch-template-select"),
              dofBadge: byId("sketch-dof-badge"),
              constraintValInput: byId("sk-constraint-val"),
              selectionLabel: byId("sketch-selection-label"),
              z0Input: byId("sk-z0-input"),
              z1Input: byId("sk-z1-input"),
              branchModeSelect: byId("sk-branch-mode"),
              pointsList: byId("sketch-points-list"),
              constraintsList: byId("sketch-constraints-list"),
              toolButtons: {
                select: byId("sk-tool-select"),
                point: byId("sk-tool-point"),
                line: byId("sk-tool-line"),
                circle: byId("sk-tool-circle"),
                polygon: byId("sk-tool-polygon"),
              },
            },
          });
        }
        if (v03State.sketchTemplates.length > 0 && v03State.sketchCtrl) {
          v03State.sketchCtrl.setTemplates(v03State.sketchTemplates);
        }
        if (v03State.scriptTemplates.length > 0 && byId("script-code-input")) {
          byId("script-code-input").value = v03State.scriptTemplates[0].code || "";
        }
      }
    } catch (_err) {
      v03State.loaded = false;
    }
  }

  function initV03() {
    const host = global.StudioV03Host;
    if (host && host.setModeReturnHook) {
      host.setModeReturnHook(function () { hideV03Panes(); });
    }
    const btnDrag = byId("btn-mode-drag");
    const btnAuth = byId("btn-mode-author");
    if (btnDrag) btnDrag.addEventListener("click", showMode3DragKkt);
    if (btnAuth) btnAuth.addEventListener("click", function () { showMode4Author(v03State.authorSub); });

    const bSubSk = byId("btn-sub-sketch");
    const bSubSc = byId("btn-sub-script");
    const bSubSk2 = byId("btn-sub-sketch-2");
    const bSubSc2 = byId("btn-sub-script-2");
    if (bSubSk) bSubSk.addEventListener("click", function () { showMode4Author("sketch"); });
    if (bSubSc) bSubSc.addEventListener("click", function () { showMode4Author("script"); });
    if (bSubSk2) bSubSk2.addEventListener("click", function () { showMode4Author("sketch"); });
    if (bSubSc2) bSubSc2.addEventListener("click", function () { showMode4Author("script"); });

    const msel = byId("drag-mech-select");
    if (msel) msel.addEventListener("change", function () { selectMechanism(msel.value); });
    const dreset = byId("drag-btn-reset");
    if (dreset) dreset.addEventListener("click", function () {
      if (v03State.activeMech) selectMechanism(v03State.activeMech.id);
    });
    bindDragCanvasEvents();

    const ksel = byId("kkt-prob-select");
    if (ksel) ksel.addEventListener("change", function () {
      const p = v03State.kktProblems.find(function (x) { return x.id === ksel.value; });
      const desc = byId("kkt-desc");
      if (desc && p) desc.textContent = p.description;
    });
    const ksolve = byId("kkt-btn-solve");
    if (ksolve) ksolve.addEventListener("click", runKktProblem);
    const kstep = byId("kkt-btn-step");
    if (kstep) kstep.addEventListener("click", function () {
      if (ksel && ksel.value) {
        postStepDownload("/api/kkt/export.step", { problem_id: ksel.value }, ksel.value + ".step");
      }
    });

    const toolBindings = [
      ["sk-tool-select", "select"],
      ["sk-tool-point", "point"],
      ["sk-tool-line", "line"],
      ["sk-tool-circle", "circle"],
      ["sk-tool-polygon", "polygon"],
    ];
    toolBindings.forEach(function (pair) {
      const btn = byId(pair[0]);
      if (btn) btn.addEventListener("click", function () {
        if (v03State.sketchCtrl) v03State.sketchCtrl.setTool(pair[1]);
      });
    });
    const skFit = byId("sk-btn-fit");
    if (skFit) skFit.addEventListener("click", function () {
      if (v03State.sketchCtrl) v03State.sketchCtrl.fitView();
    });
    const constraintBindings = [
      ["sk-add-dist", "distance"],
      ["sk-add-coinc", "coincident"],
      ["sk-add-horiz", "horizontal"],
      ["sk-add-vert", "vertical"],
      ["sk-add-perp", "perpendicular"],
      ["sk-add-tan", "tangent"],
      ["sk-add-rad", "radius"],
      ["sk-add-ygt", "y_gt"],
    ];
    constraintBindings.forEach(function (pair) {
      const btn = byId(pair[0]);
      if (btn) btn.addEventListener("click", function () {
        if (v03State.sketchCtrl) v03State.sketchCtrl.addConstraint(pair[1]);
      });
    });
    const skParam = byId("sk-param-input");
    if (skParam) skParam.addEventListener("change", solveCurrentSketch);
    const skSolve = byId("sk-btn-solve");
    if (skSolve) skSolve.addEventListener("click", solveCurrentSketch);
    const skStep = byId("sk-btn-step");
    if (skStep) skStep.addEventListener("click", function () {
      if (!v03State.sketchCtrl) return;
      const payload = v03State.sketchCtrl.getSketchPayload();
      const pv = byId("sk-param-input") ? byId("sk-param-input").value.trim() : "";
      if (pv) payload.p = pv;
      postStepDownload("/api/author/sketch/export.step", payload, "sketch2d.step");
    });

    const scSel = byId("script-template-select");
    if (scSel) scSel.addEventListener("change", function () {
      const tpl = v03State.scriptTemplates.find(function (t) { return t.id === scSel.value; });
      if (tpl && byId("script-code-input")) byId("script-code-input").value = tpl.code || "";
    });
    const scRun = byId("script-btn-run");
    if (scRun) scRun.addEventListener("click", runAstScript);
    const scStep = byId("script-btn-step");
    if (scStep) scStep.addEventListener("click", function () {
      const codeEl = byId("script-code-input");
      if (codeEl) postStepDownload("/api/author/eval/export.step", { code: codeEl.value }, "authored_script.step");
    });
  }

  document.addEventListener("DOMContentLoaded", initV03);
})(window);
