/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 */
(function (global) {
  "use strict";

  const SVG_NS = "http://www.w3.org/2000/svg";

  function escapeHtml(value) {
    return String(value == null ? "" : value)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;")
      .replace(/'/g, "&#39;");
  }

  function prettifyMathText(text) {
    return String(text == null ? "" : text)
      .replace(/\bQ\(/g, "\u211a(")
      .replace(/^Q$/g, "\u211a")
      .replace(/sqrt\(([^)]+)\)/g, "\u221a$1")
      .replace(/2\*pi\/5/g, "2\u03c0/5")
      .replace(/\bpi\b/g, "\u03c0")
      .replace(/\s+U\s+/g, " \u222a ");
  }

  function parseNumericPreview(raw) {
    if (typeof raw === "number") {
      return Number.isFinite(raw) ? raw : NaN;
    }
    const text = String(raw == null ? "" : raw).trim();
    if (!text) return NaN;
    const slashIdx = text.indexOf("/");
    if (slashIdx > 0 && text.indexOf("/", slashIdx + 1) === -1) {
      const num = Number(text.slice(0, slashIdx));
      const den = Number(text.slice(slashIdx + 1));
      if (Number.isFinite(num) && Number.isFinite(den) && den !== 0) {
        return num / den;
      }
      return NaN;
    }
    const val = Number(text);
    return Number.isFinite(val) ? val : NaN;
  }

  function stepDecimals(step) {
    if (!Number.isFinite(step) || step <= 0) return 3;
    const s = String(step);
    if (s.includes("e-")) {
      return Math.min(8, parseInt(s.split("e-")[1], 10) || 4);
    }
    const dot = s.indexOf(".");
    return dot === -1 ? 0 : Math.min(8, s.length - dot - 1);
  }

  function formatCleanNumber(val, decimals) {
    if (!Number.isFinite(val)) return "0";
    const fixed = val.toFixed(Math.max(0, Math.min(8, decimals)));
    if (fixed.indexOf(".") === -1) return fixed;
    return fixed.replace(/\.?0+$/, "") || "0";
  }

  function formatBBox(bbox) {
    if (!Array.isArray(bbox) || bbox.length !== 6) return "-";
    const dx = Math.abs(bbox[3] - bbox[0]);
    const dy = Math.abs(bbox[4] - bbox[1]);
    const dz = Math.abs(bbox[5] - bbox[2]);
    return (
      formatCleanNumber(dx, 2) +
      " x " +
      formatCleanNumber(dy, 2) +
      " x " +
      formatCleanNumber(dz, 2)
    );
  }

  function isRationalString(str) {
    const t = String(str == null ? "" : str).trim();
    return /^[+-]?\d+(?:\/[1-9]\d*)?$/.test(t) || /^[+-]?(?:\d+(?:\.\d*)?|\.\d+)$/.test(t);
  }

  const state = {
    mode: "1d",
    models: [],
    modelMap: new Map(),
    models2d: [],
    model2dMap: new Map(),
    backendInfo: {},
    currentModel: null,
    currentModel2d: null,
    validRange: null,
    validMap2d: null,
    currentPExact: "",
    currentPFloat: 0,
    currentUExact: "",
    currentVExact: "",
    currentUFloat: 0,
    currentVFloat: 0,
    currentValid: false,
    segs: 16,
    sampleCursor: 0,
    sample2dCursor: 0,
    meshAbort: null,
    scrubTimer: null,
    toastTimer: null,
    renderer: null,
    viewOpts: {
      solid: true,
      wireframe: false,
      faceColors: true,
      grid: true,
    },
    draggingTimeline: false,
    draggingMap2d: false,
    hoveredCellId: null,
  };

  const dom = {};

  function collectDom() {
    const ids = [
      "btn-mode-1d", "btn-mode-2d",
      "model-select", "model-pills",
      "status-brep", "status-flint", "status-flint-solve", "status-flint-solve-text",
      "status-vm2d-x64", "status-vm2d-x64-text",
      "status-slvs2-x64", "status-slvs2-x64-text",
      "status-step", "btn-export-step",
      "model-title", "model-category", "model-desc", "model-lean-ref", "preset-list",
      "field-badge", "field-degree", "field-meta",
      "field-minpoly-wrap", "field-minpoly", "field-certs", "badge-rur", "badge-d5",
      "inv-v", "inv-e", "inv-f", "inv-s", "inv-vef", "inv-chi", "inv-genus", "inv-tris",
      "inv-volume", "inv-bbox", "badge-watertight", "badge-cert",
      "extra-invariants-section", "extra-invariants-list",
      "vr-formatted", "vr-flint-tag", "bifurcation-list",
      "vm2d-pane", "vm2d-x64-badge", "vm2d-counts-chip", "vm2d-model-tabs",
      "valid-map-2d-svg", "vm2d-hover-hud", "vm2d-cert-detail",
      "viewport-container", "cad-canvas",
      "btn-solid", "btn-wireframe", "btn-face-colors", "btn-grid",
      "btn-view-iso", "btn-view-front", "btn-view-top", "btn-view-reset",
      "segs-select",
      "hud-renderer", "hud-latency", "hud-tris",
      "viewport-loading",
      "invalid-banner", "invalid-p-text", "invalid-reason-text", "btn-banner-jump",
      "studio-toast",
      "scrubber-dock-1d", "scrubber-dock-2d",
      "param-label", "param-current-exact", "param-validity-pill",
      "exact-p-form", "exact-p-input", "btn-apply-p", "btn-jump-valid",
      "valid-range-svg", "param-slider", "slider-min-label", "slider-max-label",
      "vm2d-param-label", "vm2d-current-exact", "vm2d-validity-pill", "vm2d-active-cell-pill",
      "vm2d-uv-form", "vm2d-u-input", "vm2d-v-input", "btn-apply-uv", "btn-vm2d-jump-valid",
    ];
    for (let i = 0; i < ids.length; i += 1) {
      dom[ids[i]] = document.getElementById(ids[i]);
    }
  }

  function showToast(message, isError) {
    const el = dom["studio-toast"];
    if (!el) return;
    if (state.toastTimer) {
      clearTimeout(state.toastTimer);
      state.toastTimer = null;
    }
    el.textContent = String(message);
    el.classList.toggle("toast-err", Boolean(isError));
    el.classList.remove("hidden");
    state.toastTimer = setTimeout(function () {
      el.classList.add("hidden");
      state.toastTimer = null;
    }, 3400);
  }

  function setLoading(loading) {
    dom["viewport-loading"].classList.toggle("hidden", !loading);
  }

  function updateBackendBadges(info) {
    state.backendInfo = info || {};
    const brepOn = info ? info.brep_core !== false : true;
    dom["status-brep"].classList.toggle("status-on", brepOn);

    const flintVrActive = Boolean(info && info.flint_vr_active);
    dom["status-flint"].classList.toggle("status-on", flintVrActive);
    dom["status-flint"].title = flintVrActive
      ? "Verified FLINT CAS #validRange active"
      : "Using built-in exact C11 #validRange solver";

    const flintSolveActive = Boolean(info && info.flint_solve_active);
    const maxDeg =
      info && Number.isFinite(Number(info.max_field_deg)) && Number(info.max_field_deg) > 0
        ? Number(info.max_field_deg)
        : 16;
    dom["status-flint-solve"].classList.toggle("status-on", flintSolveActive);
    dom["status-flint-solve-text"].textContent =
      "FLINT Solve (deg \u2264 " + maxDeg + ")";
    dom["status-flint-solve"].title = flintSolveActive
      ? "General 0-D Groebner/RUR solver active with D5 primitive fields up to degree " + maxDeg
      : "General 0-D FLINT solver inactive (v0.1 quadratic solver only)";

    const vm2dActive = Boolean(info && info.validmap2d_cert_x64_active);
    if (dom["status-vm2d-x64"]) {
      dom["status-vm2d-x64"].classList.toggle("status-on", vm2dActive);
      const tbytes = info && info.validmap2d_cert_text_bytes ? Number(info.validmap2d_cert_text_bytes) : 568;
      dom["status-vm2d-x64-text"].textContent = vm2dActive
        ? "x86-64 #validMap2D (" + tbytes + " B)"
        : "x86-64 #validMap2D";
      dom["status-vm2d-x64"].title = vm2dActive
        ? "Kernel-verified SysV x86-64 NativeValidMap2DCert live on silicon"
        : "2D #validMap2D verifier unavailable";
    }

    const x64Images = info && info.verified_x64_images && typeof info.verified_x64_images === "object"
      ? info.verified_x64_images
      : {};
    const slvs2Active = Boolean(
      x64Images.slvs2_krawczyk || (info && info.slvs2_krawczyk_x64_active)
    );
    if (dom["status-slvs2-x64"]) {
      dom["status-slvs2-x64"].classList.toggle("status-on", slvs2Active);
      if (dom["status-slvs2-x64-text"]) {
        dom["status-slvs2-x64-text"].textContent = slvs2Active
          ? "x86-64 SLVS2 (live)"
          : "x86-64 SLVS2";
      }
      dom["status-slvs2-x64"].title = slvs2Active
        ? "Kernel-verified SysV x86-64 NativeSlvs2Krawczyk (16,343 B, 0 relocs) live on silicon"
        : "Verified x86-64 SLVS2 transcendental Krawczyk image inactive";
    }
  }

  function renderModelControls() {
    const select = dom["model-select"];
    const pills = dom["model-pills"];
    select.textContent = "";
    pills.textContent = "";

    const byCat = new Map();
    for (let i = 0; i < state.models.length; i += 1) {
      const m = state.models[i];
      const cat = m.category || "v0.1";
      if (!byCat.has(cat)) byCat.set(cat, []);
      byCat.get(cat).push(m);
    }

    const catOrder = ["v0.2", "v0.1"];
    byCat.forEach(function (_list, cat) {
      if (catOrder.indexOf(cat) === -1) catOrder.push(cat);
    });

    for (let cIdx = 0; cIdx < catOrder.length; cIdx += 1) {
      const cat = catOrder[cIdx];
      const list = byCat.get(cat);
      if (!list || list.length === 0) continue;
      const group = document.createElement("optgroup");
      group.label =
        cat === "v0.2"
          ? "v0.2 General 0-D Solver (deg 2-8)"
          : cat === "v0.1"
            ? "v0.1 Quadratic / Contact Demos"
            : cat;
      for (let i = 0; i < list.length; i += 1) {
        const m = list[i];
        const opt = document.createElement("option");
        opt.value = m.id;
        opt.textContent = m.name || m.id;
        group.appendChild(opt);
      }
      select.appendChild(group);
    }

    for (let i = 0; i < state.models.length; i += 1) {
      const m = state.models[i];
      const isV02 = m.category === "v0.2";
      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = "model-pill" + (isV02 ? " model-pill-v02" : "");
      btn.dataset.modelId = m.id;
      btn.setAttribute("role", "tab");
      if (isV02) {
        const tag = document.createElement("span");
        tag.className = "pill-v02-tag";
        tag.textContent = "v0.2";
        btn.appendChild(tag);
      }
      const labelSpan = document.createElement("span");
      labelSpan.textContent = m.name || m.id;
      btn.appendChild(labelSpan);
      btn.addEventListener("click", function () {
        selectModel(m.id);
      });
      pills.appendChild(btn);
    }
  }

  function highlightActiveModel(modelId) {
    dom["model-select"].value = modelId;
    const buttons = dom["model-pills"].querySelectorAll(".model-pill");
    for (let i = 0; i < buttons.length; i += 1) {
      const active = buttons[i].dataset.modelId === modelId;
      buttons[i].classList.toggle("active", active);
      buttons[i].setAttribute("aria-selected", active ? "true" : "false");
    }
  }

  function renderPresets(model) {
    const container = dom["preset-list"];
    container.textContent = "";
    const presets = Array.isArray(model.presets) ? model.presets : [];
    if (presets.length === 0) {
      const empty = document.createElement("span");
      empty.className = "field-meta";
      empty.textContent = "Default parameter only";
      container.appendChild(empty);
      return;
    }

    for (let i = 0; i < presets.length; i += 1) {
      const pr = presets[i];
      const chip = document.createElement("button");
      chip.type = "button";
      chip.className = "preset-chip";
      const exactStr = pr.exact != null ? String(pr.exact) : String(pr.value);
      chip.dataset.exact = exactStr;
      chip.textContent = pr.label || exactStr;
      chip.title = "Set " + (model.param_name || "p") + " = " + exactStr;
      chip.addEventListener("click", function () {
        const valNum = Number.isFinite(pr.value)
          ? pr.value
          : parseNumericPreview(exactStr);
        applyParameter(exactStr, valNum, { immediate: true, frameCamera: false });
      });
      container.appendChild(chip);
    }
  }

  function highlightActivePreset(exactStr) {
    const chips = dom["preset-list"].querySelectorAll(".preset-chip");
    for (let i = 0; i < chips.length; i += 1) {
      chips[i].classList.toggle("active", chips[i].dataset.exact === exactStr);
    }
  }

  function updateFieldCard(badge, degree, kind, quadD, quadD2, minpoly, rurCert, d5Active) {
    const degNum = Number.isFinite(Number(degree)) ? Number(degree) : 1;
    dom["field-badge"].textContent = prettifyMathText(badge || "Q");
    dom["field-degree"].textContent = "deg " + degNum;
    const degClass =
      degNum <= 1
        ? "degree-1"
        : degNum === 2
          ? "degree-2"
          : degNum <= 4
            ? "degree-4"
            : "degree-8";
    dom["field-degree"].className = "degree-pill " + degClass;

    const parts = [];
    if (kind) parts.push("Kind: " + kind);
    if (quadD != null && Number(quadD) > 1) parts.push("d = " + quadD);
    if (quadD2 != null && Number(quadD2) > 1) parts.push("d2 = " + quadD2);
    if (parts.length === 0) {
      parts.push(
        degNum <= 1
          ? "Exact rational field (zero floating-point tolerances)"
          : "Exact algebraic number field extension"
      );
    }
    dom["field-meta"].textContent = parts.join(" \u00b7 ");

    const mpStr = minpoly != null ? String(minpoly).trim() : "";
    if (mpStr) {
      dom["field-minpoly-wrap"].classList.remove("hidden");
      dom["field-minpoly"].textContent = mpStr;
      dom["field-minpoly"].title = mpStr;
    } else {
      dom["field-minpoly-wrap"].classList.add("hidden");
      dom["field-minpoly"].textContent = "-";
      dom["field-minpoly"].title = "";
    }

    const showRur = rurCert === true || rurCert === false;
    const showD5 = d5Active === true;
    if (showRur || showD5) {
      dom["field-certs"].classList.remove("hidden");
    } else {
      dom["field-certs"].classList.add("hidden");
    }

    if (showRur) {
      dom["badge-rur"].classList.remove("hidden");
      dom["badge-rur"].textContent = rurCert ? "RUR Cert: PASS" : "RUR Cert: FAIL";
      dom["badge-rur"].className = "cert-inline " + (rurCert ? "cert-pass" : "cert-fail");
    } else {
      dom["badge-rur"].classList.add("hidden");
    }

    if (showD5) {
      dom["badge-d5"].classList.remove("hidden");
      dom["badge-d5"].textContent = "D5 Splitting: Active";
    } else {
      dom["badge-d5"].classList.add("hidden");
    }
  }

  function formatExtraValue(val) {
    if (val === null || val === undefined) return "\u2014";
    if (typeof val !== "object") return String(val);
    if (Array.isArray(val)) {
      return "[" + val.map(formatExtraValue).join(", ") + "]";
    }
    const keys = Object.keys(val);
    if (keys.length === 0) return "{}";
    try {
      return keys.map(function (key) {
        return key + ": " + formatExtraValue(val[key]);
      }).join(", ");
    } catch (_err) {
      return JSON.stringify(val);
    }
  }

  function renderInvariants(invariants, mesh) {
    dom["inv-v"].textContent = String(invariants.vertices);
    dom["inv-e"].textContent = String(invariants.edges);
    dom["inv-f"].textContent = String(invariants.faces);
    dom["inv-s"].textContent = String(invariants.sheets);
    dom["inv-vef"].textContent = String(invariants.v_minus_e_plus_f);
    dom["inv-chi"].textContent = String(invariants.euler_chi);
    dom["inv-genus"].textContent = String(invariants.genus);
    dom["inv-tris"].textContent = String(mesh ? mesh.n_tris : 0);

    const volText = invariants.exact_volume != null ? String(invariants.exact_volume) : "-";
    dom["inv-volume"].textContent = volText;
    dom["inv-volume"].title = volText;
    dom["inv-bbox"].textContent = formatBBox(mesh ? mesh.bbox : null);

    const wt = Boolean(invariants.watertight);
    dom["badge-watertight"].textContent = wt ? "WATERTIGHT" : "OPEN";
    dom["badge-watertight"].className = "cert-pill " + (wt ? "cert-pass" : "cert-fail");

    const cert = Boolean(invariants.cert_ok);
    dom["badge-cert"].textContent = cert ? "PASS (Cond 1-5)" : "FAIL";
    dom["badge-cert"].className = "cert-inline " + (cert ? "cert-pass" : "cert-fail");

    updateFieldCard(
      invariants.field_badge || invariants.field_label,
      invariants.field_degree,
      invariants.field_kind,
      invariants.quad_d,
      invariants.quad_d2,
      invariants.minpoly,
      invariants.rur_certified,
      invariants.d5_splitting
    );

    const extra = invariants.extra_invariants;
    const extraSec = dom["extra-invariants-section"];
    const extraList = dom["extra-invariants-list"];
    extraList.textContent = "";
    if (extra && typeof extra === "object") {
      const keys = Object.keys(extra);
      if (keys.length > 0) {
        extraSec.classList.remove("hidden");
        for (let i = 0; i < keys.length; i += 1) {
          const k = keys[i];
          const row = document.createElement("div");
          row.className = "kv-row";
          const kSpan = document.createElement("span");
          kSpan.className = "kv-k";
          kSpan.textContent = k.replace(/_/g, " ");
          const vCode = document.createElement("code");
          vCode.className = "kv-v mono";
          const vStr = formatExtraValue(extra[k]);
          vCode.textContent = vStr;
          vCode.title = vStr;
          row.appendChild(kSpan);
          row.appendChild(vCode);
          extraList.appendChild(row);
        }
      } else {
        extraSec.classList.add("hidden");
      }
    } else {
      extraSec.classList.add("hidden");
    }
  }

  function clearInvariantsForInvalid() {
    const dash = "\u2014";
    ["inv-v", "inv-e", "inv-f", "inv-s", "inv-vef", "inv-chi", "inv-genus", "inv-tris"].forEach(
      function (id) {
        dom[id].textContent = dash;
      }
    );
    dom["inv-volume"].textContent = dash;
    dom["inv-bbox"].textContent = dash;
    dom["badge-watertight"].textContent = "REJECTED";
    dom["badge-watertight"].className = "cert-pill cert-fail";
    dom["badge-cert"].textContent = "FAIL-CLOSED";
    dom["badge-cert"].className = "cert-inline cert-fail";
    dom["field-minpoly-wrap"].classList.add("hidden");
    dom["field-certs"].classList.add("hidden");
    dom["extra-invariants-section"].classList.add("hidden");
  }

  function getDomainBounds() {
    const vr = state.validRange;
    const m = state.currentModel;
    if (vr && Array.isArray(vr.domain) && vr.domain.length === 2) {
      return [Number(vr.domain[0]), Number(vr.domain[1])];
    }
    if (m) {
      return [Number(m.dom_lo), Number(m.dom_hi)];
    }
    return [0, 1];
  }

  function findValidNudgeForBifurcation(bif) {
    const vr = state.validRange;
    const m = state.currentModel;
    const bVal = Number(bif.value);
    const step = m && Number.isFinite(m.step) && m.step > 0 ? m.step : 0.25;
    const dec = Math.max(stepDecimals(step), 3);

    if (vr && Array.isArray(vr.intervals)) {
      for (let i = 0; i < vr.intervals.length; i += 1) {
        const iv = vr.intervals[i];
        const width = iv.hi - iv.lo;
        const eps = Math.min(Math.max(step, width * 0.04), width * 0.25);
        if (Math.abs(iv.lo - bVal) <= Math.max(1e-3, width * 0.02)) {
          const v = iv.lo + eps;
          return { exact: formatCleanNumber(v, dec), value: v };
        }
        if (Math.abs(iv.hi - bVal) <= Math.max(1e-3, width * 0.02)) {
          const v = iv.hi - eps;
          return { exact: formatCleanNumber(v, dec), value: v };
        }
      }
    }
    return pickNextValidSample();
  }

  function bifurcationTargetParam(bif) {
    if (bif.is_rational && isRationalString(bif.exact)) {
      return { exact: String(bif.exact).trim(), value: Number(bif.value) };
    }
    // For irrational endpoints, pick a rational approximation on the invalid side if open
    const vr = state.validRange;
    const bVal = Number(bif.value);
    let candidate = bVal;
    if (vr && Array.isArray(vr.intervals) && !bif.valid_at_point) {
      let inside = false;
      for (let i = 0; i < vr.intervals.length; i += 1) {
        const iv = vr.intervals[i];
        if (candidate > iv.lo && candidate < iv.hi) {
          inside = true;
          const dLo = Math.abs(candidate - iv.lo);
          const dHi = Math.abs(candidate - iv.hi);
          candidate = dLo <= dHi ? iv.lo - 1e-4 : iv.hi + 1e-4;
          break;
        }
      }
      if (!inside) {
        candidate = bVal;
      }
    }
    const exactStr = formatCleanNumber(candidate, 5);
    return { exact: exactStr, value: candidate };
  }

  function renderBifurcations(vr) {
    const listEl = dom["bifurcation-list"];
    listEl.textContent = "";

    const formatted = vr && vr.formatted ? prettifyMathText(vr.formatted) : "-";
    dom["vr-formatted"].textContent = formatted;
    const usedFlint = Boolean(vr && vr.flint_vr_used);
    dom["vr-flint-tag"].textContent = usedFlint ? "FLINT QqbarCert" : "Exact 1D";
    dom["vr-flint-tag"].className = "tag-pill" + (usedFlint ? " tag-flint" : "");

    const bifs = vr && Array.isArray(vr.bifurcations) ? vr.bifurcations : [];
    if (bifs.length === 0) {
      const empty = document.createElement("div");
      empty.className = "field-meta";
      empty.textContent = "No interior bifurcation points in domain.";
      listEl.appendChild(empty);
      return;
    }

    for (let i = 0; i < bifs.length; i += 1) {
      const bif = bifs[i];
      const row = document.createElement("div");
      row.className = "bif-item";

      const mainBtn = document.createElement("button");
      mainBtn.type = "button";
      mainBtn.className = "bif-main-btn";
      mainBtn.title = "Inspect exact bifurcation at " + (bif.exact || bif.value);

      const top = document.createElement("div");
      top.className = "bif-top";

      const valSpan = document.createElement("span");
      valSpan.className = "bif-val";
      valSpan.textContent = prettifyMathText(bif.exact || formatCleanNumber(bif.value, 4));
      top.appendChild(valSpan);

      const kindSpan = document.createElement("span");
      kindSpan.className = "bif-kind";
      kindSpan.textContent = bif.is_rational
        ? "Q"
        : bif.is_quad
          ? "Q(\u221ad)"
          : "alg";
      top.appendChild(kindSpan);

      const reasonSpan = document.createElement("span");
      reasonSpan.className = "bif-reason";
      reasonSpan.textContent = bif.reason || (bif.valid_at_point ? "Valid boundary" : "Bifurcation boundary");

      mainBtn.appendChild(top);
      mainBtn.appendChild(reasonSpan);
      mainBtn.addEventListener("click", function () {
        const target = bifurcationTargetParam(bif);
        applyParameter(target.exact, target.value, { immediate: true, frameCamera: false });
      });

      const nudgeBtn = document.createElement("button");
      nudgeBtn.type = "button";
      nudgeBtn.className = "bif-nudge-btn";
      nudgeBtn.textContent = "\u2192 valid";
      nudgeBtn.title = "Jump slightly inside adjacent certified valid interval";
      nudgeBtn.addEventListener("click", function (ev) {
        ev.stopPropagation();
        const target = findValidNudgeForBifurcation(bif);
        applyParameter(target.exact, target.value, { immediate: true, frameCamera: false });
      });

      row.appendChild(mainBtn);
      row.appendChild(nudgeBtn);
      listEl.appendChild(row);
    }
  }

  function svgEl(tag, attrs) {
    const el = document.createElementNS(SVG_NS, tag);
    if (attrs) {
      const keys = Object.keys(attrs);
      for (let i = 0; i < keys.length; i += 1) {
        el.setAttribute(keys[i], String(attrs[keys[i]]));
      }
    }
    return el;
  }

  function renderValidRangeSvg() {
    const svg = dom["valid-range-svg"];
    if (!svg) return;
    svg.textContent = "";

    const rect = svg.getBoundingClientRect();
    const width = Math.max(Math.round(rect.width), 320);
    const height = Math.max(Math.round(rect.height), 52);
    svg.setAttribute("viewBox", "0 0 " + width + " " + height);

    const padX = 18;
    const usableW = Math.max(width - padX * 2, 10);
    const trackY = 23;
    const trackH = 12;
    const bounds = getDomainBounds();
    const lo = bounds[0];
    const hi = bounds[1];
    const span = hi - lo;

    function valToX(v) {
      if (!Number.isFinite(span) || Math.abs(span) < 1e-12) {
        return padX + usableW * 0.5;
      }
      const t = Math.max(0, Math.min(1, (v - lo) / span));
      return padX + t * usableW;
    }

    // Invalid base track
    svg.appendChild(
      svgEl("rect", {
        x: padX,
        y: trackY,
        width: usableW,
        height: trackH,
        rx: 4,
        class: "vr-track-invalid",
      })
    );

    const vr = state.validRange;
    const intervals = vr && Array.isArray(vr.intervals) ? vr.intervals : [];

    // Certified green valid intervals
    for (let i = 0; i < intervals.length; i += 1) {
      const iv = intervals[i];
      const x0 = valToX(iv.lo);
      const x1 = valToX(iv.hi);
      const w = Math.max(x1 - x0, 2);
      svg.appendChild(
        svgEl("rect", {
          x: x0,
          y: trackY,
          width: w,
          height: trackH,
          rx: 2,
          class: "vr-interval-valid",
        })
      );
    }

    // Subtle track border
    svg.appendChild(
      svgEl("rect", {
        x: padX,
        y: trackY,
        width: usableW,
        height: trackH,
        rx: 4,
        class: "vr-track-border",
      })
    );

    // Open (hollow) vs closed (filled) endpoint circles
    const cy = trackY + trackH * 0.5;
    for (let i = 0; i < intervals.length; i += 1) {
      const iv = intervals[i];
      svg.appendChild(
        svgEl("circle", {
          cx: valToX(iv.lo),
          cy: cy,
          r: 4.5,
          class: iv.lo_closed ? "vr-endpoint-closed" : "vr-endpoint-open",
        })
      );
      svg.appendChild(
        svgEl("circle", {
          cx: valToX(iv.hi),
          cy: cy,
          r: 4.5,
          class: iv.hi_closed ? "vr-endpoint-closed" : "vr-endpoint-open",
        })
      );
    }

    // Bifurcation markers with collision-safe label staggering
    const bifs = vr && Array.isArray(vr.bifurcations) ? vr.bifurcations.slice() : [];
    bifs.sort(function (a, b) {
      return Number(a.value) - Number(b.value);
    });
    let lastTopLabelX = -100;
    for (let i = 0; i < bifs.length; i += 1) {
      const bif = bifs[i];
      const bx = valToX(Number(bif.value));
      svg.appendChild(
        svgEl("line", {
          x1: bx,
          y1: 12,
          x2: bx,
          y2: trackY + trackH + 7,
          class: "vr-bif-line",
        })
      );

      const labelText = prettifyMathText(bif.exact || formatCleanNumber(bif.value, 3));
      const useBottom = bx - lastTopLabelX < 44;
      const ly = useBottom ? height - 3 : 11;
      if (!useBottom) lastTopLabelX = bx;

      const clampedLabelX = Math.max(padX + 16, Math.min(width - padX - 16, bx));
      const lbl = svgEl("text", {
        x: clampedLabelX,
        y: ly,
        class: "vr-bif-label",
      });
      lbl.textContent = labelText;
      lbl.addEventListener("click", function (ev) {
        ev.stopPropagation();
        const target = bifurcationTargetParam(bif);
        applyParameter(target.exact, target.value, { immediate: true, frameCamera: false });
      });
      svg.appendChild(lbl);

      const hit = svgEl("rect", {
        x: bx - 7,
        y: 12,
        width: 14,
        height: trackH + 14,
        class: "vr-bif-hit",
      });
      const tip = svgEl("title");
      tip.textContent = labelText + (bif.reason ? " \u2014 " + bif.reason : "");
      hit.appendChild(tip);
      hit.addEventListener("click", function (ev) {
        ev.stopPropagation();
        const target = bifurcationTargetParam(bif);
        applyParameter(target.exact, target.value, { immediate: true, frameCamera: false });
      });
      svg.appendChild(hit);
    }

    // Domain end labels
    const loLbl = svgEl("text", { x: padX, y: height - 3, class: "vr-domain-label" });
    loLbl.textContent = formatCleanNumber(lo, 2);
    svg.appendChild(loLbl);

    const hiLbl = svgEl("text", {
      x: width - padX,
      y: height - 3,
      "text-anchor": "end",
      class: "vr-domain-label",
    });
    hiLbl.textContent = formatCleanNumber(hi, 2);
    svg.appendChild(hiLbl);

    // Current parameter needle
    if (Number.isFinite(state.currentPFloat)) {
      const nx = valToX(state.currentPFloat);
      const invClass = state.currentValid ? "" : " needle-invalid";
      svg.appendChild(
        svgEl("line", {
          x1: nx,
          y1: 14,
          x2: nx,
          y2: trackY + trackH + 8,
          class: "vr-needle-line" + invClass,
        })
      );
      svg.appendChild(
        svgEl("polygon", {
          points: nx + ",22 " + (nx - 5) + ",14 " + (nx + 5) + ",14",
          class: "vr-needle-head" + invClass,
        })
      );
    }
  }

  function scrubFromTimelineEvent(ev) {
    const svg = dom["valid-range-svg"];
    const rect = svg.getBoundingClientRect();
    const padX = 18;
    const usableW = Math.max(rect.width - padX * 2, 10);
    const t = Math.max(0, Math.min(1, (ev.clientX - rect.left - padX) / usableW));
    const bounds = getDomainBounds();
    const m = state.currentModel;
    const step = m && Number.isFinite(m.step) && m.step > 0 ? m.step : (bounds[1] - bounds[0]) / 100;
    let val = bounds[0] + t * (bounds[1] - bounds[0]);
    if (step > 0) {
      val = Math.round(val / step) * step;
    }
    val = Math.max(bounds[0], Math.min(bounds[1], val));
    const exactStr = formatCleanNumber(val, stepDecimals(step));
    applyParameter(exactStr, val, { immediate: false, frameCamera: false });
  }

  function pickNextValidSample() {
    const vr = state.validRange;
    const m = state.currentModel;
    const candidates = [];

    if (vr && Array.isArray(vr.samples)) {
      for (let i = 0; i < vr.samples.length; i += 1) {
        if (vr.samples[i].valid) {
          candidates.push({
            exact: String(vr.samples[i].exact != null ? vr.samples[i].exact : vr.samples[i].value),
            value: Number(vr.samples[i].value),
          });
        }
      }
    }
    if (candidates.length === 0 && vr && Array.isArray(vr.intervals)) {
      const dec = m ? stepDecimals(m.step) : 2;
      for (let i = 0; i < vr.intervals.length; i += 1) {
        const mid = 0.5 * (vr.intervals[i].lo + vr.intervals[i].hi);
        candidates.push({ exact: formatCleanNumber(mid, dec), value: mid });
      }
    }
    if (candidates.length === 0 && m) {
      const ex = m.param_default_exact != null ? String(m.param_default_exact) : String(m.param_default);
      candidates.push({ exact: ex, value: Number(m.param_default) });
    }
    if (candidates.length === 0) {
      return { exact: "0", value: 0 };
    }
    const chosen = candidates[state.sampleCursor % candidates.length];
    state.sampleCursor = (state.sampleCursor + 1) % candidates.length;
    return chosen;
  }

  function updateParameterUi(exactStr, numericVal) {
    const m = state.currentModel;
    const name = m ? m.param_name || "p" : "p";
    const unit = m && m.param_unit ? " " + m.param_unit : "";
    dom["param-current-exact"].textContent = name + " = " + exactStr + unit;
    if (document.activeElement !== dom["exact-p-input"]) {
      dom["exact-p-input"].value = exactStr;
    }
    if (Number.isFinite(numericVal)) {
      dom["param-slider"].value = String(numericVal);
    }
    highlightActivePreset(exactStr);
    renderValidRangeSvg();
  }

  function applyParameter(exactStr, numericVal, opts) {
    const immediate = Boolean(opts && opts.immediate);
    const frameCamera = Boolean(opts && opts.frameCamera);
    state.currentPExact = String(exactStr);
    state.currentPFloat = Number.isFinite(numericVal)
      ? numericVal
      : parseNumericPreview(exactStr);
    updateParameterUi(state.currentPExact, state.currentPFloat);

    if (state.scrubTimer) {
      clearTimeout(state.scrubTimer);
      state.scrubTimer = null;
    }

    if (immediate) {
      fetchAndRenderMesh(frameCamera);
    } else {
      state.scrubTimer = setTimeout(function () {
        state.scrubTimer = null;
        fetchAndRenderMesh(frameCamera);
      }, 45);
    }
  }

  async function fetchAndRenderMesh(frameCamera) {
    const m = state.currentModel;
    if (!m) return;

    if (state.meshAbort) {
      state.meshAbort.abort();
    }
    const controller = new AbortController();
    state.meshAbort = controller;
    setLoading(true);

    const qs = new URLSearchParams({
      model: m.id,
      p: state.currentPExact,
      segs: String(state.segs),
    });

    try {
      const resp = await fetch("/api/mesh?" + qs.toString(), {
        signal: controller.signal,
        headers: { Accept: "application/json" },
      });
      const data = await resp.json();
      if (controller.signal.aborted) return;

      if (data && data.valid) {
        state.currentValid = true;
        if (data.p_exact != null && String(data.p_exact) !== "") {
          state.currentPExact = String(data.p_exact);
        }
        if (typeof data.p_float === "number" && Number.isFinite(data.p_float)) {
          state.currentPFloat = data.p_float;
        }
        dom["invalid-banner"].classList.add("hidden");
        dom["cad-canvas"].classList.remove("invalid-dim");
        dom["param-validity-pill"].textContent = "VALID";
        dom["param-validity-pill"].className = "validity-pill valid";
        dom["btn-export-step"].disabled = false;
        dom["btn-export-step"].title = "Download certified watertight AP214 STEP file";

        renderInvariants(data.invariants || {}, data.mesh || {});
        if (state.renderer && data.mesh) {
          state.renderer.setMesh(data.mesh, frameCamera);
        }
        dom["hud-latency"].textContent =
          (data.build_ms != null ? formatCleanNumber(data.build_ms, 1) : "-") + " ms";
        dom["hud-tris"].textContent =
          String(data.mesh ? data.mesh.n_tris : 0) + " tris";
        updateParameterUi(state.currentPExact, state.currentPFloat);
      } else {
        state.currentValid = false;
        const errMsg =
          (data && data.error) || "Parameter violates exact algebraic validity constraints.";
        const badP =
          (data && data.p_exact) || state.currentPExact || "?";

        dom["invalid-p-text"].textContent =
          (m.param_name || "p") + " = " + badP;
        dom["invalid-reason-text"].textContent = errMsg;
        dom["invalid-banner"].classList.remove("hidden");
        dom["cad-canvas"].classList.add("invalid-dim");
        dom["param-validity-pill"].textContent = "INVALID";
        dom["param-validity-pill"].className = "validity-pill invalid";
        dom["btn-export-step"].disabled = true;
        dom["btn-export-step"].title = "STEP export disabled: parameter rejected fail-closed";
        clearInvariantsForInvalid();
        renderValidRangeSvg();
      }
    } catch (err) {
      if (err && err.name === "AbortError") return;
      showToast("Failed to reach localhost CAD kernel.", true);
    } finally {
      if (state.meshAbort === controller) {
        setLoading(false);
      }
    }
  }

  async function selectModel(modelId) {
    const model = state.modelMap.get(modelId);
    if (!model) return;

    state.currentModel = model;
    state.validRange = null;
    state.sampleCursor = 0;
    highlightActiveModel(model.id);

    dom["model-title"].textContent = model.name || model.id;
    const cat = model.category || "v0.1";
    dom["model-category"].textContent = cat;
    dom["model-category"].className = "tag-pill" + (cat === "v0.2" ? " tag-v02" : "");
    dom["model-desc"].textContent = model.description || "";
    dom["model-lean-ref"].textContent = model.lean_ref || "-";
    dom["model-lean-ref"].title = model.lean_ref || "";
    renderPresets(model);
    updateFieldCard(model.field_badge || "Q", 1, "", null, null, "", null, null);

    const pLabel = model.param_label || model.param_name || "Parameter p";
    const unitSuffix = model.param_unit ? " (" + model.param_unit + ")" : "";
    dom["param-label"].textContent = pLabel + unitSuffix;

    const lo = Number(model.dom_lo);
    const hi = Number(model.dom_hi);
    const step = Number(model.step) > 0 ? Number(model.step) : 0.1;
    dom["param-slider"].min = String(lo);
    dom["param-slider"].max = String(hi);
    dom["param-slider"].step = String(step);
    dom["slider-min-label"].textContent = formatCleanNumber(lo, 2);
    dom["slider-max-label"].textContent = formatCleanNumber(hi, 2);

    const defaultExact =
      model.param_default_exact != null
        ? String(model.param_default_exact)
        : String(model.param_default);
    const defaultVal = Number(model.param_default);

    state.currentPExact = defaultExact;
    state.currentPFloat = defaultVal;
    updateParameterUi(defaultExact, defaultVal);

    try {
      const vrResp = await fetch(
        "/api/valid_range?model=" + encodeURIComponent(model.id),
        { headers: { Accept: "application/json" } }
      );
      if (vrResp.ok) {
        const vrData = await vrResp.json();
        if (state.currentModel && state.currentModel.id === model.id) {
          state.validRange = vrData;
          renderBifurcations(vrData);
          renderValidRangeSvg();
        }
      }
    } catch (_err) {
      // Non-fatal: still build default mesh
    }

    if (state.currentModel && state.currentModel.id === model.id) {
      applyParameter(defaultExact, defaultVal, { immediate: true, frameCamera: true });
    }
  }

  async function handleExportStep() {
    if (state.mode === "2d") {
      await handleExportStep2d();
      return;
    }
    const m = state.currentModel;
    if (!m) return;
    const qs = new URLSearchParams({
      model: m.id,
      p: state.currentPExact,
    });

    try {
      const resp = await fetch("/api/export.step?" + qs.toString());
      if (!resp.ok) {
        let msg = "STEP export rejected (HTTP " + resp.status + ")";
        try {
          const errJson = await resp.json();
          if (errJson && errJson.error) msg = errJson.error;
        } catch (_ignored) {
          // Use fallback message
        }
        showToast(msg, true);
        return;
      }

      const blob = await resp.blob();
      const cd = resp.headers.get("Content-Disposition") || "";
      const match = /filename="([^"]+)"/.exec(cd);
      const filename = match ? match[1] : m.id + ".step";
      const wt = resp.headers.get("X-Watertight-Verified") === "true";

      const url = URL.createObjectURL(blob);
      const link = document.createElement("a");
      link.href = url;
      link.download = filename;
      document.body.appendChild(link);
      link.click();
      document.body.removeChild(link);
      setTimeout(function () {
        URL.revokeObjectURL(url);
      }, 1500);

      showToast(
        "Exported " +
          filename +
          (wt ? " (AP214 Watertight Verified)" : " (STEP AP214)"),
        false
      );
    } catch (_err) {
      showToast("Failed to download STEP file from localhost server.", true);
    }
  }

  /* =========================================================================
   * 2D #validMap2D Interactive Heatmap + Live x86-64 Certified Scrubbing
   * ========================================================================= */

  function pointInPolygon2d(px, py, poly) {
    if (!Array.isArray(poly) || poly.length < 3) return false;
    let inside = false;
    for (let i = 0, j = poly.length - 1; i < poly.length; j = i++) {
      const xi = poly[i][0];
      const yi = poly[i][1];
      const xj = poly[j][0];
      const yj = poly[j][1];
      const intersect =
        yi > py !== yj > py &&
        px < ((xj - xi) * (py - yi)) / (yj - yi + 1e-18) + xi;
      if (intersect) inside = !inside;
    }
    return inside;
  }

  function findContainingCell2d(uVal, vVal) {
    const vm = state.validMap2d;
    if (!vm || !Array.isArray(vm.cells)) return null;
    for (let i = 0; i < vm.cells.length; i += 1) {
      const cell = vm.cells[i];
      if (pointInPolygon2d(uVal, vVal, cell.polygon)) {
        return cell;
      }
    }
    return null;
  }

  function getMap2dLayout() {
    const svg = dom["valid-map-2d-svg"];
    const rect = svg ? svg.getBoundingClientRect() : { width: 420, height: 340 };
    const width = Math.max(Math.round(rect.width), 300);
    const height = Math.max(Math.round(rect.height), 220);
    const padL = 44;
    const padR = 18;
    const padT = 26;
    const padB = 34;
    const plotW = Math.max(width - padL - padR, 40);
    const plotH = Math.max(height - padT - padB, 40);
    const vm = state.validMap2d;
    const m = state.currentModel2d;
    const domU = vm && Array.isArray(vm.dom_u) ? vm.dom_u : m ? m.dom_u : [0, 20];
    const domV = vm && Array.isArray(vm.dom_v) ? vm.dom_v : m ? m.dom_v : [0, 20];
    const u0 = Number(domU[0]);
    const u1 = Number(domU[1]);
    const v0 = Number(domV[0]);
    const v1 = Number(domV[1]);
    return { width, height, padL, padR, padT, padB, plotW, plotH, u0, u1, v0, v1 };
  }

  function map2dToSvg(uVal, vVal, lay) {
    const tu = (uVal - lay.u0) / (lay.u1 - lay.u0 || 1);
    const tv = (vVal - lay.v0) / (lay.v1 - lay.v0 || 1);
    return {
      x: lay.padL + Math.max(0, Math.min(1, tu)) * lay.plotW,
      y: lay.padT + (1 - Math.max(0, Math.min(1, tv))) * lay.plotH,
    };
  }

  function svgEventToMap2d(ev) {
    const svg = dom["valid-map-2d-svg"];
    const rect = svg.getBoundingClientRect();
    const lay = getMap2dLayout();
    const sx = ev.clientX - rect.left;
    const sy = ev.clientY - rect.top;
    const tu = Math.max(0, Math.min(1, (sx - lay.padL) / lay.plotW));
    const tv = Math.max(0, Math.min(1, 1 - (sy - lay.padT) / lay.plotH));
    return {
      u: lay.u0 + tu * (lay.u1 - lay.u0),
      v: lay.v0 + tv * (lay.v1 - lay.v0),
    };
  }

  function renderValidMap2dSvg() {
    const svg = dom["valid-map-2d-svg"];
    const vm = state.validMap2d;
    if (!svg || !vm) return;
    svg.textContent = "";

    const lay = getMap2dLayout();
    svg.setAttribute("viewBox", "0 0 " + lay.width + " " + lay.height);

    // 1. Certified cylindrical 2D cells (green valid, red invalid)
    const cells = Array.isArray(vm.cells) ? vm.cells : [];
    for (let i = 0; i < cells.length; i += 1) {
      const cell = cells[i];
      if (!Array.isArray(cell.polygon) || cell.polygon.length < 3) continue;
      const ptsStr = cell.polygon
        .map(function (pt) {
          const p = map2dToSvg(Number(pt[0]), Number(pt[1]), lay);
          return p.x.toFixed(2) + "," + p.y.toFixed(2);
        })
        .join(" ");
      const polyEl = svgEl("polygon", {
        points: ptsStr,
        class:
          (cell.valid ? "vm2d-cell-valid" : "vm2d-cell-invalid") +
          (state.hoveredCellId === cell.id ? " vm2d-cell-hovered" : ""),
      });
      const tip = svgEl("title");
      tip.textContent =
        "Cell #" +
        cell.id +
        " (fiber " +
        cell.fiber_idx +
        "): " +
        (cell.valid ? "VALID" : "INVALID") +
        " | sample (" +
        cell.u_sample_exact +
        ", " +
        cell.v_sample_exact +
        ") | x86-64 rc=" +
        cell.x64_cell_bounds_rc;
      polyEl.appendChild(tip);
      svg.appendChild(polyEl);
    }

    // 2. Vertical critical u-fiber lines
    const critU = Array.isArray(vm.critical_u) ? vm.critical_u : [];
    let lastLblX = -100;
    for (let i = 0; i < critU.length; i += 1) {
      const cu = critU[i];
      const pTop = map2dToSvg(Number(cu.value), lay.v1, lay);
      const pBot = map2dToSvg(Number(cu.value), lay.v0, lay);
      svg.appendChild(
        svgEl("line", {
          x1: pTop.x.toFixed(2),
          y1: pTop.y.toFixed(2),
          x2: pBot.x.toFixed(2),
          y2: pBot.y.toFixed(2),
          class: "vm2d-fiber-line",
        })
      );
      if (pTop.x - lastLblX >= 34) {
        const lbl = svgEl("text", {
          x: pTop.x.toFixed(1),
          y: (lay.padT - 8).toFixed(1),
          class: "vm2d-fiber-label",
        });
        lbl.textContent = prettifyMathText(cu.exact || formatCleanNumber(cu.value, 2));
        svg.appendChild(lbl);
        lastLblX = pTop.x;
      }
    }

    // 3. Exact algebraic bifurcation curves
    const curves = Array.isArray(vm.curves) ? vm.curves : [];
    for (let i = 0; i < curves.length; i += 1) {
      const polylines = Array.isArray(curves[i].polylines) ? curves[i].polylines : [];
      for (let j = 0; j < polylines.length; j += 1) {
        const pl = polylines[j];
        if (!Array.isArray(pl) || pl.length < 2) continue;
        const ptsStr = pl
          .map(function (pt) {
            const p = map2dToSvg(Number(pt[0]), Number(pt[1]), lay);
            return p.x.toFixed(2) + "," + p.y.toFixed(2);
          })
          .join(" ");
        svg.appendChild(svgEl("polyline", { points: ptsStr, class: "vm2d-curve" }));
      }
    }

    // 4. Certified rational sample dots (clickable)
    for (let i = 0; i < cells.length; i += 1) {
      const cell = cells[i];
      const sp = map2dToSvg(Number(cell.u_sample), Number(cell.v_sample), lay);
      const dot = svgEl("circle", {
        cx: sp.x.toFixed(2),
        cy: sp.y.toFixed(2),
        r: cell.valid ? "4.2" : "2.6",
        class: "vm2d-sample-dot " + (cell.valid ? "vm2d-sample-valid" : "vm2d-sample-invalid"),
      });
      const tip = svgEl("title");
      tip.textContent =
        "Jump to certified sample (" +
        cell.u_sample_exact +
        ", " +
        cell.v_sample_exact +
        ") — " +
        (cell.valid ? "VALID" : "INVALID");
      dot.appendChild(tip);
      dot.addEventListener("click", function (ev) {
        ev.stopPropagation();
        applyParameter2d(cell.u_sample_exact, cell.v_sample_exact, cell.u_sample, cell.v_sample, {
          immediate: true,
          frameCamera: false,
        });
      });
      svg.appendChild(dot);
    }

    // 5. Plot border & axis labels
    svg.appendChild(
      svgEl("rect", {
        x: lay.padL,
        y: lay.padT,
        width: lay.plotW,
        height: lay.plotH,
        fill: "none",
        class: "vm2d-axis-line",
      })
    );

    const uMinLbl = svgEl("text", { x: lay.padL, y: lay.height - 12, class: "vm2d-axis-label" });
    uMinLbl.textContent = formatCleanNumber(lay.u0, 1);
    svg.appendChild(uMinLbl);

    const uMaxLbl = svgEl("text", {
      x: lay.padL + lay.plotW,
      y: lay.height - 12,
      "text-anchor": "end",
      class: "vm2d-axis-label",
    });
    uMaxLbl.textContent = formatCleanNumber(lay.u1, 1);
    svg.appendChild(uMaxLbl);

    const uAxisTitle = svgEl("text", {
      x: lay.padL + lay.plotW * 0.5,
      y: lay.height - 10,
      "text-anchor": "middle",
      class: "vm2d-axis-label",
    });
    uAxisTitle.textContent =
      (vm.model && vm.model.u_label ? vm.model.u_label : "u") + " \u2192";
    svg.appendChild(uAxisTitle);

    const vMinLbl = svgEl("text", {
      x: lay.padL - 6,
      y: lay.padT + lay.plotH,
      "text-anchor": "end",
      class: "vm2d-axis-label",
    });
    vMinLbl.textContent = formatCleanNumber(lay.v0, 1);
    svg.appendChild(vMinLbl);

    const vMaxLbl = svgEl("text", {
      x: lay.padL - 6,
      y: lay.padT + 9,
      "text-anchor": "end",
      class: "vm2d-axis-label",
    });
    vMaxLbl.textContent = formatCleanNumber(lay.v1, 1);
    svg.appendChild(vMaxLbl);

    // 6. Active (u, v) reticle
    if (Number.isFinite(state.currentUFloat) && Number.isFinite(state.currentVFloat)) {
      const rp = map2dToSvg(state.currentUFloat, state.currentVFloat, lay);
      svg.appendChild(
        svgEl("line", {
          x1: lay.padL,
          y1: rp.y.toFixed(2),
          x2: lay.padL + lay.plotW,
          y2: rp.y.toFixed(2),
          class: "vm2d-reticle-cross",
        })
      );
      svg.appendChild(
        svgEl("line", {
          x1: rp.x.toFixed(2),
          y1: lay.padT,
          x2: rp.x.toFixed(2),
          y2: lay.padT + lay.plotH,
          class: "vm2d-reticle-cross",
        })
      );
      svg.appendChild(
        svgEl("circle", {
          cx: rp.x.toFixed(2),
          cy: rp.y.toFixed(2),
          r: "6",
          class: "vm2d-reticle-ring" + (state.currentValid ? "" : " reticle-invalid"),
        })
      );
    }
  }

  function renderModel2dTabs() {
    const wrap = dom["vm2d-model-tabs"];
    if (!wrap) return;
    wrap.textContent = "";
    for (let i = 0; i < state.models2d.length; i += 1) {
      const m = state.models2d[i];
      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = "vm2d-tab-btn";
      btn.dataset.modelId = m.id;
      btn.setAttribute("role", "tab");
      btn.textContent = m.id;
      btn.title = m.name;
      btn.addEventListener("click", function () {
        selectModel2d(m.id);
      });
      wrap.appendChild(btn);
    }
  }

  function highlightActiveModel2d(modelId) {
    const wrap = dom["vm2d-model-tabs"];
    if (!wrap) return;
    const btns = wrap.querySelectorAll(".vm2d-tab-btn");
    for (let i = 0; i < btns.length; i += 1) {
      const active = btns[i].dataset.modelId === modelId;
      btns[i].classList.toggle("active", active);
      btns[i].setAttribute("aria-selected", active ? "true" : "false");
    }
  }

  function renderPresets2d(model) {
    const container = dom["preset-list"];
    container.textContent = "";
    const presets = Array.isArray(model.presets) ? model.presets : [];
    for (let i = 0; i < presets.length; i += 1) {
      const pr = presets[i];
      const chip = document.createElement("button");
      chip.type = "button";
      chip.className = "preset-chip";
      chip.textContent = pr.label || "(" + pr.u + ", " + pr.v + ")";
      chip.addEventListener("click", function () {
        applyParameter2d(
          String(pr.u),
          String(pr.v),
          parseNumericPreview(pr.u),
          parseNumericPreview(pr.v),
          { immediate: true, frameCamera: false }
        );
      });
      container.appendChild(chip);
    }
  }

  function updateParameter2dUi() {
    dom["vm2d-current-exact"].textContent =
      "(u, v) = (" + state.currentUExact + ", " + state.currentVExact + ")";
    if (document.activeElement !== dom["vm2d-u-input"]) {
      dom["vm2d-u-input"].value = state.currentUExact;
    }
    if (document.activeElement !== dom["vm2d-v-input"]) {
      dom["vm2d-v-input"].value = state.currentVExact;
    }
    const cell = findContainingCell2d(state.currentUFloat, state.currentVFloat);
    dom["vm2d-active-cell-pill"].textContent = cell
      ? "cell #" + cell.id + " (F" + cell.fiber_idx + ")"
      : "boundary";
    renderValidMap2dSvg();
  }

  function applyParameter2d(uExact, vExact, uFloat, vFloat, opts) {
    const immediate = Boolean(opts && opts.immediate);
    const frameCamera = Boolean(opts && opts.frameCamera);
    state.currentUExact = String(uExact);
    state.currentVExact = String(vExact);
    state.currentUFloat = Number.isFinite(uFloat) ? uFloat : parseNumericPreview(uExact);
    state.currentVFloat = Number.isFinite(vFloat) ? vFloat : parseNumericPreview(vExact);
    updateParameter2dUi();

    if (state.scrubTimer) {
      clearTimeout(state.scrubTimer);
      state.scrubTimer = null;
    }
    if (immediate) {
      fetchAndRenderMesh2d(frameCamera);
    } else {
      state.scrubTimer = setTimeout(function () {
        state.scrubTimer = null;
        fetchAndRenderMesh2d(frameCamera);
      }, 45);
    }
  }

  async function fetchAndRenderMesh2d(frameCamera) {
    const m = state.currentModel2d;
    if (!m) return;
    if (state.meshAbort) {
      state.meshAbort.abort();
    }
    const controller = new AbortController();
    state.meshAbort = controller;
    setLoading(true);

    const qs = new URLSearchParams({
      model: m.id,
      u: state.currentUExact,
      v: state.currentVExact,
      segs: String(state.segs),
    });
    try {
      const resp = await fetch("/api/mesh?" + qs.toString(), {
        signal: controller.signal,
        headers: { Accept: "application/json" },
      });
      const data = await resp.json();
      if (controller.signal.aborted) return;

      if (data && data.valid) {
        state.currentValid = true;
        if (data.u_exact) state.currentUExact = String(data.u_exact);
        if (data.v_exact) state.currentVExact = String(data.v_exact);
        if (typeof data.u_float === "number") state.currentUFloat = data.u_float;
        if (typeof data.v_float === "number") state.currentVFloat = data.v_float;
        dom["invalid-banner"].classList.add("hidden");
        dom["cad-canvas"].classList.remove("invalid-dim");
        dom["vm2d-validity-pill"].textContent = "VALID";
        dom["vm2d-validity-pill"].className = "validity-pill valid";
        dom["btn-export-step"].disabled = false;
        dom["btn-export-step"].title = "Download certified watertight AP214 STEP file for (u, v)";

        renderInvariants(data.invariants || {}, data.mesh || {});
        if (state.renderer && data.mesh) {
          state.renderer.setMesh(data.mesh, frameCamera);
        }
        dom["hud-latency"].textContent =
          (data.build_ms != null ? formatCleanNumber(data.build_ms, 1) : "-") + " ms";
        dom["hud-tris"].textContent =
          String(data.mesh ? data.mesh.n_tris : 0) + " tris";
        updateParameter2dUi();
      } else {
        state.currentValid = false;
        const errMsg =
          (data && data.error) || "Parameters (u, v) violate exact 2D algebraic barriers.";
        dom["invalid-p-text"].textContent =
          "(u, v) = (" + state.currentUExact + ", " + state.currentVExact + ")";
        dom["invalid-reason-text"].textContent = errMsg;
        dom["invalid-banner"].classList.remove("hidden");
        dom["cad-canvas"].classList.add("invalid-dim");
        dom["vm2d-validity-pill"].textContent = "INVALID";
        dom["vm2d-validity-pill"].className = "validity-pill invalid";
        dom["btn-export-step"].disabled = true;
        dom["btn-export-step"].title = "STEP export disabled: (u, v) rejected fail-closed";
        clearInvariantsForInvalid();
        updateParameter2dUi();
      }
    } catch (err) {
      if (err && err.name === "AbortError") return;
      showToast("Failed to evaluate 2D CAD model.", true);
    } finally {
      if (state.meshAbort === controller) {
        setLoading(false);
      }
    }
  }

  async function handleExportStep2d() {
    const m = state.currentModel2d;
    if (!m) return;
    const qs = new URLSearchParams({
      model: m.id,
      u: state.currentUExact,
      v: state.currentVExact,
    });
    try {
      const resp = await fetch("/api/export.step?" + qs.toString());
      if (!resp.ok) {
        let msg = "STEP export rejected (HTTP " + resp.status + ")";
        try {
          const errJson = await resp.json();
          if (errJson && errJson.error) msg = errJson.error;
        } catch (_ignored) {
          // fallback
        }
        showToast(msg, true);
        return;
      }
      const blob = await resp.blob();
      const cd = resp.headers.get("Content-Disposition") || "";
      const match = /filename="([^"]+)"/.exec(cd);
      const filename = match ? match[1] : m.id + ".step";
      const wt = resp.headers.get("X-Watertight-Verified") === "true";

      const url = URL.createObjectURL(blob);
      const link = document.createElement("a");
      link.href = url;
      link.download = filename;
      document.body.appendChild(link);
      link.click();
      document.body.removeChild(link);
      setTimeout(function () {
        URL.revokeObjectURL(url);
      }, 1500);
      showToast(
        "Exported " + filename + (wt ? " (AP214 Watertight Verified)" : " (STEP AP214)"),
        false
      );
    } catch (_err) {
      showToast("Failed to download 2D STEP file.", true);
    }
  }

  function renderCriticalUList(vm) {
    const listEl = dom["bifurcation-list"];
    listEl.textContent = "";
    dom["vr-formatted"].textContent = prettifyMathText(
      (vm.model && vm.model.formula_text) || "-"
    );
    dom["vr-flint-tag"].textContent = "x86-64 #validMap2D";
    dom["vr-flint-tag"].className = "tag-pill tag-flint";

    const critU = Array.isArray(vm.critical_u) ? vm.critical_u : [];
    if (critU.length === 0) {
      const empty = document.createElement("div");
      empty.className = "field-meta";
      empty.textContent = "No interior critical u-fibers.";
      listEl.appendChild(empty);
      return;
    }
    for (let i = 0; i < critU.length; i += 1) {
      const cu = critU[i];
      const row = document.createElement("div");
      row.className = "bif-item";
      const top = document.createElement("div");
      top.className = "bif-top";
      const valSpan = document.createElement("span");
      valSpan.className = "bif-val";
      valSpan.textContent = "u = " + prettifyMathText(cu.exact || formatCleanNumber(cu.value, 4));
      const kindSpan = document.createElement("span");
      kindSpan.className = "bif-kind";
      kindSpan.textContent = cu.is_rational ? "Q" : cu.is_quad ? "Q(\u221ad)" : "alg";
      top.appendChild(valSpan);
      top.appendChild(kindSpan);
      const reasonSpan = document.createElement("span");
      reasonSpan.className = "bif-reason";
      reasonSpan.textContent = cu.reason || "Critical u-fiber";
      const col = document.createElement("div");
      col.className = "bif-main-btn";
      col.appendChild(top);
      col.appendChild(reasonSpan);
      row.appendChild(col);
      listEl.appendChild(row);
    }
  }

  async function selectModel2d(modelId) {
    const m = state.model2dMap.get(modelId);
    if (!m) return;
    state.currentModel2d = m;
    state.validMap2d = null;
    state.sample2dCursor = 0;
    highlightActiveModel2d(m.id);

    dom["model-title"].textContent = m.name || m.id;
    dom["model-category"].textContent = "validMap2D";
    dom["model-category"].className = "tag-pill tag-flint";
    dom["model-desc"].textContent = m.description || "";
    dom["model-lean-ref"].textContent = m.lean_ref || "-";
    dom["model-lean-ref"].title = m.lean_ref || "";
    renderPresets2d(m);
    updateFieldCard(m.field_badge || "Q", 1, "", null, null, "", null, null);

    dom["vm2d-param-label"].textContent =
      (m.u_name || "u") + ", " + (m.v_name || "v") + " (" + (m.u_unit || "mm") + ")";

    try {
      const resp = await fetch("/api/valid-map-2d?model=" + encodeURIComponent(m.id), {
        headers: { Accept: "application/json" },
      });
      if (resp.ok) {
        const vm = await resp.json();
        if (state.currentModel2d && state.currentModel2d.id === m.id) {
          state.validMap2d = vm;
          const xc = vm.x64_cert || {};
          dom["vm2d-x64-badge"].textContent = xc.verified
            ? "x86-64 CERT PASS"
            : "CERT PENDING";
          dom["vm2d-x64-badge"].className =
            "cert-pill " + (xc.verified ? "cert-pass" : "cert-fail");
          dom["vm2d-counts-chip"].textContent =
            vm.n_fibers +
            " fibers / " +
            vm.n_cells +
            " cells (" +
            vm.n_valid_cells +
            " valid)";
          const tPass = xc.tamper_tests ? xc.tamper_tests.passed : 0;
          const tTot = xc.tamper_tests ? xc.tamper_tests.total : 0;
          dom["vm2d-cert-detail"].textContent =
            "NativeValidMap2DCert (" +
            (xc.text_bytes || 568) +
            " B x86-64) · cover_all=1 · " +
            (xc.cert_us || 0) +
            " us · tamper " +
            tPass +
            "/" +
            tTot +
            " rejected";
          renderCriticalUList(vm);
          renderValidMap2dSvg();
        }
      }
    } catch (_err) {
      showToast("Failed to load /api/valid-map-2d for " + m.id, true);
    }

    if (state.currentModel2d && state.currentModel2d.id === m.id) {
      applyParameter2d(m.default_u_exact, m.default_v_exact, m.default_u, m.default_v, {
        immediate: true,
        frameCamera: true,
      });
    }
  }

  function pickNextValidCell2d() {
    const vm = state.validMap2d;
    const validCells =
      vm && Array.isArray(vm.cells)
        ? vm.cells.filter(function (c) {
            return Boolean(c.valid);
          })
        : [];
    if (validCells.length === 0) {
      const m = state.currentModel2d;
      return m
        ? { uExact: m.default_u_exact, vExact: m.default_v_exact, u: m.default_u, v: m.default_v }
        : { uExact: "5", vExact: "2", u: 5, v: 2 };
    }
    const chosen = validCells[state.sample2dCursor % validCells.length];
    state.sample2dCursor = (state.sample2dCursor + 1) % validCells.length;
    return {
      uExact: chosen.u_sample_exact,
      vExact: chosen.v_sample_exact,
      u: Number(chosen.u_sample),
      v: Number(chosen.v_sample),
    };
  }

  async function setStudioMode(mode) {
    state.mode = mode === "2d" ? "2d" : "1d";
    if (typeof state._onReturnTo1d2d === "function") {
      state._onReturnTo1d2d(state.mode);
    }
    const is2d = state.mode === "2d";
    dom["btn-mode-1d"].classList.toggle("active", !is2d);
    dom["btn-mode-1d"].setAttribute("aria-pressed", !is2d ? "true" : "false");
    dom["btn-mode-2d"].classList.toggle("active", is2d);
    dom["btn-mode-2d"].setAttribute("aria-pressed", is2d ? "true" : "false");

    dom["vm2d-pane"].classList.toggle("hidden", !is2d);
    dom["scrubber-dock-1d"].classList.toggle("hidden", is2d);
    dom["scrubber-dock-2d"].classList.toggle("hidden", !is2d);

    if (state.renderer) {
      setTimeout(function () {
        state.renderer.resize();
      }, 20);
    }

    if (is2d) {
      if (!state.currentModel2d && state.models2d.length > 0) {
        await selectModel2d(state.models2d[0].id);
      } else if (state.currentModel2d) {
        await selectModel2d(state.currentModel2d.id);
      }
    } else if (state.currentModel) {
      await selectModel(state.currentModel.id);
    }
  }

  function bindToolbarEvents() {
    function bindToggle(btnId, key) {
      const btn = dom[btnId];
      btn.addEventListener("click", function () {
        state.viewOpts[key] = !state.viewOpts[key];
        btn.classList.toggle("active", state.viewOpts[key]);
        btn.setAttribute("aria-pressed", state.viewOpts[key] ? "true" : "false");
        if (state.renderer) {
          state.renderer.setOptions(state.viewOpts);
        }
      });
    }

    bindToggle("btn-solid", "solid");
    bindToggle("btn-wireframe", "wireframe");
    bindToggle("btn-face-colors", "faceColors");
    bindToggle("btn-grid", "grid");

    dom["btn-view-iso"].addEventListener("click", function () {
      if (state.renderer) state.renderer.setView("iso");
    });
    dom["btn-view-front"].addEventListener("click", function () {
      if (state.renderer) state.renderer.setView("front");
    });
    dom["btn-view-top"].addEventListener("click", function () {
      if (state.renderer) state.renderer.setView("top");
    });
    dom["btn-view-reset"].addEventListener("click", function () {
      if (state.renderer) state.renderer.resetCamera();
    });

    dom["segs-select"].addEventListener("change", function () {
      const val = parseInt(dom["segs-select"].value, 10);
      if (Number.isFinite(val)) {
        state.segs = val;
        if (state.mode === "2d") {
          fetchAndRenderMesh2d(false);
        } else {
          fetchAndRenderMesh(false);
        }
      }
    });

    dom["btn-mode-1d"].addEventListener("click", function () {
      setStudioMode("1d");
    });
    dom["btn-mode-2d"].addEventListener("click", function () {
      setStudioMode("2d");
    });

    dom["model-select"].addEventListener("change", function () {
      if (state.mode !== "1d") {
        setStudioMode("1d").then(function () {
          selectModel(dom["model-select"].value);
        });
      } else {
        selectModel(dom["model-select"].value);
      }
    });

    dom["btn-export-step"].addEventListener("click", handleExportStep);

    dom["param-slider"].addEventListener("input", function () {
      const m = state.currentModel;
      const val = Number(dom["param-slider"].value);
      const dec = m ? stepDecimals(m.step) : 2;
      const exactStr = formatCleanNumber(val, dec);
      applyParameter(exactStr, val, { immediate: false, frameCamera: false });
    });

    dom["exact-p-form"].addEventListener("submit", function (ev) {
      ev.preventDefault();
      const raw = dom["exact-p-input"].value.trim();
      if (!raw) return;
      const numVal = parseNumericPreview(raw);
      applyParameter(raw, numVal, { immediate: true, frameCamera: false });
    });

    dom["vm2d-uv-form"].addEventListener("submit", function (ev) {
      ev.preventDefault();
      const rawU = dom["vm2d-u-input"].value.trim();
      const rawV = dom["vm2d-v-input"].value.trim();
      if (!rawU || !rawV) return;
      applyParameter2d(rawU, rawV, parseNumericPreview(rawU), parseNumericPreview(rawV), {
        immediate: true,
        frameCamera: false,
      });
    });

    function jumpToValid() {
      if (state.mode === "2d") {
        const s2 = pickNextValidCell2d();
        applyParameter2d(s2.uExact, s2.vExact, s2.u, s2.v, {
          immediate: true,
          frameCamera: false,
        });
        return;
      }
      const sample = pickNextValidSample();
      applyParameter(sample.exact, sample.value, { immediate: true, frameCamera: false });
    }

    dom["btn-jump-valid"].addEventListener("click", jumpToValid);
    dom["btn-banner-jump"].addEventListener("click", jumpToValid);
    dom["btn-vm2d-jump-valid"].addEventListener("click", jumpToValid);

    const mapSvg = dom["valid-map-2d-svg"];
    function updateHoverHud(ev) {
      const pt = svgEventToMap2d(ev);
      const cell = findContainingCell2d(pt.u, pt.v);
      state.hoveredCellId = cell ? cell.id : null;
      const uTxt = formatCleanNumber(pt.u, 2);
      const vTxt = formatCleanNumber(pt.v, 2);
      dom["vm2d-hover-hud"].textContent = cell
        ? "(u, v) = (" +
          uTxt +
          ", " +
          vTxt +
          ") \u00b7 Cell #" +
          cell.id +
          " [" +
          (cell.valid ? "VALID" : "INVALID") +
          "]"
        : "(u, v) = (" + uTxt + ", " + vTxt + ")";
      return pt;
    }

    mapSvg.addEventListener("pointerdown", function (ev) {
      if (ev.target && ev.target.classList.contains("vm2d-sample-dot")) return;
      state.draggingMap2d = true;
      mapSvg.setPointerCapture(ev.pointerId);
      const pt = updateHoverHud(ev);
      applyParameter2d(formatCleanNumber(pt.u, 2), formatCleanNumber(pt.v, 2), pt.u, pt.v, {
        immediate: false,
        frameCamera: false,
      });
    });
    mapSvg.addEventListener("pointermove", function (ev) {
      const pt = updateHoverHud(ev);
      if (!state.draggingMap2d) return;
      applyParameter2d(formatCleanNumber(pt.u, 2), formatCleanNumber(pt.v, 2), pt.u, pt.v, {
        immediate: false,
        frameCamera: false,
      });
    });
    mapSvg.addEventListener("pointerup", function () {
      state.draggingMap2d = false;
    });
    mapSvg.addEventListener("pointercancel", function () {
      state.draggingMap2d = false;
    });

    const svg = dom["valid-range-svg"];
    svg.addEventListener("pointerdown", function (ev) {
      if (ev.target && (ev.target.classList.contains("vr-bif-hit") || ev.target.classList.contains("vr-bif-label"))) {
        return;
      }
      state.draggingTimeline = true;
      svg.setPointerCapture(ev.pointerId);
      scrubFromTimelineEvent(ev);
    });
    svg.addEventListener("pointermove", function (ev) {
      if (!state.draggingTimeline) return;
      scrubFromTimelineEvent(ev);
    });
    svg.addEventListener("pointerup", function () {
      state.draggingTimeline = false;
    });
    svg.addEventListener("pointercancel", function () {
      state.draggingTimeline = false;
    });
  }

  async function initStudio() {
    collectDom();

    state.renderer = global.LeanQbeRenderer.create(dom["cad-canvas"]);
    dom["hud-renderer"].textContent = state.renderer.getMode();

    const handleResize = function () {
      if (state.renderer) state.renderer.resize();
      renderValidRangeSvg();
      if (state.mode === "2d") renderValidMap2dSvg();
    };
    if (typeof global.ResizeObserver === "function") {
      const ro = new global.ResizeObserver(handleResize);
      ro.observe(dom["viewport-container"]);
    }
    global.addEventListener("resize", handleResize);

    bindToolbarEvents();

    try {
      const resp = await fetch("/api/models", {
        headers: { Accept: "application/json" },
      });
      if (!resp.ok) {
        throw new Error("HTTP " + resp.status);
      }
      const data = await resp.json();
      updateBackendBadges(data.backend || {});
      state.models = Array.isArray(data.models) ? data.models : [];
      state.modelMap.clear();
      for (let i = 0; i < state.models.length; i += 1) {
        state.modelMap.set(state.models[i].id, state.models[i]);
      }
      renderModelControls();

      if (state.models.length > 0) {
        await selectModel(state.models[0].id);
      } else {
        dom["model-title"].textContent = "No models available";
      }

      // Discover 2D #validMap2D models in background
      try {
        const resp2d = await fetch("/api/valid-map-2d", {
          headers: { Accept: "application/json" },
        });
        if (resp2d.ok) {
          const data2d = await resp2d.json();
          state.models2d = Array.isArray(data2d.models) ? data2d.models : [];
          state.model2dMap.clear();
          for (let i = 0; i < state.models2d.length; i += 1) {
            state.model2dMap.set(state.models2d[i].id, state.models2d[i]);
          }
          renderModel2dTabs();
        }
      } catch (_err2d) {
        // Non-fatal if 2D producer is absent
      }
    } catch (_err) {
      dom["model-title"].textContent = "Backend unavailable";
      dom["model-desc"].textContent =
        "Could not load models from localhost server. Verify server.py is running.";
      showToast("Could not connect to /api/models.", true);
    }
  }


  global.StudioV03Host = {
    getState: function () { return state; },
    getSegs: function () { return state.segs || 16; },
    showToast: function (msg, isErr) { showToast(msg, Boolean(isErr)); },
    setExternalMode: function (modeName) {
      state.mode = modeName;
      if (dom["vm2d-pane"]) dom["vm2d-pane"].classList.add("hidden");
      if (dom["scrubber-dock-1d"]) dom["scrubber-dock-1d"].classList.add("hidden");
      if (dom["scrubber-dock-2d"]) dom["scrubber-dock-2d"].classList.add("hidden");
      if (dom["btn-mode-1d"]) {
        dom["btn-mode-1d"].classList.remove("active");
        dom["btn-mode-1d"].setAttribute("aria-pressed", "false");
      }
      if (dom["btn-mode-2d"]) {
        dom["btn-mode-2d"].classList.remove("active");
        dom["btn-mode-2d"].setAttribute("aria-pressed", "false");
      }
      if (state.renderer) state.renderer.resize();
    },
    renderMeshPayload: function (meshData, invariants, title, desc, buildMs) {
      if (dom["invalid-banner"]) dom["invalid-banner"].classList.add("hidden");
      if (title && dom["model-title"]) dom["model-title"].textContent = String(title);
      if (desc && dom["model-desc"]) dom["model-desc"].textContent = String(desc);
      if (state.renderer && meshData) {
        state.renderer.setMesh(meshData, { preserveCamera: false });
      }
      if (invariants) {
        renderInvariants(invariants, meshData || {});
      }
      if (dom["hud-latency"] && typeof buildMs === "number") {
        dom["hud-latency"].textContent = buildMs.toFixed(1) + " ms";
      }
      if (dom["hud-tris"] && meshData) {
        dom["hud-tris"].textContent = String(meshData.n_tris || 0) + " tris";
      }
    },
    showInvalid: function (label, reason) {
      if (dom["invalid-p-text"]) dom["invalid-p-text"].textContent = String(label || "");
      if (dom["invalid-reason-text"]) dom["invalid-reason-text"].textContent = String(reason || "Invalid");
      if (dom["invalid-banner"]) dom["invalid-banner"].classList.remove("hidden");
    },
    setModeReturnHook: function (fn) {
      state._onReturnTo1d2d = fn;
    },
  };

  global.LeanQbeStudioUtil = {
    escapeHtml,
    prettifyMathText,
    parseNumericPreview,
  };

  document.addEventListener("DOMContentLoaded", initStudio);
})(window);
