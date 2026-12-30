/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Track A+ Strict Verified-Only STEP Round-Trip & Multi-Solid Assembly Host
 * (`vkernel_strict_step_roundtrip_host.hpp`):
 * Drives live verified `NativeBRepStepImport` + `NativeBRepStepExportV3` +
 * `NativeBRepStepVerify --strict` (ZERO OpenCASCADE, ZERO unverified C11 parsers):
 *   1. Exact `S6` (`1e-6` mm) STEP round-trip for large (>16 mm) real-world CAD parts
 *      directly through `BrepStepV3Desc` + `leanqbe_brep_stepv3_export` without `BrepVkabSurf`
 *      `16384` coordinate quantization loss!
 *   2. Exact OCCT seam-edge (`v0 == v1` periodic circles + same `EDGE_CURVE` used .T./.F.
 *      in the same `EDGE_LOOP`), multi-loop `FACE_BOUND` `.F.` normalization, `EDGE_CURVE` `.F.`
 *      normalization, and entity-ID-keyed edge deduplication.
 *   3. Full `B_SPLINE_SURFACE_WITH_KNOTS` / `RATIONAL_B_SPLINE_SURFACE` & arbitrary-degree
 *      `B_SPLINE_CURVE_WITH_KNOTS` / `RATIONAL_B_SPLINE_CURVE` extraction (backed by verified
 *      `leanqbe_brep_stepimp_{index_entities,parse_point3,parse_fixed_s6,parse_edge_curve}`)
 *      and canonical ISO 10303-21 AP214/AP242 emission gated fail-closed by
 *      `leanqbe_brep_step_verify_bytes --strict`.
 *   4. Multi-solid assembly export (`export_imported_step_assembly_v3_bytes/_file` and
 *      `export_analytic_assembly_step_bytes/_file`) supporting `MANIFOLD_SOLID_BREP` &
 *      `BREP_WITH_VOIDS` across N solids in a single `ADVANCED_BREP_SHAPE_REPRESENTATION`.
 */
#pragma once

#include "brep_step_export_v3_proto.h"
#include "brep_step_import_proto.h"

#include <algorithm>
#include <array>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <filesystem>
#include <limits>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace dune3d::vkstrict {

/* ============================================================================
 * 1. Verified-Index Entity Lookup & Safe Bounds-Checked Cursor
 * ============================================================================ */

inline const BrepStepImpEnt *stepimp_find_ent(const StrictImportedStepScene &sc, uint32_t entity_id) {
    if (entity_id == 0u || sc.ents.empty()) return nullptr;
    size_t lo = 0, hi = sc.ents.size();
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2u;
        uint32_t id = sc.ents[mid].entity_id;
        if (id == entity_id) {
            const auto &e = sc.ents[mid];
            if ((size_t)e.payload_off + (size_t)e.payload_len > sc.raw_bytes.size()) return nullptr;
            return &e;
        }
        if (id < entity_id) lo = mid + 1u;
        else hi = mid;
    }
    return nullptr;
}

struct StepImpCursor {
    const uint8_t *buf = nullptr;
    size_t         pos = 0;
    size_t         end = 0;

    bool skip_ws() {
        while (pos < end) {
            uint8_t c = buf[pos];
            if (c == ' ' || c == '\t' || c == '\r' || c == '\n') {
                pos++;
            } else if (c == '/' && pos + 1u < end && buf[pos + 1u] == '*') {
                pos += 2u;
                bool closed = false;
                while (pos + 1u < end) {
                    if (buf[pos] == '*' && buf[pos + 1u] == '/') {
                        pos += 2u;
                        closed = true;
                        break;
                    }
                    pos++;
                }
                if (!closed) return false;
            } else {
                break;
            }
        }
        return true;
    }

    bool consume_char(char ch) {
        if (!skip_ws() || pos >= end || (char)buf[pos] != ch) return false;
        pos++;
        return true;
    }

    bool peek_char(char ch) {
        if (!skip_ws() || pos >= end) return false;
        return (char)buf[pos] == ch;
    }

    bool skip_string() {
        if (!consume_char('\'')) return false;
        while (pos < end) {
            if (buf[pos] == '\'') {
                pos++;
                if (pos < end && buf[pos] == '\'') { pos++; continue; }
                return true;
            }
            pos++;
        }
        return false;
    }

    bool skip_opt_string() {
        if (consume_char('$')) return true;
        return skip_string();
    }

    bool parse_keyword(std::string &out) {
        if (!skip_ws() || pos >= end) return false;
        size_t st = pos;
        while (pos < end) {
            uint8_t c = buf[pos];
            if ((c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_') pos++;
            else break;
        }
        if (pos == st) return false;
        out.assign(reinterpret_cast<const char *>(buf + st), pos - st);
        for (char &ch : out) if (ch >= 'a' && ch <= 'z') ch = (char)(ch - 'a' + 'A');
        return true;
    }

    bool parse_enum(std::string &out) {
        if (!skip_ws() || pos >= end || buf[pos] != '.') return false;
        size_t st = pos++;
        while (pos < end && buf[pos] != '.') {
            uint8_t c = buf[pos];
            if ((c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_') pos++;
            else return false;
        }
        if (pos >= end || buf[pos] != '.') return false;
        pos++;
        out.assign(reinterpret_cast<const char *>(buf + st), pos - st);
        for (char &ch : out) if (ch >= 'a' && ch <= 'z') ch = (char)(ch - 'a' + 'A');
        return true;
    }

    bool parse_bool(uint32_t &out) {
        std::string tok;
        if (!parse_enum(tok)) return false;
        if (tok == ".T.") { out = 1u; return true; }
        if (tok == ".F.") { out = 0u; return true; }
        return false;
    }

    bool parse_logical(std::string &out) {
        std::string tok;
        if (!parse_enum(tok)) return false;
        if (tok == ".T." || tok == ".F." || tok == ".U.") { out = std::move(tok); return true; }
        return false;
    }

    bool parse_u64(uint64_t &out) {
        if (!skip_ws() || pos >= end) return false;
        if (buf[pos] < '0' || buf[pos] > '9') return false;
        uint64_t v = 0ULL;
        size_t digits = 0;
        while (pos < end && buf[pos] >= '0' && buf[pos] <= '9') {
            if (++digits > 18u) return false;
            v = v * 10ULL + (uint64_t)(buf[pos] - '0');
            pos++;
        }
        out = v;
        return true;
    }

    bool parse_ref(uint32_t &out) {
        if (!consume_char('#')) return false;
        uint64_t v = 0ULL;
        if (!parse_u64(v) || v == 0ULL || v > UINT32_MAX) return false;
        out = (uint32_t)v;
        return true;
    }

    /* Parse ISO 10303-21 real literal via live verified `leanqbe_brep_stepimp_parse_fixed_s6`. */
    bool parse_real(int64_t &out_s6, double &out_d) {
        if (!skip_ws() || pos >= end) return false;
        int64_t vs6 = 0;
        uint64_t npos = pos;
        count_x64();
        uint64_t rc = leanqbe_brep_stepimp_parse_fixed_s6(buf, (uint64_t)end, (uint64_t)pos, &vs6, &npos);
        if (rc != BREP_STEPIMP_OK || npos <= pos || npos > end) return false;
        double dval = (double)vs6 * 1e-6;
        const char *p0 = reinterpret_cast<const char *>(buf + pos);
        const char *p1 = reinterpret_cast<const char *>(buf + npos);
        if (p0 < p1 && *p0 == '+') p0++;
        double parsed = 0.0;
        auto fc = std::from_chars(p0, p1, parsed);
        if (fc.ec == std::errc() && fc.ptr == p1 && std::isfinite(parsed)) dval = parsed;
        if (!std::isfinite(dval)) return false;
        pos = (size_t)npos;
        out_s6 = vs6;
        out_d = dval;
        return true;
    }

    bool skip_balanced_parens() {
        if (!consume_char('(')) return false;
        int depth = 1;
        while (pos < end && depth > 0) {
            if (!skip_ws()) return false;
            if (pos >= end) return false;
            uint8_t c = buf[pos];
            if (c == '\'') { if (!skip_string()) return false; }
            else if (c == '(') { depth++; pos++; }
            else if (c == ')') { depth--; pos++; }
            else { pos++; }
        }
        return depth == 0;
    }

    bool parse_ref_list(std::vector<uint32_t> &out) {
        out.clear();
        if (!consume_char('(')) return false;
        if (peek_char(')')) { pos++; return true; }
        while (true) {
            uint32_t id = 0u;
            if (!parse_ref(id)) return false;
            out.push_back(id);
            if (consume_char(',')) continue;
            if (consume_char(')')) return true;
            return false;
        }
    }

    bool parse_u64_list(std::vector<uint64_t> &out) {
        out.clear();
        if (!consume_char('(')) return false;
        if (peek_char(')')) { pos++; return true; }
        while (true) {
            uint64_t v = 0ULL;
            if (!parse_u64(v)) return false;
            out.push_back(v);
            if (consume_char(',')) continue;
            if (consume_char(')')) return true;
            return false;
        }
    }

    bool parse_real_list(std::vector<int64_t> &out_s6, std::vector<double> &out_d) {
        out_s6.clear();
        out_d.clear();
        if (!consume_char('(')) return false;
        if (peek_char(')')) { pos++; return true; }
        while (true) {
            int64_t s6 = 0; double d = 0.0;
            if (!parse_real(s6, d)) return false;
            out_s6.push_back(s6);
            out_d.push_back(d);
            if (consume_char(',')) continue;
            if (consume_char(')')) return true;
            return false;
        }
    }

    bool parse_2d_ref_grid(std::vector<std::vector<uint32_t>> &out) {
        out.clear();
        if (!consume_char('(')) return false;
        while (true) {
            std::vector<uint32_t> row;
            if (!parse_ref_list(row) || row.empty()) return false;
            out.push_back(std::move(row));
            if (consume_char(',')) continue;
            if (consume_char(')')) return !out.empty();
            return false;
        }
    }

    bool parse_2d_real_grid(std::vector<std::vector<double>> &out) {
        out.clear();
        if (!consume_char('(')) return false;
        while (true) {
            std::vector<int64_t> rs6;
            std::vector<double> rd;
            if (!parse_real_list(rs6, rd) || rd.empty()) return false;
            out.push_back(std::move(rd));
            if (consume_char(',')) continue;
            if (consume_char(')')) return !out.empty();
            return false;
        }
    }
};

inline StepImpCursor stepimp_cursor(const StrictImportedStepScene &sc, const BrepStepImpEnt &e) {
    return {sc.raw_bytes.data(), (size_t)e.payload_off, (size_t)e.payload_off + (size_t)e.payload_len};
}

/* Parse a CARTESIAN_POINT entity by ID using live verified `leanqbe_brep_stepimp_parse_point3`. */
inline bool stepimp_resolve_cp_s6(const StrictImportedStepScene &sc, uint32_t cp_id,
                                  BrepStepImpVec3 &out, std::string &err) {
    const BrepStepImpEnt *e = stepimp_find_ent(sc, cp_id);
    if (!e || e->kind != BREP_STEPIMP_K_CARTESIAN_POINT)
        return fail(err, "missing or non-CARTESIAN_POINT ref #" + std::to_string(cp_id));
    count_x64();
    uint64_t rc = leanqbe_brep_stepimp_parse_point3(
        sc.raw_bytes.data(), (uint64_t)sc.raw_bytes.size(), (uint64_t)e->payload_off, &out);
    if (rc != BREP_STEPIMP_OK)
        return fail(err, "NativeBRepStepImport parse_point3 failed on #" + std::to_string(cp_id));
    return true;
}

/* ============================================================================
 * 2. B-Spline Curve & Surface Data + Verified-Index Extraction
 * ============================================================================ */

struct StepImpBSplineCurve {
    uint32_t                     deg = 0u;
    bool                         is_rational = false;
    std::string                  closed_tok = ".F.";
    std::string                  self_int_tok = ".F.";
    std::string                  curve_form = ".UNSPECIFIED.";
    std::string                  knot_spec = ".UNSPECIFIED.";
    std::vector<BrepStepImpVec3> ctrl_pts_s6;
    std::vector<double>          weights;
    std::vector<uint64_t>        knot_mults;
    std::vector<int64_t>         knots_s6;
    std::vector<double>          knots_d;
};

struct StepImpBSplineSurf {
    uint32_t                                  deg_u = 0u;
    uint32_t                                  deg_v = 0u;
    bool                                      is_rational = false;
    std::string                               u_closed_tok = ".F.";
    std::string                               v_closed_tok = ".F.";
    std::string                               self_int_tok = ".F.";
    std::string                               surf_form = ".UNSPECIFIED.";
    std::string                               knot_spec = ".UNSPECIFIED.";
    std::vector<std::vector<BrepStepImpVec3>> ctrl_grid_s6;
    std::vector<std::vector<double>>          weights;
    std::vector<uint64_t>                     u_mults;
    std::vector<uint64_t>                     v_mults;
    std::vector<double>                       u_knots_d;
    std::vector<double>                       v_knots_d;
};

inline bool validate_bspline_knots(uint32_t deg, size_t n_ctrl,
                                   const std::vector<uint64_t> &mults,
                                   const std::vector<double> &knots_d,
                                   std::string &err) {
    if (deg < 1u || n_ctrl < (size_t)deg + 1u)
        return fail(err, "B-spline degree/control count invalid");
    if (mults.size() < 2u || mults.size() != knots_d.size())
        return fail(err, "B-spline knot/multiplicity count mismatch");
    uint64_t msum = 0ULL;
    const uint64_t expected_sum = (uint64_t)n_ctrl + (uint64_t)deg + 1ULL;
    for (size_t j = 0; j < mults.size(); j++) {
        uint64_t m = mults[j];
        uint64_t max_m = (j == 0u || j + 1u == mults.size()) ? ((uint64_t)deg + 1ULL) : (uint64_t)deg;
        if (m < 1ULL || m > max_m)
            return fail(err, "B-spline knot multiplicity out of valid bounds");
        if (!std::isfinite(knots_d[j]))
            return fail(err, "B-spline knot non-finite");
        if (j + 1u < knots_d.size() && !(knots_d[j] < knots_d[j + 1u]))
            return fail(err, "B-spline knots not strictly increasing");
        if (m > expected_sum - msum)
            return fail(err, "B-spline knot multiplicity sum exceeds n_ctrl + deg + 1");
        msum += m;
    }
    if (msum != expected_sum)
        return fail(err, "B-spline knot multiplicity sum != n_ctrl + deg + 1");
    return true;
}

inline bool parse_stepimp_bspline_curve(const StrictImportedStepScene &sc, uint32_t crv_id,
                                        StepImpBSplineCurve &out, std::string &err) {
    out = {};
    const BrepStepImpEnt *e = stepimp_find_ent(sc, crv_id);
    if (!e) return fail(err, "missing B-spline curve entity #" + std::to_string(crv_id));

    /* Transparently unwrap SURFACE_CURVE to its underlying 3D curve. */
    if (e->kind == BREP_STEPIMP_K_SURFACE_CURVE) {
        StepImpCursor sc_cur = stepimp_cursor(sc, *e);
        uint32_t inner_id = 0u;
        if (!sc_cur.consume_char('(')
            || !sc_cur.skip_string() || !sc_cur.consume_char(',')
            || !sc_cur.parse_ref(inner_id))
            return fail(err, "malformed SURFACE_CURVE #" + std::to_string(crv_id));
        e = stepimp_find_ent(sc, inner_id);
        if (!e) return fail(err, "SURFACE_CURVE points to missing curve #" + std::to_string(inner_id));
    }

    StepImpCursor cur = stepimp_cursor(sc, *e);
    std::vector<uint32_t> cp_ids;
    if (!cur.consume_char('(')) return fail(err, "malformed B-spline curve #" + std::to_string(crv_id));
    if (!cur.peek_char('\'')) {
        /* Complex B-spline curve entity: (BOUNDED_CURVE() B_SPLINE_CURVE(...) B_SPLINE_CURVE_WITH_KNOTS(...) [RATIONAL_B_SPLINE_CURVE(...)] ...) */
        bool got_base = false, got_knots = false;
        while (!cur.peek_char(')')) {
            std::string sub;
            if (!cur.parse_keyword(sub)) return fail(err, "malformed complex B-spline curve sub-entity");
            if (sub == "B_SPLINE_CURVE") {
                uint64_t d = 0ULL;
                if (!cur.consume_char('(') || !cur.parse_u64(d) || !cur.consume_char(',')
                    || !cur.parse_ref_list(cp_ids) || !cur.consume_char(',')
                    || !cur.parse_enum(out.curve_form) || !cur.consume_char(',')
                    || !cur.parse_logical(out.closed_tok) || !cur.consume_char(',')
                    || !cur.parse_logical(out.self_int_tok) || !cur.consume_char(')'))
                    return fail(err, "malformed B_SPLINE_CURVE component");
                if (d == 0ULL || d > 64ULL) return fail(err, "B-spline curve degree out of range");
                out.deg = (uint32_t)d;
                got_base = true;
            } else if (sub == "B_SPLINE_CURVE_WITH_KNOTS") {
                if (!cur.consume_char('(') || !cur.parse_u64_list(out.knot_mults) || !cur.consume_char(',')
                    || !cur.parse_real_list(out.knots_s6, out.knots_d) || !cur.consume_char(',')
                    || !cur.parse_enum(out.knot_spec) || !cur.consume_char(')'))
                    return fail(err, "malformed B_SPLINE_CURVE_WITH_KNOTS component");
                got_knots = true;
            } else if (sub == "RATIONAL_B_SPLINE_CURVE") {
                std::vector<int64_t> ws6;
                if (!cur.consume_char('(') || !cur.parse_real_list(ws6, out.weights) || !cur.consume_char(')'))
                    return fail(err, "malformed RATIONAL_B_SPLINE_CURVE component");
                out.is_rational = true;
            } else {
                if (!cur.skip_balanced_parens()) return fail(err, "malformed complex B-spline curve component");
            }
        }
        if (!got_base || !got_knots)
            return fail(err, "complex B-spline curve missing B_SPLINE_CURVE or KNOTS component");
    } else {
        /* Simple B_SPLINE_CURVE_WITH_KNOTS('name', deg, (#cp...), .FORM., .closed., .self_int., (mults), (knots), .spec.) */
        uint64_t d = 0ULL;
        if (!cur.skip_string() || !cur.consume_char(',')
            || !cur.parse_u64(d) || !cur.consume_char(',')
            || !cur.parse_ref_list(cp_ids) || !cur.consume_char(',')
            || !cur.parse_enum(out.curve_form) || !cur.consume_char(',')
            || !cur.parse_logical(out.closed_tok) || !cur.consume_char(',')
            || !cur.parse_logical(out.self_int_tok) || !cur.consume_char(',')
            || !cur.parse_u64_list(out.knot_mults) || !cur.consume_char(',')
            || !cur.parse_real_list(out.knots_s6, out.knots_d) || !cur.consume_char(',')
            || !cur.parse_enum(out.knot_spec) || !cur.consume_char(')'))
            return fail(err, "malformed B_SPLINE_CURVE_WITH_KNOTS #" + std::to_string(crv_id));
        if (d == 0ULL || d > 64ULL) return fail(err, "B-spline curve degree out of range");
        out.deg = (uint32_t)d;
    }

    out.ctrl_pts_s6.resize(cp_ids.size());
    for (size_t i = 0; i < cp_ids.size(); i++) {
        if (!stepimp_resolve_cp_s6(sc, cp_ids[i], out.ctrl_pts_s6[i], err)) return false;
    }
    if (!validate_bspline_knots(out.deg, out.ctrl_pts_s6.size(), out.knot_mults, out.knots_d, err))
        return false;
    if (out.is_rational) {
        if (out.weights.size() != out.ctrl_pts_s6.size())
            return fail(err, "rational B-spline curve weight count mismatch");
        for (double w : out.weights)
            if (!std::isfinite(w) || !(w > 0.0))
                return fail(err, "rational B-spline curve has non-positive or non-finite weight");
    }
    return true;
}

inline bool parse_stepimp_bspline_surf(const StrictImportedStepScene &sc, uint32_t surf_id,
                                       StepImpBSplineSurf &out, std::string &err) {
    out = {};
    const BrepStepImpEnt *e = stepimp_find_ent(sc, surf_id);
    if (!e) return fail(err, "missing B-spline surface entity #" + std::to_string(surf_id));

    StepImpCursor cur = stepimp_cursor(sc, *e);
    std::vector<std::vector<uint32_t>> cp_grid;
    if (!cur.consume_char('(')) return fail(err, "malformed B-spline surface #" + std::to_string(surf_id));
    if (!cur.peek_char('\'')) {
        bool got_base = false, got_knots = false;
        while (!cur.peek_char(')')) {
            std::string sub;
            if (!cur.parse_keyword(sub)) return fail(err, "malformed complex B-spline surface sub-entity");
            if (sub == "B_SPLINE_SURFACE") {
                uint64_t du = 0ULL, dv = 0ULL;
                if (!cur.consume_char('(') || !cur.parse_u64(du) || !cur.consume_char(',')
                    || !cur.parse_u64(dv) || !cur.consume_char(',')
                    || !cur.parse_2d_ref_grid(cp_grid) || !cur.consume_char(',')
                    || !cur.parse_enum(out.surf_form) || !cur.consume_char(',')
                    || !cur.parse_logical(out.u_closed_tok) || !cur.consume_char(',')
                    || !cur.parse_logical(out.v_closed_tok) || !cur.consume_char(',')
                    || !cur.parse_logical(out.self_int_tok) || !cur.consume_char(')'))
                    return fail(err, "malformed B_SPLINE_SURFACE component");
                if (du == 0ULL || du > 64ULL || dv == 0ULL || dv > 64ULL)
                    return fail(err, "B-spline surface degree out of range");
                out.deg_u = (uint32_t)du; out.deg_v = (uint32_t)dv;
                got_base = true;
            } else if (sub == "B_SPLINE_SURFACE_WITH_KNOTS") {
                std::vector<int64_t> us6, vs6;
                if (!cur.consume_char('(') || !cur.parse_u64_list(out.u_mults) || !cur.consume_char(',')
                    || !cur.parse_u64_list(out.v_mults) || !cur.consume_char(',')
                    || !cur.parse_real_list(us6, out.u_knots_d) || !cur.consume_char(',')
                    || !cur.parse_real_list(vs6, out.v_knots_d) || !cur.consume_char(',')
                    || !cur.parse_enum(out.knot_spec) || !cur.consume_char(')'))
                    return fail(err, "malformed B_SPLINE_SURFACE_WITH_KNOTS component");
                got_knots = true;
            } else if (sub == "RATIONAL_B_SPLINE_SURFACE") {
                if (!cur.consume_char('(') || !cur.parse_2d_real_grid(out.weights) || !cur.consume_char(')'))
                    return fail(err, "malformed RATIONAL_B_SPLINE_SURFACE component");
                out.is_rational = true;
            } else {
                if (!cur.skip_balanced_parens()) return fail(err, "malformed complex B-spline surface component");
            }
        }
        if (!got_base || !got_knots)
            return fail(err, "complex B-spline surface missing B_SPLINE_SURFACE or KNOTS component");
    } else {
        uint64_t du = 0ULL, dv = 0ULL;
        std::vector<int64_t> us6, vs6;
        if (!cur.skip_string() || !cur.consume_char(',')
            || !cur.parse_u64(du) || !cur.consume_char(',')
            || !cur.parse_u64(dv) || !cur.consume_char(',')
            || !cur.parse_2d_ref_grid(cp_grid) || !cur.consume_char(',')
            || !cur.parse_enum(out.surf_form) || !cur.consume_char(',')
            || !cur.parse_logical(out.u_closed_tok) || !cur.consume_char(',')
            || !cur.parse_logical(out.v_closed_tok) || !cur.consume_char(',')
            || !cur.parse_logical(out.self_int_tok) || !cur.consume_char(',')
            || !cur.parse_u64_list(out.u_mults) || !cur.consume_char(',')
            || !cur.parse_u64_list(out.v_mults) || !cur.consume_char(',')
            || !cur.parse_real_list(us6, out.u_knots_d) || !cur.consume_char(',')
            || !cur.parse_real_list(vs6, out.v_knots_d) || !cur.consume_char(',')
            || !cur.parse_enum(out.knot_spec) || !cur.consume_char(')'))
            return fail(err, "malformed B_SPLINE_SURFACE_WITH_KNOTS #" + std::to_string(surf_id));
        if (du == 0ULL || du > 64ULL || dv == 0ULL || dv > 64ULL)
            return fail(err, "B-spline surface degree out of range");
        out.deg_u = (uint32_t)du; out.deg_v = (uint32_t)dv;
    }

    const size_t nu = cp_grid.size();
    const size_t nv = cp_grid.empty() ? 0u : cp_grid[0].size();
    if (nu == 0u || nv == 0u) return fail(err, "empty B-spline surface control grid");
    out.ctrl_grid_s6.resize(nu);
    for (size_t i = 0; i < nu; i++) {
        if (cp_grid[i].size() != nv)
            return fail(err, "non-rectangular B-spline surface control grid");
        out.ctrl_grid_s6[i].resize(nv);
        for (size_t j = 0; j < nv; j++) {
            if (!stepimp_resolve_cp_s6(sc, cp_grid[i][j], out.ctrl_grid_s6[i][j], err)) return false;
        }
    }
    if (!validate_bspline_knots(out.deg_u, nu, out.u_mults, out.u_knots_d, err)
        || !validate_bspline_knots(out.deg_v, nv, out.v_mults, out.v_knots_d, err))
        return false;
    if (out.is_rational) {
        if (out.weights.size() != nu) return fail(err, "rational B-spline surface weight row mismatch");
        for (size_t i = 0; i < nu; i++) {
            if (out.weights[i].size() != nv) return fail(err, "rational B-spline surface weight col mismatch");
            for (double w : out.weights[i])
                if (!std::isfinite(w) || !(w > 0.0))
                    return fail(err, "rational B-spline surface has non-positive or non-finite weight");
        }
    }
    return true;
}

/* ============================================================================
 * 3. Canonical Frame Sanitization & Rigid Assembly Transform Helpers
 * ============================================================================ */

inline void clamp_dir_i64(int64_t &x, int64_t &y, int64_t &z) {
    uint64_t mx = std::max({uabs_i64(x), uabs_i64(y), uabs_i64(z)});
    while (mx > (uint64_t)BREP_STEPV3_DIR_MAX) {
        x /= 2; y /= 2; z /= 2;
        mx = std::max({uabs_i64(x), uabs_i64(y), uabs_i64(z)});
    }
}

inline bool checked_s6_double(double v_mm, int64_t &out_s6, std::string &err) {
    if (!std::isfinite(v_mm)) return fail(err, "transformed STEP coordinate is non-finite");
    double scaled = v_mm * 1000000.0;
    if (!std::isfinite(scaled) || std::abs(scaled) > (double)BREP_STEPIMP_MAX_S6)
        return fail(err, "transformed STEP coordinate exceeds S6 bound");
    out_s6 = (int64_t)std::llround(scaled);
    return true;
}

/* Sanitize a `BrepStepImpAx2` into a `BrepStepV3Frame` certified by `leanqbe_brep_stepv3_check_ax2`. */
inline bool sanitize_stepv3_frame(const BrepStepImpAx2 &in, BrepStepV3Frame &out, std::string &err) {
    out.orig = {in.orig.x_s6, in.orig.y_s6, in.orig.z_s6};
    out.ax = {in.ax.x_s6, in.ax.y_s6, in.ax.z_s6};
    out.ref_dir = {in.ref_dir.x_s6, in.ref_dir.y_s6, in.ref_dir.z_s6};
    clamp_dir_i64(out.ax.x_s, out.ax.y_s, out.ax.z_s);
    clamp_dir_i64(out.ref_dir.x_s, out.ref_dir.y_s, out.ref_dir.z_s);
    if ((out.ax.x_s | out.ax.y_s | out.ax.z_s) == 0LL)
        return fail(err, "STEP AXIS2_PLACEMENT_3D has zero axis vector");
    count_x64();
    if (leanqbe_brep_stepv3_check_ax2(&out) == 1ULL) return true;
    /* Fallback orthogonal reference direction when input ref_dir was omitted/collinear. */
    double ax_d[3] = {(double)out.ax.x_s, (double)out.ax.y_s, (double)out.ax.z_s};
    double w[3];
    if (!v3_norm(ax_d, w)) return fail(err, "STEP AXIS2_PLACEMENT_3D degenerate axis");
    double fb[3] = {(std::abs(w[0]) < 0.9) ? 1.0 : 0.0, (std::abs(w[0]) < 0.9) ? 0.0 : 1.0, 0.0};
    double uo[3], un[3];
    v3_cross(w, fb, uo);
    if (!v3_norm(uo, un)) return fail(err, "STEP AXIS2_PLACEMENT_3D failed orthogonal fallback");
    out.ref_dir = {s6_round(un[0]), s6_round(un[1]), s6_round(un[2])};
    clamp_dir_i64(out.ref_dir.x_s, out.ref_dir.y_s, out.ref_dir.z_s);
    count_x64();
    if (leanqbe_brep_stepv3_check_ax2(&out) != 1ULL)
        return fail(err, "STEP AXIS2_PLACEMENT_3D rejected by stepv3_check_ax2");
    return true;
}

struct StepImpRigidXform {
    bool   is_identity = true;
    double R[3][3] = {{1, 0, 0}, {0, 1, 0}, {0, 0, 1}};
    double t[3] = {0, 0, 0};

    bool apply_pt_s6(const BrepStepImpVec3 &p, BrepStepImpVec3 &out, std::string &err) const {
        if (is_identity) { out = p; return true; }
        double x = (double)p.x_s6 * 1e-6, y = (double)p.y_s6 * 1e-6, z = (double)p.z_s6 * 1e-6;
        return checked_s6_double(R[0][0]*x + R[0][1]*y + R[0][2]*z + t[0], out.x_s6, err)
            && checked_s6_double(R[1][0]*x + R[1][1]*y + R[1][2]*z + t[1], out.y_s6, err)
            && checked_s6_double(R[2][0]*x + R[2][1]*y + R[2][2]*z + t[2], out.z_s6, err);
    }
    bool apply_dir_s6(const BrepStepImpVec3 &d, BrepStepImpVec3 &out, std::string &err) const {
        if (is_identity) { out = d; return true; }
        double dr[3] = {(double)d.x_s6, (double)d.y_s6, (double)d.z_s6}, dn[3];
        if (!v3_norm(dr, dn)) return fail(err, "transformed STEP direction vector is zero");
        out = {s6_round(R[0][0]*dn[0] + R[0][1]*dn[1] + R[0][2]*dn[2]),
               s6_round(R[1][0]*dn[0] + R[1][1]*dn[1] + R[1][2]*dn[2]),
               s6_round(R[2][0]*dn[0] + R[2][1]*dn[1] + R[2][2]*dn[2])};
        return true;
    }
    bool apply_ax2(const BrepStepImpAx2 &a, BrepStepImpAx2 &out, std::string &err) const {
        if (is_identity) { out = a; return true; }
        if (!apply_pt_s6(a.orig, out.orig, err) || !apply_dir_s6(a.ax, out.ax, err)) return false;
        if (!apply_dir_s6(a.ref_dir, out.ref_dir, err)) out.ref_dir = {0, 0, 0};
        return true;
    }
};

inline StepImpRigidXform compose_rigid_xform(const StepImpRigidXform &parent,
                                             const StepImpRigidXform &child) {
    if (parent.is_identity) return child;
    if (child.is_identity) return parent;
    StepImpRigidXform out{};
    out.is_identity = false;
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            out.R[i][j] = parent.R[i][0]*child.R[0][j] + parent.R[i][1]*child.R[1][j]
                        + parent.R[i][2]*child.R[2][j];
        }
        out.t[i] = parent.R[i][0]*child.t[0] + parent.R[i][1]*child.t[1]
                 + parent.R[i][2]*child.t[2] + parent.t[i];
    }
    double diff = std::abs(out.t[0]) + std::abs(out.t[1]) + std::abs(out.t[2]);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++)
            diff += std::abs(out.R[i][j] - ((i == j) ? 1.0 : 0.0));
    out.is_identity = (diff < 1e-9);
    return out;
}

inline bool make_rigid_xform_from_ax2_pair(const BrepStepImpAx2 &src_ax2,
                                           const BrepStepImpAx2 &dst_ax2,
                                           StepImpRigidXform &out) {
    auto basis = [](const BrepStepImpAx2 &a, double o[3], double B[3][3]) -> bool {
        o[0] = (double)a.orig.x_s6 * 1e-6; o[1] = (double)a.orig.y_s6 * 1e-6; o[2] = (double)a.orig.z_s6 * 1e-6;
        double wr[3] = {(double)a.ax.x_s6, (double)a.ax.y_s6, (double)a.ax.z_s6};
        double ur[3] = {(double)a.ref_dir.x_s6, (double)a.ref_dir.y_s6, (double)a.ref_dir.z_s6};
        double w[3], u[3], v[3];
        if (!v3_norm(wr, w)) return false;
        double dw = v3_dot(ur, w);
        double uo[3] = {ur[0] - dw * w[0], ur[1] - dw * w[1], ur[2] - dw * w[2]};
        if (!v3_norm(uo, u)) {
            /* Orthogonal fallback matching sanitize_stepv3_frame when omitted ref_dir is collinear with ax. */
            double fb[3] = {(std::abs(w[0]) < 0.9) ? 1.0 : 0.0, (std::abs(w[0]) < 0.9) ? 0.0 : 1.0, 0.0};
            v3_cross(w, fb, uo);
            if (!v3_norm(uo, u)) return false;
        }
        v3_cross(w, u, v);
        for (int k = 0; k < 3; k++) { B[k][0] = u[k]; B[k][1] = v[k]; B[k][2] = w[k]; }
        return true;
    };
    double o1[3], o2[3], B1[3][3], B2[3][3];
    if (!basis(src_ax2, o1, B1) || !basis(dst_ax2, o2, B2)) return false;
    /* R = B2 * B1^T, t = o2 - R * o1 */
    out = {};
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            out.R[i][j] = B2[i][0]*B1[j][0] + B2[i][1]*B1[j][1] + B2[i][2]*B1[j][2];
        }
        out.t[i] = o2[i] - (out.R[i][0]*o1[0] + out.R[i][1]*o1[1] + out.R[i][2]*o1[2]);
    }
    double diff = std::abs(out.t[0]) + std::abs(out.t[1]) + std::abs(out.t[2]);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++)
            diff += std::abs(out.R[i][j] - ((i == j) ? 1.0 : 0.0));
    out.is_identity = (diff < 1e-9);
    return true;
}

/* ============================================================================
 * 4. Canonical Extracted Scene (Exact 2-Manifold Topology + Full B-Splines)
 * ============================================================================ */

struct CanonStepEdge {
    uint32_t           geom_edge_id = 0u;
    uint32_t           curve_kind = 0u; /* BREP_STEPIMP_K_{LINE,CIRCLE,ELLIPSE,BSPLINE_CURVE} */
    uint32_t           v_start = 0u;
    uint32_t           v_end = 0u;
    uint32_t           he_pos = UINT32_MAX;
    uint32_t           he_neg = UINT32_MAX;
    BrepStepV3Frame    frame{};
    uint64_t           param0_s = 0ULL;
    uint64_t           param1_s = 0ULL;
    uint32_t           bs_curve_idx = UINT32_MAX;
};

struct CanonStepFace {
    uint32_t        face_id = 0u;
    uint32_t        shell_id = 0u;
    uint32_t        surf_kind = 0u; /* BREP_STEPIMP_K_{PLANE..BSPLINE_SURFACE} */
    uint32_t        orient = 1u;
    uint32_t        loop_start = 0u;
    uint32_t        loop_cnt = 0u;
    BrepStepV3Frame frame{};
    uint64_t        r_major_s = 0ULL;
    uint64_t        r_minor_s = 0ULL;
    uint32_t        bs_surf_idx = UINT32_MAX;
};

struct CanonStepScene {
    std::vector<BrepStepV3Vert>      verts;
    std::vector<CanonStepEdge>       edges;
    std::vector<BrepStepV3He>        hes;
    std::vector<BrepStepV3Loop>      loops;
    std::vector<CanonStepFace>       faces;
    std::vector<BrepStepV3Shell>     shells;
    std::vector<BrepStepV3Solid>     solids;
    std::vector<StepImpBSplineCurve> bs_curves;
    std::vector<StepImpBSplineSurf>  bs_surfs;
    bool                             can_use_stepv3 = true;
};

/* Parse ADVANCED_FACE('name', (#fb0,...), #surf_id, .T./.F.) -> bound IDs, surf ID, same_sense. */
inline bool parse_stepimp_af_refs(const StrictImportedStepScene &sc, uint32_t af_id,
                                  std::vector<uint32_t> &out_bounds, uint32_t &out_surf_id,
                                  uint32_t &out_same_sense, std::string &err) {
    const BrepStepImpEnt *e = stepimp_find_ent(sc, af_id);
    if (!e || e->kind != BREP_STEPIMP_K_ADVANCED_FACE)
        return fail(err, "missing ADVANCED_FACE #" + std::to_string(af_id));
    StepImpCursor cur = stepimp_cursor(sc, *e);
    if (!cur.consume_char('(') || !cur.skip_string() || !cur.consume_char(',')
        || !cur.parse_ref_list(out_bounds) || !cur.consume_char(',')
        || !cur.parse_ref(out_surf_id) || !cur.consume_char(',')
        || !cur.parse_bool(out_same_sense) || !cur.consume_char(')'))
        return fail(err, "malformed ADVANCED_FACE #" + std::to_string(af_id));
    if (out_bounds.empty())
        return fail(err, "ADVANCED_FACE #" + std::to_string(af_id) + " has 0 bounds");
    return true;
}

/* Parse FACE_BOUND / FACE_OUTER_BOUND('name', #loop, .T./.F.). */
inline bool parse_stepimp_fb_refs(const StrictImportedStepScene &sc, uint32_t fb_id,
                                  uint32_t &out_is_outer, uint32_t &out_loop_id,
                                  uint32_t &out_orient, std::string &err) {
    const BrepStepImpEnt *e = stepimp_find_ent(sc, fb_id);
    if (!e || (e->kind != BREP_STEPIMP_K_FACE_OUTER_BOUND && e->kind != BREP_STEPIMP_K_FACE_BOUND))
        return fail(err, "missing FACE_BOUND/FACE_OUTER_BOUND #" + std::to_string(fb_id));
    out_is_outer = (e->kind == BREP_STEPIMP_K_FACE_OUTER_BOUND) ? 1u : 0u;
    StepImpCursor cur = stepimp_cursor(sc, *e);
    if (!cur.consume_char('(') || !cur.skip_string() || !cur.consume_char(',')
        || !cur.parse_ref(out_loop_id) || !cur.consume_char(',')
        || !cur.parse_bool(out_orient) || !cur.consume_char(')'))
        return fail(err, "malformed FACE_BOUND #" + std::to_string(fb_id));
    return true;
}

/* Parse EDGE_LOOP('name', (#oe0,...)) -> oriented edge refs. */
inline bool parse_stepimp_el_refs(const StrictImportedStepScene &sc, uint32_t el_id,
                                  std::vector<uint32_t> &out_oes, std::string &err) {
    const BrepStepImpEnt *e = stepimp_find_ent(sc, el_id);
    if (!e || e->kind != BREP_STEPIMP_K_EDGE_LOOP)
        return fail(err, "missing or non-EDGE_LOOP #" + std::to_string(el_id));
    StepImpCursor cur = stepimp_cursor(sc, *e);
    if (!cur.consume_char('(') || !cur.skip_string() || !cur.consume_char(',')
        || !cur.parse_ref_list(out_oes) || !cur.consume_char(')'))
        return fail(err, "malformed EDGE_LOOP #" + std::to_string(el_id));
    if (out_oes.empty()) return fail(err, "empty EDGE_LOOP #" + std::to_string(el_id));
    return true;
}

/* Parse ORIENTED_EDGE('name', *, *, #ec, .T./.F.). */
inline bool parse_stepimp_oe_refs(const StrictImportedStepScene &sc, uint32_t oe_id,
                                  uint32_t &out_ec_id, uint32_t &out_orient, std::string &err) {
    const BrepStepImpEnt *e = stepimp_find_ent(sc, oe_id);
    if (!e || e->kind != BREP_STEPIMP_K_ORIENTED_EDGE)
        return fail(err, "missing ORIENTED_EDGE #" + std::to_string(oe_id));
    StepImpCursor cur = stepimp_cursor(sc, *e);
    if (!cur.consume_char('(') || !cur.skip_string() || !cur.consume_char(',')
        || !cur.consume_char('*') || !cur.consume_char(',')
        || !cur.consume_char('*') || !cur.consume_char(',')
        || !cur.parse_ref(out_ec_id) || !cur.consume_char(',')
        || !cur.parse_bool(out_orient) || !cur.consume_char(')'))
        return fail(err, "malformed ORIENTED_EDGE #" + std::to_string(oe_id));
    return true;
}

/* Parse EDGE_CURVE('name', #vp0, #vp1, #crv, .T./.F.). */
inline bool parse_stepimp_ec_refs(const StrictImportedStepScene &sc, uint32_t ec_id,
                                  uint32_t &out_vp0, uint32_t &out_vp1,
                                  uint32_t &out_crv_id, uint32_t &out_same_sense,
                                  std::string &err) {
    const BrepStepImpEnt *e = stepimp_find_ent(sc, ec_id);
    if (!e || e->kind != BREP_STEPIMP_K_EDGE_CURVE)
        return fail(err, "missing EDGE_CURVE #" + std::to_string(ec_id));
    StepImpCursor cur = stepimp_cursor(sc, *e);
    if (!cur.consume_char('(') || !cur.skip_string() || !cur.consume_char(',')
        || !cur.parse_ref(out_vp0) || !cur.consume_char(',')
        || !cur.parse_ref(out_vp1) || !cur.consume_char(',')
        || !cur.parse_ref(out_crv_id) || !cur.consume_char(',')
        || !cur.parse_bool(out_same_sense) || !cur.consume_char(')'))
        return fail(err, "malformed EDGE_CURVE #" + std::to_string(ec_id));
    return true;
}

/* Resolve VERTEX_POINT('name', #cp) -> S6 position via live verified `parse_point3`. */
inline bool resolve_stepimp_vp_s6(const StrictImportedStepScene &sc, uint32_t vp_id,
                                  BrepStepImpVec3 &out, std::string &err) {
    const BrepStepImpEnt *e = stepimp_find_ent(sc, vp_id);
    if (!e || e->kind != BREP_STEPIMP_K_VERTEX_POINT)
        return fail(err, "missing VERTEX_POINT #" + std::to_string(vp_id));
    StepImpCursor cur = stepimp_cursor(sc, *e);
    uint32_t cp_id = 0u;
    if (!cur.consume_char('(') || !cur.skip_string() || !cur.consume_char(',')
        || !cur.parse_ref(cp_id) || !cur.consume_char(')'))
        return fail(err, "malformed VERTEX_POINT #" + std::to_string(vp_id));
    return stepimp_resolve_cp_s6(sc, cp_id, out, err);
}

/* Extract canonical 2-manifold scene for `solid_indices` from a verified `StrictImportedStepScene`.
 * Correctly normalizes `FACE_BOUND .F.`, `EDGE_CURVE .F.`, seam edges, `v0 == v1` periodic loops,
 * multi-edge shared-endpoint curves, `BREP_WITH_VOIDS`, and full rational/non-rational B-splines! */
inline bool extract_stepimp_solids_canon(const StrictImportedStepScene &sc,
                                         const std::vector<uint32_t> &solid_indices,
                                         CanonStepScene &out, std::string &err,
                                         const std::vector<StepImpRigidXform> *xforms_opt = nullptr) {
    if (solid_indices.empty()) return fail(err, "no STEP solids selected for extraction");
    if (sc.ents.empty() || sc.raw_bytes.empty()) return fail(err, "empty imported STEP scene");
    out = {};
    out.can_use_stepv3 = true;

    BrepStepImpIdx idx{
        sc.raw_bytes.data(), (uint64_t)sc.raw_bytes.size(),
        sc.ents.data(), (uint64_t)sc.ents.size()
    };

    for (size_t sol_out_i = 0; sol_out_i < solid_indices.size(); sol_out_i++) {
        uint32_t solid_idx = solid_indices[sol_out_i];
        if (solid_idx >= sc.solids.size())
            return fail(err, "imported STEP solid index out of bounds");
        const BrepStepImpSolid &sol = sc.solids[solid_idx];
        if (sol.shell_cnt == 0u || (size_t)sol.shell_start + (size_t)sol.shell_cnt > sc.shells.size())
            return fail(err, "imported STEP solid has empty or invalid shell slice");

        const StepImpRigidXform xf = (xforms_opt && sol_out_i < xforms_opt->size())
            ? (*xforms_opt)[sol_out_i] : StepImpRigidXform{};

        uint32_t out_solid_id = (uint32_t)out.solids.size();
        uint32_t out_shell_start = (uint32_t)out.shells.size();

        /* Vertex deduplication per solid instance (keeps distinct transformed instances disjoint). */
        std::unordered_map<uint32_t, uint32_t> vp_map;
        auto get_vert = [&](uint32_t vp_id, uint32_t &out_vid) -> bool {
            auto it = vp_map.find(vp_id);
            if (it != vp_map.end()) { out_vid = it->second; return true; }
            BrepStepImpVec3 pt{};
            if (!resolve_stepimp_vp_s6(sc, vp_id, pt, err)) return false;
            if (!xf.apply_pt_s6(pt, pt, err)) return false;
            uint32_t vid = (uint32_t)out.verts.size();
            out.verts.push_back({(uint64_t)vid, {pt.x_s6, pt.y_s6, pt.z_s6}});
            vp_map.emplace(vp_id, vid);
            out_vid = vid;
            return true;
        };

        for (uint32_t si = 0; si < sol.shell_cnt; si++) {
            const BrepStepImpShell &sh = sc.shells[(size_t)sol.shell_start + si];
            if (sh.face_cnt == 0u || (size_t)sh.face_start + (size_t)sh.face_cnt > sc.faces.size())
                return fail(err, "imported STEP shell has empty or invalid face slice");
            if (si == 0u && sh.is_void != 0u)
                return fail(err, "imported STEP solid outer shell marked as void");
            if (si > 0u && sh.is_void == 0u)
                return fail(err, "imported STEP solid cavity shell missing is_void flag");
            if (si > 0u && sh.orient != 0u)
                return fail(err, "imported STEP cavity ORIENTED_CLOSED_SHELL must have .F. (AIC 514 WR5)");

            uint32_t out_shell_id = (uint32_t)out.shells.size();
            uint32_t out_face_start = (uint32_t)out.faces.size();
            uint32_t shell_edge_start = (uint32_t)out.edges.size();

            /* Edge deduplication scoped to this shell by exact STEP EDGE_CURVE entity ID! */
            struct EcRec { uint32_t edge_id; bool flipped; };
            std::unordered_map<uint32_t, EcRec> ec_map;

            auto get_edge = [&](uint32_t ec_id, EcRec &out_rec) -> bool {
                auto it = ec_map.find(ec_id);
                if (it != ec_map.end()) { out_rec = it->second; return true; }

                uint32_t vp0 = 0u, vp1 = 0u, crv_id = 0u, ec_ss = 1u;
                if (!parse_stepimp_ec_refs(sc, ec_id, vp0, vp1, crv_id, ec_ss, err)) return false;
                uint32_t vs = 0u, ve = 0u;
                if (!get_vert(vp0, vs) || !get_vert(vp1, ve)) return false;

                BrepStepImpEdge ie{};
                count_x64();
                if (leanqbe_brep_stepimp_parse_edge_curve(&idx, (uint64_t)ec_id, &ie) != BREP_STEPIMP_OK)
                    return fail(err, "NativeBRepStepImport parse_edge_curve failed on #" + std::to_string(ec_id));

                bool flipped = (ec_ss == 0u);
                if (flipped) std::swap(vs, ve);

                CanonStepEdge ce{};
                ce.geom_edge_id = (uint32_t)out.edges.size();
                ce.curve_kind = ie.curve_kind;
                ce.v_start = vs;
                ce.v_end = ve;
                if (ie.curve_kind == BREP_STEPIMP_K_LINE) {
                    if (vs == ve)
                        return fail(err, "degenerate LINE EDGE_CURVE with identical endpoints #" + std::to_string(ec_id));
                    const auto &p0 = out.verts[vs].pt;
                    const auto &p1 = out.verts[ve].pt;
                    __int128 d128[3] = {(__int128)p1.x_s - (__int128)p0.x_s,
                                        (__int128)p1.y_s - (__int128)p0.y_s,
                                        (__int128)p1.z_s - (__int128)p0.z_s};
                    auto uabs128 = [](__int128 v) -> unsigned __int128 {
                        return (v < 0) ? (unsigned __int128)(-(v + 1)) + 1 : (unsigned __int128)v;
                    };
                    unsigned __int128 m128 = std::max({uabs128(d128[0]), uabs128(d128[1]), uabs128(d128[2])});
                    while (m128 > (unsigned __int128)BREP_STEPV3_DIR_MAX) {
                        d128[0] /= 2; d128[1] /= 2; d128[2] /= 2;
                        m128 = std::max({uabs128(d128[0]), uabs128(d128[1]), uabs128(d128[2])});
                    }
                    int64_t dx = (int64_t)d128[0], dy = (int64_t)d128[1], dz = (int64_t)d128[2];
                    if ((dx | dy | dz) == 0LL) {
                        /* Fallback to LINE vector: already oriented from canonical v_start -> v_end! */
                        BrepStepImpVec3 d{};
                        if (!xf.apply_dir_s6(ie.ax2.ax, d, err)) return false;
                        dx = d.x_s6; dy = d.y_s6; dz = d.z_s6;
                        clamp_dir_i64(dx, dy, dz);
                    }
                    if ((dx | dy | dz) == 0LL)
                        return fail(err, "degenerate zero-length LINE EDGE_CURVE #" + std::to_string(ec_id));
                    ce.frame.orig = p0;
                    ce.frame.ax = {dx, dy, dz};
                    ce.param0_s = 1000000ULL;
                } else if (ie.curve_kind == BREP_STEPIMP_K_CIRCLE) {
                    BrepStepImpAx2 ax2{};
                    if (!xf.apply_ax2(ie.ax2, ax2, err) || !sanitize_stepv3_frame(ax2, ce.frame, err)) return false;
                    if (ie.r1_s6 <= 0)
                        return fail(err, "CIRCLE edge has non-positive radius #" + std::to_string(ec_id));
                    ce.param0_s = (uint64_t)ie.r1_s6;
                } else if (ie.curve_kind == BREP_STEPIMP_K_ELLIPSE) {
                    BrepStepImpAx2 ax2{};
                    if (!xf.apply_ax2(ie.ax2, ax2, err) || !sanitize_stepv3_frame(ax2, ce.frame, err)) return false;
                    if (ie.r1_s6 <= 0 || ie.r2_s6 <= 0 || ie.r2_s6 > ie.r1_s6)
                        return fail(err, "ELLIPSE edge has invalid semi-axes #" + std::to_string(ec_id));
                    ce.param0_s = (uint64_t)ie.r1_s6;
                    ce.param1_s = (uint64_t)ie.r2_s6;
                } else if (ie.curve_kind == BREP_STEPIMP_K_BSPLINE_CURVE) {
                    StepImpBSplineCurve bsc{};
                    if (!parse_stepimp_bspline_curve(sc, crv_id, bsc, err)) return false;
                    if (!xf.is_identity) {
                        for (auto &cp : bsc.ctrl_pts_s6) {
                            if (!xf.apply_pt_s6(cp, cp, err)) return false;
                        }
                    }
                    /* Check StepExportV3 compatibility (deg 1..3, non-closed/non-self-int .F., strictly increasing S6 knots, S6 weights > 0). */
                    bool v3_ok = (bsc.deg >= 1u && bsc.deg <= 3u
                               && bsc.closed_tok == ".F." && bsc.self_int_tok == ".F.");
                    for (size_t k = 0; v3_ok && k + 1u < bsc.knots_s6.size(); k++) {
                        if (!(bsc.knots_s6[k] < bsc.knots_s6[k + 1u])) v3_ok = false;
                    }
                    if (v3_ok && bsc.is_rational) {
                        for (double w : bsc.weights) {
                            if (u6_round(w) == 0ULL) { v3_ok = false; break; }
                        }
                    }
                    if (!v3_ok) out.can_use_stepv3 = false;
                    ce.bs_curve_idx = (uint32_t)out.bs_curves.size();
                    out.bs_curves.push_back(std::move(bsc));
                } else {
                    return fail(err, "unsupported EDGE_CURVE curve kind=" + std::to_string(ie.curve_kind));
                }

                uint32_t eid = ce.geom_edge_id;
                out.edges.push_back(ce);
                out_rec = {eid, flipped};
                ec_map.emplace(ec_id, out_rec);
                return true;
            };

            for (uint32_t fi = 0; fi < sh.face_cnt; fi++) {
                const BrepStepImpFace &fc = sc.faces[(size_t)sh.face_start + fi];
                std::vector<uint32_t> fb_ids;
                uint32_t surf_ent_id = 0u, af_ss = 1u;
                if (!parse_stepimp_af_refs(sc, fc.entity_id, fb_ids, surf_ent_id, af_ss, err))
                    return false;

                CanonStepFace cf{};
                cf.face_id = (uint32_t)out.faces.size();
                cf.shell_id = out_shell_id;
                cf.surf_kind = fc.surf.kind;
                cf.orient = (af_ss != 0u) ? 1u : 0u;
                cf.loop_start = (uint32_t)out.loops.size();

                if (fc.surf.kind == BREP_STEPIMP_K_BSPLINE_SURFACE) {
                    StepImpBSplineSurf bss{};
                    if (!parse_stepimp_bspline_surf(sc, surf_ent_id, bss, err)) return false;
                    if (!xf.is_identity) {
                        for (auto &row : bss.ctrl_grid_s6)
                            for (auto &cp : row) {
                                if (!xf.apply_pt_s6(cp, cp, err)) return false;
                            }
                    }
                    cf.bs_surf_idx = (uint32_t)out.bs_surfs.size();
                    out.bs_surfs.push_back(std::move(bss));
                    out.can_use_stepv3 = false;
                } else {
                    BrepStepImpAx2 ax2{};
                    if (!xf.apply_ax2(fc.surf.ax2, ax2, err) || !sanitize_stepv3_frame(ax2, cf.frame, err))
                        return false;
                    if (fc.surf.kind == BREP_STEPIMP_K_PLANE) {
                        /* frame only */
                    } else if (fc.surf.kind == BREP_STEPIMP_K_CYLINDRICAL_SURFACE
                               || fc.surf.kind == BREP_STEPIMP_K_SPHERICAL_SURFACE) {
                        if (fc.surf.r1_s6 <= 0)
                            return fail(err, "cylinder/sphere surface has non-positive radius");
                        cf.r_major_s = (uint64_t)fc.surf.r1_s6;
                    } else if (fc.surf.kind == BREP_STEPIMP_K_CONICAL_SURFACE) {
                        if (fc.surf.r1_s6 < 0 || fc.surf.r2_s6 <= 0
                            || (uint64_t)fc.surf.r2_s6 > BREP_STEPV3_CONE_MAX_6)
                            return fail(err, "conical surface radius/semi-angle out of valid bounds");
                        cf.r_major_s = (uint64_t)fc.surf.r1_s6;
                        cf.r_minor_s = (uint64_t)fc.surf.r2_s6;
                    } else if (fc.surf.kind == BREP_STEPIMP_K_TOROIDAL_SURFACE) {
                        if (fc.surf.r1_s6 <= 0 || fc.surf.r2_s6 <= 0 || fc.surf.r2_s6 >= fc.surf.r1_s6)
                            return fail(err, "toroidal surface radii invalid or self-intersecting");
                        cf.r_major_s = (uint64_t)fc.surf.r1_s6;
                        cf.r_minor_s = (uint64_t)fc.surf.r2_s6;
                    } else {
                        return fail(err, "unsupported surface kind=" + std::to_string(fc.surf.kind));
                    }
                }

                uint32_t outer_cnt = 0u;
                for (uint32_t fb_id : fb_ids) {
                    uint32_t is_outer = 0u, el_id = 0u, fb_ori = 1u;
                    if (!parse_stepimp_fb_refs(sc, fb_id, is_outer, el_id, fb_ori, err)) return false;
                    if (is_outer) outer_cnt++;
                    if (outer_cnt > 1u)
                        return fail(err, "ADVANCED_FACE #" + std::to_string(fc.entity_id) + " has >1 FACE_OUTER_BOUND");

                    std::vector<uint32_t> oe_ids;
                    if (!parse_stepimp_el_refs(sc, el_id, oe_ids, err)) return false;

                    std::vector<std::pair<uint32_t, uint32_t>> loop_oes;
                    loop_oes.reserve(oe_ids.size());
                    for (uint32_t oe_id : oe_ids) {
                        uint32_t ec_id = 0u, oe_ori = 1u;
                        if (!parse_stepimp_oe_refs(sc, oe_id, ec_id, oe_ori, err)) return false;
                        loop_oes.emplace_back(ec_id, oe_ori);
                    }
                    /* Canonicalize FACE_BOUND .F. -> reverse wire & flip every OE orientation -> FACE_BOUND .T.! */
                    if (fb_ori == 0u) {
                        std::reverse(loop_oes.begin(), loop_oes.end());
                        for (auto &kv : loop_oes) kv.second = 1u - kv.second;
                    }

                    uint32_t lid = (uint32_t)out.loops.size();
                    uint32_t he_start = (uint32_t)out.hes.size();
                    uint32_t he_cnt = (uint32_t)loop_oes.size();
                    for (uint32_t k = 0; k < he_cnt; k++) {
                        EcRec erec{};
                        if (!get_edge(loop_oes[k].first, erec)) return false;
                        uint32_t sense = erec.flipped ? (1u - loop_oes[k].second) : loop_oes[k].second;
                        uint32_t hid = (uint32_t)out.hes.size();
                        uint32_t hnext = he_start + ((k + 1u < he_cnt) ? (k + 1u) : 0u);
                        uint32_t hprev = he_start + ((k == 0u) ? (he_cnt - 1u) : (k - 1u));
                        out.hes.push_back({erec.edge_id, sense, lid, UINT32_MAX, hnext, hprev, out_shell_id, 0u});
                        CanonStepEdge &ce = out.edges[erec.edge_id];
                        if (sense != 0u) {
                            if (ce.he_pos != UINT32_MAX)
                                return fail(err, "non-manifold duplicate positive half-edge on EDGE_CURVE #"
                                                     + std::to_string(loop_oes[k].first));
                            ce.he_pos = hid;
                        } else {
                            if (ce.he_neg != UINT32_MAX)
                                return fail(err, "non-manifold duplicate negative half-edge on EDGE_CURVE #"
                                                     + std::to_string(loop_oes[k].first));
                            ce.he_neg = hid;
                        }
                    }
                    /* Verify exact VERTEX_POINT loop closure! */
                    for (uint32_t k = 0; k < he_cnt; k++) {
                        const auto &h0 = out.hes[he_start + k];
                        const auto &h1 = out.hes[h0.next];
                        const auto &e0 = out.edges[h0.geom_edge_id];
                        const auto &e1 = out.edges[h1.geom_edge_id];
                        uint32_t v_end0 = h0.sense ? e0.v_end : e0.v_start;
                        uint32_t v_beg1 = h1.sense ? e1.v_start : e1.v_end;
                        if (v_end0 != v_beg1)
                            return fail(err, "open EDGE_LOOP vertex mismatch on ADVANCED_FACE #"
                                                 + std::to_string(fc.entity_id));
                    }
                    out.loops.push_back({he_start, he_cnt, is_outer, cf.face_id});
                }

                cf.loop_cnt = (uint32_t)out.loops.size() - cf.loop_start;
                out.faces.push_back(cf);
            }

            /* Wire & verify exact 2-manifold opposite-sense twins for every edge in this shell! */
            for (uint32_t ei = shell_edge_start; ei < (uint32_t)out.edges.size(); ei++) {
                const auto &ce = out.edges[ei];
                if (ce.he_pos == UINT32_MAX || ce.he_neg == UINT32_MAX || ce.he_pos == ce.he_neg)
                    return fail(err, "imported STEP shell is not watertight (unpaired boundary edge)");
                out.hes[ce.he_pos].twin = ce.he_neg;
                out.hes[ce.he_neg].twin = ce.he_pos;
            }

            uint32_t out_face_cnt = (uint32_t)out.faces.size() - out_face_start;
            out.shells.push_back({out_shell_id, out_solid_id, sh.is_void ? 1u : 0u, out_face_start, out_face_cnt, 0u, 0ULL});
        }

        uint32_t out_shell_cnt = (uint32_t)out.shells.size() - out_shell_start;
        out.solids.push_back({out_solid_id, out_shell_start, out_shell_cnt, 0u});
    }
    return true;
}

/* ============================================================================
 * 5. Verified StepVerify --strict Gate Helper
 * ============================================================================ */

inline bool verify_step_bytes_strict(const std::vector<uint8_t> &bytes, size_t hint_ents, std::string &err) {
    if (bytes.empty() || bytes.size() > BREP_STEPV_MAX_LEN)
        return fail(err, "STEP buffer empty or exceeds 64 MiB StepVerify bound");
    size_t scap = std::clamp<size_t>(std::max<size_t>(hint_ents * 2u + 4096u, 16384u),
                                     16384u, (size_t)BREP_STEPV_MAX_SLOTS);
    for (int a = 0; a < 7; a++) {
        std::vector<BrepStepVSlot> slots(scap);
        std::memset(slots.data(), 0, slots.size() * sizeof(BrepStepVSlot));
        BrepStepVerifyDesc vd{bytes.data(), bytes.size(), slots.data(), scap, BREP_STEPV_FLAG_STRICT, 999ULL};
        count_x64();
        uint64_t vrc = leanqbe_brep_step_verify_bytes(&vd);
        if (vrc == BREP_OK && vd.err_code == 0ULL) return true;
        if (vrc == BREP_ERR_CAPACITY && scap < (size_t)BREP_STEPV_MAX_SLOTS) {
            scap = std::min<size_t>(scap * 2u, (size_t)BREP_STEPV_MAX_SLOTS);
            continue;
        }
        return fail(err, "NativeBRepStepVerify --strict failed (rc=" + std::to_string(vrc)
                             + ", err=" + std::to_string(vd.err_code) + ")");
    }
    return fail(err, "NativeBRepStepVerify slot capacity exhausted");
}

/* ============================================================================
 * 6. Path A: Native Verified `StepExportV3` Backend (`S6` Full Precision!)
 * ============================================================================ */

inline bool emit_canon_scene_stepv3(const CanonStepScene &cs, uint64_t step_flags,
                                    std::vector<uint8_t> &out_bytes, std::string &err) {
    if (!cs.can_use_stepv3) return fail(err, "scene requires hybrid B-spline STEP exporter");
    std::vector<BrepStepV3CtrlPt> ctrl_pts;
    std::vector<BrepStepV3Knot>   knots;
    std::vector<BrepStepV3Edge>   v3_edges(cs.edges.size());
    for (size_t i = 0; i < cs.edges.size(); i++) {
        const auto &ce = cs.edges[i];
        BrepStepV3Edge &ve = v3_edges[i];
        ve = {};
        ve.geom_edge_id = ce.geom_edge_id;
        ve.v_start = ce.v_start;
        ve.v_end = ce.v_end;
        ve.he_pos = ce.he_pos;
        ve.he_neg = ce.he_neg;
        ve.frame = ce.frame;
        ve.param0_s = ce.param0_s;
        ve.param1_s = ce.param1_s;
        if (ce.curve_kind == BREP_STEPIMP_K_LINE) {
            ve.curve_kind = BREP_STEPV3_CURVE_LINE;
        } else if (ce.curve_kind == BREP_STEPIMP_K_CIRCLE) {
            ve.curve_kind = BREP_STEPV3_CURVE_CIRCLE;
        } else if (ce.curve_kind == BREP_STEPIMP_K_ELLIPSE) {
            ve.curve_kind = BREP_STEPV3_CURVE_ELLIPSE;
        } else if (ce.curve_kind == BREP_STEPIMP_K_BSPLINE_CURVE) {
            const auto &bsc = cs.bs_curves[ce.bs_curve_idx];
            ve.curve_kind = bsc.is_rational ? BREP_STEPV3_CURVE_RAT_BSPLINE : BREP_STEPV3_CURVE_BSPLINE;
            ve.bs_deg = bsc.deg;
            ve.bs_ctrl_st = (uint32_t)ctrl_pts.size();
            ve.bs_ctrl_cnt = (uint32_t)bsc.ctrl_pts_s6.size();
            for (size_t k = 0; k < bsc.ctrl_pts_s6.size(); k++) {
                uint64_t ws = bsc.is_rational ? u6_round(bsc.weights[k]) : 1000000ULL;
                ctrl_pts.push_back({{bsc.ctrl_pts_s6[k].x_s6, bsc.ctrl_pts_s6[k].y_s6, bsc.ctrl_pts_s6[k].z_s6}, ws});
            }
            ve.bs_knot_st = (uint32_t)knots.size();
            ve.bs_knot_cnt = (uint32_t)bsc.knots_s6.size();
            for (size_t k = 0; k < bsc.knots_s6.size(); k++) {
                knots.push_back({bsc.knots_s6[k], bsc.knot_mults[k]});
            }
        } else {
            return fail(err, "unsupported curve kind for StepExportV3");
        }
    }

    std::vector<BrepStepV3Face> v3_faces(cs.faces.size());
    for (size_t i = 0; i < cs.faces.size(); i++) {
        const auto &cf = cs.faces[i];
        BrepStepV3Face &vf = v3_faces[i];
        vf = {};
        vf.face_id = cf.face_id;
        vf.shell_id = cf.shell_id;
        vf.orient = cf.orient;
        vf.loop_start = cf.loop_start;
        vf.loop_cnt = cf.loop_cnt;
        vf.frame = cf.frame;
        vf.r_major_s = cf.r_major_s;
        vf.r_minor_s = cf.r_minor_s;
        switch (cf.surf_kind) {
            case BREP_STEPIMP_K_PLANE:               vf.surf_kind = BREP_STEPV3_SURF_PLANE; break;
            case BREP_STEPIMP_K_CYLINDRICAL_SURFACE: vf.surf_kind = BREP_STEPV3_SURF_CYLINDER; break;
            case BREP_STEPIMP_K_SPHERICAL_SURFACE:   vf.surf_kind = BREP_STEPV3_SURF_SPHERE; break;
            case BREP_STEPIMP_K_CONICAL_SURFACE:     vf.surf_kind = BREP_STEPV3_SURF_CONE; break;
            case BREP_STEPIMP_K_TOROIDAL_SURFACE:    vf.surf_kind = BREP_STEPV3_SURF_TORUS; break;
            default: return fail(err, "non-analytic surface in StepExportV3 path");
        }
    }

    const uint64_t v3_flags = ((step_flags & BREP_STEP_FLAG_AP242) ? BREP_STEPV3_FLAG_AP242 : BREP_STEPV3_FLAG_AP214)
                            | BREP_STEPV3_FLAG_SCALE6;
    BrepStepV3Desc desc{};
    desc.verts = cs.verts.data();          desc.n_verts = cs.verts.size();
    desc.ctrl_pts = ctrl_pts.empty() ? nullptr : ctrl_pts.data(); desc.n_ctrl_pts = ctrl_pts.size();
    desc.knots = knots.empty() ? nullptr : knots.data();          desc.n_knots = knots.size();
    desc.pcurve_pts = nullptr;             desc.n_pcurve_pts = 0ULL;
    desc.pcurves = nullptr;                desc.n_pcurves = 0ULL;
    desc.edges = v3_edges.data();          desc.n_edges = v3_edges.size();
    desc.hes = cs.hes.data();              desc.n_hes = cs.hes.size();
    desc.loops = cs.loops.data();          desc.n_loops = cs.loops.size();
    desc.faces = v3_faces.data();          desc.n_faces = v3_faces.size();
    desc.shells = cs.shells.data();        desc.n_shells = cs.shells.size();
    desc.solids = cs.solids.data();        desc.n_solids = cs.solids.size();
    desc.flags = v3_flags;

    size_t cap = std::max<size_t>(cs.hes.size() * 640u + ctrl_pts.size() * 96u + 32768u, 65536u);
    uint64_t out_len = 0ULL;
    for (int a = 0; a < 10; a++, cap *= 2u, out_len = 0ULL) {
        if (cap > (size_t)BREP_STEPV_MAX_LEN) cap = (size_t)BREP_STEPV_MAX_LEN;
        out_bytes.resize(cap);
        count_x64();
        uint64_t rc = leanqbe_brep_stepv3_export(&desc, out_bytes.data(), cap, &out_len);
        if (rc == BREP_STEPV3_OK && out_len > 100ULL && out_len <= cap) {
            out_bytes.resize((size_t)out_len);
            break;
        }
        if (rc != BREP_STEPV3_ERR_CAPACITY || cap == (size_t)BREP_STEPV_MAX_LEN)
            return fail(err, "NativeBRepStepExportV3 export failed (rc=" + std::to_string(rc) + ")");
    }
    if (!out_len) return fail(err, "NativeBRepStepExportV3 buffer exhausted");

    size_t est_ents = 24u + cs.verts.size() * 2u + ctrl_pts.size() + cs.edges.size() * 7u
                    + cs.hes.size() + cs.loops.size() * 2u + cs.faces.size() * 6u
                    + cs.shells.size() * 2u + cs.solids.size() + 4u;
    return verify_step_bytes_strict(out_bytes, est_ents, err);
}

/* ============================================================================
 * 7. Path B: Hybrid Analytic + Full B-Spline ISO 10303-21 Exporter
 *    (Header/Footer via Verified StepExport + Gated by `StepVerify --strict`!)
 * ============================================================================ */

inline void append_step_s6(std::string &s, int64_t v) {
    if (v == 0LL) { s += "0."; return; }
    uint64_t mag = (v < 0LL) ? (uint64_t)(-(v + 1LL)) + 1ULL : (uint64_t)v;
    if (v < 0LL) s.push_back('-');
    char buf[40];
    int n = std::snprintf(buf, sizeof(buf), "%llu.%06llu",
                          (unsigned long long)(mag / 1000000ULL),
                          (unsigned long long)(mag % 1000000ULL));
    if (n > 0) s.append(buf, (size_t)n);
}

inline void append_step_u6(std::string &s, uint64_t mag) {
    if (mag == 0ULL) { s += "0."; return; }
    char buf[40];
    int n = std::snprintf(buf, sizeof(buf), "%llu.%06llu",
                          (unsigned long long)(mag / 1000000ULL),
                          (unsigned long long)(mag % 1000000ULL));
    if (n > 0) s.append(buf, (size_t)n);
}

/* Locale-independent ISO 10303-21 Part 21:2002 high-precision REAL formatter.
 * Always emits '.' (never ','), normalizes -0.0 -> "0.", and uses uppercase 'E' scientific
 * notation for very small (< 1e-10) or very large (>= 1e12) nonzero magnitudes. */
inline void append_step_real_hi(std::string &s, double d) {
    if (!std::isfinite(d) || d == 0.0) { s += "0."; return; }
    const double ad = std::abs(d);
    char buf[64];
    if (ad < 1e-10 || ad >= 1e12) {
        auto res = std::to_chars(buf, buf + sizeof(buf), d, std::chars_format::scientific, 12);
        if (res.ec != std::errc()) { s += "0."; return; }
        std::string tok(buf, res.ptr);
        for (char &ch : tok) if (ch == 'e') ch = 'E';
        if (tok.find('.') == std::string::npos) {
            size_t ep = tok.find('E');
            if (ep != std::string::npos) tok.insert(ep, ".");
            else tok.push_back('.');
        }
        s += tok;
        return;
    }
    auto res = std::to_chars(buf, buf + sizeof(buf), d, std::chars_format::fixed, 12);
    if (res.ec != std::errc()) { s += "0."; return; }
    size_t n = (size_t)(res.ptr - buf);
    while (n > 2u && buf[n - 1u] == '0' && buf[n - 2u] != '.') n--;
    if ((n == 3u && buf[0] == '-' && buf[1] == '0' && buf[2] == '.')
        || (n == 4u && buf[0] == '-' && buf[1] == '0' && buf[2] == '.' && buf[3] == '0')) {
        s += "0.";
        return;
    }
    s.append(buf, n);
}

inline void append_step_vec3_s6(std::string &s, const BrepStepV3Vec3 &v) {
    s.push_back('(');
    append_step_s6(s, v.x_s); s.push_back(',');
    append_step_s6(s, v.y_s); s.push_back(',');
    append_step_s6(s, v.z_s);
    s.push_back(')');
}

inline bool emit_canon_scene_hybrid(const CanonStepScene &cs, uint64_t step_flags,
                                    std::vector<uint8_t> &out_bytes, std::string &err) {
    if (cs.verts.empty() || cs.edges.empty() || cs.hes.empty()
        || cs.loops.empty() || cs.faces.empty() || cs.shells.empty() || cs.solids.empty())
        return fail(err, "hybrid STEP export: empty scene tables");

    std::string s;
    s.reserve(cs.hes.size() * 320u + cs.bs_surfs.size() * 512u + 16384u);

    uint8_t hdr[2048]{};
    count_x64();
    uint64_t hlen = (step_flags & BREP_STEP_FLAG_AP242)
        ? leanqbe_brep_step_emit_header_ap242(hdr, sizeof(hdr), 0ULL)
        : leanqbe_brep_step_emit_header(hdr, sizeof(hdr), 0ULL);
    if (hlen == BREP_STEP_OVF || hlen > sizeof(hdr))
        return fail(err, "hybrid STEP header emit failed");
    s.append(reinterpret_cast<const char *>(hdr), (size_t)hlen);

    uint32_t nid = 20u;
    auto emit_cp = [&](const BrepStepV3Vec3 &pt) -> uint32_t {
        uint32_t id = nid++;
        s += '#'; s += std::to_string(id); s += "=CARTESIAN_POINT('',";
        append_step_vec3_s6(s, pt); s += ");\n";
        return id;
    };
    auto emit_dir = [&](const BrepStepV3Vec3 &d) -> uint32_t {
        uint32_t id = nid++;
        s += '#'; s += std::to_string(id); s += "=DIRECTION('',";
        append_step_vec3_s6(s, d); s += ");\n";
        return id;
    };
    auto emit_ax2 = [&](const BrepStepV3Frame &fr) -> uint32_t {
        uint32_t cp = emit_cp(fr.orig);
        uint32_t ax = emit_dir(fr.ax);
        uint32_t rf = emit_dir(fr.ref_dir);
        uint32_t id = nid++;
        s += '#'; s += std::to_string(id); s += "=AXIS2_PLACEMENT_3D('',#";
        s += std::to_string(cp); s += ",#"; s += std::to_string(ax);
        s += ",#"; s += std::to_string(rf); s += ");\n";
        return id;
    };

    /* 1. Emit VERTEX_POINTs */
    std::vector<uint32_t> vp_ids(cs.verts.size());
    for (size_t i = 0; i < cs.verts.size(); i++) {
        uint32_t cp = emit_cp(cs.verts[i].pt);
        uint32_t vp = nid++;
        s += '#'; s += std::to_string(vp); s += "=VERTEX_POINT('',#";
        s += std::to_string(cp); s += ");\n";
        vp_ids[i] = vp;
    }

    /* 2. Emit 3D curves & EDGE_CURVEs */
    std::vector<uint32_t> ec_ids(cs.edges.size());
    for (size_t i = 0; i < cs.edges.size(); i++) {
        const auto &ce = cs.edges[i];
        uint32_t crv = 0u;
        if (ce.curve_kind == BREP_STEPIMP_K_LINE) {
            uint32_t cp = emit_cp(cs.verts[ce.v_start].pt);
            uint32_t dr = emit_dir(ce.frame.ax);
            uint32_t vc = nid++;
            s += '#'; s += std::to_string(vc); s += "=VECTOR('',#";
            s += std::to_string(dr); s += ','; append_step_u6(s, ce.param0_s); s += ");\n";
            crv = nid++;
            s += '#'; s += std::to_string(crv); s += "=LINE('',#";
            s += std::to_string(cp); s += ",#"; s += std::to_string(vc); s += ");\n";
        } else if (ce.curve_kind == BREP_STEPIMP_K_CIRCLE) {
            uint32_t ax2 = emit_ax2(ce.frame);
            crv = nid++;
            s += '#'; s += std::to_string(crv); s += "=CIRCLE('',#";
            s += std::to_string(ax2); s += ','; append_step_u6(s, ce.param0_s); s += ");\n";
        } else if (ce.curve_kind == BREP_STEPIMP_K_ELLIPSE) {
            uint32_t ax2 = emit_ax2(ce.frame);
            crv = nid++;
            s += '#'; s += std::to_string(crv); s += "=ELLIPSE('',#";
            s += std::to_string(ax2); s += ','; append_step_u6(s, ce.param0_s);
            s += ','; append_step_u6(s, ce.param1_s); s += ");\n";
        } else if (ce.curve_kind == BREP_STEPIMP_K_BSPLINE_CURVE) {
            const auto &bsc = cs.bs_curves[ce.bs_curve_idx];
            std::vector<uint32_t> cids(bsc.ctrl_pts_s6.size());
            for (size_t k = 0; k < bsc.ctrl_pts_s6.size(); k++) {
                const auto &p = bsc.ctrl_pts_s6[k];
                cids[k] = emit_cp({p.x_s6, p.y_s6, p.z_s6});
            }
            crv = nid++;
            if (!bsc.is_rational) {
                s += '#'; s += std::to_string(crv); s += "=B_SPLINE_CURVE_WITH_KNOTS('',";
                s += std::to_string(bsc.deg); s += ",(";
                for (size_t k = 0; k < cids.size(); k++) { if (k) s += ','; s += '#'; s += std::to_string(cids[k]); }
                s += "),"; s += bsc.curve_form; s += ',';
                s += bsc.closed_tok; s += ',';
                s += bsc.self_int_tok; s += ",(";
                for (size_t k = 0; k < bsc.knot_mults.size(); k++) { if (k) s += ','; s += std::to_string(bsc.knot_mults[k]); }
                s += "),(";
                for (size_t k = 0; k < bsc.knots_d.size(); k++) { if (k) s += ','; append_step_real_hi(s, bsc.knots_d[k]); }
                s += "),"; s += bsc.knot_spec; s += ");\n";
            } else {
                /* Strictly ASCII-sorted complex entity for StepVerify --strict! */
                s += '#'; s += std::to_string(crv); s += "=(BOUNDED_CURVE()B_SPLINE_CURVE(";
                s += std::to_string(bsc.deg); s += ",(";
                for (size_t k = 0; k < cids.size(); k++) { if (k) s += ','; s += '#'; s += std::to_string(cids[k]); }
                s += "),"; s += bsc.curve_form; s += ',';
                s += bsc.closed_tok; s += ',';
                s += bsc.self_int_tok; s += ")B_SPLINE_CURVE_WITH_KNOTS((";
                for (size_t k = 0; k < bsc.knot_mults.size(); k++) { if (k) s += ','; s += std::to_string(bsc.knot_mults[k]); }
                s += "),(";
                for (size_t k = 0; k < bsc.knots_d.size(); k++) { if (k) s += ','; append_step_real_hi(s, bsc.knots_d[k]); }
                s += "),"; s += bsc.knot_spec;
                s += ")CURVE()GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_CURVE((";
                for (size_t k = 0; k < bsc.weights.size(); k++) { if (k) s += ','; append_step_real_hi(s, bsc.weights[k]); }
                s += "))REPRESENTATION_ITEM(''));\n";
            }
        } else {
            return fail(err, "hybrid STEP export: unsupported curve kind");
        }
        uint32_t ec = nid++;
        s += '#'; s += std::to_string(ec); s += "=EDGE_CURVE('',#";
        s += std::to_string(vp_ids[ce.v_start]); s += ",#";
        s += std::to_string(vp_ids[ce.v_end]); s += ",#";
        s += std::to_string(crv); s += ",.T.);\n";
        ec_ids[i] = ec;
    }

    /* 3. Emit ORIENTED_EDGEs */
    std::vector<uint32_t> oe_ids(cs.hes.size());
    for (size_t i = 0; i < cs.hes.size(); i++) {
        const auto &he = cs.hes[i];
        uint32_t oe = nid++;
        s += '#'; s += std::to_string(oe); s += "=ORIENTED_EDGE('',*,*,#";
        s += std::to_string(ec_ids[he.geom_edge_id]); s += ',';
        s += (he.sense ? ".T." : ".F."); s += ");\n";
        oe_ids[i] = oe;
    }

    /* 4. Emit EDGE_LOOPs & FACE_OUTER_BOUND/FACE_BOUNDs */
    std::vector<uint32_t> fb_ids(cs.loops.size());
    for (size_t i = 0; i < cs.loops.size(); i++) {
        const auto &lp = cs.loops[i];
        uint32_t el = nid++;
        s += '#'; s += std::to_string(el); s += "=EDGE_LOOP('',(";
        for (uint32_t k = 0; k < lp.he_cnt; k++) {
            if (k) s += ',';
            s += '#'; s += std::to_string(oe_ids[lp.he_start + k]);
        }
        s += "));\n";
        uint32_t fb = nid++;
        s += '#'; s += std::to_string(fb);
        s += (lp.is_outer ? "=FACE_OUTER_BOUND('',#" : "=FACE_BOUND('',#");
        s += std::to_string(el); s += ",.T.);\n";
        fb_ids[i] = fb;
    }

    /* 5. Emit surfaces & ADVANCED_FACEs */
    std::vector<uint32_t> af_ids(cs.faces.size());
    for (size_t i = 0; i < cs.faces.size(); i++) {
        const auto &cf = cs.faces[i];
        uint32_t sf = 0u;
        if (cf.surf_kind == BREP_STEPIMP_K_PLANE) {
            uint32_t ax2 = emit_ax2(cf.frame);
            sf = nid++;
            s += '#'; s += std::to_string(sf); s += "=PLANE('',#"; s += std::to_string(ax2); s += ");\n";
        } else if (cf.surf_kind == BREP_STEPIMP_K_CYLINDRICAL_SURFACE) {
            uint32_t ax2 = emit_ax2(cf.frame);
            sf = nid++;
            s += '#'; s += std::to_string(sf); s += "=CYLINDRICAL_SURFACE('',#";
            s += std::to_string(ax2); s += ','; append_step_u6(s, cf.r_major_s); s += ");\n";
        } else if (cf.surf_kind == BREP_STEPIMP_K_SPHERICAL_SURFACE) {
            uint32_t ax2 = emit_ax2(cf.frame);
            sf = nid++;
            s += '#'; s += std::to_string(sf); s += "=SPHERICAL_SURFACE('',#";
            s += std::to_string(ax2); s += ','; append_step_u6(s, cf.r_major_s); s += ");\n";
        } else if (cf.surf_kind == BREP_STEPIMP_K_CONICAL_SURFACE) {
            uint32_t ax2 = emit_ax2(cf.frame);
            sf = nid++;
            s += '#'; s += std::to_string(sf); s += "=CONICAL_SURFACE('',#";
            s += std::to_string(ax2); s += ','; append_step_u6(s, cf.r_major_s);
            s += ','; append_step_u6(s, cf.r_minor_s); s += ");\n";
        } else if (cf.surf_kind == BREP_STEPIMP_K_TOROIDAL_SURFACE) {
            uint32_t ax2 = emit_ax2(cf.frame);
            sf = nid++;
            s += '#'; s += std::to_string(sf); s += "=TOROIDAL_SURFACE('',#";
            s += std::to_string(ax2); s += ','; append_step_u6(s, cf.r_major_s);
            s += ','; append_step_u6(s, cf.r_minor_s); s += ");\n";
        } else if (cf.surf_kind == BREP_STEPIMP_K_BSPLINE_SURFACE) {
            const auto &bss = cs.bs_surfs[cf.bs_surf_idx];
            const size_t nu = bss.ctrl_grid_s6.size();
            const size_t nv = bss.ctrl_grid_s6[0].size();
            std::vector<std::vector<uint32_t>> cgrid(nu, std::vector<uint32_t>(nv));
            for (size_t r = 0; r < nu; r++) {
                for (size_t c = 0; c < nv; c++) {
                    const auto &p = bss.ctrl_grid_s6[r][c];
                    cgrid[r][c] = emit_cp({p.x_s6, p.y_s6, p.z_s6});
                }
            }
            sf = nid++;
            if (!bss.is_rational) {
                s += '#'; s += std::to_string(sf); s += "=B_SPLINE_SURFACE_WITH_KNOTS('',";
                s += std::to_string(bss.deg_u); s += ','; s += std::to_string(bss.deg_v); s += ",(";
                for (size_t r = 0; r < nu; r++) {
                    s += (r ? ",(" : "(");
                    for (size_t c = 0; c < nv; c++) { if (c) s += ','; s += '#'; s += std::to_string(cgrid[r][c]); }
                    s += ')';
                }
                s += "),"; s += bss.surf_form; s += ',';
                s += bss.u_closed_tok; s += ',';
                s += bss.v_closed_tok; s += ',';
                s += bss.self_int_tok; s += ",(";
                for (size_t k = 0; k < bss.u_mults.size(); k++) { if (k) s += ','; s += std::to_string(bss.u_mults[k]); }
                s += "),(";
                for (size_t k = 0; k < bss.v_mults.size(); k++) { if (k) s += ','; s += std::to_string(bss.v_mults[k]); }
                s += "),(";
                for (size_t k = 0; k < bss.u_knots_d.size(); k++) { if (k) s += ','; append_step_real_hi(s, bss.u_knots_d[k]); }
                s += "),(";
                for (size_t k = 0; k < bss.v_knots_d.size(); k++) { if (k) s += ','; append_step_real_hi(s, bss.v_knots_d[k]); }
                s += "),"; s += bss.knot_spec; s += ");\n";
            } else {
                /* Strictly ASCII-sorted complex entity for StepVerify --strict! */
                s += '#'; s += std::to_string(sf); s += "=(BOUNDED_SURFACE()B_SPLINE_SURFACE(";
                s += std::to_string(bss.deg_u); s += ','; s += std::to_string(bss.deg_v); s += ",(";
                for (size_t r = 0; r < nu; r++) {
                    s += (r ? ",(" : "(");
                    for (size_t c = 0; c < nv; c++) { if (c) s += ','; s += '#'; s += std::to_string(cgrid[r][c]); }
                    s += ')';
                }
                s += "),"; s += bss.surf_form; s += ',';
                s += bss.u_closed_tok; s += ',';
                s += bss.v_closed_tok; s += ',';
                s += bss.self_int_tok; s += ")B_SPLINE_SURFACE_WITH_KNOTS((";
                for (size_t k = 0; k < bss.u_mults.size(); k++) { if (k) s += ','; s += std::to_string(bss.u_mults[k]); }
                s += "),(";
                for (size_t k = 0; k < bss.v_mults.size(); k++) { if (k) s += ','; s += std::to_string(bss.v_mults[k]); }
                s += "),(";
                for (size_t k = 0; k < bss.u_knots_d.size(); k++) { if (k) s += ','; append_step_real_hi(s, bss.u_knots_d[k]); }
                s += "),(";
                for (size_t k = 0; k < bss.v_knots_d.size(); k++) { if (k) s += ','; append_step_real_hi(s, bss.v_knots_d[k]); }
                s += "),"; s += bss.knot_spec;
                s += ")GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_SURFACE((";
                for (size_t r = 0; r < nu; r++) {
                    s += (r ? ",(" : "(");
                    for (size_t c = 0; c < nv; c++) { if (c) s += ','; append_step_real_hi(s, bss.weights[r][c]); }
                    s += ')';
                }
                s += "))REPRESENTATION_ITEM('')SURFACE());\n";
            }
        } else {
            return fail(err, "hybrid STEP export: unsupported surface kind");
        }
        uint32_t af = nid++;
        s += '#'; s += std::to_string(af); s += "=ADVANCED_FACE('',(";
        for (uint32_t k = 0; k < cf.loop_cnt; k++) {
            if (k) s += ',';
            s += '#'; s += std::to_string(fb_ids[cf.loop_start + k]);
        }
        s += "),#"; s += std::to_string(sf); s += ','; s += (cf.orient ? ".T." : ".F."); s += ");\n";
        af_ids[i] = af;
    }

    /* 6. Emit CLOSED_SHELLs & void ORIENTED_CLOSED_SHELLs (.F., AIC 514 WR5) */
    std::vector<uint32_t> cs_ids(cs.shells.size());
    std::vector<uint32_t> ocs_ids(cs.shells.size(), 0u);
    for (size_t i = 0; i < cs.shells.size(); i++) {
        const auto &sh = cs.shells[i];
        uint32_t csid = nid++;
        s += '#'; s += std::to_string(csid); s += "=CLOSED_SHELL('',(";
        for (uint32_t k = 0; k < sh.face_cnt; k++) {
            if (k) s += ',';
            s += '#'; s += std::to_string(af_ids[sh.face_start + k]);
        }
        s += "));\n";
        cs_ids[i] = csid;
        if (sh.is_void) {
            uint32_t ocs = nid++;
            s += '#'; s += std::to_string(ocs); s += "=ORIENTED_CLOSED_SHELL('',*,#";
            s += std::to_string(csid); s += ",.F.);\n";
            ocs_ids[i] = ocs;
        }
    }

    /* 7. Emit MANIFOLD_SOLID_BREP / BREP_WITH_VOIDS & Multi-Solid ABSR + SDR */
    std::vector<uint32_t> solid_ids(cs.solids.size());
    for (size_t i = 0; i < cs.solids.size(); i++) {
        const auto &sol = cs.solids[i];
        uint32_t sid = nid++;
        if (sol.shell_cnt == 1u) {
            s += '#'; s += std::to_string(sid); s += "=MANIFOLD_SOLID_BREP('solid_";
            s += std::to_string(i); s += "',#"; s += std::to_string(cs_ids[sol.shell_start]); s += ");\n";
        } else {
            s += '#'; s += std::to_string(sid); s += "=BREP_WITH_VOIDS('solid_";
            s += std::to_string(i); s += "',#"; s += std::to_string(cs_ids[sol.shell_start]); s += ",(";
            for (uint32_t k = 1u; k < sol.shell_cnt; k++) {
                if (k > 1u) s += ',';
                s += '#'; s += std::to_string(ocs_ids[sol.shell_start + k]);
            }
            s += "));\n";
        }
        solid_ids[i] = sid;
    }

    uint32_t absr = nid++;
    s += '#'; s += std::to_string(absr); s += "=ADVANCED_BREP_SHAPE_REPRESENTATION('',(#17";
    for (uint32_t sid : solid_ids) { s += ",#"; s += std::to_string(sid); }
    s += "),#13);\n";
    uint32_t sdr = nid++;
    s += '#'; s += std::to_string(sdr); s += "=SHAPE_DEFINITION_REPRESENTATION(#8,#";
    s += std::to_string(absr); s += ");\n";

    uint8_t ftr[64]{};
    count_x64();
    uint64_t flen = leanqbe_brep_step_emit_footer(ftr, sizeof(ftr), 0ULL);
    if (flen == BREP_STEP_OVF || flen > sizeof(ftr))
        return fail(err, "hybrid STEP footer emit failed");
    s.append(reinterpret_cast<const char *>(ftr), (size_t)flen);

    out_bytes.assign(s.begin(), s.end());
    return verify_step_bytes_strict(out_bytes, (size_t)sdr + 64u, err);
}

/* ============================================================================
 * 8. Public Round-Trip & Multi-Solid Assembly APIs
 * ============================================================================ */

/* Export a single imported STEP solid at full native S6 (`1e-6` mm) precision.
 * Uses verified `NativeBRepStepExportV3` directly for all analytic/deg<=3-curve solids,
 * and verified-header + `StepVerify --strict`-gated hybrid ISO 10303-21 writer for
 * solids containing `B_SPLINE_SURFACE_WITH_KNOTS` or degree > 3 B-spline curves! */
inline bool export_imported_step_solid_v3_bytes(const StrictImportedStepScene &sc,
                                                uint32_t solid_idx, uint64_t step_flags,
                                                std::vector<uint8_t> &out_bytes, std::string &err) {
    CanonStepScene cs{};
    if (!extract_stepimp_solids_canon(sc, {solid_idx}, cs, err)) return false;
    return cs.can_use_stepv3
        ? emit_canon_scene_stepv3(cs, step_flags, out_bytes, err)
        : emit_canon_scene_hybrid(cs, step_flags, out_bytes, err);
}

inline bool export_imported_step_solid_v3_file(const StrictImportedStepScene &sc,
                                               uint32_t solid_idx,
                                               const std::filesystem::path &path,
                                               uint64_t step_flags, std::string &err) {
    std::vector<uint8_t> bytes;
    return export_imported_step_solid_v3_bytes(sc, solid_idx, step_flags, bytes, err)
        && write_bytes_atomic(path, bytes.data(), bytes.size(), err);
}

} // namespace dune3d::vkstrict
