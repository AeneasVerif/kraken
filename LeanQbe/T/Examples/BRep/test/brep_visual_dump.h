// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
//
// Zero-overhead visual-inspection JSON exporter for all B-Rep test suites.
// Activated ONLY when environment variable `BREP_RENDER_DIR` is non-empty;
// returns immediately with zero heap allocations when unset.

#ifndef BREP_VISUAL_DUMP_H
#define BREP_VISUAL_DUMP_H

#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <sys/stat.h>
#include <vector>

extern "C" {
#include "brep_exact_core.h"
}

namespace brep_vis {

struct Tri {
    double a[3];
    double b[3];
    double c[3];
    uint32_t face;
};

struct Edge {
    double a[3];
    double b[3];
};

struct Model {
    bool present = false;
    std::string status;
    std::string note;
    double volume = 0.0;
    int faces = 0;
    int sheets = 0;
    int broken_count = 0;
    bool leaks = false;
    bool inters = false;
    bool cert_ok = false;
    uint64_t x64_calls = 0;
    std::vector<Tri> tris;
    std::vector<Edge> feat_edges;
    std::vector<Edge> broken_edges;
    std::vector<Edge> ghost_edges;
};

inline const char *render_dir() {
    const char *d = std::getenv("BREP_RENDER_DIR");
    return (d && d[0] != '\0') ? d : nullptr;
}

inline bool enabled() { return render_dir() != nullptr; }

inline void capture_exact(Model &out, const BrepShell &sh, const BrepMeshOut *mesh_opt,
                          const char *status, double vol, bool cert_ok, bool leaks,
                          uint64_t x64_calls, const char *note = "") {
    if (!enabled()) return;
    out.present = true;
    out.status = status ? status : "PASS";
    out.note = note ? note : "";
    out.volume = vol;
    out.faces = (int)sh.n_faces;
    out.sheets = (int)sh.n_sheets;
    out.broken_count = 0;
    out.leaks = leaks;
    out.inters = false;
    out.cert_ok = cert_ok;
    out.x64_calls = x64_calls;
    out.tris.clear();
    out.feat_edges.clear();

    for (u32 i = 0; i < sh.n_gcurves; i++) {
        const BrepGeomCurve &gc = sh.gcurves[i];
        if (gc.is_pole || !gc.pts_xyz || gc.n_pts < 2u) continue;
        for (u32 k = 0; k + 1u < gc.n_pts; k++) {
            Edge e;
            e.a[0] = gc.pts_xyz[k * 3u + 0];
            e.a[1] = gc.pts_xyz[k * 3u + 1];
            e.a[2] = gc.pts_xyz[k * 3u + 2];
            e.b[0] = gc.pts_xyz[(k + 1u) * 3u + 0];
            e.b[1] = gc.pts_xyz[(k + 1u) * 3u + 1];
            e.b[2] = gc.pts_xyz[(k + 1u) * 3u + 2];
            out.feat_edges.push_back(e);
        }
    }

    BrepMeshOut tmp{};
    const BrepMeshOut *mp = mesh_opt;
    if (!mp) {
        brep_mesh_init(&tmp);
        brep_export_mesh(nullptr, &tmp, &sh, 12u, 0ULL);
        mp = &tmp;
    }
    out.tris.reserve(mp->n_tris);
    for (u32 t = 0; t < mp->n_tris; t++) {
        const BrepTri &bt = mp->tris[t];
        Tri tr;
        for (int k = 0; k < 3; k++) {
            tr.a[k] = bt.a[k];
            tr.b[k] = bt.b[k];
            tr.c[k] = bt.c[k];
        }
        tr.face = bt.face_id;
        out.tris.push_back(tr);
    }
    if (!mesh_opt) brep_mesh_free(&tmp);
}

inline void write_json_str(std::FILE *fp, const char *s) {
    std::fputc('"', fp);
    if (s) {
        for (const char *p = s; *p; p++) {
            if (*p == '"' || *p == '\\') { std::fputc('\\', fp); std::fputc(*p, fp); }
            else if (*p == '\n') { std::fputs("\\n", fp); }
            else if (*p == '\r') { std::fputs("\\r", fp); }
            else if (*p == '\t') { std::fputs("\\t", fp); }
            else { std::fputc(*p, fp); }
        }
    }
    std::fputc('"', fp);
}

inline double finite_or_zero(double v) { return std::isfinite(v) ? v : 0.0; }

inline void write_edges_json(std::FILE *fp, const std::vector<Edge> &edges) {
    std::fputc('[', fp);
    for (size_t i = 0; i < edges.size(); i++) {
        if (i) std::fputc(',', fp);
        const Edge &e = edges[i];
        std::fprintf(fp, "[%.6g,%.6g,%.6g,%.6g,%.6g,%.6g]",
                     finite_or_zero(e.a[0]), finite_or_zero(e.a[1]), finite_or_zero(e.a[2]),
                     finite_or_zero(e.b[0]), finite_or_zero(e.b[1]), finite_or_zero(e.b[2]));
    }
    std::fputc(']', fp);
}

inline void write_model_json(std::FILE *fp, const Model &m) {
    std::fputs("{\"status\":", fp); write_json_str(fp, m.status.c_str());
    std::fputs(",\"note\":", fp); write_json_str(fp, m.note.c_str());
    std::fprintf(fp, ",\"vol\":%.8g,\"faces\":%d,\"sheets\":%d,\"broken_count\":%d"
                     ",\"leaks\":%s,\"inters\":%s,\"cert_ok\":%s,\"x64_calls\":%llu,\"tris\":[",
                 finite_or_zero(m.volume), m.faces, m.sheets, m.broken_count,
                 m.leaks ? "true" : "false", m.inters ? "true" : "false",
                 m.cert_ok ? "true" : "false", (unsigned long long)m.x64_calls);
    for (size_t i = 0; i < m.tris.size(); i++) {
        if (i) std::fputc(',', fp);
        const Tri &t = m.tris[i];
        std::fprintf(fp, "[%.6g,%.6g,%.6g,%.6g,%.6g,%.6g,%.6g,%.6g,%.6g,%u]",
                     finite_or_zero(t.a[0]), finite_or_zero(t.a[1]), finite_or_zero(t.a[2]),
                     finite_or_zero(t.b[0]), finite_or_zero(t.b[1]), finite_or_zero(t.b[2]),
                     finite_or_zero(t.c[0]), finite_or_zero(t.c[1]), finite_or_zero(t.c[2]),
                     t.face);
    }
    std::fputs("],\"feat_edges\":", fp);   write_edges_json(fp, m.feat_edges);
    std::fputs(",\"broken_edges\":", fp);  write_edges_json(fp, m.broken_edges);
    std::fputs(",\"ghost_edges\":", fp);   write_edges_json(fp, m.ghost_edges);
    std::fputc('}', fp);
}

inline void write_case_json(const char *suite, const char *id, const char *title,
                            double exact_vol, const Model &ex, const Model *ss_opt = nullptr) {
    const char *dir = render_dir();
    if (!dir || !id) return;
    mkdir(dir, 0755);
    std::string fname;
    for (const char *p = id; *p; p++) {
        char c = *p;
        if (c == '/' || c == '\\' || c == ' ') fname.push_back('_');
        else fname.push_back(c);
    }
    std::string path = std::string(dir) + "/" + fname + ".json";
    std::FILE *fp = std::fopen(path.c_str(), "w");
    if (!fp) return;
    bool has_ss = (ss_opt != nullptr && ss_opt->present);
    std::fputs("{\"suite\":", fp); write_json_str(fp, suite ? suite : "brep");
    std::fputs(",\"id\":", fp); write_json_str(fp, id);
    std::fputs(",\"title\":", fp); write_json_str(fp, title ? title : id);
    std::fprintf(fp, ",\"exact_vol\":%.8g,\"has_ss\":%s,\"ex\":",
                 finite_or_zero(exact_vol), has_ss ? "true" : "false");
    write_model_json(fp, ex);
    if (has_ss) {
        std::fputs(",\"ss\":", fp);
        write_model_json(fp, *ss_opt);
    }
    std::fputs("}\n", fp);
    std::fclose(fp);
}

} // namespace brep_vis

#endif // BREP_VISUAL_DUMP_H
