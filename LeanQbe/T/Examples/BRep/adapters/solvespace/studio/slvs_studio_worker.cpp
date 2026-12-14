// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Licensed under the Apache License, Version 2.0 (the "License");
// You may obtain a copy of the License at
//     http://www.apache.org/licenses/LICENSE-2.0
//-----------------------------------------------------------------------------
// Headless persistent JSON-lines SolveSpace + Verified B-Rep studio worker.
// Protocol (stdin -> stdout, one line per request/response):
//   LOAD <verified 0|1> <path>
//   TOGGLE <verified 0|1>
//   DRAG <constraint_id_uint32> <new_val_double>
//   RESET
//   QUIT
//-----------------------------------------------------------------------------
#include "solvespace.h"
#include "verified_brep/cag_bridge.h"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <unistd.h>
#include <vector>

using namespace SolveSpace;

namespace {

static std::string json_escape(const std::string &s) {
    std::string out;
    out.reserve(s.size() + 8);
    for(unsigned char c : s) {
        switch(c) {
            case '\"': out += "\\\""; break;
            case '\\': out += "\\\\"; break;
            case '\n': out += "\\n";  break;
            case '\r': out += "\\r";  break;
            case '\t': out += "\\t";  break;
            default:
                if(c < 0x20) {
                    char buf[8];
                    snprintf(buf, sizeof(buf), "\\u%04x", c);
                    out += buf;
                } else {
                    out.push_back((char)c);
                }
        }
    }
    return out;
}

static const char *group_type_name(Group::Type t) {
    switch(t) {
        case Group::Type::DRAWING_3D:        return "DRAWING_3D";
        case Group::Type::DRAWING_WORKPLANE: return "SKETCH";
        case Group::Type::EXTRUDE:           return "EXTRUDE";
        case Group::Type::LATHE:             return "LATHE";
        case Group::Type::REVOLVE:           return "REVOLVE";
        case Group::Type::HELIX:             return "HELIX";
        case Group::Type::ROTATE:            return "ROTATE";
        case Group::Type::TRANSLATE:         return "TRANSLATE";
        case Group::Type::LINKED:            return "LINKED";
    }
    return "OTHER";
}

static const char *combine_name(Group::CombineAs c) {
    switch(c) {
        case Group::CombineAs::UNION:        return "UNION";
        case Group::CombineAs::DIFFERENCE:   return "DIFFERENCE";
        case Group::CombineAs::INTERSECTION: return "INTERSECTION";
        case Group::CombineAs::ASSEMBLE:     return "ASSEMBLE";
    }
    return "UNION";
}

static const char *constraint_type_name(Constraint::Type t) {
    switch(t) {
        case Constraint::Type::PT_PT_DISTANCE:    return "PT_PT_DISTANCE";
        case Constraint::Type::DIAMETER:          return "DIAMETER";
        case Constraint::Type::ANGLE:             return "ANGLE";
        case Constraint::Type::PT_LINE_DISTANCE:  return "PT_LINE_DISTANCE";
        case Constraint::Type::PT_PLANE_DISTANCE: return "PT_PLANE_DISTANCE";
        case Constraint::Type::PT_FACE_DISTANCE:  return "PT_FACE_DISTANCE";
        default:                                  return "OTHER";
    }
}

static bool is_draggable_constraint(const Constraint &c) {
    if(c.reference) return false;
    switch(c.type) {
        case Constraint::Type::PT_PT_DISTANCE:
        case Constraint::Type::DIAMETER:
        case Constraint::Type::ANGLE:
        case Constraint::Type::PT_LINE_DISTANCE:
        case Constraint::Type::PT_PLANE_DISTANCE:
        case Constraint::Type::PT_FACE_DISTANCE:
            return std::isfinite(c.valA) && std::fabs(c.valA) > 1e-6;
        default:
            return false;
    }
}

static void emit_json_state(FILE *out, const std::string &current_file, double eval_ms) {
    Group *act = SK.group.FindByIdNoOops(SS.GW.activeGroup);
    if(!act && !SK.groupOrder.IsEmpty()) {
        act = SK.GetGroup(*SK.groupOrder.Last());
    }
    if(!act) {
        fprintf(out, "{\"ok\":false,\"error\":\"no_active_group\"}\n");
        fflush(out);
        return;
    }
    act->GenerateDisplayItems();
    SMesh *m = &act->displayMesh;

    // Run SKdNode leak & self-intersection check
    SEdgeList naked = {};
    bool has_inters = false, has_leaks = false;
    if(!m->IsEmpty()) {
        SKdNode::From(m)->MakeCertainEdgesInto(&naked, EdgeKind::NAKED_OR_SELF_INTER,
                                               /*coplanarIsInter=*/true, &has_inters, &has_leaks);
    }

    double vol = m->IsEmpty() ? 0.0 : m->CalculateVolume();
    Vector bmin = {0, 0, 0}, bmax = {0, 0, 0};
    if(!m->IsEmpty()) {
        bmin = {VERY_POSITIVE, VERY_POSITIVE, VERY_POSITIVE};
        bmax = {VERY_NEGATIVE, VERY_NEGATIVE, VERY_NEGATIVE};
        m->GetBounding(&bmax, &bmin);
    }

    std::string status = act->verifiedStatus;
    if(status.empty()) {
        status = SS.useVerifiedBrep ? "FALLBACK (no_solid)" : "UPSTREAM (disabled)";
    }
    bool is_verified    = (status.rfind("VERIFIED", 0) == 0);
    bool is_fail_closed = (status.rfind("FAIL_CLOSED", 0) == 0);

    std::ostringstream js;
    js.precision(6);
    js << std::fixed;
    js << "{\"ok\":true";
    js << ",\"file\":\"" << json_escape(current_file) << "\"";
    js << ",\"verified_enabled\":" << (SS.useVerifiedBrep ? "true" : "false");
    js << ",\"eval_ms\":" << eval_ms;
    js << ",\"status\":\"" << json_escape(status) << "\"";
    js << ",\"is_verified\":" << (is_verified ? "true" : "false");
    js << ",\"is_fail_closed\":" << (is_fail_closed ? "true" : "false");
    js << ",\"volume\":" << vol;
    js << ",\"n_tris\":" << m->l.n;
    js << ",\"n_surfaces\":" << act->runningShell.surface.n;
    js << ",\"n_brep_faces\":" << ((act->runningBrep && act->runningBrep->initialized) ? act->runningBrep->sh.n_faces : 0u);
    js << ",\"n_leaks\":" << naked.l.n;
    js << ",\"has_leaks\":" << (has_leaks ? "true" : "false");
    js << ",\"has_inters\":" << (has_inters ? "true" : "false");
    js << ",\"bbox\":[" << bmin.x << "," << bmin.y << "," << bmin.z << ","
                        << bmax.x << "," << bmax.y << "," << bmax.z << "]";

    // Groups summary
    js << ",\"groups\":[";
    bool first = true;
    for(hGroup hg : SK.groupOrder) {
        Group *g = SK.GetGroup(hg);
        if(!first) js << ",";
        first = false;
        js << "{\"id\":" << g->h.v
           << ",\"name\":\"" << json_escape(g->name) << "\""
           << ",\"type\":\"" << group_type_name(g->type) << "\""
           << ",\"combine\":\"" << combine_name(g->meshCombine) << "\""
           << ",\"status\":\"" << json_escape(g->verifiedStatus) << "\""
           << ",\"is_fail_closed\":" << ((g->verifiedStatus.rfind("FAIL_CLOSED", 0) == 0) ? "true" : "false")
           << ",\"boolean_failed\":" << (g->booleanFailed ? "true" : "false")
           << "}";
    }
    js << "]";

    // Auto-discovered draggable driven constraints
    js << ",\"constraints\":[";
    first = true;
    for(const Constraint &c : SK.constraint) {
        if(!is_draggable_constraint(c)) continue;
        Group *cg = SK.group.FindByIdNoOops(c.group);
        double v = c.valA;
        double vmin, vmax, step;
        if(c.type == Constraint::Type::ANGLE) {
            vmin = std::max(5.0, v - 45.0);
            vmax = std::min(175.0, v + 45.0);
            step = 1.0;
        } else {
            double mag = std::fabs(v);
            if(v > 0) {
                vmin = std::max(mag * 0.4, 0.5);
                vmax = mag * 1.8;
            } else {
                vmin = v * 1.8;
                vmax = v * 0.4;
            }
            step = std::max(mag * 0.01, 0.1);
        }
        std::string gname = cg ? cg->name : "";
        char lbl[160];
        snprintf(lbl, sizeof(lbl), "%s [%s #%u]",
                 constraint_type_name(c.type), gname.c_str(), c.h.v);
        if(!first) js << ",";
        first = false;
        js << "{\"id\":" << c.h.v
           << ",\"type\":\"" << constraint_type_name(c.type) << "\""
           << ",\"label\":\"" << json_escape(lbl) << "\""
           << ",\"group_id\":" << c.group.v
           << ",\"group_name\":\"" << json_escape(gname) << "\""
           << ",\"value\":" << v
           << ",\"min\":" << vmin
           << ",\"max\":" << vmax
           << ",\"step\":" << step
           << "}";
    }
    js << "]";

    // Collect distinct face hEntities present on displayMesh for click-to-inspect
    std::map<uint32_t, int> faceTriCounts;
    for(const STriangle &t : m->l) {
        if(t.meta.face != 0) faceTriCounts[t.meta.face]++;
    }
    js << ",\"faces\":{";
    first = true;
    for(const auto &kv : faceTriCounts) {
        Entity *e = SK.entity.FindByIdNoOops({kv.first});
        if(!e) continue;
        Group *fg = SK.group.FindByIdNoOops(e->group);
        Vector fn = e->IsFace() ? e->FaceGetNormalNum().WithMagnitude(1.0) : Vector::From(0,0,1);
        Vector fp = e->IsFace() ? e->FaceGetPointNum() : Vector::From(0,0,0);
        if(!first) js << ",";
        first = false;
        char hexbuf[32];
        snprintf(hexbuf, sizeof(hexbuf), "0x%08x", kv.first);
        js << "\"" << kv.first << "\":{"
           << "\"hex\":\"" << hexbuf << "\""
           << ",\"desc\":\"" << json_escape(e->DescriptionString()) << "\""
           << ",\"group\":\"" << json_escape(fg ? fg->name : "") << "\""
           << ",\"tris\":" << kv.second
           << ",\"normal\":[" << fn.x << "," << fn.y << "," << fn.z << "]"
           << ",\"point\":[" << fp.x << "," << fp.y << "," << fp.z << "]"
           << "}";
    }
    js << "}";

    // Packed triangle arrays for fast WebGL rendering
    js << ",\"pos\":[";
    for(int i = 0; i < m->l.n; i++) {
        const STriangle &t = m->l[i];
        if(i > 0) js << ",";
        js << t.a.x << "," << t.a.y << "," << t.a.z << ","
           << t.b.x << "," << t.b.y << "," << t.b.z << ","
           << t.c.x << "," << t.c.y << "," << t.c.z;
    }
    js << "],\"nrm\":[";
    for(int i = 0; i < m->l.n; i++) {
        const STriangle &t = m->l[i];
        Vector an = t.an.Magnitude() > LENGTH_EPS ? t.an.WithMagnitude(1.0) : t.Normal().WithMagnitude(1.0);
        Vector bn = t.bn.Magnitude() > LENGTH_EPS ? t.bn.WithMagnitude(1.0) : an;
        Vector cn = t.cn.Magnitude() > LENGTH_EPS ? t.cn.WithMagnitude(1.0) : an;
        if(i > 0) js << ",";
        js << an.x << "," << an.y << "," << an.z << ","
           << bn.x << "," << bn.y << "," << bn.z << ","
           << cn.x << "," << cn.y << "," << cn.z;
    }
    js << "],\"col\":[";
    for(int i = 0; i < m->l.n; i++) {
        const STriangle &t = m->l[i];
        if(i > 0) js << ",";
        js << (int)t.meta.color.red << "," << (int)t.meta.color.green << "," << (int)t.meta.color.blue;
    }
    js << "],\"tri_face\":[";
    for(int i = 0; i < m->l.n; i++) {
        if(i > 0) js << ",";
        js << m->l[i].meta.face;
    }

    // Crisp sharp outlines
    js << "],\"outlines\":[";
    for(int i = 0; i < act->displayOutlines.l.n; i++) {
        const SOutline &o = act->displayOutlines.l[i];
        if(i > 0) js << ",";
        js << o.a.x << "," << o.a.y << "," << o.a.z << ","
           << o.b.x << "," << o.b.y << "," << o.b.z;
    }

    // Red SKdNode leak/self-intersection edges
    js << "],\"leak_edges\":[";
    for(int i = 0; i < naked.l.n; i++) {
        const SEdge &e = naked.l[i];
        if(i > 0) js << ",";
        js << e.a.x << "," << e.a.y << "," << e.a.z << ","
           << e.b.x << "," << e.b.y << "," << e.b.z;
    }
    js << "]}\n";

    naked.Clear();
    std::string payload = js.str();
    fwrite(payload.data(), 1, payload.size(), out);
    fflush(out);
}

} // namespace

int main(int argc, char **argv) {
    // Isolate stdout exclusively for clean JSON-lines output; route all SolveSpace dbp/logs to stderr!
    int json_fd = dup(STDOUT_FILENO);
    dup2(STDERR_FILENO, STDOUT_FILENO);
    FILE *json_out = fdopen(json_fd, "w");

    Platform::InitCli(argc, argv);
    SS.Init();
    SS.GW.showEdges = true;
    SS.GW.showOutlines = false;

    std::string current_file;
    std::string line;
    while(std::getline(std::cin, line)) {
        if(line.empty()) continue;
        std::istringstream iss(line);
        std::string cmd;
        iss >> cmd;
        if(cmd == "QUIT") {
            fprintf(json_out, "{\"ok\":true,\"quit\":true}\n");
            fflush(json_out);
            break;
        } else if(cmd == "LOAD") {
            int ver = 1;
            iss >> ver;
            std::string path;
            std::getline(iss, path);
            while(!path.empty() && (path.front() == ' ' || path.front() == '\t')) path.erase(path.begin());
            while(!path.empty() && (path.back() == '\r' || path.back() == '\n')) path.pop_back();

            SS.useVerifiedBrep = (ver != 0);
            SS.ClearExisting();
            auto t0 = std::chrono::steady_clock::now();
            bool loaded = SS.LoadFromFile(Platform::Path::From(path));
            if(!loaded) {
                fprintf(json_out, "{\"ok\":false,\"error\":\"load_failed\",\"file\":\"%s\"}\n",
                        json_escape(path).c_str());
                fflush(json_out);
                continue;
            }
            current_file = path;
            SS.AfterNewFile();
            if(Group *act = SK.group.FindByIdNoOops(SS.GW.activeGroup)) {
                act->GenerateDisplayItems();
            }
            auto t1 = std::chrono::steady_clock::now();
            double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
            emit_json_state(json_out, current_file, ms);
        } else if(cmd == "TOGGLE") {
            int ver = 1;
            iss >> ver;
            if(current_file.empty()) {
                fprintf(json_out, "{\"ok\":false,\"error\":\"no_file_loaded\"}\n");
                fflush(json_out);
                continue;
            }
            SS.useVerifiedBrep = (ver != 0);
            auto t0 = std::chrono::steady_clock::now();
            SS.GenerateAll(SolveSpaceUI::Generate::ALL);
            if(Group *act = SK.group.FindByIdNoOops(SS.GW.activeGroup)) {
                act->GenerateDisplayItems();
            }
            auto t1 = std::chrono::steady_clock::now();
            double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
            emit_json_state(json_out, current_file, ms);
        } else if(cmd == "DRAG") {
            uint32_t cid = 0;
            double val = 0.0;
            iss >> cid >> val;
            Constraint *c = SK.constraint.FindByIdNoOops({cid});
            if(!c) {
                fprintf(json_out, "{\"ok\":false,\"error\":\"constraint_not_found\"}\n");
                fflush(json_out);
                continue;
            }
            double oldVal = c->valA;
            c->valA = val;
            auto t0 = std::chrono::steady_clock::now();
            SK.MarkGroupDirty(c->group);
            SS.GenerateAll(SolveSpaceUI::Generate::DIRTY);
            Group *cg = SK.group.FindByIdNoOops(c->group);
            if(cg && !cg->IsSolvedOkay()) {
                // Revert cleanly if user dragged past geometric feasibility
                c->valA = oldVal;
                SK.MarkGroupDirty(c->group);
                SS.GenerateAll(SolveSpaceUI::Generate::DIRTY);
            }
            if(Group *act = SK.group.FindByIdNoOops(SS.GW.activeGroup)) {
                act->GenerateDisplayItems();
            }
            auto t1 = std::chrono::steady_clock::now();
            double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
            emit_json_state(json_out, current_file, ms);
        } else if(cmd == "RESET") {
            if(current_file.empty()) {
                fprintf(json_out, "{\"ok\":false,\"error\":\"no_file_loaded\"}\n");
                fflush(json_out);
                continue;
            }
            bool ver = SS.useVerifiedBrep;
            SS.ClearExisting();
            SS.useVerifiedBrep = ver;
            auto t0 = std::chrono::steady_clock::now();
            SS.LoadFromFile(Platform::Path::From(current_file));
            SS.AfterNewFile();
            if(Group *act = SK.group.FindByIdNoOops(SS.GW.activeGroup)) {
                act->GenerateDisplayItems();
            }
            auto t1 = std::chrono::steady_clock::now();
            double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
            emit_json_state(json_out, current_file, ms);
        } else {
            fprintf(json_out, "{\"ok\":false,\"error\":\"unknown_cmd\"}\n");
            fflush(json_out);
        }
    }

    SK.Clear();
    SS.Clear();
    fclose(json_out);
    return 0;
}
