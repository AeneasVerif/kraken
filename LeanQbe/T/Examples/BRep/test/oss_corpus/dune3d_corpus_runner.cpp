/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * dune3d_corpus_runner.cpp
 * Headless zero-OpenCASCADE corpus runner for evaluating real upstream
 * `.d3ddoc` files through LeanQbe's `SolidModelVerified` backend OR Stage V5d
 * `-DBREP_STRICT_VERIFIED_ONLY` `SolidModelStrictVerified` backend (linking
 * ONLY `libvbrep.a` + `verified_slvs2_krawczyk_x64.o`, 0 OCCT, 0 unverified C11)
 * alongside the live `SLVS2` Krawczyk constraint certifier.
 *
 * Compiled on demand by `oss_corpus.py` into `/tmp/leanqbe_oss_cad_corpus/bin/`
 * reusing prebuilt object files from `$DUNE3D_BUILD_DIR/dune3d_src/build{,_strict}/`.
 *
 * Usage:
 *   dune3d_corpus_runner <input.d3ddoc> [--step-out <out.step>] [--stl-out <out.stl>]
 */

#include "document/document.hpp"
#include "document/group/group.hpp"
#include "document/group/igroup_solid_model.hpp"
#include "document/solid_model/solid_model.hpp"
#ifdef BREP_STRICT_VERIFIED_ONLY
#include "document/solid_model/verified_brep/solid_model_vkernel_strict.hpp"
#else
#include "document/solid_model/verified_brep/brep_adapter_common.hpp"
#include "document/solid_model/verified_brep/solid_model_verified.hpp"
#endif
#include "logger/logger.hpp"
#include "nlohmann/json.hpp"
#include "preferences/preferences.hpp"
#include "solvespace/src/verified_slvs2/slvs2_solve_cert.hpp"
#include "util/fs_util.hpp"
#include <glibmm.h>

#include <chrono>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using namespace dune3d;
namespace fs = std::filesystem;

namespace {

const char *solve_result_name(SolveResult r)
{
    switch (r) {
    case SolveResult::OKAY:
        return "OKAY";
    case SolveResult::DIDNT_CONVERGE:
        return "DIDNT_CONVERGE";
    case SolveResult::REDUNDANT_DIDNT_CONVERGE:
        return "REDUNDANT_DIDNT_CONVERGE";
    case SolveResult::REDUNDANT_OKAY:
        return "REDUNDANT_OKAY";
    case SolveResult::TOO_MANY_UNKNOWNS:
        return "TOO_MANY_UNKNOWNS";
    }
    return "UNKNOWN";
}

const char *msg_status_name(GroupStatusMessage::Status s)
{
    switch (s) {
    case GroupStatusMessage::Status::NONE:
        return "NONE";
    case GroupStatusMessage::Status::INFO:
        return "INFO";
    case GroupStatusMessage::Status::WARN:
        return "WARN";
    case GroupStatusMessage::Status::ERR:
        return "ERR";
    }
    return "NONE";
}

struct ScopedLogHandlerReset {
    ~ScopedLogHandlerReset()
    {
        Logger::get().set_log_handler({});
    }
};

#ifdef BREP_STRICT_VERIFIED_ONLY
using ActiveSolidModel = SolidModelStrictVerified;

bool verify_strict_step_roots(const std::filesystem::path &p)
{
    std::ifstream in(p, std::ios::binary);
    if (!in)
        return false;
    std::string txt((std::istreambuf_iterator<char>(in)), std::istreambuf_iterator<char>());
    return txt.find("ISO-10303-21;") != std::string::npos
        && txt.find("ADVANCED_BREP_SHAPE_REPRESENTATION(") != std::string::npos
        && (txt.find("MANIFOLD_SOLID_BREP(") != std::string::npos
            || txt.find("BREP_WITH_VOIDS(") != std::string::npos)
        && txt.find("END-ISO-10303-21;") != std::string::npos;
}
#else
using ActiveSolidModel = SolidModelVerified;
#endif

} // namespace

const Preferences &Preferences::get()
{
    static Preferences the_preferences;
    return the_preferences;
}

int main(int argc, char **argv)
{
    Glib::init();
    if (argc < 2) {
        std::cerr << "Usage: dune3d_corpus_runner <input.d3ddoc> [--step-out <path>] [--stl-out <path>]\n";
        return 2;
    }

    const std::string doc_arg = argv[1];
    if (doc_arg.empty() || doc_arg[0] == '-') {
        std::cerr << "Error: first argument must be an input .d3ddoc path (got '" << doc_arg << "')\n";
        std::cerr << "Usage: dune3d_corpus_runner <input.d3ddoc> [--step-out <path>] [--stl-out <path>]\n";
        return 2;
    }

    fs::path doc_path = path_from_string(doc_arg);
    fs::path step_out;
    fs::path stl_out;
    for (int i = 2; i < argc; i++) {
        std::string arg = argv[i];
        if (arg == "--step-out") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --step-out requires a file path argument\n";
                return 2;
            }
            step_out = path_from_string(argv[++i]);
        }
        else if (arg == "--stl-out") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --stl-out requires a file path argument\n";
                return 2;
            }
            stl_out = path_from_string(argv[++i]);
        }
        else {
            std::cerr << "Error: unknown argument '" << arg << "'\n";
            std::cerr << "Usage: dune3d_corpus_runner <input.d3ddoc> [--step-out <path>] [--stl-out <path>]\n";
            return 2;
        }
    }

    std::vector<std::string> log_warnings;
    std::vector<std::string> log_criticals;
    Logger::get().set_log_handler([&](const Logger::Item &it) {
        if (it.level == Logger::Level::WARNING) {
            log_warnings.push_back(it.message + (it.detail.empty() ? "" : (": " + it.detail)));
        }
        else if (it.level == Logger::Level::CRITICAL) {
            log_criticals.push_back(it.message + (it.detail.empty() ? "" : (": " + it.detail)));
        }
    });
    ScopedLogHandlerReset log_guard;

    ActiveSolidModel::reset_total_verified_x64_calls();
    slvs2_solve_cert_reset_stats();

    json report;
    report["file"] = argv[1];
    report["ok"] = false;
#ifdef BREP_STRICT_VERIFIED_ONLY
    report["strict_verified_only"] = true;
#else
    report["strict_verified_only"] = false;
#endif

    const auto t0 = std::chrono::steady_clock::now();
    try {
        Document doc = Document::new_from_file(doc_path);
        const auto t1 = std::chrono::steady_clock::now();
        const double elapsed_ms =
                std::chrono::duration<double, std::milli>(t1 - t0).count();

        json groups_json = json::array();
        int n_groups = 0;
        int n_solid_groups = 0;
        int n_solid_built = 0;
        int n_solid_failed = 0;
        int n_solve_fail = 0;

        const ActiveSolidModel *last_valid_sm = nullptr;
        std::string last_valid_group_name;

        for (const Group *g : doc.get_groups_sorted()) {
            n_groups++;
            json gj;
            gj["index"] = g->get_index();
            gj["name"] = g->m_name;
            gj["type"] = g->get_type_name();
            gj["solve_result"] = solve_result_name(g->m_solve_result);
            gj["dof"] = g->m_dof;

            if (g->m_solve_result != SolveResult::OKAY
                && g->m_solve_result != SolveResult::REDUNDANT_OKAY) {
                n_solve_fail++;
            }

            json msgs = json::array();
            for (const auto &m : g->get_messages()) {
                msgs.push_back({{"status", msg_status_name(m.status)}, {"message", m.message}});
            }
            gj["messages"] = msgs;

            const auto *igsm = dynamic_cast<const IGroupSolidModel *>(g);
            const bool is_sketch_or_ref =
                    (g->get_type() == Group::Type::SKETCH || g->get_type() == Group::Type::REFERENCE);
            if (igsm != nullptr && !is_sketch_or_ref) {
                n_solid_groups++;
                const SolidModel *sm = igsm->get_solid_model();
                const auto *smv = dynamic_cast<const ActiveSolidModel *>(sm);
                if (smv != nullptr && smv->has_valid_solid()) {
                    n_solid_built++;
                    last_valid_sm = smv;
                    last_valid_group_name = g->m_name;
                    gj["solid_built"] = true;
                    gj["verified_status"] = smv->verified_status_string();
                    gj["volume"] = smv->m_stats.volume;
                    gj["n_faces"] = smv->m_stats.n_faces;
                    gj["n_tris"] = smv->m_stats.n_tris;
                    gj["verified_x64_calls"] = smv->m_stats.verified_x64_calls;
#ifdef BREP_STRICT_VERIFIED_ONLY
                    gj["n_sheets"] = smv->m_stats.n_shells;
                    gj["n_shells"] = smv->m_stats.n_shells;
                    gj["n_edges"] = smv->m_stats.n_edges;
                    gj["cert_rc"] = smv->m_stats.wf_ok ? 0 : 1;
                    gj["x64_watertight_ok"] = smv->m_stats.wf_ok;
                    gj["x64_sheet_topo_ok"] = smv->m_stats.dcel2d_ok;
                    gj["used_freeform_solid"] = false;
                    gj["has_analytic"] = smv->m_has_analytic_acc;
                    gj["has_fillet"] = smv->m_has_fillet;
#else
                    gj["n_sheets"] = smv->m_stats.n_sheets;
                    gj["cert_rc"] = smv->m_stats.cert_rc;
                    gj["x64_watertight_ok"] = smv->m_stats.x64_watertight_ok;
                    gj["x64_sheet_topo_ok"] = smv->m_stats.x64_sheet_topo_ok;
                    gj["used_freeform_solid"] = smv->m_stats.used_freeform_solid;
#endif
                }
                else {
                    n_solid_failed++;
                    gj["solid_built"] = false;
                    gj["verified_status"] = smv ? smv->verified_status_string() : "NULL_SOLID_MODEL";
                }
            }
            groups_json.push_back(gj);
        }

        bool step_exported = false;
        bool step_ap214_roots_ok = false;
        bool stl_exported = false;
        std::string export_error;

        if (last_valid_sm != nullptr) {
            if (!step_out.empty()) {
                try {
                    if (!step_out.parent_path().empty()) {
                        fs::create_directories(step_out.parent_path());
                    }
                    last_valid_sm->export_step(step_out);
                    step_exported = fs::exists(step_out) && fs::file_size(step_out) > 200;
                    if (step_exported) {
#ifdef BREP_STRICT_VERIFIED_ONLY
                        step_ap214_roots_ok = verify_strict_step_roots(step_out);
#else
                        const std::string step_str = path_to_string(step_out);
                        step_ap214_roots_ok =
                                brep_common::verify_step_has_ap214_roots(step_str.c_str());
#endif
                    }
                }
                catch (const std::exception &ex) {
                    export_error = ex.what();
                }
            }
            if (!stl_out.empty()) {
                try {
                    if (!stl_out.parent_path().empty()) {
                        fs::create_directories(stl_out.parent_path());
                    }
                    last_valid_sm->export_stl(stl_out);
                    stl_exported = fs::exists(stl_out) && fs::file_size(stl_out) > 84;
                }
                catch (const std::exception &ex) {
                    if (export_error.empty())
                        export_error = ex.what();
                }
            }
        }

        Slvs2SolveCertStats slvs2{};
        slvs2_solve_cert_get_stats(&slvs2);

        report["ok"] = true;
        report["elapsed_ms"] = elapsed_ms;
        report["n_groups"] = n_groups;
        report["n_solid_groups"] = n_solid_groups;
        report["n_solid_built"] = n_solid_built;
        report["n_solid_failed"] = n_solid_failed;
        report["complete_model"] = (n_solid_groups > 0 && n_solid_failed == 0 && n_solid_built == n_solid_groups);
        report["n_solve_fail"] = n_solve_fail;
        report["total_verified_x64_calls"] = ActiveSolidModel::total_verified_x64_calls();
        report["slvs2"] = {
            {"total_calls", slvs2.total_calls},
            {"total_certified", slvs2.total_certified},
            {"ok_krawczyk", slvs2.ok_krawczyk},
            {"ok_residual", slvs2.ok_residual},
            {"rejected_residual", slvs2.rejected_residual},
            {"rejected_rank", slvs2.rejected_rank},
            {"rejected_krawczyk", slvs2.rejected_krawczyk},
            {"rejected_domain", slvs2.rejected_domain},
            {"unsupported_op", slvs2.unsupported_op},
            {"limit_exceeded", slvs2.limit_exceeded},
        };
        if (last_valid_sm != nullptr) {
            report["final_solid"] = {
                {"group_name", last_valid_group_name},
                {"verified_status", last_valid_sm->verified_status_string()},
                {"volume", last_valid_sm->m_stats.volume},
                {"n_faces", last_valid_sm->m_stats.n_faces},
#ifdef BREP_STRICT_VERIFIED_ONLY
                {"n_sheets", last_valid_sm->m_stats.n_shells},
                {"n_shells", last_valid_sm->m_stats.n_shells},
                {"cert_rc", last_valid_sm->m_stats.wf_ok ? 0 : 1},
                {"x64_watertight_ok", last_valid_sm->m_stats.wf_ok},
                {"has_analytic", last_valid_sm->m_has_analytic_acc},
                {"has_fillet", last_valid_sm->m_has_fillet},
#else
                {"n_sheets", last_valid_sm->m_stats.n_sheets},
                {"cert_rc", last_valid_sm->m_stats.cert_rc},
                {"x64_watertight_ok", last_valid_sm->m_stats.x64_watertight_ok},
#endif
                {"n_tris", last_valid_sm->m_stats.n_tris},
                {"step_exported", step_exported},
                {"step_ap214_roots_ok", step_ap214_roots_ok},
                {"stl_exported", stl_exported},
                {"export_error", export_error},
            };
        }
        report["warnings"] = log_warnings;
        report["criticals"] = log_criticals;
        report["groups"] = groups_json;
    }
    catch (const std::exception &ex) {
        const auto t1 = std::chrono::steady_clock::now();
        report["elapsed_ms"] =
                std::chrono::duration<double, std::milli>(t1 - t0).count();
        report["error"] = ex.what();
        report["warnings"] = log_warnings;
        report["criticals"] = log_criticals;
    }

    try {
        std::cout << report.dump(-1, ' ', false, nlohmann::json::error_handler_t::replace) << "\n";
    }
    catch (const std::exception &ex) {
        json fallback = {{"ok", false}, {"error", std::string("json serialization failed: ") + ex.what()}};
        std::cout << fallback.dump(-1, ' ', false, nlohmann::json::error_handler_t::replace) << "\n";
        return 1;
    }
    return report["ok"].get<bool>() ? 0 : 1;
}
