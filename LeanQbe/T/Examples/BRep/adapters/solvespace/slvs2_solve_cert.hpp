/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE
 * (see adapters/solvespace/LICENSE for per-file license boundaries).
 *
 * slvs2_solve_cert.hpp - Clean-room shared SolveSpace / Dune 3D `Expr* -> SLVS2`
 * DAG serializer and live verified SysV x86-64 Krawczyk posterior certification
 * hook (`leanqbe_slvs2_check_krawczyk_iv64`).
 *
 * Trust Boundary:
 *   - VERIFIED: `leanqbe_slvs2_{expected_bytes,scratch_bytes,check_krawczyk_iv64}`
 *     emitted directly from LeanQbe's kernel-verified `NativeSlvs2Krawczyk`
 *     SysV x86-64 Realization (`16,343 B`, `0` relocations, `<= std3`, `0 sorry`).
 *   - UNVERIFIED: This C++17 serializer translates SolveSpace `Expr*` trees and
 *     candidate solver outputs `(x*, free_idx, R, box_rad)` into the `SLVS2`
 *     flat binary tape; all mathematical claims (residual, Neumann full row rank,
 *     exact `DOF = n_vars - m_eqs`, Krawczyk root existence/uniqueness, strict
 *     domain guards) are checked fail-closed by the verified x86-64 machine code.
 */
#ifndef LEANQBE_SLVS2_SOLVE_CERT_HPP
#define LEANQBE_SLVS2_SOLVE_CERT_HPP

#include <stdint.h>

#include "slvs2_trig_abi.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Extended serializer-level status codes (distinct from SLVS1_OK_* / SLVS1_ERR_* 1..8) */
#define SLVS2_CERT_UNSUPPORTED_OP  100ULL /* Expr::Op outside the 13 verified SLVS2 opcodes */
#define SLVS2_CERT_SKIPPED_EMPTY   101ULL /* Empty equation set (no constraints to certify) */
#define SLVS2_CERT_LIMIT_EXCEEDED  102ULL /* Exceeds SLVS1_MAX_{VARS,EQS,NODES,CONSTS} */

typedef struct {
  double   eps_res;              /* required residual bound (<= 0 => default 1e-7) */
  double   kappa_max;            /* contraction cap in (0, 1) (<= 0 or >= 1 => default 0.99) */
  double   max_box_rad;          /* cap on point-mode Krawczyk radius (<= 0 => default 1e-4) */
  double   free_param_rad;       /* > 0 enables #certifyBox uniform radius on free params */
  uint32_t max_krawczyk_eqs;     /* > this falls back to RESIDUAL_ONLY (0 => default 256) */
  uint32_t residual_only;          /* 1 to force SLVS1_FLAG_RESIDUAL_ONLY */
  uint32_t disable_subst_fallback; /* 1 to disable pure-substitution fallback certification */
} Slvs2SolveCertConfig;

typedef struct {
  uint64_t status;       /* SLVS1_OK_* / SLVS1_ERR_* / SLVS2_CERT_* */
  uint64_t dof;          /* certified exact DOF = n_vars - m_eqs on OK_KRAWCZYK */
  uint32_t n_vars;       /* active-candidate variables in SLVS2 tape */
  uint32_t m_eqs;        /* equations in SLVS2 tape */
  uint32_t n_nodes;      /* deduplicated flat DAG nodes in SLVS2 tape */
  uint32_t n_consts;     /* deduplicated constants in SLVS2 tape */
  uint32_t used_trig;    /* 1 if DAG contains SIN / COS / ASIN / ACOS */
  uint32_t is_box_gdt;   /* 1 if SLVS1_FLAG_CHECK_BOX_GDT (#certifyBox) was used */
  double   max_abs_res;  /* certified upper bound on max_i |F_i(x*)| */
  double   kappa_inf;    /* certified upper bound on ||I - R * J_y([Y])||_inf */
  double   cert_radius;  /* certified max_i r_i root enclosure radius */
  double   elapsed_us;   /* wall-clock microseconds for serialize + x86-64 check */
} Slvs2SolveCertResult;

typedef struct {
  uint64_t total_calls;
  uint64_t total_certified;    /* ok_krawczyk + ok_residual */
  uint64_t ok_krawczyk;
  uint64_t ok_residual;
  uint64_t ok_krawczyk_trig;   /* subset of ok_krawczyk using trig ops 9..12 */
  uint64_t rejected_residual;
  uint64_t rejected_rank;
  uint64_t rejected_krawczyk;
  uint64_t rejected_domain;
  uint64_t rejected_bad_wire;
  uint64_t unsupported_op;
  uint64_t skipped_empty;
  uint64_t limit_exceeded;
  uint64_t last_status;
  uint64_t last_dof;
  double   last_max_abs_res;
  double   last_kappa_inf;
  double   last_cert_radius;
  double   total_us;
  double   avg_us;
} Slvs2SolveCertStats;

/* Thread-safe telemetry & runtime configuration API (LC_NUMERIC-agnostic) */
void slvs2_solve_cert_get_stats(Slvs2SolveCertStats *out);
void slvs2_solve_cert_reset_stats(void);
void slvs2_solve_cert_get_last_result(Slvs2SolveCertResult *out);

/* Strict fail-closed mode: turns SLVS1_ERR_{RESIDUAL,RANK,KRAWCZYK,DOMAIN,BAD_WIRE}
 * into SolveResult::DIDNT_CONVERGE inside System::Solve().
 * Controlled via env LEANQBE_SLVS2_STRICT=1 or slvs2_solve_cert_set_strict_mode(1).
 * Pass -1 to restore env-var control. */
int  slvs2_solve_cert_is_strict_mode(void);
void slvs2_solve_cert_set_strict_mode(int mode);

/* Enable/disable live certification hook in System::Solve() (default ON;
 * override via env LEANQBE_SLVS2_CERT=0 or slvs2_solve_cert_set_enabled(0)).
 * Pass -1 to restore env-var control. */
int  slvs2_solve_cert_is_enabled(void);
void slvs2_solve_cert_set_enabled(int enabled);

/* Returns 1 if `status` is a fail-closed rejection that fails strict mode. */
int slvs2_solve_cert_is_rejection(uint64_t status);

/* Human-readable status code name. */
const char *slvs2_solve_cert_status_name(uint64_t status);

#ifdef __cplusplus
} /* extern "C" */
#endif

/* C++ SolveSpace / Dune 3D System::Solve() integration API (only exposed when
 * included after solvespace.h). */
#if defined(__cplusplus) && defined(SOLVESPACE_H)
#include <unordered_map>
#include <vector>

namespace SolveSpace {

/* Certify a solved SolveSpace::System right before System::Solve() returns OKAY.
 * Expects `sys.param` to hold solved values for all parameters (including
 * VAR_SUBSTITUTED params with `p.substd` set to their substitution target).
 * `all_params` provides fixed parameter values from earlier groups
 * (`sketch->param` in upstream SolveSpace, `SK.param` in Dune 3D). */
Slvs2SolveCertResult slvs2_certify_system_solve(
    System &sys,
    ParamList &all_params,
    const Slvs2SolveCertConfig *cfg = nullptr,
    bool record_stats = true);

/* Certify an explicit list of SolveSpace `Expr*` equations over `unknown_params`.
 * Any `Expr::Op::PARAM` not in `unknown_params` is resolved as a fixed constant
 * from `solver_params` / `all_params`. Optional `box_guards` (each required > 0
 * on `[Y] x [P]`) and `custom_free_rads` (map from `hParam.v` -> half-width)
 * enable `#certifyBox` GD&T sheet certification. */
Slvs2SolveCertResult slvs2_certify_expr_system(
    const std::vector<const Expr *> &eqs,
    const std::vector<hParam> &unknown_params,
    ParamList &solver_params,
    ParamList &all_params,
    const Slvs2SolveCertConfig *cfg = nullptr,
    bool record_stats = true,
    const std::vector<const Expr *> *box_guards = nullptr,
    const std::unordered_map<uint32_t, double> *custom_free_rads = nullptr);

} /* namespace SolveSpace */
#endif /* __cplusplus && SOLVESPACE_H */

#endif /* LEANQBE_SLVS2_SOLVE_CERT_HPP */
