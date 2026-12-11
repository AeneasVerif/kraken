/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.LinkRec
public import LeanQbe.T.LinkBudgetCore
public import LeanQbe.T.WP
public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Native.Arena
public import LeanQbe.T.Examples.LeanKernelPrep.Runtime
public import LeanQbe.T.Examples.LeanKernelPrep.Ast
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import Lean
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# Mutually-Recursive C0++ Miniature Lean Kernel Core (`Examples/LeanKernelPrep/TypeChecker`)

Compiles a concrete, idiomatic, **3-way mutually recursive** miniature Lean 4 kernel core via
`cpp0_decl! (wf := true, prune_inline := true, cyclic := true)`:
* **Chunk 0 (acyclic leaf helpers):** `lean__LocalCtx__find_type` and `lean__Environment__find`.
* **Chunk 1 (3-function mutually recursive SCC):**
  `lean__whnf` ↔ `lean__is_def_eq` ↔ `lean__infer_type` with explicit `fuel` guard,
  `expected<T, KernelErr>`, `TRY(...)`, and RAII `ScopedDiagnostics`.
* **Chunk 2 (acyclic top-level entrypoints):**
  `lean__check_decl`, `extern "C" lean_kernel_check_decl_entry`,
  `extern "C" lean_kernel_is_def_eq_entry`, and position-independent
  `extern "C" lean_kernel_check_native` (`NativeAbi`-ready for dual-arch `x86-64` + `AArch64`).

Exports `tc_mod_module`, `tc_mod_not_acyclic`, `tc_mod_checkCyclic`, `tc_mod_fns_wf`,
stack-budgeted `tcBudgetMod`, and shared arch-free `NativeAbi`/`NativeDom` definitions.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernelPrep.TypeChecker

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernelPrep.Runtime
open LeanQbe.T.Examples.LeanKernelPrep.Ast

public section

private meta def tcModSrc : String := "
#include \"lean_kernel_ast.hpp\"

namespace lean {

// Forward declarations for the 3-way mutually recursive kernel SCC.
expected<Expr, KernelErr> whnf(Environment const & env, LocalCtx const & lctx,
                               Expr const & e, u64 fuel, Diagnostics & diag);
expected<u64, KernelErr> is_def_eq(Environment const & env, LocalCtx const & lctx,
                                   Expr const & a, Expr const & b, u64 fuel,
                                   Diagnostics & diag);
expected<Expr, KernelErr> infer_type(Environment const & env, LocalCtx const & lctx,
                                     Expr const & e, u64 fuel, Diagnostics & diag);

expected<Expr, KernelErr> whnf(Environment const & env, LocalCtx const & lctx,
                               Expr const & e, u64 fuel, Diagnostics & diag) {
  ScopedDiagnostics guard(&diag, 1u);
  if (fuel == 0ULL) {
    diag.last_err = static_cast<u64>(KernelErr::OUT_OF_FUEL);
    return expected<Expr, KernelErr>::err(KernelErr::OUT_OF_FUEL);
  }
  diag.checks = diag.checks + 1u;
  if (e.is_scalar()) {
    if (e.scalar_tag() == SCALAR_TAG_MVAR) {
      diag.last_err = static_cast<u64>(KernelErr::HAS_METAVARS);
      return expected<Expr, KernelErr>::err(KernelErr::HAS_METAVARS);
    }
    return expected<Expr, KernelErr>::ok(e);
  }
  if (!e.is_node() || e.node_idx() >= env.num_nodes()) {
    diag.last_err = static_cast<u64>(KernelErr::INVALID_NODE);
    return expected<Expr, KernelErr>::err(KernelErr::INVALID_NODE);
  }
  const ExprNode * nd = env.nodes_ptr() + e.node_idx();
  u8 tag = nd->m_tag;
  if (tag == NODE_TAG_CONST) {
    auto found = env.find(Name(nd->a0));
    if (!found.has_value()) {
      diag.last_err = static_cast<u64>(KernelErr::UNKNOWN_CONST);
      return expected<Expr, KernelErr>::err(KernelErr::UNKNOWN_CONST);
    }
    const ConstEntry * ce = env.consts_ptr() + found.value_unchecked().index();
    if (ce->m_tag == CONST_KIND_DEF && ce->val_raw != 0ULL) {
      Expr body = subst_levels(Expr(ce->val_raw), 0ULL, Level(nd->a1));
      return whnf(env, lctx, body, fuel - 1ULL, diag);
    }
    return expected<Expr, KernelErr>::ok(e);
  }
  if (tag == NODE_TAG_LET) {
    TRY(auto val_ty, infer_type(env, lctx, Expr(nd->a1), fuel - 1ULL, diag));
    TRY(auto eq_ok, is_def_eq(env, lctx, val_ty, Expr(nd->a0), fuel - 1ULL, diag));
    if (eq_ok == 0ULL) {
      diag.last_err = static_cast<u64>(KernelErr::TYPE_MISMATCH);
      return expected<Expr, KernelErr>::err(KernelErr::TYPE_MISMATCH);
    }
    Expr red = instantiate_bvar0(Expr(nd->a2), Expr(nd->a1));
    return whnf(env, lctx, red, fuel - 1ULL, diag);
  }
  if (tag == NODE_TAG_APP) {
    TRY(auto fn_w, whnf(env, lctx, Expr(nd->a0), fuel - 1ULL, diag));
    if (fn_w.is_node() && fn_w.node_idx() < env.num_nodes()) {
      const ExprNode * fn_nd = env.nodes_ptr() + fn_w.node_idx();
      if (fn_nd->m_tag == NODE_TAG_LAM) {
        Expr red = instantiate_bvar0(Expr(fn_nd->a1), Expr(nd->a1));
        return whnf(env, lctx, red, fuel - 1ULL, diag);
      }
    }
    return expected<Expr, KernelErr>::ok(e);
  }
  if (tag == NODE_TAG_LAM || tag == NODE_TAG_FORALL) {
    return expected<Expr, KernelErr>::ok(e);
  }
  diag.last_err = static_cast<u64>(KernelErr::INVALID_NODE);
  return expected<Expr, KernelErr>::err(KernelErr::INVALID_NODE);
}

expected<u64, KernelErr> is_def_eq(Environment const & env, LocalCtx const & lctx,
                                   Expr const & a, Expr const & b, u64 fuel,
                                   Diagnostics & diag) {
  ScopedDiagnostics guard(&diag, 1u);
  if (fuel == 0ULL) {
    diag.last_err = static_cast<u64>(KernelErr::OUT_OF_FUEL);
    return expected<u64, KernelErr>::err(KernelErr::OUT_OF_FUEL);
  }
  diag.checks = diag.checks + 1u;
  if (a == b) {
    return expected<u64, KernelErr>::ok(1ULL);
  }
  TRY(auto wa, whnf(env, lctx, a, fuel - 1ULL, diag));
  TRY(auto wb, whnf(env, lctx, b, fuel - 1ULL, diag));
  if (wa == wb) {
    return expected<u64, KernelErr>::ok(1ULL);
  }
  if (wa.is_node() && wa.node_idx() < env.num_nodes() &&
      wb.is_node() && wb.node_idx() < env.num_nodes()) {
    const ExprNode * na = env.nodes_ptr() + wa.node_idx();
    const ExprNode * nb = env.nodes_ptr() + wb.node_idx();
    if (na->m_tag == nb->m_tag) {
      if (na->m_tag == NODE_TAG_CONST) {
        if (na->a0 == nb->a0 && na->a1 == nb->a1) {
          return expected<u64, KernelErr>::ok(1ULL);
        }
      } else if (na->m_tag == NODE_TAG_APP ||
                 na->m_tag == NODE_TAG_FORALL ||
                 na->m_tag == NODE_TAG_LAM) {
        TRY(auto eq0, is_def_eq(env, lctx, Expr(na->a0), Expr(nb->a0), fuel - 1ULL, diag));
        if (eq0 != 0ULL) {
          TRY(auto eq1, is_def_eq(env, lctx, Expr(na->a1), Expr(nb->a1), fuel - 1ULL, diag));
          if (eq1 != 0ULL) {
            return expected<u64, KernelErr>::ok(1ULL);
          }
        }
      }
    }
  }
  // Lean 4 proof irrelevance (is_def_eq_proof_irrel)
  TRY(auto ta, infer_type(env, lctx, wa, fuel - 1ULL, diag));
  TRY(auto sa, infer_type(env, lctx, ta, fuel - 1ULL, diag));
  TRY(auto sa_w, whnf(env, lctx, sa, fuel - 1ULL, diag));
  if (sa_w == Expr::mk_sort(Level::zero())) {
    TRY(auto tb, infer_type(env, lctx, wb, fuel - 1ULL, diag));
    return is_def_eq(env, lctx, ta, tb, fuel - 1ULL, diag);
  }
  return expected<u64, KernelErr>::ok(0ULL);
}

expected<Expr, KernelErr> infer_type(Environment const & env, LocalCtx const & lctx,
                                     Expr const & e, u64 fuel, Diagnostics & diag) {
  ScopedDiagnostics guard(&diag, 1u);
  if (fuel == 0ULL) {
    diag.last_err = static_cast<u64>(KernelErr::OUT_OF_FUEL);
    return expected<Expr, KernelErr>::err(KernelErr::OUT_OF_FUEL);
  }
  diag.checks = diag.checks + 1u;
  if (e.is_scalar()) {
    u64 stag = e.scalar_tag();
    if (stag == SCALAR_TAG_MVAR) {
      diag.last_err = static_cast<u64>(KernelErr::HAS_METAVARS);
      return expected<Expr, KernelErr>::err(KernelErr::HAS_METAVARS);
    }
    if (stag == SCALAR_TAG_BVAR) {
      diag.last_err = static_cast<u64>(KernelErr::HAS_FREE_VARS);
      return expected<Expr, KernelErr>::err(KernelErr::HAS_FREE_VARS);
    }
    if (stag == SCALAR_TAG_FVAR) {
      auto found = lctx.find_type(e.scalar_payload());
      if (!found.has_value()) {
        diag.last_err = static_cast<u64>(KernelErr::HAS_FREE_VARS);
        return expected<Expr, KernelErr>::err(KernelErr::HAS_FREE_VARS);
      }
      return expected<Expr, KernelErr>::ok(found.value_unchecked());
    }
    if (stag == SCALAR_TAG_SORT) {
      return expected<Expr, KernelErr>::ok(Expr::mk_sort(e.as_level().succ()));
    }
    diag.last_err = static_cast<u64>(KernelErr::INVALID_NODE);
    return expected<Expr, KernelErr>::err(KernelErr::INVALID_NODE);
  }
  if (!e.is_node() || e.node_idx() >= env.num_nodes()) {
    diag.last_err = static_cast<u64>(KernelErr::INVALID_NODE);
    return expected<Expr, KernelErr>::err(KernelErr::INVALID_NODE);
  }
  const ExprNode * nd = env.nodes_ptr() + e.node_idx();
  u8 tag = nd->m_tag;
  if (tag == NODE_TAG_CONST) {
    auto found = env.find(Name(nd->a0));
    if (!found.has_value()) {
      diag.last_err = static_cast<u64>(KernelErr::UNKNOWN_CONST);
      return expected<Expr, KernelErr>::err(KernelErr::UNKNOWN_CONST);
    }
    const ConstEntry * ce = env.consts_ptr() + found.value_unchecked().index();
    return expected<Expr, KernelErr>::ok(
      subst_levels(Expr(ce->type_raw), 0ULL, Level(nd->a1)));
  }
  if (tag == NODE_TAG_APP) {
    TRY(auto fn_ty, infer_type(env, lctx, Expr(nd->a0), fuel - 1ULL, diag));
    TRY(auto fn_ty_w, whnf(env, lctx, fn_ty, fuel - 1ULL, diag));
    if (!fn_ty_w.is_node() || fn_ty_w.node_idx() >= env.num_nodes()) {
      diag.last_err = static_cast<u64>(KernelErr::APP_FN_EXPECTED);
      return expected<Expr, KernelErr>::err(KernelErr::APP_FN_EXPECTED);
    }
    const ExprNode * pi_nd = env.nodes_ptr() + fn_ty_w.node_idx();
    if (pi_nd->m_tag != NODE_TAG_FORALL) {
      diag.last_err = static_cast<u64>(KernelErr::APP_FN_EXPECTED);
      return expected<Expr, KernelErr>::err(KernelErr::APP_FN_EXPECTED);
    }
    TRY(auto arg_ty, infer_type(env, lctx, Expr(nd->a1), fuel - 1ULL, diag));
    TRY(auto eq_ok, is_def_eq(env, lctx, arg_ty, Expr(pi_nd->a0), fuel - 1ULL, diag));
    if (eq_ok == 0ULL) {
      diag.last_err = static_cast<u64>(KernelErr::TYPE_MISMATCH);
      return expected<Expr, KernelErr>::err(KernelErr::TYPE_MISMATCH);
    }
    return expected<Expr, KernelErr>::ok(
      instantiate_bvar0(Expr(pi_nd->a1), Expr(nd->a1)));
  }
  if (tag == NODE_TAG_FORALL) {
    TRY(auto d_ty, infer_type(env, lctx, Expr(nd->a0), fuel - 1ULL, diag));
    TRY(auto d_w, whnf(env, lctx, d_ty, fuel - 1ULL, diag));
    if (!d_w.is_scalar() || d_w.scalar_tag() != SCALAR_TAG_SORT) {
      diag.last_err = static_cast<u64>(KernelErr::SORT_EXPECTED);
      return expected<Expr, KernelErr>::err(KernelErr::SORT_EXPECTED);
    }
    TRY(auto c_ty, infer_type(env, lctx, Expr(nd->a1), fuel - 1ULL, diag));
    TRY(auto c_w, whnf(env, lctx, c_ty, fuel - 1ULL, diag));
    if (!c_w.is_scalar() || c_w.scalar_tag() != SCALAR_TAG_SORT) {
      diag.last_err = static_cast<u64>(KernelErr::SORT_EXPECTED);
      return expected<Expr, KernelErr>::err(KernelErr::SORT_EXPECTED);
    }
    return expected<Expr, KernelErr>::ok(
      Expr::mk_sort(Level::imax(d_w.as_level(), c_w.as_level())));
  }
  if (tag == NODE_TAG_LAM) {
    TRY(auto d_ty, infer_type(env, lctx, Expr(nd->a0), fuel - 1ULL, diag));
    TRY(auto d_w, whnf(env, lctx, d_ty, fuel - 1ULL, diag));
    if (!d_w.is_scalar() || d_w.scalar_tag() != SCALAR_TAG_SORT) {
      diag.last_err = static_cast<u64>(KernelErr::SORT_EXPECTED);
      return expected<Expr, KernelErr>::err(KernelErr::SORT_EXPECTED);
    }
    TRY(auto b_ty, infer_type(env, lctx, Expr(nd->a1), fuel - 1ULL, diag));
    Expr pi_hint = Expr(nd->a2);
    if (!pi_hint.is_node() || pi_hint.node_idx() >= env.num_nodes()) {
      diag.last_err = static_cast<u64>(KernelErr::TYPE_MISMATCH);
      return expected<Expr, KernelErr>::err(KernelErr::TYPE_MISMATCH);
    }
    const ExprNode * pi_nd = env.nodes_ptr() + pi_hint.node_idx();
    if (pi_nd->m_tag != NODE_TAG_FORALL) {
      diag.last_err = static_cast<u64>(KernelErr::TYPE_MISMATCH);
      return expected<Expr, KernelErr>::err(KernelErr::TYPE_MISMATCH);
    }
    TRY(auto eq_d, is_def_eq(env, lctx, Expr(nd->a0), Expr(pi_nd->a0), fuel - 1ULL, diag));
    if (eq_d == 0ULL) {
      diag.last_err = static_cast<u64>(KernelErr::TYPE_MISMATCH);
      return expected<Expr, KernelErr>::err(KernelErr::TYPE_MISMATCH);
    }
    TRY(auto eq_c, is_def_eq(env, lctx, b_ty, Expr(pi_nd->a1), fuel - 1ULL, diag));
    if (eq_c == 0ULL) {
      diag.last_err = static_cast<u64>(KernelErr::TYPE_MISMATCH);
      return expected<Expr, KernelErr>::err(KernelErr::TYPE_MISMATCH);
    }
    return expected<Expr, KernelErr>::ok(pi_hint);
  }
  if (tag == NODE_TAG_LET) {
    TRY(auto t_ty, infer_type(env, lctx, Expr(nd->a0), fuel - 1ULL, diag));
    TRY(auto t_w, whnf(env, lctx, t_ty, fuel - 1ULL, diag));
    if (!t_w.is_scalar() || t_w.scalar_tag() != SCALAR_TAG_SORT) {
      diag.last_err = static_cast<u64>(KernelErr::SORT_EXPECTED);
      return expected<Expr, KernelErr>::err(KernelErr::SORT_EXPECTED);
    }
    TRY(auto v_ty, infer_type(env, lctx, Expr(nd->a1), fuel - 1ULL, diag));
    TRY(auto eq_v, is_def_eq(env, lctx, v_ty, Expr(nd->a0), fuel - 1ULL, diag));
    if (eq_v == 0ULL) {
      diag.last_err = static_cast<u64>(KernelErr::TYPE_MISMATCH);
      return expected<Expr, KernelErr>::err(KernelErr::TYPE_MISMATCH);
    }
    Expr red = instantiate_bvar0(Expr(nd->a2), Expr(nd->a1));
    return infer_type(env, lctx, red, fuel - 1ULL, diag);
  }
  diag.last_err = static_cast<u64>(KernelErr::INVALID_NODE);
  return expected<Expr, KernelErr>::err(KernelErr::INVALID_NODE);
}

expected<Expr, KernelErr> check_decl(Environment const & env, LocalCtx const & lctx,
                                     Name const & n, Expr const & e, u64 fuel,
                                     Diagnostics & diag) {
  ScopedDiagnostics guard(&diag, 1u);
  auto existing = env.find(n);
  if (existing.has_value()) {
    diag.last_err = static_cast<u64>(KernelErr::ALREADY_DECLARED);
    return expected<Expr, KernelErr>::err(KernelErr::ALREADY_DECLARED);
  }
  TRY(auto ty, infer_type(env, lctx, e, fuel, diag));
  TRY(auto ty_sort, infer_type(env, lctx, ty, fuel, diag));
  TRY(auto ty_sort_w, whnf(env, lctx, ty_sort, fuel, diag));
  if (!ty_sort_w.is_scalar() || ty_sort_w.scalar_tag() != SCALAR_TAG_SORT) {
    diag.last_err = static_cast<u64>(KernelErr::SORT_EXPECTED);
    return expected<Expr, KernelErr>::err(KernelErr::SORT_EXPECTED);
  }
  return expected<Expr, KernelErr>::ok(ty);
}

extern \"C\" u64 lean_kernel_check_decl_entry(const Environment * env, const LocalCtx * lctx,
                                              u64 decl_name, u64 expr_raw, u64 fuel,
                                              Diagnostics * diag) {
  auto res = check_decl(*env, *lctx, Name::mk(decl_name), Expr(expr_raw), fuel, *diag);
  if (res.is_ok()) {
    return res.value_unchecked().raw();
  }
  return ERR_SENTINEL_HI | static_cast<u64>(res.error_unchecked());
}

extern \"C\" u64 lean_kernel_is_def_eq_entry(const Environment * env, const LocalCtx * lctx,
                                             u64 a_raw, u64 b_raw, u64 fuel,
                                             Diagnostics * diag) {
  auto res = is_def_eq(*env, *lctx, Expr(a_raw), Expr(b_raw), fuel, *diag);
  if (res.is_ok()) {
    return res.value_unchecked();
  }
  return ERR_SENTINEL_HI | static_cast<u64>(res.error_unchecked());
}

extern \"C\" u64 lean_kernel_check_native(const ConstEntry * consts, u64 consts_bytes,
                                          const ExprNode * nodes, u64 nodes_bytes,
                                          u8 * work, u64 packed_req) {
  u64 decl_name    = packed_req & 0xFFFFULL;
  u64 fuel         = (packed_req >> 16) & 0xFFULL;
  u32 init_enabled = static_cast<u32>((packed_req >> 24) & 0xFFULL);
  u64 expr_raw     = packed_req >> 32;

  Environment * env = reinterpret_cast<Environment *>(work);
  LocalCtx * lctx   = reinterpret_cast<LocalCtx *>(work + 32ULL);
  Diagnostics * diag = reinterpret_cast<Diagnostics *>(work + 48ULL);

  env->init(consts, consts_bytes >> 5, nodes, nodes_bytes >> 5);
  lctx->init(nullptr, 0ULL);
  diag->enabled = init_enabled;
  diag->checks = 0u;
  diag->last_err = 0ULL;

  return lean_kernel_check_decl_entry(env, lctx, decl_name, expr_raw, fuel, diag);
}

} // namespace lean
"

run_cmd
  elabCpp0Module (some `tc_mod) tcModSrc (forceExpose := true)
    (emitWf := true) (pruneInline := true) (cyclic := true)

/-! ## Cyclic Module Witnesses, Stack-Budgeted `BudgetModule`, & Shared `NativeAbi` -/

/-- Shared per-frame stack budget (`maxFrame`) for the 3-way mutually recursive SCC on both
x86-64 and AArch64 (`256` B comfortably bounds register-allocated spill frames on both ISAs). -/
@[expose] def tcSccMaxFrame : Nat := 256

/-- Shared minimum entry stack budget (`minEntry`) covering leaf callees (`find`, `find_type`). -/
@[expose] def tcSccMinEntry : Nat := 512

/-- Total certified stack budget (`maxBound = 8192 ≤ maxNativeStack = 32768`), supporting
recursion depths up to `fuel ≤ 30` (`512 + 30 * 256 = 8192`). -/
@[expose] def tcMaxBound : Nat := 8192

/-- Required stack budget as a function of recursion fuel `k`. -/
@[expose] def tcReqBudget (k : Nat) : Nat :=
  tcSccMinEntry + k * tcSccMaxFrame

/-- Clean exit-free module (`exits := []`) since none of the 9 kernel functions call `c0_abort`. -/
@[expose] def tcCleanMod : Module :=
  { fns := tc_mod_fns, externs := [], exits := [] }

/-- Stack-budgeted `BudgetModule` for `compile_linked_budget_scc!` on both x86-64 and AArch64. -/
@[expose] def tcBudgetMod : BudgetModule :=
  { fns := tc_mod_fns.map (fun fn =>
      { toFn := fn, maxFrame := tcSccMaxFrame, minEntry := tcSccMinEntry })
    externs := []
    exits := [] }

/-- Shared 6-argument position-independent `NativeAbi` for `lean_kernel_check_native`:
`in0 = ConstEntry[]`, `in1 = ExprNode[]`, `scr0 = 64 B` (`Environment 32B | LocalCtx 16B |
Diagnostics 16B`), reading back `obs.outs[0]` (`64 B`) so `Diagnostics.enabled` restoration is
directly observed on real x86-64 and AArch64 `byteSem`. -/
@[expose] def kernelNativeAbi (packedReq : UInt64) : NativeAbi :=
  NativeAbi.ofArgs
    #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .imm packedReq]
    #[64]
    #[(0, 64)]

/-- Decidable input domain guard for `lean_kernel_check_native`: requires 2 input buffers whose
byte lengths are multiples of `32` (`ConstEntry[]` and `ExprNode[]`) and within arena limits. -/
@[expose] def kernelNativeDom (packedReq : UInt64) : NativeDom :=
  (kernelNativeAbi packedReq).guardDom fun ins =>
    decide (ins.size == 2 &&
      (ins[0]?.map List.length |>.getD 0) % 32 == 0 &&
      (ins[1]?.map List.length |>.getD 0) % 32 == 0 &&
      (ins.toList.map List.length).sum + 64 ≤ maxNativeArenaBytes)

end

/-- Confirms genuine mutual recursion: `tc_mod_module` is NOT acyclic! -/
public theorem tc_mod_not_acyclic : tc_mod_module.checkAcyclic = false := by t_kernel_rfl

/-- Confirms valid cyclic call closure for `LinkRec` & `MainLinkScc`. -/
public theorem tc_mod_checkCyclic : LinkRec.checkCyclic tc_mod_module = true := by t_kernel_rfl

/-- Confirms exit-free `tcCleanMod` satisfies `LinkRec.checkCyclic` (zero `c0_abort` calls). -/
public theorem tcCleanMod_checkCyclic : LinkRec.checkCyclic tcCleanMod = true := by t_kernel_rfl

public theorem tcBudgetMod_toModule : tcBudgetMod.toModule = tcCleanMod := by
  simp [tcBudgetMod, BudgetModule.toModule, tcCleanMod, List.map_map, Function.comp_def]

public theorem tcBudgetMod_fns_wf : ∀ f ∈ tcBudgetMod.toModule.fns, f.Wf := by
  rw [tcBudgetMod_toModule]
  exact tc_mod_fns_wf

public theorem kernelNativeAbi_scratchWellFormed (req : UInt64) :
    (kernelNativeAbi req).scratchWellFormed = true := rfl

public theorem kernelNativeAbi_wellFormed_of_dom (req : UInt64) {ins : NativeInputs}
    (hdom : kernelNativeDom req ins = true) :
    (kernelNativeAbi req).wellFormed ins.size = true := by
  unfold kernelNativeDom at hdom
  exact NativeAbi.wellFormed_of_guardDom hdom

end LeanQbe.T.Examples.LeanKernelPrep.TypeChecker
