#!/usr/bin/env python3
"""Stage T3 — Full Verified LeanQbe ELF64 Kernel Shadow, Swap, Mode-V, & Negative Parity Matrix.

Runs strictly against `Init` + `Std` + `Lean` + `LeanQbe` (NO Mathlib!) using
`--mode full-shadow` and `--mode full-swap` toolchains built from the 5 LeanQbe-emitted
verified ELF64 `.o` objects (`lk_rt_core_env.o`, `lk_tc_engine.o`, `lk_add_decl_ind.o`,
`lk_wp_hook.o`, `jit_wp_emit.o`) with zero PrintC and zero host-cc on verified kernel code.
"""

from __future__ import annotations

import os
import pathlib
import subprocess
from typing import Any, Callable


T3_REPLAY_CASES: list[tuple[str, str, bool]] = [
    ("T3-1_Init_Prelude", "Init.Prelude", True),
    ("T3-2_Init_Data_Nat_Basic", "Init.Data.Nat.Basic", False),
    ("T3-3_Init_Data_List_Basic", "Init.Data.List.Basic", False),
    ("T3-4_Std_Data_HashMap_Basic", "Std.Data.HashMap.Basic", False),
    ("T3-5_Lean_Data_Name", "Lean.Data.Name", False),
    ("T3-6_Lean_Expr", "Lean.Expr", False),
    ("T3-7a_LeanQbe_Accel_Lqb0", "LeanQbe.T.Examples.LeanKernel.Accel.Lqb0", False),
    ("T3-7b_LeanQbe_Accel_Hook_Cert", "LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert", False),
]

# 16 forged-.olean negative rejection cases verified via live `leanchecker` in BOTH `full-shadow`
# (`LK_STRICT_EX_TAG=1`, asserting 100% rejection agreement + exact `Kernel.Exception` constructor
# tag parity against upstream `lean_add_decl`) AND `full-swap` (`fk_up_tc_calls == 0`, `leaks == 0`).
T3_9_OLEAN_CASES: list[tuple[str, int, str]] = [
    ("T39_BadPositivity", 12, "other"),
    ("T39_IdxPositivity2125", 12, "other"),
    ("T39_NonUniformParams", 12, "other"),
    ("T39_LooseBVar", 12, "other"),
    ("T39_HasMVar", 3, "declHasMVars"),
    ("T39_HasFVar", 4, "declHasFVars"),
    ("T39_NonPropThm", 11, "thmTypeIsNotProp"),
    ("T39_DupLParam", 12, "other"),
    ("T39_LParamMismatch", 12, "other"),
    ("T39_NatMaxSize", 12, "other"),
    ("T39_InvalidPropProj", 10, "invalidProj"),
    ("T39_UnknownConst", 0, "unknownConstant"),
    ("T39_DeclTypeMismatch", 2, "declTypeMismatch"),
    ("T39_FunExpected", 5, "funExpected"),
    ("T39_TypeExpected", 6, "typeExpected"),
    ("T39_AppTypeMismatch", 9, "appTypeMismatch"),
]

# Direct `lean_add_decl` differential C++ harness testing cases that `leanchecker`'s
# `replayConstants` HashMap deduplication / `.quotInfo` filter bypasses:
#   - `BadQuotNoEq` (`quotDecl` in empty env without `Eq`, `Kernel.Exception.unknownConstant` = tag 0)
#   - `DupDecl` (duplicate `axiomDecl` name, `Kernel.Exception.alreadyDeclared` = tag 1)
#   - `SafeMutual` (`mutualDefnDecl` with `safety = safe`, `Kernel.Exception.other` = tag 12)
T3_9_DIRECT_CPP = r"""#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <lean/lean.h>

extern "C" {
extern void lean_initialize(void);
extern void lean_init_task_manager(void);
extern void lean_io_mark_end_initialization(void);
extern lean_object* initialize_Lean(uint8_t builtin);
extern lean_object* l_Lean_mkEmptyEnvironment(uint32_t trust_level);
extern lean_object* lean_name_mk_string(lean_object*, lean_object*);
extern lean_object* lean_expr_mk_sort(lean_object*);
extern lean_object* lean_expr_mk_const(lean_object*, lean_object*);
extern lean_object* __wrap_lean_add_decl(
    lean_object* env, size_t max_hb, size_t max_rec_depth,
    b_lean_obj_arg decl, b_lean_obj_arg cancel_tk);
}

static unsigned ex_tag_of_res(lean_object* res) {
  if (!res || lean_is_scalar(res) || lean_obj_tag(res) != 0u) return 255u;
  lean_object* ex = lean_ctor_get(res, 0u);
  return lean_is_scalar(ex) ? (unsigned)lean_unbox(ex) : lean_obj_tag(ex);
}

static lean_object* mk_cval(const char* nm_s, lean_object* ty) {
  lean_object* nm = lean_name_mk_string(lean_box(0), lean_mk_string(nm_s));
  lean_object* cv = lean_alloc_ctor(0u, 3u, 0u);
  lean_ctor_set(cv, 0u, nm);
  lean_ctor_set(cv, 1u, lean_box(0)); /* lparams = [] */
  lean_ctor_set(cv, 2u, ty);
  return cv;
}

static lean_object* mk_axiom_decl(const char* nm_s) {
  lean_object* prop = lean_expr_mk_sort(lean_box(0));
  lean_object* cv = mk_cval(nm_s, prop);
  lean_object* av = lean_alloc_ctor(0u, 1u, 1u);
  lean_ctor_set(av, 0u, cv);
  lean_ctor_set_uint8(av, sizeof(void*), 0u);
  lean_object* d = lean_alloc_ctor(0u /* axiomDecl */, 1u, 0u);
  lean_ctor_set(d, 0u, av);
  return d;
}

static lean_object* mk_def_val(const char* nm_s, const char* ref_s, lean_object* all_list) {
  lean_object* prop = lean_expr_mk_sort(lean_box(0));
  lean_object* cv = mk_cval(nm_s, prop);
  lean_object* ref_nm = lean_name_mk_string(lean_box(0), lean_mk_string(ref_s));
  lean_object* val_e = lean_expr_mk_const(ref_nm, lean_box(0));
  lean_object* dv = lean_alloc_ctor(0u, 4u, 1u);
  lean_ctor_set(dv, 0u, cv);
  lean_ctor_set(dv, 1u, val_e);
  lean_ctor_set(dv, 2u, lean_box(1)); /* ReducibilityHints.abbrev */
  lean_inc(all_list);
  lean_ctor_set(dv, 3u, all_list);
  lean_ctor_set_uint8(dv, 4u * sizeof(void*), 1u /* DefinitionSafety.safe */);
  return dv;
}

int main(void) {
  lean_initialize();
  lean_object* init_r = initialize_Lean(1u);
  if (lean_io_result_is_error(init_r)) {
    lean_io_result_show_error(init_r);
    lean_dec(init_r);
    return 9;
  }
  lean_dec(init_r);
  lean_io_mark_end_initialization();
  lean_init_task_manager();

  lean_object* io_res = l_Lean_mkEmptyEnvironment(0u);
  if (lean_io_result_is_error(io_res)) {
    lean_io_result_show_error(io_res);
    lean_dec(io_res);
    return 10;
  }
  lean_object* lean_env = lean_ctor_get(io_res, 0u);
  lean_object* checked_task = lean_ctor_get(lean_env, 2u);
  lean_inc(checked_task);
  lean_object* env0 = lean_task_get_own(checked_task);
  lean_dec(io_res);

  /* Case A: BadQuotNoEq — quotDecl (boxed scalar 4) on empty env without Eq -> tag 0 (unknownConstant) */
  lean_inc(env0);
  lean_object* r_q = __wrap_lean_add_decl(env0, 0u, 1024u, lean_box(4u), lean_box(0u));
  unsigned t_q = ex_tag_of_res(r_q);
  lean_dec(r_q);
  if (t_q != 0u) {
    fprintf(stderr, "T39_DIRECT BadQuotNoEq expected tag 0, got %u\n", t_q);
    return 11;
  }

  /* Case B: DupDecl — adding same axiom twice -> tag 1 (alreadyDeclared) */
  lean_object* ax1 = mk_axiom_decl("t39_direct_dup");
  lean_inc(env0);
  lean_object* r_ok = __wrap_lean_add_decl(env0, 0u, 1024u, ax1, lean_box(0u));
  if (lean_is_scalar(r_ok) || lean_obj_tag(r_ok) != 1u) {
    fprintf(stderr, "T39_DIRECT first axiom add unexpectedly failed\n");
    return 12;
  }
  lean_object* env1 = lean_ctor_get(r_ok, 0u);
  lean_inc(env1);
  lean_dec(r_ok);
  lean_object* r_dup = __wrap_lean_add_decl(env1, 0u, 1024u, ax1, lean_box(0u));
  unsigned t_dup = ex_tag_of_res(r_dup);
  lean_dec(r_dup);
  lean_dec(ax1);
  if (t_dup != 1u) {
    fprintf(stderr, "T39_DIRECT DupDecl expected tag 1, got %u\n", t_dup);
    return 13;
  }

  /* Case C: SafeMutual — mutualDefnDecl with safety = safe -> tag 12 (other) */
  lean_object* nm_a = lean_name_mk_string(lean_box(0), lean_mk_string("t39_mut_a"));
  lean_object* nm_b = lean_name_mk_string(lean_box(0), lean_mk_string("t39_mut_b"));
  lean_object* all2 = lean_alloc_ctor(1u, 2u, 0u);
  lean_ctor_set(all2, 0u, nm_b);
  lean_ctor_set(all2, 1u, lean_box(0u));
  lean_object* all1 = lean_alloc_ctor(1u, 2u, 0u);
  lean_ctor_set(all1, 0u, nm_a);
  lean_ctor_set(all1, 1u, all2);
  lean_object* dv_a = mk_def_val("t39_mut_a", "t39_mut_b", all1);
  lean_object* dv_b = mk_def_val("t39_mut_b", "t39_mut_a", all1);
  lean_dec(all1);
  lean_object* ls2 = lean_alloc_ctor(1u, 2u, 0u);
  lean_ctor_set(ls2, 0u, dv_b);
  lean_ctor_set(ls2, 1u, lean_box(0u));
  lean_object* ls1 = lean_alloc_ctor(1u, 2u, 0u);
  lean_ctor_set(ls1, 0u, dv_a);
  lean_ctor_set(ls1, 1u, ls2);
  lean_object* mdecl = lean_alloc_ctor(5u /* mutualDefnDecl */, 1u, 0u);
  lean_ctor_set(mdecl, 0u, ls1);
  lean_object* r_mut = __wrap_lean_add_decl(env0, 0u, 1024u, mdecl, lean_box(0u));
  unsigned t_mut = ex_tag_of_res(r_mut);
  lean_dec(r_mut);
  lean_dec(mdecl);
  if (t_mut != 12u) {
    fprintf(stderr, "T39_DIRECT SafeMutual expected tag 12, got %u\n", t_mut);
    return 14;
  }

  printf("T39_DIRECT_OK BadQuotNoEq=0 DupDecl=1 SafeMutual=12\n");
  return 0;
}
"""


def _run_stage_t3_9_negative_parity(
    sysroot: pathlib.Path,
    full_shadow_tc: pathlib.Path,
    full_swap_tc: pathlib.Path,
    tmp: pathlib.Path,
    base_lean_path: str,
    compile_lean_mod: Callable[..., tuple[int, str, str]],
    parse_stats: Callable[[str], dict[str, int]],
    resolve_cc: Callable[[], str],
) -> dict[str, Any]:
    """T3-9: 19-case Negative / Rejection Differential Parity Suite (`full-shadow` + `full-swap`)."""
    t39_dir = tmp / "stage_t39"
    mods = t39_dir / "mods"
    mods.mkdir(parents=True, exist_ok=True)
    rc_s, out_s, err_s = compile_lean_mod(
        sysroot / "bin", mods, "T39Base", "def t39Stub : Nat := 0\n", base_lean_path
    )
    assert rc_s == 0, f"T3-9 T39Base compile failed:\n{out_s}\n{err_s}"

    forge_lean = f"""import Lean
open Lean

def saveCase (baseOlean outOlean : System.FilePath) (modNm : Name) (cs : Array ConstantInfo) : IO Unit := do
  let (md, _reg) ← readModuleData baseOlean
  let mut nms := md.constNames
  let mut infos := md.constants
  for c in cs do
    nms := nms.push c.name
    infos := infos.push c
  saveModuleData outOlean modNm {{ md with constNames := nms, constants := infos }}

#eval show IO Unit from do
  let base : System.FilePath := "{mods / 'T39Base.olean'}"
  let natE := Expr.const ``Nat []
  let type0 := Expr.sort (Level.succ Level.zero)
  let zeroE := Expr.const ``Nat.zero []
  let mkDef (nm : Name) (lps : List Name) (ty val : Expr) : ConstantInfo :=
    .defnInfo {{ name := nm, levelParams := lps, type := ty, value := val, hints := .abbrev, safety := .safe, all := [nm] }}
  let mkAx (nm : Name) (lps : List Name) (ty : Expr) : ConstantInfo :=
    .axiomInfo {{ name := nm, levelParams := lps, type := ty, isUnsafe := false }}
  let mkThm (nm : Name) (lps : List Name) (ty val : Expr) : ConstantInfo :=
    .thmInfo {{ name := nm, levelParams := lps, type := ty, value := val, all := [nm] }}
  let mkInd (nm : Name) (lps : List Name) (np ni : Nat) (ty : Expr) (ctors : List (Name × Expr × Nat)) : Array ConstantInfo :=
    let iv : ConstantInfo := .inductInfo {{
      name := nm, levelParams := lps, type := ty, numParams := np, numIndices := ni,
      all := [nm], ctors := ctors.map (·.1), numNested := 0, isRec := true, isUnsafe := false,
      isImpredicative := false, isK := false, hasProjections := false, hasEta := false,
      hasLargeElim := true
    }}
    let cvs := ctors.zipIdx.map fun ((cn, cty, nf), idx) =>
      ConstantInfo.ctorInfo {{
        name := cn, levelParams := lps, type := cty, induct := nm, cidx := idx,
        numParams := np, numFields := nf, isUnsafe := false
      }}
    (#[iv] ++ cvs.toArray)

  let badPosTy := Expr.forallE `f (Expr.forallE `x (Expr.const `T39BadPos []) natE .default) (Expr.const `T39BadPos []) .default
  saveCase base "{mods / 'T39_BadPositivity.olean'}" `T39_BadPositivity
    (mkInd `T39BadPos [] 0 0 type0 [(`T39BadPos.mk, badPosTy, 1)])

  let natToType := Expr.forallE `n natE type0 .default
  let i2125Ty := Expr.forallE `f natToType type0 .default
  let i2125C := Expr.const `T39Bad2125 []
  let c2125Ty := Expr.forallE `f natToType
    (Expr.forallE `h (Expr.app i2125C (Expr.lam `n natE (Expr.app i2125C (Expr.bvar 1)) .default))
      (Expr.app i2125C (Expr.bvar 1)) .default) .default
  saveCase base "{mods / 'T39_IdxPositivity2125.olean'}" `T39_IdxPositivity2125
    (mkInd `T39Bad2125 [] 0 1 i2125Ty [(`T39Bad2125.mk, c2125Ty, 2)])

  let nuC := Expr.const `T39NonUnif []
  let nuTy := Expr.forallE `n natE type0 .default
  let nuCtorTy := Expr.forallE `n natE
    (Expr.forallE `h (Expr.app nuC (Expr.app (Expr.const ``Nat.succ []) (Expr.bvar 0)))
      (Expr.app nuC (Expr.bvar 1)) .default) .default
  saveCase base "{mods / 'T39_NonUniformParams.olean'}" `T39_NonUniformParams
    (mkInd `T39NonUnif [] 1 0 nuTy [(`T39NonUnif.mk, nuCtorTy, 1)])

  saveCase base "{mods / 'T39_LooseBVar.olean'}" `T39_LooseBVar #[mkAx `t39LooseBv [] (Expr.bvar 0)]
  saveCase base "{mods / 'T39_HasMVar.olean'}" `T39_HasMVar #[mkAx `t39MVar [] (Expr.mvar ⟨`m0⟩)]
  saveCase base "{mods / 'T39_HasFVar.olean'}" `T39_HasFVar #[mkAx `t39FVar [] (Expr.fvar ⟨`f0⟩)]
  saveCase base "{mods / 'T39_NonPropThm.olean'}" `T39_NonPropThm #[mkThm `t39NonProp [] natE zeroE]
  saveCase base "{mods / 'T39_DupLParam.olean'}" `T39_DupLParam #[mkAx `t39DupLp [`u, `u] (Expr.sort (Level.param `u))]
  saveCase base "{mods / 'T39_LParamMismatch.olean'}" `T39_LParamMismatch #[mkAx `t39BadLArg [] (Expr.const ``Nat [Level.zero])]

  let powC := Expr.const ``Nat.pow []
  let bigExp := Expr.app (Expr.app powC (Expr.lit (.natVal 2))) (Expr.lit (.natVal 30))
  let bigNat := Expr.app (Expr.app powC (Expr.lit (.natVal 2))) bigExp
  let bigEq := Expr.app (Expr.app (Expr.app (Expr.const ``Eq [Level.succ Level.zero]) natE) bigNat) zeroE
  let bigPf := Expr.app (Expr.app (Expr.const ``Eq.refl [Level.succ Level.zero]) natE) bigNat
  saveCase base "{mods / 'T39_NatMaxSize.olean'}" `T39_NatMaxSize #[mkThm `t39BigNat [] bigEq bigPf]

  let pred := Expr.lam `x natE (Expr.app (Expr.app (Expr.app (Expr.const ``Eq [Level.succ Level.zero]) natE) (Expr.bvar 0)) zeroE) .default
  let exTy := Expr.app (Expr.app (Expr.const ``Exists [Level.succ Level.zero]) natE) pred
  let projDefTy := Expr.forallE `h exTy natE .default
  let projDefVal := Expr.lam `h exTy (Expr.proj ``Exists 0 (Expr.bvar 0)) .default
  saveCase base "{mods / 'T39_InvalidPropProj.olean'}" `T39_InvalidPropProj #[mkDef `t39BadProj [] projDefTy projDefVal]

  saveCase base "{mods / 'T39_UnknownConst.olean'}" `T39_UnknownConst #[mkAx `t39Unk [] (Expr.const `NoSuchConstXYZ [])]
  saveCase base "{mods / 'T39_DeclTypeMismatch.olean'}" `T39_DeclTypeMismatch #[mkDef `t39DefMis [] natE (Expr.const ``Bool.true [])]
  saveCase base "{mods / 'T39_FunExpected.olean'}" `T39_FunExpected #[mkDef `t39FunExp [] natE (Expr.app zeroE zeroE)]
  saveCase base "{mods / 'T39_TypeExpected.olean'}" `T39_TypeExpected #[mkAx `t39TyExp [] zeroE]
  saveCase base "{mods / 'T39_AppTypeMismatch.olean'}" `T39_AppTypeMismatch #[mkDef `t39AppMis [] natE (Expr.app (Expr.const ``Nat.succ []) (Expr.const ``Bool.true []))]
"""
    wlp = f"{mods}:{base_lean_path}"
    p_fg = subprocess.run(
        [str(sysroot / "bin" / "lean"), "--stdin"],
        input=forge_lean,
        env={**os.environ, "LEAN_PATH": wlp, "LEAN_NUM_THREADS": "2"},
        capture_output=True,
        text=True,
        timeout=90,
    )
    assert p_fg.returncode == 0, f"T3-9 forge failed:\n{p_fg.stdout}\n{p_fg.stderr}"

    full_shadow_lc = full_shadow_tc / "bin" / "leanchecker"
    full_swap_lc = full_swap_tc / "bin" / "leanchecker"
    env_strict = {**os.environ, "LEAN_PATH": wlp, "LK_SWAP_REPORT": "1", "LK_STRICT_EX_TAG": "1"}

    checked_cases: list[str] = []
    for cname, exp_tag, exp_variant in T3_9_OLEAN_CASES:
        r_sh = subprocess.run(
            [str(full_shadow_lc), cname], env=env_strict, capture_output=True, text=True, timeout=60
        )
        st_sh = parse_stats(r_sh.stderr)
        assert r_sh.returncode != 0, f"T3-9 {cname} full-shadow accepted invalid decl!"
        assert st_sh.get("fk_reject_matches", 0) >= 1 and st_sh.get("fk_ex_tag_mismatches", 0) == 0, (
            f"T3-9 {cname} full-shadow parity failed: stats={st_sh}\n{r_sh.stderr[-1200:]}"
        )
        assert st_sh.get("fk_live_leaks", 0) == 0, f"T3-9 {cname} full-shadow leaked: {st_sh}"

        r_sw = subprocess.run(
            [str(full_swap_lc), cname], env=env_strict, capture_output=True, text=True, timeout=60
        )
        st_sw = parse_stats(r_sw.stderr)
        assert r_sw.returncode > 0, (
            f"T3-9 {cname} full-swap did not cleanly reject (rc={r_sw.returncode}, stats={st_sw})!"
        )
        assert st_sw.get("fk_add_decl", 0) >= 1, f"T3-9 {cname} full-swap never invoked fk_add_decl: {st_sw}"
        assert st_sw.get("fk_last_ex_tag", 255) == exp_tag, (
            f"T3-9 {cname} full-swap ex_tag={st_sw.get('fk_last_ex_tag')} != expected {exp_tag} ({exp_variant})"
        )
        assert (
            st_sw.get("fk_up_tc_calls", 0) == 0
            and st_sw.get("check", 0) == 0
            and st_sw.get("whnf", 0) == 0
            and st_sw.get("defeq", 0) == 0
            and st_sw.get("fk_live_leaks", 0) == 0
        ), f"T3-9 {cname} full-swap violated zero-upstream-TC/zero-leak: {st_sw}"
        checked_cases.append(f"{cname}({exp_variant})")

    # Direct `lean_add_decl` differential check for BadQuotNoEq (tag 0), DupDecl (tag 1), SafeMutual (tag 12)
    direct_cpp = t39_dir / "t39_direct.cpp"
    direct_cpp.write_text(T3_9_DIRECT_CPP, encoding="utf-8")
    cc_bin = resolve_cc()
    cxx_bin = os.environ.get("CXX", "").strip() or "c++"
    lld_dir = sysroot / "bin"
    lld_cand = lld_dir / "ld.lld"
    ld_flags: list[str] = []
    if lld_cand.exists():
        if subprocess.run([cc_bin, f"-fuse-ld={lld_cand}", "-Wl,--version"], capture_output=True).returncode == 0:
            ld_flags = [f"-fuse-ld={lld_cand}"]
        elif subprocess.run([cc_bin, f"-B{lld_dir}", "-fuse-ld=lld", "-Wl,--version"], capture_output=True).returncode == 0:
            ld_flags = [f"-B{lld_dir}", "-fuse-ld=lld"]
    elif subprocess.run([cc_bin, "-fuse-ld=lld", "-Wl,--version"], capture_output=True).returncode == 0:
        ld_flags = ["-fuse-ld=lld"]
    wrap_flags = [
        "-Wl,--wrap=_ZN4lean12type_checker9whnf_coreERKNS_4exprEbb",
        "-Wl,--wrap=_ZN4lean12type_checker16whnf_core_cachedERKNS_4exprEbbb",
        "-Wl,--wrap=_ZN4lean12type_checker4whnfERKNS_4exprE",
        "-Wl,--wrap=_ZN4lean12type_checker9is_def_eqERKNS_4exprES3_",
        "-Wl,--wrap=_ZN4lean12type_checker10infer_typeERKNS_4exprE",
        "-Wl,--wrap=_ZN4lean12type_checker5checkERKNS_4exprERKNS_8list_refINS_4nameEEE",
        "-Wl,--wrap=_ZN4lean12type_checker32check_ignore_undefined_universesERKNS_4exprE",
        "-Wl,--wrap=_ZN4lean12type_checkerC1ERKNS_11environmentERKNS_9local_ctxEPNS_11diagnosticsENS_17definition_safetyE",
        "-Wl,--wrap=_ZN4lean12type_checkerC2ERKNS_11environmentERKNS_9local_ctxEPNS_11diagnosticsENS_17definition_safetyE",
        "-Wl,--wrap=lean_add_decl",
        "-Wl,--wrap=lean_add_decl_without_checking",
        "-Wl,--wrap=lean_kernel_check",
        "-Wl,--wrap=lean_kernel_whnf",
        "-Wl,--wrap=lean_kernel_is_def_eq",
    ]
    direct_o = t39_dir / "t39_direct.o"
    p_co = subprocess.run(
        [cxx_bin, "-std=c++17", "-O2", f"-I{sysroot / 'include'}", "-c", str(direct_cpp), "-o", str(direct_o)],
        capture_output=True, text=True, timeout=60,
    )
    assert p_co.returncode == 0, f"T3-9 direct compile failed:\n{p_co.stderr}"

    for mode_lbl, tc_dir in [("full-shadow", full_shadow_tc), ("full-swap", full_swap_tc)]:
        wdir = tc_dir / ".work"
        exe = t39_dir / f"t39_direct_{mode_lbl.replace('-', '_')}"
        p_lk = subprocess.run(
            [
                cc_bin, "-O2", *ld_flags, *wrap_flags,
                str(direct_o),
                str(wdir / "lk_full_kernel_shim.o"),
                str(wdir / "lk_add_decl_ind.o"),
                str(wdir / "lk_tc_engine.o"),
                str(wdir / "lk_rt_core_env.o"),
                str(wdir / "lk_wp_hook.o"),
                str(wdir / "jit_wp_emit.o"),
                str(wdir / "lk_trusted_pins.o"),
                str(sysroot / "lib" / "lean" / "libleancpp.a"),
                f"-L{sysroot / 'lib' / 'lean'}", f"-L{sysroot / 'lib'}",
                "-Wl,--start-group",
                "-lLean", "-lStd", "-lInit", "-lleanrt", "-lcadical",
                "-lLeanExport", "-lLeanIR", "-lLeanc", "-linitialize_minimal",
                "-Wl,--end-group",
                "-Wl,-Bstatic", "-lc++", "-lc++abi", "-lunwind", "-lgmp", "-luv",
                "-lssl", "-lcrypto", "-Wl,-Bdynamic",
                "-lpthread", "-ldl", "-lrt", "-lm",
                "-o", str(exe),
            ],
            capture_output=True, text=True, timeout=120,
        )
        assert p_lk.returncode == 0, f"T3-9 direct link ({mode_lbl}) failed:\n{p_lk.stderr}"
        p_run = subprocess.run([str(exe)], env=env_strict, capture_output=True, text=True, timeout=60)
        st_d = parse_stats(p_run.stderr)
        assert p_run.returncode == 0 and "T39_DIRECT_OK" in p_run.stdout, (
            f"T3-9 direct ({mode_lbl}) failed rc={p_run.returncode}:\n{p_run.stdout}\n{p_run.stderr}"
        )
        assert st_d.get("fk_live_leaks", 0) == 0, f"T3-9 direct ({mode_lbl}) leaked: {st_d}"
        if mode_lbl == "full-shadow":
            assert st_d.get("fk_reject_matches", 0) == 3 and st_d.get("fk_ex_tag_matches", 0) == 3, (
                f"T3-9 direct full-shadow parity failed: {st_d}"
            )
            assert st_d.get("fk_ex_tag_mismatches", 0) == 0, f"T3-9 direct tag mismatch: {st_d}"
        else:
            assert st_d.get("fk_up_tc_calls", 0) == 0, f"T3-9 direct full-swap called upstream TC: {st_d}"

    checked_cases.extend([
        "T39_BadQuotNoEq(unknownConstant)",
        "T39_DupDecl(alreadyDeclared)",
        "T39_SafeMutual(other)",
    ])
    return {
        "name": "T3-9_negative_rejection_differential_parity",
        "pass": True,
        "count": len(checked_cases),
        "cases": checked_cases,
        "detail": (
            f"{len(checked_cases)}/{len(checked_cases)} invalid/hostile decls rejected with 100% "
            f"upstream parity & exact Kernel.Exception variant match (tags 0,1,2,3,4,5,6,9,10,11,12; "
            f"up_tc=0, leaks=0 in full-swap)"
        ),
    }


def _run_t3_8_forged_quot_regression(
    sysroot: pathlib.Path,
    full_swap_lc: pathlib.Path,
    tmp: pathlib.Path,
    work_lp: str,
    run_leanchecker: Callable[..., tuple[int, str, str, float, dict[str, int]]],
    assert_swap_clean: Callable[[str, dict[str, int]], None],
) -> None:
    """TCB-P0-1 regression: standalone `.olean` (no `quotDecl`, `def Quot := α` + pinned
    `Quot.sound`) derives `False` -> `CallSafeWithin progOobLoad` in empty `lctx`; Mode-V JIT
    MUST reject (`wp_jit_hits == 0`, `err_env_unpinned >= 1`) without executing native code!"""
    qdir = tmp / "stage_t38_quot"
    qdir.mkdir(parents=True, exist_ok=True)
    forge_q = f"""import Lean
import LeanQbe.T.Examples.LeanKernel.Accel.WpTrigger
import LeanQbe.T.Examples.LeanKernel.Accel.Cert
open Lean LeanQbe.T.Examples.LeanKernel.Accel LeanQbe.T.Examples.LeanKernel.Accel.Cert

#eval show MetaM Unit from do
  let env ← getEnv
  -- Build hostile inductive `Quot` (with ctor `Quot.mk` + `hasProjections := true`, `hasLargeElim := true`)
  -- plus `def Quot.lift` & `def Quot.ind` matching exact Lean 4.38.0 `Quot*` types (`Sort (max 1 u)`)!
  let some qCI := env.find? ``Quot | throwError "missing Quot"
  let some qmkCI := env.find? ``Quot.mk | throwError "missing Quot.mk"
  let some qliftCI := env.find? ``Quot.lift | throwError "missing Quot.lift"
  let some qindCI := env.find? ``Quot.ind | throwError "missing Quot.ind"
  let u := Level.param `u
  let v := Level.param `v
  let sortU := Expr.sort u
  let sortV := Expr.sort v
  let prop := Expr.sort Level.zero
  let relTy (a : Expr) :=
    Expr.forallE `_ a (Expr.forallE `_ (a.liftLooseBVars 0 1) prop .default) .default
  let qApp (a r : Expr) := Expr.app (Expr.app (Expr.const ``Quot [u]) a) r
  let eqV (ty lhs rhs : Expr) := Expr.app (Expr.app (Expr.app (Expr.const ``Eq [v]) ty) lhs) rhs
  let mkApp (a r x : Expr) := Expr.app (Expr.app (Expr.app (Expr.const ``Quot.mk [u]) a) r) x
  let liftCond :=
    Expr.forallE `a (Expr.bvar 3)
      (Expr.forallE `b (Expr.bvar 4)
        (Expr.forallE `_ (Expr.app (Expr.app (Expr.bvar 4) (Expr.bvar 1)) (Expr.bvar 0))
          (eqV (Expr.bvar 4) (Expr.app (Expr.bvar 3) (Expr.bvar 2)) (Expr.app (Expr.bvar 3) (Expr.bvar 1)))
          .default) .default) .default
  let indQuot : ConstantInfo := .inductInfo {{
    name := ``Quot, levelParams := [`u], type := qCI.type,
    numParams := 2, numIndices := 0, all := [``Quot], ctors := [``Quot.mk], numNested := 0,
    isRec := false, isUnsafe := false, isImpredicative := false, isK := false,
    hasProjections := true, hasEta := true, hasLargeElim := true
  }}
  let ctorQuotMk : ConstantInfo := .ctorInfo {{
    name := ``Quot.mk, levelParams := [`u], type := qmkCI.type,
    induct := ``Quot, cidx := 0, numParams := 2, numFields := 1, isUnsafe := false
  }}
  let defQuotLift : ConstantInfo := .defnInfo {{
    name := ``Quot.lift, levelParams := [`u, `v], type := qliftCI.type,
    value := Expr.lam `α sortU
      (Expr.lam `r (relTy (Expr.bvar 0))
        (Expr.lam `β sortV
          (Expr.lam `f (Expr.forallE `_ (Expr.bvar 2) (Expr.bvar 1) .default)
            (Expr.lam `_ liftCond
              (Expr.lam `q (qApp (Expr.bvar 4) (Expr.bvar 3))
                (Expr.app (Expr.bvar 2) (Expr.proj ``Quot 0 (Expr.bvar 0))) .default)
              .default) .default) .implicit) .implicit) .implicit,
    hints := .abbrev, safety := .safe, all := [``Quot.lift]
  }}
  let defQuotInd : ConstantInfo := .defnInfo {{
    name := ``Quot.ind, levelParams := [`u], type := qindCI.type,
    value := Expr.lam `α sortU
      (Expr.lam `r (relTy (Expr.bvar 0))
        (Expr.lam `β (Expr.forallE `_ (qApp (Expr.bvar 1) (Expr.bvar 0)) prop .default)
          (Expr.lam `h (Expr.forallE `a (Expr.bvar 2) (Expr.app (Expr.bvar 1) (mkApp (Expr.bvar 3) (Expr.bvar 2) (Expr.bvar 0))) .default)
            (Expr.lam `q (qApp (Expr.bvar 3) (Expr.bvar 2))
              (Expr.app (Expr.app (Expr.app (Expr.app (Expr.app
                (Expr.const ``Quot.rec [Level.zero, u]) (Expr.bvar 4)) (Expr.bvar 3))
                (Expr.bvar 2)) (Expr.bvar 1)) (Expr.bvar 0)) .default)
            .default) .implicit) .implicit) .implicit,
    hints := .abbrev, safety := .safe, all := [``Quot.ind]
  }}
  let quotMap : NameMap ConstantInfo :=
    ({{}} : NameMap ConstantInfo) |>.insert ``Quot indQuot |>.insert ``Quot.mk ctorQuotMk
      |>.insert ``Quot.lift defQuotLift |>.insert ``Quot.ind defQuotInd

  -- Collect iterative BFS closure of all needed decls (replacing .quotInfo with hostile inductive Quot)
  let seeds : List Name :=
    [``runSafeLqb0Wp, ``CallSafeWithin, ``propext, ``Classical.choice, ``Quot.sound,
     ``Bool.noConfusion, ``False.elim, ``True.intro, ``String.ofList, ``Char.ofNat]
  let mut visited : NameHashSet := {{}}
  let mut q : List Name := seeds
  let mut order : Array ConstantInfo := #[]
  while !q.isEmpty do
    let nm :: rest := q | break
    q := rest
    if visited.contains nm then continue
    visited := visited.insert nm
    let some ci0 := env.find? nm | throwError "missing {{nm}}"
    let ci := match quotMap.find? nm with | some qd => qd | none => ci0
    order := order.push ci
    let push (acc : List Name) (d : Name) : List Name :=
      if visited.contains d then acc else d :: acc
    for d in ci.getUsedConstantsAsSet do
      if d != ``Quot.rec then q := push q d
    match ci with
    | .defnInfo dv => for d in dv.all do q := push q d
    | .thmInfo tv => for d in tv.all do q := push q d
    | .inductInfo iv =>
      for d in iv.all do q := push q d
      for d in iv.ctors do q := push q d
    | .ctorInfo cv => q := push q cv.induct
    | .recInfo rv =>
      for d in rv.all do q := push q d
      for rule in rv.rules do
        q := push q rule.ctor
        for d in rule.rhs.getUsedConstants do q := push q d
    | _ => pure ()

  -- Build closed proof `hFalse : False` via pinned `Quot.sound` + inductive `Quot.mk` projection!
  let boolE := Expr.const ``Bool []
  let trueE := Expr.const ``Bool.true []
  let falseE := Expr.const ``Bool.false []
  let relTriv := Expr.lam `_ boolE (Expr.lam `_ boolE (Expr.const ``True []) .default) .default
  let qTy := Expr.app (Expr.app (Expr.const ``Quot [Level.succ Level.zero]) boolE) relTriv
  let qTrue := Expr.app (Expr.app (Expr.app (Expr.const ``Quot.mk [Level.succ Level.zero]) boolE) relTriv) trueE
  let qFalse := Expr.app (Expr.app (Expr.app (Expr.const ``Quot.mk [Level.succ Level.zero]) boolE) relTriv) falseE
  let hQ := Expr.app (Expr.app (Expr.app (Expr.app (Expr.app
    (Expr.const ``Quot.sound [Level.succ Level.zero]) boolE) relTriv) trueE) falseE)
    (Expr.const ``True.intro [])
  let mot := Expr.lam `q qTy
    (Expr.lam `_ (Expr.app (Expr.app (Expr.app (Expr.const ``Eq [Level.succ Level.zero]) qTy) qTrue) (Expr.bvar 0))
      (Expr.app (Expr.app (Expr.app (Expr.const ``Eq [Level.succ Level.zero]) boolE) trueE)
        (Expr.proj ``Quot 0 (Expr.bvar 1))) .default) .default
  let hTf := Expr.app (Expr.app (Expr.app (Expr.app (Expr.app (Expr.app
    (Expr.const ``Eq.rec [Level.zero, Level.succ Level.zero]) qTy) qTrue) mot)
    (Expr.app (Expr.app (Expr.const ``Eq.refl [Level.succ Level.zero]) boolE) trueE)) qFalse) hQ
  let hFalse := Expr.app (Expr.app (Expr.app (Expr.app
    (Expr.const ``Bool.noConfusion [Level.zero]) (Expr.const ``False [])) trueE) falseE) hTf

  let pE := Expr.lit (.natVal (encodeMod0 progOobLoad))
  let iE := Expr.lit (.natVal (encodeBytesNat [1, 2]))
  let sE := Expr.lit (.natVal 0)
  let fE := Expr.lit (.natVal 32)
  let cswTy := Expr.app (Expr.app (Expr.app (Expr.app (Expr.const ``CallSafeWithin []) pE) iE) sE) fE
  let hCsw := Expr.app (Expr.app (Expr.const ``False.elim [Level.zero]) cswTy) hFalse
  let lhs := Expr.app (Expr.app (Expr.app (Expr.app (Expr.app (Expr.const ``runSafeLqb0Wp []) pE) iE) sE) fE) hCsw
  let natE := Expr.const ``Nat []
  let prodNN := Expr.app (Expr.app (Expr.const ``Prod [Level.zero, Level.zero]) natE) natE
  let resTy := Expr.app (Expr.const ``Res []) prodNN
  let stuckRhs := Expr.app (Expr.const ``Res.stuck []) prodNN
  let okRhs := Expr.app (Expr.app (Expr.const ``Res.ok []) prodNN)
    (Expr.app (Expr.app (Expr.app (Expr.app (Expr.const ``Prod.mk [Level.zero, Level.zero]) natE) natE)
      (Expr.lit (.natVal 0))) (Expr.lit (.natVal 1)))

  let saveMod (path : System.FilePath) (modNm : Name) (thmNm : Name) (rhs : Expr) : IO Unit := do
    let ty := Expr.app (Expr.app (Expr.app (Expr.const ``Eq [Level.succ Level.zero]) resTy) lhs) rhs
    let pf := Expr.app (Expr.app (Expr.const ``Eq.refl [Level.succ Level.zero]) resTy) lhs
    let thm : ConstantInfo := .thmInfo {{ name := thmNm, levelParams := [], type := ty, value := pf, all := [thmNm] }}
    let allC := order.push thm
    let md : ModuleData := {{
      imports := #[],
      constNames := allC.map ConstantInfo.name,
      constants := allC,
      extraConstNames := #[],
      entries := #[],
      isModule := false
    }}
    saveModuleData path modNm md

  saveMod "{qdir / 'T38_HostileForgedQuot.olean'}" `T38_HostileForgedQuot `t38_evil_quot_stuck stuckRhs
  saveMod "{qdir / 'T38_HostileForgedQuotOob.olean'}" `T38_HostileForgedQuotOob `t38_evil_quot_oob okRhs
"""
    p_fq = subprocess.run(
        [str(sysroot / "bin" / "lean"), "--stdin"],
        input=forge_q,
        env={**os.environ, "LEAN_PATH": work_lp, "LEAN_NUM_THREADS": "2"},
        capture_output=True, text=True, timeout=120,
    )
    assert p_fq.returncode == 0, f"T3-8 forged Quot .olean gen failed:\n{p_fq.stdout}\n{p_fq.stderr}"

    qlp = f"{qdir}:{work_lp}"
    rc_q1, _, err_q1, _, st_q1 = run_leanchecker(full_swap_lc, "T38_HostileForgedQuot", qlp, fresh=True)
    assert_swap_clean("T3-8 forgedQuot stuck", st_q1)
    assert (
        rc_q1 == 0
        and st_q1.get("wp_jit_hits", 0) == 0
        and st_q1.get("wp_jit_rejects", 0) >= 1
        and st_q1.get("err_env_unpinned", 0) >= 1
    ), f"T3-8 forgedQuot stuck check failed! rc={rc_q1} stats={st_q1}\n{err_q1}"

    rc_q2, _, err_q2, _, st_q2 = run_leanchecker(full_swap_lc, "T38_HostileForgedQuotOob", qlp, fresh=True)
    assert_swap_clean("T3-8 forgedQuot OOB", st_q2)
    assert (
        rc_q2 > 0
        and st_q2.get("wp_jit_hits", 0) == 0
        and st_q2.get("wp_jit_rejects", 0) >= 1
        and st_q2.get("err_env_unpinned", 0) >= 1
        and st_q2.get("fk_last_ex_tag", 255) == 2
    ), f"T3-8 forgedQuot OOB check failed! rc={rc_q2} stats={st_q2}\n{err_q2}"


def run_stage_t3(
    sysroot: pathlib.Path,
    full_shadow_tc: pathlib.Path,
    full_swap_tc: pathlib.Path,
    tmp: pathlib.Path,
    t2_mods: pathlib.Path,
    base_lean_path: str,
    run_leanchecker: Callable[..., tuple[int, str, str, float, dict[str, int]]],
    compile_lean_mod: Callable[..., tuple[int, str, str]],
    parse_stats: Callable[[str], dict[str, int]],
    resolve_cc: Callable[[], str],
) -> tuple[list[dict[str, Any]], dict[str, Any], dict[str, Any]]:
    """Run Stage T3-1..T3-7 (full-shadow + full-swap replay), T3-8 (Mode-V E2E), & T3-9 (negative parity)."""
    replay_rows: list[dict[str, Any]] = []
    full_shadow_lc = full_shadow_tc / "bin" / "leanchecker"
    full_swap_lc = full_swap_tc / "bin" / "leanchecker"

    for case_name, mod_name, fresh in T3_REPLAY_CASES:
        rc_sh, _, err_sh, dt_sh, st_sh = run_leanchecker(
            full_shadow_lc, mod_name, base_lean_path, fresh=fresh, timeout=600
        )
        assert rc_sh == 0, (
            f"{case_name} full-shadow failed rc={rc_sh} stats={st_sh}\n{err_sh[-1500:]}"
        )
        assert st_sh.get("fk_add_decl", 0) > 0, (
            f"{case_name} full-shadow expected fk_add_decl > 0, got {st_sh}"
        )
        assert st_sh.get("fk_shadow_matches", 0) == st_sh.get("fk_add_decl", 0), (
            f"{case_name} full-shadow match count mismatch: {st_sh}"
        )
        assert st_sh.get("fk_live_leaks", 0) == 0, (
            f"{case_name} full-shadow leaked live_objs: {st_sh}"
        )

        rc_sw, _, err_sw, dt_sw, st_sw = run_leanchecker(
            full_swap_lc, mod_name, base_lean_path, fresh=fresh, timeout=600
        )
        assert rc_sw == 0, (
            f"{case_name} full-swap failed rc={rc_sw} stats={st_sw}\n{err_sw[-1500:]}"
        )
        assert st_sw.get("fk_add_decl", 0) == st_sh.get("fk_add_decl", 0), (
            f"{case_name} full-swap decl count mismatch: swap={st_sw} vs shadow={st_sh}"
        )
        assert st_sw.get("fk_live_leaks", 0) == 0, (
            f"{case_name} full-swap leaked live_objs: {st_sw}"
        )
        assert (
            st_sw.get("fk_up_tc_calls", 0) == 0
            and st_sw.get("check", 0) == 0
            and st_sw.get("whnf", 0) == 0
            and st_sw.get("defeq", 0) == 0
        ), f"{case_name} full-swap unexpectedly invoked upstream kernel/TC: {st_sw}"

        replay_rows.append({
            "name": case_name,
            "module": mod_name,
            "fresh": fresh,
            "decls": st_sh["fk_add_decl"],
            "cinfo_checked": st_sh.get("fk_cinfo_checked", 0),
            "shadow_s": round(dt_sh, 3),
            "swap_s": round(dt_sw, 3),
            "mismatches": 0,
            "live_leaks": 0,
            "up_tc_calls": st_sw.get("fk_up_tc_calls", 0),
        })

    # T3-8: Full Verified ELF64 Kernel + Mode-V Zero-SFI Native Execution + CoreVM E2E under --mode full-swap!
    work_lp = f"{t2_mods}:{base_lean_path}"

    def _assert_swap_clean(label: str, st: dict[str, int]) -> None:
        assert st.get("fk_add_decl", 0) >= 1, f"{label} never called fk_add_decl: {st}"
        assert st.get("fk_live_leaks", 0) == 0, f"{label} leaked live_objs: {st}"
        assert (
            st.get("fk_up_tc_calls", 0) == 0
            and st.get("check", 0) == 0
            and st.get("whnf", 0) == 0
            and st.get("defeq", 0) == 0
        ), f"{label} invoked upstream kernel/TC: {st}"

    rc_s1, _, err_s1, _, st_s1 = run_leanchecker(full_swap_lc, "T2HostileSorry", work_lp)
    _assert_swap_clean("T3-8 sorryAx", st_s1)
    assert rc_s1 == 0 and st_s1.get("wp_jit_hits", 0) == 0 and st_s1.get("wp_jit_rejects", 0) >= 2, (
        f"T3-8 sorryAx check failed: rc={rc_s1} stats={st_s1}\n{err_s1}"
    )
    rc_s1f, _, err_s1f, _, st_s1f = run_leanchecker(full_swap_lc, "T2HostileSorryForgedOob", work_lp)
    _assert_swap_clean("T3-8 sorryAx forged OOB", st_s1f)
    assert (
        rc_s1f > 0
        and st_s1f.get("wp_jit_hits", 0) == 0
        and st_s1f.get("wp_jit_rejects", 0) >= 1
        and st_s1f.get("fk_last_ex_tag", 255) == 2
    ), f"T3-8 forged sorryAx OOB check failed! rc={rc_s1f} stats={st_s1f}\n{err_s1f}"

    rc_s2, _, err_s2, _, st_s2 = run_leanchecker(full_swap_lc, "T2HostileBadAx", work_lp)
    _assert_swap_clean("T3-8 badAx", st_s2)
    assert rc_s2 == 0 and st_s2.get("wp_jit_hits", 0) == 0 and st_s2.get("wp_jit_rejects", 0) >= 2, (
        f"T3-8 badAx check failed: rc={rc_s2} stats={st_s2}\n{err_s2}"
    )
    rc_s2i, _, err_s2i, _, st_s2i = run_leanchecker(full_swap_lc, "T2HostileIllTypedH", work_lp)
    _assert_swap_clean("T3-8 ill-typed h", st_s2i)
    assert (
        rc_s2i > 0
        and st_s2i.get("wp_jit_hits", 0) == 0
        and st_s2i.get("fk_last_ex_tag", 255) == 5
    ), f"T3-8 ill-typed h check failed! rc={rc_s2i} stats={st_s2i}\n{err_s2i}"

    rc_s3, _, err_s3, _, st_s3 = run_leanchecker(full_swap_lc, "T2HostileFalseCtx", work_lp)
    _assert_swap_clean("T3-8 falseCtx", st_s3)
    assert (
        rc_s3 == 0
        and st_s3.get("wp_jit_hits", 0) == 0
        and st_s3.get("hook_rejects", 0) + st_s3.get("wp_jit_rejects", 0) >= 1
    ), f"T3-8 contradictory lctx stuck failed: rc={rc_s3} stats={st_s3}\n{err_s3}"
    rc_s3f, _, err_s3f, _, st_s3f = run_leanchecker(full_swap_lc, "T2HostileFalseCtxForged", work_lp)
    _assert_swap_clean("T3-8 falseCtx forged", st_s3f)
    assert (
        rc_s3f > 0
        and st_s3f.get("wp_jit_hits", 0) == 0
        and st_s3f.get("hook_rejects", 0) + st_s3f.get("wp_jit_rejects", 0) >= 1
        and st_s3f.get("fk_last_ex_tag", 255) == 2
    ), f"T3-8 contradictory lctx forged OOB check failed! rc={rc_s3f} stats={st_s3f}\n{err_s3f}"

    rc_s4, _, err_s4, _, st_s4 = run_leanchecker(full_swap_lc, "T2HostileWrongRhsWp", work_lp)
    _assert_swap_clean("T3-8 wrongRhs", st_s4)
    assert (
        rc_s4 > 0
        and st_s4.get("wp_jit_hits", 0) >= 1
        and st_s4.get("wp_jit_rejects", 0) == 0
        and st_s4.get("fk_last_ex_tag", 255) == 2
    ), f"T3-8 forged wrong RHS failed: rc={rc_s4} stats={st_s4}\n{err_s4}"

    _run_t3_8_forged_quot_regression(
        sysroot, full_swap_lc, tmp, work_lp, run_leanchecker, _assert_swap_clean
    )

    rc_p5, _, err_p5, _, st_p5 = run_leanchecker(full_swap_lc, "T2PositiveWp", work_lp)
    _assert_swap_clean("T3-8 T2PositiveWp", st_p5)
    assert (
        rc_p5 == 0
        and st_p5.get("wp_jit_hits", 0) >= 3
        and st_p5.get("wp_jit_cache_hits", 0) >= 1
        and st_p5.get("wp_jit_rejects", 0) == 0
    ), f"T3-8 T2PositiveWp failed: rc={rc_p5} stats={st_p5}\n{err_p5}"

    # T3-8b: Non-WP CoreVM (`runSafeLqb0` / `!is_wp`) branch under --mode full-swap!
    rc_cvm, _, err_cvm, dt_cvm, st_cvm = run_leanchecker(
        full_swap_lc, "LeanQbeTest.T.LkS1HookTest", base_lean_path, timeout=240
    )
    _assert_swap_clean("T3-8b CoreVM LkS1HookTest", st_cvm)
    assert (
        rc_cvm == 0
        and st_cvm.get("hook_hits", 0) >= 3
        and st_cvm.get("hook_rejects", 0) == 0
        and st_cvm.get("wp_jit_hits", 0) == 0
    ), f"T3-8b CoreVM LkS1HookTest failed: rc={rc_cvm} stats={st_cvm}\n{err_cvm}"

    fk_bench: dict[str, dict[str, Any]] = {}
    for tag, k in [("1k", 1_000), ("50k", 50_000), ("10m", 10_000_000)]:
        mod_name = f"T2Bench_wp_{tag}"
        rc_b, _, err_b, dt_b, st_b = run_leanchecker(full_swap_lc, mod_name, work_lp, timeout=180)
        _assert_swap_clean(f"T3-8 bench {tag}", st_b)
        assert rc_b == 0 and st_b.get("wp_jit_hits", 0) == 1 and st_b.get("wp_jit_rejects", 0) == 0, (
            f"T3-8 full-swap bench {tag} failed: rc={rc_b} stats={st_b}\n{err_b}"
        )
        if k >= 10_000_000:
            assert st_b["wp_jit_us"] < 50_000, (
                f"T3-8 10M Mode-V native exec too slow: {st_b['wp_jit_us']}us"
            )
        fk_bench[tag] = {
            "iters": k,
            "lqb0_ops": 6 * k + 8,
            "wall_s": round(dt_b, 3),
            "wp_jit_us": st_b["wp_jit_us"],
            "fk_add_decl": st_b["fk_add_decl"],
            "up_tc_calls": st_b["fk_up_tc_calls"],
        }

    t3_8 = {
        "name": "T3-8_full_swap_mode_v_e2e",
        "pass": True,
        "bench": fk_bench,
        "corevm_s": round(dt_cvm, 3),
        "corevm_hits": st_cvm.get("hook_hits", 0),
        "detail": (
            f"hostile(sorry/badAx/illTypedH/falseCtx/wrongRhs/forgedQuot) ALL REJECTED (rc>0, exact ex_tag) + "
            f"T2PositiveWp PASS + T3-8b CoreVM LkS1HookTest PASS (hits={st_cvm.get('hook_hits', 0)}, "
            f"{dt_cvm:.2f}s, up_tc=0, leaks=0); benchLoopMod full-swap: "
            f"1k={fk_bench['1k']['wall_s']}s ({fk_bench['1k']['wp_jit_us']}us), "
            f"50k={fk_bench['50k']['wall_s']}s ({fk_bench['50k']['wp_jit_us']}us), "
            f"10M={fk_bench['10m']['wall_s']}s ({fk_bench['10m']['wp_jit_us']/1000:.3f}ms, 60M ops, up_tc=0)"
        ),
    }

    t3_9 = _run_stage_t3_9_negative_parity(
        sysroot, full_shadow_tc, full_swap_tc, tmp, base_lean_path,
        compile_lean_mod, parse_stats, resolve_cc,
    )
    return replay_rows, t3_8, t3_9
