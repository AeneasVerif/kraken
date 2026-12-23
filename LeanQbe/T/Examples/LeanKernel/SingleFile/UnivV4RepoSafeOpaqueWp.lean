/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Repo
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivM4ArbCircuitSound
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivM4ArbCircuitWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Compiled C0 WP & `16 MiB` Soundness for `KernelV4Repo` (`SingleFile/UnivV4RepoSafeOpaqueWp`)

Strictly architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` new `structure`/`inductive`/`class`/`abbrev .*Hyp`):

1. **Compiled C0 FrameCalc WP (`XPost := False`, `0` leaks) for `lk_sf_v4r_mark_safe_opaque_clean`
   (`KernelV4Repo`):**
   - Proves exact fail-closed WP for the compiled C++0 body `lk_sf_v4r_mark_safe_opaque_clean.body`:
     returns `0#32` without ever calling `lk_env_set_entry_clean` whenever `rt = 0`, `decl` is
     null/scalar or not `LK_DECL_OPAQUE` (`3#32`), `lk_env_clean_valid = 0`, `dv`/`ov` is unsafe
     (`lk_opaque_val_is_unsafe ≠ 0`), `nm` is `Quot*` (`lk_sc_std_quot_tag ≠ 0`), `cnm ≠ nm` with
     `lk_name_eq = 0`, `lk_sc_name_list_ok = 0`, or `lk_sc_expr_deps_clean = 0` on `type` or
     `value` (non-`std3` dependencies!).
2. **Compiled C0 FrameCalc WP (`XPost := False`, `0` leaks) for `lk_sf_v4r_check_decl_hooks`
   (`KernelV4Repo`):**
   - Proves `lk_sf_v4r_check_decl_hooks.body` preserves `lk_sf_v4d_check_decl_hooks`'s exact return
     code `rc`, never touches the clean cache on error (`rc ≠ 0`) or non-`LK_DECL_OPAQUE` decls,
     and only invokes `lk_sf_v4r_mark_safe_opaque_clean` on accepted safe `LK_DECL_OPAQUE` decls.
3. **`16 MiB` `bvSolve16MVerifiedBin` Soundness Inheriting `UnivM4ArbCircuitSound`:**
   - Proves `NativeBinAlignedSlabIndep bvSolve16MVerifiedBin ↔ NativeBinAlignedSlabIndep
     bvSolveVerifiedBin` and lifts `m4_bvSolve_arbCircuit_exact_and_unsat` +
     `m4_bvSolve_arbCircuit_packed_exact_and_unsat` verbatim onto `bvSolve16MVerifiedBin`
     (`maxWorkCap = 16_777_216 ≤ qbe3MaxBytes`).
4. **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false`) Concrete Witnesses:**
   - Concrete `0`-hyp executions of compiled `lk_sf_v4r_mark_safe_opaque_clean.body` (null `rt`
     rejection), compiled `lk_sf_v4r_check_decl_hooks.body` (error `rc = 13#32` preservation),
     and `bvSolve16MVerifiedBin` UNSAT soundness on `m4AbsorpBA` (`nvAbsorpExpr.Unsat`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV4RepoSafeOpaqueWp

open Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.Native.BvSolveInKernelBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Repo
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivM4ArbCircuitSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivM4ArbCircuitWitness
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV4RepoSafeOpaqueWp leaked arch imports: {arch.toList}"

public section

/-! ## 1. Compiled C0 FrameCalc WP for `lk_sf_v4r_mark_safe_opaque_clean` (`XPost := False`) -/

/-- Tail CPS obligation of `lk_sf_v4r_mark_safe_opaque_clean` after verifying `isUnsafe == 0`,
non-`Quot*`, and matching name: verifies `lk_sc_name_list_ok` on `ov.all`, `lk_sc_expr_deps_clean`
on `type` AND `value`, and only then invokes `lk_env_set_entry_clean`. -/
@[expose] def lkSfV4rMarkSafeOpaqueTailSpec (Γ : Env)
    (rt pool env nm ci ov : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost) : Prop :=
  Γ "lk_ctor_get" [i64, i32] [i64] (ov, 2#32, ()) m (fun (allNms, ()) m1 =>
    Γ "lk_sc_name_list_ok" [i64, i64, i64, i64, i64] [i32]
      (pool, env, 0#64, nm, allNms, ()) m1 (fun (nlOk, ()) m2 =>
      if nlOk = 0#32 then Q (0#32, ()) m2
      else
        Γ "lk_cinfo_lparams" [i64] [i64] (ci, ()) m2 (fun (lps, ()) m3 =>
          Γ "lk_cinfo_type" [i64] [i64] (ci, ()) m3 (fun (ty, ()) m4 =>
            Γ "lk_opaque_val_value" [i64] [i64] (ov, ()) m4 (fun (val, ()) m5 =>
              Γ "lk_sc_expr_deps_clean" [i64, i64, i64, i64, i64, i64] [i32]
                (rt, pool, env, ty, lps, 0#64, ()) m5 (fun (tyOk, ()) m6 =>
                if tyOk = 0#32 then Q (0#32, ()) m6
                else
                  Γ "lk_sc_expr_deps_clean" [i64, i64, i64, i64, i64, i64] [i32]
                    (rt, pool, env, val, lps, 0#64, ()) m6 (fun (valOk, ()) m7 =>
                    if valOk = 0#32 then Q (0#32, ()) m7
                    else
                      Γ "lk_env_set_entry_clean" [i64, i64, i64] [i32]
                        (pool, env, nm, ()) m7 Q X) X) X) X) X) X) X) X

/-- Middle CPS obligation of `lk_sf_v4r_mark_safe_opaque_clean` once `nm` is extracted from
`dv`: looks up `ci`, verifies `LK_CINFO_OPAQUE` (`tag = 3`), `ov` non-null/non-scalar,
`lk_opaque_val_is_unsafe ov = 0`, non-`Quot*`, name equality, and tail dependency checks. -/
@[expose] def lkSfV4rMarkSafeOpaqueLookupSpec (Γ : Env)
    (rt pool env nm : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost) : Prop :=
  Γ "lk_sc_env_find_local" [i64, i64, i64] [i64] (pool, env, nm, ()) m (fun (ci, ()) m1 =>
    if ci = 0#64 then Q (0#32, ()) m1
    else
      Γ "lk_is_scalar" [i64] [i32] (ci, ()) m1 (fun (cis, ()) m2 =>
        if cis ≠ 0#32 then Q (0#32, ()) m2
        else
          Γ "lk_obj_tag" [i64] [i32] (ci, ()) m2 (fun (tag, ()) m3 =>
            if tag ≠ 3#32 then Q (0#32, ()) m3
            else
              Γ "lk_ctor_get" [i64, i32] [i64] (ci, 0#32, ()) m3 (fun (ov, ()) m4 =>
                if ov = 0#64 then Q (0#32, ()) m4
                else
                  Γ "lk_is_scalar" [i64] [i32] (ov, ()) m4 (fun (ovs, ()) m5 =>
                    if ovs ≠ 0#32 then Q (0#32, ()) m5
                    else
                      Γ "lk_opaque_val_is_unsafe" [i64] [i32] (ov, ()) m5 (fun (ou, ()) m6 =>
                        if ou ≠ 0#32 then Q (0#32, ()) m6
                        else
                          Γ "lk_sc_std_quot_tag" [i64] [i32] (nm, ()) m6 (fun (qt, ()) m7 =>
                            if qt ≠ 0#32 then Q (0#32, ()) m7
                            else
                              Γ "lk_cinfo_name" [i64] [i64] (ci, ()) m7 (fun (cnm, ()) m8 =>
                                if cnm = nm then
                                  lkSfV4rMarkSafeOpaqueTailSpec Γ rt pool env nm ci ov m8 Q X
                                else
                                  Γ "lk_name_eq" [i64, i64, i64] [i32] (pool, cnm, nm, ()) m8
                                    (fun (eqOk, ()) m9 =>
                                      if eqOk = 0#32 then Q (0#32, ()) m9
                                      else lkSfV4rMarkSafeOpaqueTailSpec Γ rt pool env nm ci ov
                                        m9 Q X) X) X) X) X) X) X) X) X) X

/-- Exact CPS specification of `lk_sf_v4r_mark_safe_opaque_clean` parameterized by callee specs in
`Γ`: returns `0#32` without calling `lk_env_set_entry_clean` on ANY null/scalar, non-opaque,
unsafe (`isUnsafe ≠ 0`), `Quot*`, mismatched-name, bad-`all`-list, or non-`std3`-dependency
declaration. -/
@[expose] def lkSfV4rMarkSafeOpaqueSpec (Γ : Env) : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, pool, env, decl, ()) m Q X =>
    if rt = 0#64 then Q (0#32, ()) m
    else
      Γ "lk_env_clean_valid" [i64] [i32] (env, ()) m (fun (cv, ()) m1 =>
        if cv = 0#32 ∨ decl = 0#64 then Q (0#32, ()) m1
        else
          Γ "lk_is_scalar" [i64] [i32] (decl, ()) m1 (fun (ds, ()) m2 =>
            if ds ≠ 0#32 then Q (0#32, ()) m2
            else
              Γ "lk_decl_kind" [i64] [i32] (decl, ()) m2 (fun (dk, ()) m3 =>
                if dk ≠ 3#32 then Q (0#32, ()) m3
                else
                  Γ "lk_decl_val" [i64] [i64] (decl, ()) m3 (fun (dv, ()) m4 =>
                    if dv = 0#64 then Q (0#32, ()) m4
                    else
                      Γ "lk_is_scalar" [i64] [i32] (dv, ()) m4 (fun (dvs, ()) m5 =>
                        if dvs ≠ 0#32 then Q (0#32, ()) m5
                        else
                          Γ "lk_opaque_val_is_unsafe" [i64] [i32] (dv, ()) m5 (fun (du, ()) m6 =>
                            if du ≠ 0#32 then Q (0#32, ()) m6
                            else
                              Γ "lk_ctor_get" [i64, i32] [i64] (dv, 0#32, ()) m6
                                (fun (cval, ()) m7 =>
                                  if cval = 0#64 then Q (0#32, ()) m7
                                  else
                                    Γ "lk_is_scalar" [i64] [i32] (cval, ()) m7
                                      (fun (cvs, ()) m8 =>
                                        if cvs ≠ 0#32 then Q (0#32, ()) m8
                                        else
                                          Γ "lk_cval_name" [i64] [i64] (cval, ()) m8
                                            (fun (nm, ()) m9 =>
                                              lkSfV4rMarkSafeOpaqueLookupSpec Γ rt pool env nm m9
                                                Q X) X) X) X) X) X) X) X) X) X

/-- Compiled C0 FrameCalc WP for `KernelV4Repo.lk_sf_v4r_mark_safe_opaque_clean.body`
(total safety `∀ X`, including `X := fun _ _ _ _ => False`, `0` heap allocations / `0` leaks). -/
theorem lk_sf_v4r_mark_safe_opaque_clean_wp (Γ : Env) :
    ∀ xs m Q X,
      lkSfV4rMarkSafeOpaqueSpec Γ xs m Q X →
      Func.wp Γ lk_sf_v4r_mark_safe_opaque_clean.body xs m Q X := by
  rintro ⟨rt, pool, env, decl, ⟨⟩⟩ m Q X h
  dsimp only [lkSfV4rMarkSafeOpaqueSpec] at h
  dsimp [lk_sf_v4r_mark_safe_opaque_clean]
  unfold Func.wp lk_sf_v4r_mark_safe_opaque_clean_body
  by_cases hrt : rt = 0#64
  · rw [ite_eq_left hrt] at h; subst hrt; c0_hsteps; exact h
  rw [ite_eq_right hrt] at h; c0_hsteps
  refine ⟨_, _, h, fun ⟨cv, ⟨⟩⟩ m1 h1 => ?_, fun _ _ _ _ hx => hx⟩; clear h; dsimp only at h1
  by_cases hcv : cv = 0#32
  · rw [ite_eq_left (Or.inl hcv)] at h1; subst hcv; c0_hsteps; exact h1
  by_cases hd0 : decl = 0#64
  · rw [ite_eq_left (Or.inr hd0)] at h1; subst hd0; c0_hsteps; exact h1
  rw [ite_eq_right (not_or.mpr ⟨hcv, hd0⟩)] at h1; c0_hsteps
  refine ⟨_, _, h1, fun ⟨ds, ⟨⟩⟩ m2 h2 => ?_, fun _ _ _ _ hx => hx⟩; clear h1; dsimp only at h2
  by_cases hds : ds ≠ 0#32
  · rw [ite_eq_left hds] at h2; c0_hsteps; exact h2
  rw [ite_eq_right hds] at h2; have hds0 := Classical.not_not.mp hds; subst hds0; c0_hsteps
  refine ⟨_, _, h2, fun ⟨dk, ⟨⟩⟩ m3 h3 => ?_, fun _ _ _ _ hx => hx⟩; clear h2; dsimp only at h3
  by_cases hdk : dk ≠ 3#32
  · rw [ite_eq_left hdk] at h3; c0_hsteps; exact h3
  rw [ite_eq_right hdk] at h3; have hdk3 := Classical.not_not.mp hdk; subst hdk3; c0_hsteps
  refine ⟨_, _, h3, fun ⟨dv, ⟨⟩⟩ m4 h4 => ?_, fun _ _ _ _ hx => hx⟩; clear h3; dsimp only at h4
  by_cases hdv0 : dv = 0#64
  · rw [ite_eq_left hdv0] at h4; subst hdv0; c0_hsteps; exact h4
  rw [ite_eq_right hdv0] at h4; c0_hsteps
  refine ⟨_, _, h4, fun ⟨dvs, ⟨⟩⟩ m5 h5 => ?_, fun _ _ _ _ hx => hx⟩; clear h4; dsimp only at h5
  by_cases hdvs : dvs ≠ 0#32
  · rw [ite_eq_left hdvs] at h5; c0_hsteps; exact h5
  rw [ite_eq_right hdvs] at h5; have hdvs0 := Classical.not_not.mp hdvs; subst hdvs0; c0_hsteps
  refine ⟨_, _, h5, fun ⟨du, ⟨⟩⟩ m6 h6 => ?_, fun _ _ _ _ hx => hx⟩; clear h5; dsimp only at h6
  by_cases hdu : du ≠ 0#32
  · rw [ite_eq_left hdu] at h6; c0_hsteps; exact h6
  rw [ite_eq_right hdu] at h6; have hdu0 := Classical.not_not.mp hdu; subst hdu0; c0_hsteps
  refine ⟨_, _, h6, fun ⟨cval, ⟨⟩⟩ m7 h7 => ?_, fun _ _ _ _ hx => hx⟩; clear h6; dsimp only at h7
  by_cases hcv0 : cval = 0#64
  · rw [ite_eq_left hcv0] at h7; subst hcv0; c0_hsteps; exact h7
  rw [ite_eq_right hcv0] at h7; c0_hsteps
  refine ⟨_, _, h7, fun ⟨cvs, ⟨⟩⟩ m8 h8 => ?_, fun _ _ _ _ hx => hx⟩; clear h7; dsimp only at h8
  by_cases hcvs : cvs ≠ 0#32
  · rw [ite_eq_left hcvs] at h8; c0_hsteps; exact h8
  rw [ite_eq_right hcvs] at h8; have hcvs0 := Classical.not_not.mp hcvs; subst hcvs0; c0_hsteps
  refine ⟨_, _, h8, fun ⟨nm, ⟨⟩⟩ m9 h9 => ?_, fun _ _ _ _ hx => hx⟩; clear h8
  dsimp only [lkSfV4rMarkSafeOpaqueLookupSpec] at h9; c0_hsteps
  refine ⟨_, _, h9, fun ⟨ci, ⟨⟩⟩ m10 h10 => ?_, fun _ _ _ _ hx => hx⟩
  clear h9; dsimp only at h10
  by_cases hci0 : ci = 0#64
  · rw [ite_eq_left hci0] at h10; subst hci0; c0_hsteps; exact h10
  rw [ite_eq_right hci0] at h10; c0_hsteps
  refine ⟨_, _, h10, fun ⟨cis, ⟨⟩⟩ m11 h11 => ?_, fun _ _ _ _ hx => hx⟩
  clear h10; dsimp only at h11
  by_cases hcis : cis ≠ 0#32
  · rw [ite_eq_left hcis] at h11; c0_hsteps; exact h11
  rw [ite_eq_right hcis] at h11; have hcis0 := Classical.not_not.mp hcis; subst hcis0; c0_hsteps
  refine ⟨_, _, h11, fun ⟨tag, ⟨⟩⟩ m12 h12 => ?_, fun _ _ _ _ hx => hx⟩
  clear h11; dsimp only at h12
  by_cases htag : tag ≠ 3#32
  · rw [ite_eq_left htag] at h12; c0_hsteps; exact h12
  rw [ite_eq_right htag] at h12; have htag3 := Classical.not_not.mp htag; subst htag3; c0_hsteps
  refine ⟨_, _, h12, fun ⟨ov, ⟨⟩⟩ m13 h13 => ?_, fun _ _ _ _ hx => hx⟩
  clear h12; dsimp only at h13
  by_cases hov0 : ov = 0#64
  · rw [ite_eq_left hov0] at h13; subst hov0; c0_hsteps; exact h13
  rw [ite_eq_right hov0] at h13; c0_hsteps
  refine ⟨_, _, h13, fun ⟨ovs, ⟨⟩⟩ m14 h14 => ?_, fun _ _ _ _ hx => hx⟩
  clear h13; dsimp only at h14
  by_cases hovs : ovs ≠ 0#32
  · rw [ite_eq_left hovs] at h14; c0_hsteps; exact h14
  rw [ite_eq_right hovs] at h14; have hovs0 := Classical.not_not.mp hovs; subst hovs0; c0_hsteps
  refine ⟨_, _, h14, fun ⟨ou, ⟨⟩⟩ m15 h15 => ?_, fun _ _ _ _ hx => hx⟩
  clear h14; dsimp only at h15
  by_cases hou : ou ≠ 0#32
  · rw [ite_eq_left hou] at h15; c0_hsteps; exact h15
  rw [ite_eq_right hou] at h15; have hou0 := Classical.not_not.mp hou; subst hou0; c0_hsteps
  refine ⟨_, _, h15, fun ⟨qt, ⟨⟩⟩ m16 h16 => ?_, fun _ _ _ _ hx => hx⟩
  clear h15; dsimp only at h16
  by_cases hqt : qt ≠ 0#32
  · rw [ite_eq_left hqt] at h16; c0_hsteps; exact h16
  rw [ite_eq_right hqt] at h16; have hqt0 := Classical.not_not.mp hqt; subst hqt0; c0_hsteps
  refine ⟨_, _, h16, fun ⟨cnm, ⟨⟩⟩ m17 h17 => ?_, fun _ _ _ _ hx => hx⟩
  clear h16; dsimp only at h17
  by_cases hcnm : cnm = nm
  · rw [ite_eq_left hcnm] at h17; subst hcnm; c0_hsteps
    dsimp only [lkSfV4rMarkSafeOpaqueTailSpec] at h17
    refine ⟨_, _, h17, fun ⟨allNms, ⟨⟩⟩ m19 h19 => ?_, fun _ _ _ _ hx => hx⟩
    clear h17; dsimp only at h19; c0_hsteps
    refine ⟨_, _, h19, fun ⟨nlOk, ⟨⟩⟩ m20 h20 => ?_, fun _ _ _ _ hx => hx⟩
    clear h19; dsimp only at h20
    by_cases hnl : nlOk = 0#32
    · rw [ite_eq_left hnl] at h20; subst hnl; c0_hsteps; exact h20
    rw [ite_eq_right hnl] at h20; c0_hsteps
    refine ⟨_, _, h20, fun ⟨lps, ⟨⟩⟩ m21 h21 => ?_, fun _ _ _ _ hx => hx⟩
    clear h20; dsimp only at h21; c0_hsteps
    refine ⟨_, _, h21, fun ⟨ty, ⟨⟩⟩ m22 h22 => ?_, fun _ _ _ _ hx => hx⟩
    clear h21; dsimp only at h22; c0_hsteps
    refine ⟨_, _, h22, fun ⟨val, ⟨⟩⟩ m23 h23 => ?_, fun _ _ _ _ hx => hx⟩
    clear h22; dsimp only at h23; c0_hsteps
    refine ⟨_, _, h23, fun ⟨tyOk, ⟨⟩⟩ m24 h24 => ?_, fun _ _ _ _ hx => hx⟩
    clear h23; dsimp only at h24
    by_cases hty : tyOk = 0#32
    · rw [ite_eq_left hty] at h24; subst hty; c0_hsteps; exact h24
    rw [ite_eq_right hty] at h24; c0_hsteps
    refine ⟨_, _, h24, fun ⟨valOk, ⟨⟩⟩ m25 h25 => ?_, fun _ _ _ _ hx => hx⟩
    clear h24; dsimp only at h25
    by_cases hval : valOk = 0#32
    · rw [ite_eq_left hval] at h25; subst hval; c0_hsteps; exact h25
    rw [ite_eq_right hval] at h25; c0_hsteps
    refine ⟨_, _, h25, fun ⟨res, ⟨⟩⟩ m26 h26 => ?_, fun _ _ _ _ hx => hx⟩
    clear h25; c0_hsteps; exact h26
  · rw [ite_eq_right hcnm] at h17; c0_hsteps
    refine ⟨_, _, h17, fun ⟨eqOk, ⟨⟩⟩ m18 h18 => ?_, fun _ _ _ _ hx => hx⟩
    clear h17; dsimp only at h18
    by_cases heq : eqOk = 0#32
    · rw [ite_eq_left heq] at h18; subst heq; c0_hsteps; exact h18
    rw [ite_eq_right heq] at h18; c0_hsteps
    dsimp only [lkSfV4rMarkSafeOpaqueTailSpec] at h18
    refine ⟨_, _, h18, fun ⟨allNms, ⟨⟩⟩ m19 h19 => ?_, fun _ _ _ _ hx => hx⟩
    clear h18; dsimp only at h19; c0_hsteps
    refine ⟨_, _, h19, fun ⟨nlOk, ⟨⟩⟩ m20 h20 => ?_, fun _ _ _ _ hx => hx⟩
    clear h19; dsimp only at h20
    by_cases hnl : nlOk = 0#32
    · rw [ite_eq_left hnl] at h20; subst hnl; c0_hsteps; exact h20
    rw [ite_eq_right hnl] at h20; c0_hsteps
    refine ⟨_, _, h20, fun ⟨lps, ⟨⟩⟩ m21 h21 => ?_, fun _ _ _ _ hx => hx⟩
    clear h20; dsimp only at h21; c0_hsteps
    refine ⟨_, _, h21, fun ⟨ty, ⟨⟩⟩ m22 h22 => ?_, fun _ _ _ _ hx => hx⟩
    clear h21; dsimp only at h22; c0_hsteps
    refine ⟨_, _, h22, fun ⟨val, ⟨⟩⟩ m23 h23 => ?_, fun _ _ _ _ hx => hx⟩
    clear h22; dsimp only at h23; c0_hsteps
    refine ⟨_, _, h23, fun ⟨tyOk, ⟨⟩⟩ m24 h24 => ?_, fun _ _ _ _ hx => hx⟩
    clear h23; dsimp only at h24
    by_cases hty : tyOk = 0#32
    · rw [ite_eq_left hty] at h24; subst hty; c0_hsteps; exact h24
    rw [ite_eq_right hty] at h24; c0_hsteps
    refine ⟨_, _, h24, fun ⟨valOk, ⟨⟩⟩ m25 h25 => ?_, fun _ _ _ _ hx => hx⟩
    clear h24; dsimp only at h25
    by_cases hval : valOk = 0#32
    · rw [ite_eq_left hval] at h25; subst hval; c0_hsteps; exact h25
    rw [ite_eq_right hval] at h25; c0_hsteps
    refine ⟨_, _, h25, fun ⟨res, ⟨⟩⟩ m26 h26 => ?_, fun _ _ _ _ hx => hx⟩
    clear h25; c0_hsteps; exact h26

/-- Fail-closed corollary: `lk_sf_v4r_mark_safe_opaque_clean` rejects `rt = 0#64` immediately
returning `0#32` with `m' = m` and `XPost := False` (`0` leaks, `0` callee calls). -/
theorem lk_sf_v4r_mark_safe_opaque_clean_rejects_null_rt (Γ : Env)
    (pool env decl : BitVec 64) (m : Mem 64) (Q : Post [i32]) (hq : Q (0#32, ()) m) :
    Func.wp Γ lk_sf_v4r_mark_safe_opaque_clean.body (0#64, pool, env, decl, ()) m Q
      (fun _ _ _ _ => False) :=
  lk_sf_v4r_mark_safe_opaque_clean_wp Γ _ m Q _ (by simp [lkSfV4rMarkSafeOpaqueSpec, hq])

/-! ## 2. Compiled C0 FrameCalc WP for `lk_sf_v4r_check_decl_hooks` (`XPost := False`) -/

/-- Exact CPS specification of `lk_sf_v4r_check_decl_hooks`: delegates to
`lk_sf_v4d_check_decl_hooks`, returns its exact `rc` unchanged on errors or non-`LK_DECL_OPAQUE`
decls, and only calls `lk_sf_v4r_mark_safe_opaque_clean` on accepted `LK_DECL_OPAQUE` decls. -/
@[expose] def lkSfV4rCheckDeclHooksSpec (Γ : Env) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (rt, pool, st, decl, budget, hooks, ()) m Q X =>
    Γ "lk_sf_v4d_check_decl_hooks" [i64, i64, i64, i64, i64, i64] [i32]
      (rt, pool, st, decl, budget, hooks, ()) m (fun (rc, ()) m1 =>
        if rc ≠ 0#32 ∨ decl = 0#64 then Q (rc, ()) m1
        else
          Γ "lk_is_scalar" [i64] [i32] (decl, ()) m1 (fun (ds, ()) m2 =>
            if ds ≠ 0#32 then Q (0#32, ()) m2
            else
              Γ "lk_decl_kind" [i64] [i32] (decl, ()) m2 (fun (dk, ()) m3 =>
                if dk ≠ 3#32 then Q (0#32, ()) m3
                else
                  ∃ (envPtr : BitVec 64) (R : Mem 64 → Prop),
                    (cell64 (st + 16#64) envPtr ⋆ R) m3 ∧
                    Γ "lk_sf_v4r_mark_safe_opaque_clean" [i64, i64, i64, i64] [i32]
                      (rt, pool, envPtr, decl, ()) m3
                      (fun (_, ()) m4 => Q (0#32, ()) m4) X) X) X) X

/-- Compiled C0 FrameCalc WP for `KernelV4Repo.lk_sf_v4r_check_decl_hooks.body`
(total safety `∀ X`, including `X := fun _ _ _ _ => False`, `0` leaks, preserves exact `rc`). -/
theorem lk_sf_v4r_check_decl_hooks_wp (Γ : Env) :
    ∀ xs m Q X,
      lkSfV4rCheckDeclHooksSpec Γ xs m Q X →
      Func.wp Γ lk_sf_v4r_check_decl_hooks.body xs m Q X := by
  rintro ⟨rt, pool, st, decl, budget, hooks, ⟨⟩⟩ m Q X h
  dsimp only [lkSfV4rCheckDeclHooksSpec] at h
  dsimp [lk_sf_v4r_check_decl_hooks]
  unfold Func.wp lk_sf_v4r_check_decl_hooks_body
  c0_hsteps
  refine ⟨_, _, h, fun ⟨rc, ⟨⟩⟩ m1 h1 => ?_, fun _ _ _ _ hx => hx⟩
  dsimp only at h1
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left (Or.inl hrc)] at h1; c0_hsteps; exact h1
  have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
  by_cases hd0 : decl = 0#64
  · rw [ite_eq_left (Or.inr hd0)] at h1; subst hd0; c0_hsteps; exact h1
  rw [ite_eq_right (not_or.mpr ⟨by decide, hd0⟩)] at h1; c0_hsteps
  refine ⟨_, _, h1, fun ⟨ds, ⟨⟩⟩ m2 h2 => ?_, fun _ _ _ _ hx => hx⟩
  dsimp only at h2
  by_cases hds : ds ≠ 0#32
  · rw [ite_eq_left hds] at h2; c0_hsteps; exact h2
  rw [ite_eq_right hds] at h2; have hds0 := Classical.not_not.mp hds; subst hds0; c0_hsteps
  refine ⟨_, _, h2, fun ⟨dk, ⟨⟩⟩ m3 h3 => ?_, fun _ _ _ _ hx => hx⟩
  dsimp only at h3
  by_cases hdk : dk ≠ 3#32
  · rw [ite_eq_left hdk] at h3; c0_hsteps; exact h3
  rw [ite_eq_right hdk] at h3; have hdk3 := Classical.not_not.mp hdk; subst hdk3
  rcases h3 with ⟨envPtr, R, hm3, hcall⟩
  sym => fsteps; ftactic =>
    refine ⟨_, _, hcall, fun ⟨_, ⟨⟩⟩ m4 h4 => ?_, fun _ _ _ _ hx => hx⟩
    c0_hsteps; exact h4

/-! ## 3. Exact `16 MiB` `bvSolve16MVerifiedBin` Soundness Inheriting `UnivM4ArbCircuitSound` -/

/-- `NativeBinAlignedSlabIndep` is definitionally identical for `bvSolve16MVerifiedBin` and
`bvSolveVerifiedBin` (identical `unit = bvSolveBufUnit`, `fn = "bv_solve_bytes_buf"`, `outLen = 0`).
-/
theorem bvSolve16M_alignedSlabIndep_iff (b0 b1 : ByteArray) (workCap : Nat) (rc : UInt64) :
    NativeBinAlignedSlabIndep bvSolve16MVerifiedBin b0 b1 workCap rc ↔
      NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc :=
  Iff.rfl

/-- `evalNativeBinRc4` is definitionally identical for `bvSolve16MVerifiedBin` and
`bvSolveVerifiedBin`. -/
theorem bvSolve16M_evalNativeBinRc4_eq (b0Nat b1Nat workCap : Nat)
    (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
      (decodeByteArray b0Nat) (decodeByteArray b1Nat) (zeroByteArray workCap)) :
    evalNativeBinRc4 bvSolve16MVerifiedBin b0Nat b1Nat workCap hwp =
      evalNativeBinRc4 bvSolveVerifiedBin b0Nat b1Nat workCap hwp :=
  rfl

/-- Exact arbitrary-circuit soundness for `KernelV4Repo`'s `16 MiB` Kissat binary
`bvSolve16MVerifiedBin`, inheriting MR 167 `m4_bvSolve_arbCircuit_exact_and_unsat`:
every `(b0, b1, workCap)` with `workCap ≤ 16_777_216` (`bvSolve16MVerifiedBin.maxWorkCap`) and
`b0.size + b1.size + workCap ≤ qbe3MaxBytes` has an unconditional `Qbe3WpSingleton` proof,
slab-independent exact `bvSolve16MVerifiedBin` execution, `rc = 20 → e.Unsat`, and
`¬ e.Unsat → rc ≠ 20`. -/
theorem bvSolve16M_arbCircuit_exact_and_unsat (b0 b1 : ByteArray) (workCap : Nat)
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes) :
    Qbe3WpSingleton bvSolve16MVerifiedBin.unit.mod bvSolve16MVerifiedBin.fn
      b0 b1 (zeroByteArray workCap) ∧
    ∀ (hwp : Qbe3WpSingleton bvSolve16MVerifiedBin.unit.mod bvSolve16MVerifiedBin.fn
        b0 b1 (zeroByteArray workCap)),
      let rc := NativeBinCb.evalNativeBinRc bvSolve16MVerifiedBin.unit.mod
        bvSolve16MVerifiedBin.fn b0 b1 workCap hwp
      NativeBinAlignedSlabIndep bvSolve16MVerifiedBin b0 b1 workCap rc ∧
      (∀ rc', NativeBinAlignedSlabIndep bvSolve16MVerifiedBin b0 b1 workCap rc' → rc' = rc) ∧
      (bvSolveBufProc workCap).Returns #[b0.data.toList, b1.data.toList] ⟨rc.toBitVec, #[]⟩ ∧
      (rc = 20 →
        bvSolveBufPost #[b0.data.toList, b1.data.toList] ⟨20#64, #[]⟩ ∧
        ∀ e : BVLogicalExpr, BVProg.parse b0.data.toList = some e → e.Unsat) ∧
      (∀ e : BVLogicalExpr, BVProg.parse b0.data.toList = some e → ¬ e.Unsat →
        rc ≠ 20 ∧ ∀ rc', NativeBinAlignedSlabIndep bvSolve16MVerifiedBin b0 b1 workCap rc' →
          rc' ≠ 20) :=
  m4_bvSolve_arbCircuit_exact_and_unsat b0 b1 workCap hfit

/-- Exact `O(1)`-AST packed-`Nat` companion for `bvSolve16MVerifiedBin` matching
`bv_decide_qbe.inKernel = true` (`BvSolveInKernelTrig4`). -/
theorem bvSolve16M_packed_exact_and_unsat
    (wordCount packed n cfgBytes cfgNat workCap : Nat)
    (hv0 : Nat.shiftRight n (8 * (4 * wordCount)) = 1)
    (hv1 : Nat.shiftRight cfgNat (8 * cfgBytes) = 1)
    (hfit : Nat.ble (4 * wordCount + cfgBytes + workCap) qbe3MaxBytes = true) :
    Qbe3WpSingleton bvSolve16MVerifiedBin.unit.mod bvSolve16MVerifiedBin.fn
      (decodeByteArray n) (decodeByteArray cfgNat) (zeroByteArray workCap) ∧
    ∀ (hwp : Qbe3WpSingleton bvSolve16MVerifiedBin.unit.mod bvSolve16MVerifiedBin.fn
        (decodeByteArray n) (decodeByteArray cfgNat) (zeroByteArray workCap)),
      let rc := NativeBinCb.evalNativeBinRc bvSolve16MVerifiedBin.unit.mod
        bvSolve16MVerifiedBin.fn (decodeByteArray n) (decodeByteArray cfgNat) workCap hwp
      rc = evalNativeBinRc4 bvSolve16MVerifiedBin n cfgNat workCap hwp ∧
      NativeBinAlignedSlabIndep bvSolve16MVerifiedBin
        (decodeByteArray n) (decodeByteArray cfgNat) workCap rc ∧
      (∀ e : BVLogicalExpr,
        BVProg.parseWords (unpackWordsLE wordCount packed) = some e →
        Nat.shiftRight packed (32 * wordCount) = 0 →
        packed + Nat.shiftLeft 1 (32 * wordCount) = n →
        (rc = 20 → e.Unsat) ∧ (¬ e.Unsat → rc ≠ 20)) :=
  m4_bvSolve_arbCircuit_packed_exact_and_unsat wordCount packed n cfgBytes cfgNat workCap
    hv0 hv1 hfit

/-! ## 4. Concrete `0`-Hypothesis (`isForall = false`) Witnesses -/

/-- Bottom environment (`False` for all callees) used by zero-call witnesses. -/
@[expose] def witV4rBotEnv : Env := fun _ _ _ _ _ _ _ => False

/-- Minimal concrete `Env` stub returning `rc = 13#32` from `lk_sf_v4d_check_decl_hooks` for
zero-hypothesis witness instantiation. -/
@[expose] def witV4rErrEnv : Env := fun f as bs _ m Q _ =>
  if f = "lk_sf_v4d_check_decl_hooks" ∧
     as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i32] then
    ∀ h : bs = [i32], Q (cast (by rw [h]) (13#32, ())) m
  else False

/-- Concrete `0`-hyp (`isForall = false`) compiled C0 witness: `lk_sf_v4r_mark_safe_opaque_clean`
returns `0#32` on `rt = 0#64` with empty memory `∅`, `XPost := False`, `0` leaks. -/
theorem wit_v4r_mark_safe_opaque_rejects_null_zero_hyp :
    Func.wp witV4rBotEnv lk_sf_v4r_mark_safe_opaque_clean.body
      (0#64, 0#64, 0#64, 0#64, ()) (∅ : Mem 64)
      (fun (rc, ()) m' => rc = 0#32 ∧ m' = (∅ : Mem 64)) (fun _ _ _ _ => False) :=
  lk_sf_v4r_mark_safe_opaque_clean_rejects_null_rt witV4rBotEnv 0#64 0#64 0#64 (∅ : Mem 64) _
    ⟨rfl, rfl⟩

/-- Concrete `0`-hyp (`isForall = false`) compiled C0 witness: `lk_sf_v4r_check_decl_hooks`
preserves error `rc = 13#32` from `lk_sf_v4d_check_decl_hooks` without invoking safe-opaque marking
(`∅`, `XPost := False`, `0` leaks). -/
theorem wit_v4r_check_decl_hooks_preserves_err_zero_hyp :
    Func.wp witV4rErrEnv lk_sf_v4r_check_decl_hooks.body
      (1#64, 0#64, 0#64, 0#64, 0#64, 0#64, ()) (∅ : Mem 64)
      (fun (rc, ()) m' => rc = 13#32 ∧ m' = (∅ : Mem 64)) (fun _ _ _ _ => False) :=
  lk_sf_v4r_check_decl_hooks_wp witV4rErrEnv _ (∅ : Mem 64) _ _ (by
    dsimp only [lkSfV4rCheckDeclHooksSpec, witV4rErrEnv]
    simp only [true_and, ↓reduceIte]
    intro _
    simp)

/-- Concrete `0`-hyp (`isForall = false`) `bvSolve16MVerifiedBin` UNSAT soundness witness on
`m4AbsorpBA` (`16 MiB` Kissat table cap + exact `evalNativeBinRc = 20` + `nvAbsorpExpr.Unsat`). -/
theorem wit_v4r_16m_absorp_unsat_zero_hyp :
    bvSolve16MVerifiedBin.maxWorkCap = 16777216 ∧
    bvSolve16MVerifiedBin.maxWorkCap ≤ qbe3MaxBytes ∧
    NativeBinAlignedSlabIndep bvSolve16MVerifiedBin m4AbsorpBA m4KissatFuelBA 8192 20 ∧
    nvAbsorpExpr.Unsat := by
  obtain ⟨_, _, hsi, hunsat, _⟩ := m4_witness_circuit1_absorp_unsat
  exact ⟨rfl, bvSolve16MVerifiedBin.maxWorkCap_le, hsi, hunsat⟩

end

/-! ## 5. Compile-Time `isForall = false` Guards & `100%` `#assert_std3` Audit -/

#eval show Lean.Meta.MetaM Unit from do
  let env ← Lean.getEnv
  for nm in [ ``wit_v4r_mark_safe_opaque_rejects_null_zero_hyp
            , ``wit_v4r_check_decl_hooks_preserves_err_zero_hyp
            , ``wit_v4r_16m_absorp_unsat_zero_hyp ] do
    let some ci := env.find? nm | throwError "missing witness {nm}"
    if ci.type.isForall then
      throwError "witness {nm} raw type isForall = true"
    let wh ← Lean.Meta.whnf ci.type
    if wh.isForall then
      throwError "witness {nm} whnf type isForall = true"

#assert_std3 lkSfV4rMarkSafeOpaqueTailSpec
#assert_std3 lkSfV4rMarkSafeOpaqueLookupSpec
#assert_std3 lkSfV4rMarkSafeOpaqueSpec
#assert_std3 lk_sf_v4r_mark_safe_opaque_clean_wp
#assert_std3 lk_sf_v4r_mark_safe_opaque_clean_rejects_null_rt
#assert_std3 lkSfV4rCheckDeclHooksSpec
#assert_std3 lk_sf_v4r_check_decl_hooks_wp
#assert_std3 bvSolve16M_alignedSlabIndep_iff
#assert_std3 bvSolve16M_evalNativeBinRc4_eq
#assert_std3 bvSolve16M_arbCircuit_exact_and_unsat
#assert_std3 bvSolve16M_packed_exact_and_unsat
#assert_std3 witV4rBotEnv
#assert_std3 witV4rErrEnv
#assert_std3 wit_v4r_mark_safe_opaque_rejects_null_zero_hyp
#assert_std3 wit_v4r_check_decl_hooks_preserves_err_zero_hyp
#assert_std3 wit_v4r_16m_absorp_unsat_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV4RepoSafeOpaqueWp
