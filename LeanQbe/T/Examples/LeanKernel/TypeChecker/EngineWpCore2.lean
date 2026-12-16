/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.LinkRec
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineCert
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Cyclic `54`-Fn `c0++1` `ModuleRecOk`, Semantic CIC Bridge, & `LkTcCoreWpCert` (`EngineWpCore2`)

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`)
completion of `TypeChecker` FrameCalc WP verification and direct Layer 1A/1B CIC soundness bridge:
1. **`DefEq.lean` FrameCalc WP Specs & Proofs — Part 2 (`10` fns)**.
2. **Closed `54`-Function Cyclic `LinkRec.ModuleRecOk` (`lkTcCoreRecMod`)**:
   - `44` fns (`EngineWpCore`: `Whnf`, `Infer`, `Recursor`, `DefEq` Part 1) + `10` `DefEq` Part 2
     fns (`27` `c0++1` `namespace lean` implementations + `27` pinned `extern "C"` C-ABI wrappers).
   - `lkTcCoreRecMod_checkCyclic` (`t_kernel_rfl`), `lkTcCoreRecMod_fns_wf`,
     `lkTcCoreRecMod_moduleRecOk`, `lkTcCoreRecMod_sound_rec`, `lkTcCoreRecMod_sound_rec_unfold`.
3. **Direct Semantic Bridge to `TcCheckRule` / `Spec.TrExpr` / `VEnv.IsDefEq` / `VEnv.HasType`**
   (all `11` CIC bridge theorems, composing real `lk_tc_*` C-ABI wrappers with their `lean__tc_*`
   `c0++1` implementations with zero stubbing).
4. **Master Certificate `LkTcCoreWpCert`, `5` Concrete Non-Vacuity Witnesses, & `#assert_std3`**.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.LinkRec
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Recursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineCert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open scoped LeanQbe.T.FC

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "TypeChecker.EngineWpCore2 leaked arch imports: {arch.toList}"

local macro "cstep1" hsub:ident hs:ident v:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨$v, ⟨⟩⟩ _ $hs))

local macro "cstep0" hsub:ident hs:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨⟩ _ $hs))

local macro "cdec" hsub:ident hs:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro _ _ $hs))

local macro "cstepE" hsub:ident hs:ident ok:ident v:ident err:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨$ok, $v, $err, ⟨⟩⟩ _ $hs))

local macro "cstepOE" hsub:ident hs:ident ok:ident hv:ident v:ident err:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨$ok, $hv, $v, $err, ⟨⟩⟩ _ $hs))

local macro "cnot" h:ident : tactic =>
  `(tactic| (have := Decidable.of_not_not $h; subst this))

public section

/-! ## 1. `DefEq.lean` FrameCalc WP Specs & Proofs — Part 2 (`10` fns) -/

@[expose] def leanTcIsDefEqProofIrrelSpec (Γc : Env) : Spec t4 tExpU :=
  fun (rt, tc, t, s, ()) m Q _ =>
    cCall1 Γc "lk_tc_infer" t2 i64 (tc, t, ()) (fun rawT =>
      mAdoptTcRes Γc rt tc rawT (fun ec m' => Q (false, 0#32, ec, ()) m') (fun tTy =>
        cCall1 Γc "lk_tc_is_prop" t2 i32 (tc, tTy, ()) (fun p m2 =>
          if p = 2#32 then
            mTcErrCode Γc tc 13#32 (fun ec => cDec Γc rt tTy (fun m' => Q (false, 0#32, ec, ()) m'))
              m2
          else if p ≠ 1#32 then cDec Γc rt tTy (fun m' => Q (true, 2#32, 0#32, ()) m') m2
          else cCall1 Γc "lk_tc_infer" t2 i64 (tc, s, ()) (fun rawS =>
            mAdoptTcRes Γc rt tc rawS
              (fun ec => cDec Γc rt tTy (fun m' => Q (false, 0#32, ec, ()) m'))
              (fun sTy =>
                cCall Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, tTy, sTy, ())
                  (fun (ok, eq, err, ()) m3 =>
                    if ok = false then
                      cDec Γc rt sTy (cDec Γc rt tTy (fun m' => Q (false, 0#32, err, ()) m')) m3
                    else cDec Γc rt sTy (cDec Γc rt tTy
                      (fun m' => Q (true, if eq then 1#32 else 0#32, 0#32, ()) m')) m3))) m2))) m

@[expose] def leanTcIsDefEqUnitLikeSpec (Γc : Env) : Spec t4 tExpB :=
  fun (rt, tc, t, s, ()) m Q _ =>
    cCall1 Γc "lk_tc_infer" t2 i64 (tc, t, ()) (fun rawTt0 =>
      mAdoptTcRes Γc rt tc rawTt0 (fun ec m' => Q (false, false, ec, ()) m') (fun tt0 =>
        cCall1 Γc "lk_tc_whnf" t2 i64 (tc, tt0, ()) (fun rawTty =>
          mAdoptTcRes Γc rt tc rawTty
            (fun ec => cDec Γc rt tt0 (fun m' => Q (false, false, ec, ()) m'))
            (fun tTy =>
              cCall Γc "lean__tc_is_unit_like" t3 tExpB (rt, tc, tTy, ())
                (fun (okU, ul, errU, ()) m3 =>
                  if okU = false then
                    cDec Γc rt tTy (cDec Γc rt tt0 (fun m' => Q (false, false, errU, ()) m')) m3
                  else if ul = false then
                    cDec Γc rt tTy (cDec Γc rt tt0 (fun m' => Q (true, false, 0#32, ()) m')) m3
                  else cCall1 Γc "lk_tc_infer" t2 i64 (tc, s, ()) (fun rawSty =>
                    mAdoptTcRes Γc rt tc rawSty
                      (fun ec => cDec Γc rt tTy (cDec Γc rt tt0
                        (fun m' => Q (false, false, ec, ()) m')))
                      (fun sTy =>
                        cCall Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, tTy, sTy, ())
                          (fun res => cDec Γc rt sTy (cDec Γc rt tTy (cDec Γc rt tt0
                            (fun m' => Q res m')))))) m3))))) m

@[expose] def leanTcTryUnfoldProjAppSpec (Γc : Env) : Spec t3 tExpOE :=
  fun (rt, tc, e, ()) m Q _ =>
    cCall1 Γc "lk_expr_get_app_fn" t1 i64 (e, ()) (fun f =>
    cTag Γc f (fun ft m1 =>
      if ft ≠ 11#32 then Q (true, false, 0#64, 0#32, ()) m1
      else cCall1 Γc "lk_tc_whnf_core" t2ii i64 (tc, e, 0#32, 0#32, ()) (fun rawEn =>
        mAdoptTcRes Γc rt tc rawEn (fun ec m' => Q (false, false, 0#64, ec, ()) m') (fun en m2 =>
          if en = e then cDec Γc rt en (fun m' => Q (true, false, 0#64, 0#32, ()) m') m2
          else mTcStPool tc (fun _ pool =>
            cCall1 Γc "lk_expr_eqv" t4 i32 (rt, pool, en, e, ()) (fun eqv m3 =>
              if eqv = 2#32 then
                mTcFailOom Γc tc (fun ec => cDec Γc rt en
                  (fun m' => Q (false, false, 0#64, ec, ()) m')) m3
              else if eqv = 0#32 then Q (true, true, en, 0#32, ()) m3
              else cDec Γc rt en (fun m' => Q (true, false, 0#64, 0#32, ()) m') m3)) m2)) m1)) m

@[expose] def leanTcTryStrLitExpSpec (Γc : Env) : Spec t4 tExpU :=
  fun (rt, tc, t, s, ()) m Q _ =>
    cTag Γc t (fun tt m1 =>
      if tt ≠ 9#32 then Q (true, 2#32, 0#32, ()) m1
      else cGet Γc t 0#32 (fun l =>
        cTag Γc l (fun lt m2 =>
          if lt ≠ 1#32 then Q (true, 2#32, 0#32, ()) m2
          else cCall1 Γc "lk_is_str_oflist_app" t1 i32 (s, ()) (fun iso m3 =>
            if iso = 0#32 then Q (true, 2#32, 0#32, ()) m3
            else cCall1 Γc "lk_str_lit_to_ctor" t2 i64 (rt, t, ()) (fun scRaw =>
              mAdoptExpr Γc tc scRaw (fun ec m' => Q (false, 0#32, ec, ()) m') (fun sc =>
                cCall1 Γc "lk_tc_whnf" t2 i64 (tc, sc, ()) (fun wscRaw =>
                  mAdoptTcRes Γc rt tc wscRaw
                    (fun ec => cDec Γc rt sc (fun m' => Q (false, 0#32, ec, ()) m'))
                    (fun wsc =>
                      cCall Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, wsc, s, ())
                        (fun (ok, eq, err, ()) m5 =>
                          if ok = false then
                            cDec Γc rt wsc (cDec Γc rt sc (fun m' => Q (false, 0#32, err, ()) m'))
                              m5
                          else cDec Γc rt wsc (cDec Γc rt sc
                            (fun m' => Q (true, if eq then 1#32 else 0#32, 0#32, ()) m')) m5)))))
              m3) m2)) m1) m

/-- Continuation of `lean__tc_quick_is_def_eq` after `tc_expr_eqv_call` returns false. -/
@[expose] def leanTcQuickAfterEqv (Γc : Env) (rt tc t s : BitVec 64) (Q : Post tExpU)
    (m1 : Mem 64) : Prop :=
  mTcStPool tc (fun st pool =>
  cCall1 Γc "lk_expr_pset_contains" t5 i32 (rt, pool, st + 160#64, t, s, ()) (fun sc m2 =>
    if sc = 2#32 then mTcFailOom Γc tc (fun ec m' => Q (false, 0#32, ec, ()) m') m2
    else if sc ≠ 0#32 then Q (true, 1#32, 0#32, ()) m2
    else cTag Γc t (fun tk =>
      cTag Γc s (fun sk m3 =>
        if tk = sk then
          if tk = 6#32 ∨ tk = 7#32 then
            cCall Γc "lean__tc_is_def_eq_binding" t4 tExpB (rt, tc, t, s, ())
              (fun (ok, r, err, ()) m4 =>
                if ok = false then Q (false, 0#32, err, ()) m4
                else Q (true, if r then 1#32 else 0#32, 0#32, ()) m4) m3
          else if tk = 3#32 then
            mTcStPool tc (fun _ pool2 =>
            cGet Γc t 0#32 (fun u1 => cGet Γc s 0#32 (fun u2 =>
            cCall1 Γc "lk_level_is_equivalent" t4 i32 (rt, pool2, u1, u2, ()) (fun r m4 =>
              if r = 2#32 then mTcFailOom Γc tc (fun ec m' => Q (false, 0#32, ec, ()) m') m4
              else Q (true, if r ≠ 0#32 then 1#32 else 0#32, 0#32, ()) m4)))) m3
          else if tk = 10#32 then
            cGet Γc t 1#32 (fun t1 => cGet Γc s 1#32 (fun s1 =>
            cCall Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, t1, s1, ())
              (fun (ok, r, err, ()) m4 =>
                if ok = false then Q (false, 0#32, err, ()) m4
                else Q (true, if r then 1#32 else 0#32, 0#32, ()) m4))) m3
          else if tk = 9#32 then
            mTcStPool tc (fun _ pool2 =>
            cGet Γc t 0#32 (fun l1 => cGet Γc s 0#32 (fun l2 =>
            cCall1 Γc "lk_lit_eq" t3 i32 (pool2, l1, l2, ()) (fun leq m4 =>
              Q (true, if leq ≠ 0#32 then 1#32 else 0#32, 0#32, ()) m4)))) m3
          else Q (true, 2#32, 0#32, ()) m3
        else Q (true, 2#32, 0#32, ()) m3)) m2)) m1

@[expose] def leanTcQuickIsDefEqSpec (Γc : Env) : Spec t4 tExpU :=
  fun (rt, tc, t, s, ()) m Q _ =>
    if t = s then Q (true, 1#32, 0#32, ()) m
    else mTcStPool tc (fun _ pool =>
      cCall1 Γc "lk_expr_eqv" t4 i32 (rt, pool, t, s, ()) (fun eqv m1 =>
        if eqv = 2#32 then mTcFailOom Γc tc (fun ec m' => Q (false, 0#32, ec, ()) m') m1
        else if eqv ≠ 0#32 then Q (true, 1#32, 0#32, ()) m1
        else leanTcQuickAfterEqv Γc rt tc t s Q m1)) m

/-- Thin `extern "C"` wrapper specs for `DefEq.lean` Part 2. -/
@[expose] def lkTcIsDefEqProofIrrelSpec (Γc : Env) : Spec t3 [i32] :=
  fun (tc, t, s, ()) =>
    cWrapExpU Γc "lean__tc_is_def_eq_proof_irrel" t4 tc (fun rt => (rt, tc, t, s, ()))
@[expose] def lkTcIsDefEqUnitLikeSpec (Γc : Env) : Spec t3 [i32] :=
  fun (tc, t, s, ()) =>
    cWrapExpB Γc "lean__tc_is_def_eq_unit_like" t4 tc (fun rt => (rt, tc, t, s, ()))
@[expose] def lkTcTryUnfoldProjAppSpec (Γc : Env) : Spec t2 [i64] :=
  fun (tc, e, ()) => cWrapExpOE Γc "lean__tc_try_unfold_proj_app" t3 tc (fun rt => (rt, tc, e, ()))
@[expose] def lkTcTryStrLitExpSpec (Γc : Env) : Spec t3 [i32] :=
  fun (tc, t, s, ()) =>
    cWrapExpU Γc "lean__tc_try_string_lit_expansion_core" t4 tc (fun rt => (rt, tc, t, s, ()))
@[expose] def lkTcQuickIsDefEqSpec (Γc : Env) : Spec t3 [i32] :=
  fun (tc, t, s, ()) =>
    cWrapExpU Γc "lean__tc_quick_is_def_eq" t4 tc (fun rt => (rt, tc, t, s, ()))

theorem lean__tc_is_def_eq_proof_irrel_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcIsDefEqProofIrrelSpec Γc xs m Q X →
      Func.wp Γ lean__tc_is_def_eq_proof_irrel.body xs m Q X := by
  dsimp [lean__tc_is_def_eq_proof_irrel]; rintro ⟨rt, tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_is_def_eq_proof_irrel_body
  dsimp only [leanTcIsDefEqProofIrrelSpec, mAdoptTcRes] at h
  cstep1 hsub h rawT; rcases h with ⟨e1, Re1, hme1, h⟩; by_cases he1 : e1 ≠ 0#32
  · rw [ite_eq_left he1] at h; by_cases hr0 : rawT ≠ 0#64
    · rw [ite_eq_left hr0] at h; sym => fsteps; ftactic =>
        clear hme1; cdec hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; sym => fsteps
    · rw [ite_eq_right hr0] at h; cnot hr0; sym => fsteps
  rw [ite_eq_right he1] at h; cnot he1; by_cases hr0 : rawT = 0#64
  · rw [ite_eq_left hr0] at h; subst hr0; sym => fsteps; ftactic =>
      clear hme1; cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; by_cases he2 : e2 ≠ 0#32
      · rw [ite_eq_left he2] at h; sym => fsteps
      · rw [ite_eq_right he2] at h; cnot he2; sym => fsteps
  rw [ite_eq_right hr0] at h; sym => fsteps; ftactic =>
    clear hme1; cstep1 hsub h p; by_cases hp2 : p = 2#32
    · rw [ite_eq_left hp2] at h; subst hp2; rcases h with ⟨e1, Re1, hme1, h⟩
      by_cases he1 : e1 ≠ 0#32
      · rw [ite_eq_left he1] at h; sym => fsteps; ftactic => clear hme1; cdec hsub h; sym => fsteps
      · rw [ite_eq_right he1] at h; cnot he1; sym => fsteps; ftactic =>
          clear hme1; cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; by_cases he2 : e2 ≠ 0#32
          · rw [ite_eq_left he2] at h; sym => fsteps; ftactic =>
              clear hme2; cdec hsub h; sym => fsteps
          · rw [ite_eq_right he2] at h; cnot he2; sym => fsteps; ftactic =>
              clear hme2; cdec hsub h; sym => fsteps
    rw [ite_eq_right hp2] at h; by_cases hp1 : p ≠ 1#32
    · rw [ite_eq_left hp1] at h; sym => fsteps; ftactic => cdec hsub h; sym => fsteps
    rw [ite_eq_right hp1] at h; cnot hp1; sym => fsteps; ftactic =>
      cstep1 hsub h rawS; dsimp only [mAdoptTcRes] at h
      rcases h with ⟨e1, Re1, hme1, h⟩; by_cases he1 : e1 ≠ 0#32
      · rw [ite_eq_left he1] at h; by_cases hr1 : rawS ≠ 0#64
        · rw [ite_eq_left hr1] at h; sym => fsteps; ftactic =>
            clear hme1; cdec hsub h; rcases h with ⟨e2, Re2, hme2, h⟩
            sym => fsteps; ftactic => clear hme2; cdec hsub h; sym => fsteps
        · rw [ite_eq_right hr1] at h; cnot hr1; sym => fsteps; ftactic =>
            clear hme1; cdec hsub h; sym => fsteps
      rw [ite_eq_right he1] at h; cnot he1; by_cases hr1 : rawS = 0#64
      · rw [ite_eq_left hr1] at h; subst hr1; sym => fsteps; ftactic =>
          clear hme1; cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; by_cases he2 : e2 ≠ 0#32
          · rw [ite_eq_left he2] at h; sym => fsteps; ftactic =>
              clear hme2; cdec hsub h; sym => fsteps
          · rw [ite_eq_right he2] at h; cnot he2; sym => fsteps; ftactic =>
              clear hme2; cdec hsub h; sym => fsteps
      rw [ite_eq_right hr1] at h; sym => fsteps; ftactic =>
        clear hme1; cstepE hsub h ok eq err; cases ok
        · simp only [↓reduceIte] at h; sym => fsteps; ftactic =>
            cdec hsub h; cdec hsub h; sym => fsteps
        simp only [Bool.true_eq_false, ↓reduceIte] at h; cases eq <;>
          (sym => fsteps; ftactic => cdec hsub h; cdec hsub h; sym => fsteps)

theorem lean__tc_is_def_eq_unit_like_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcIsDefEqUnitLikeSpec Γc xs m Q X →
      Func.wp Γ lean__tc_is_def_eq_unit_like.body xs m Q X := by
  dsimp [lean__tc_is_def_eq_unit_like]; rintro ⟨rt, tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_is_def_eq_unit_like_body
  dsimp only [leanTcIsDefEqUnitLikeSpec, mAdoptTcRes] at h
  cstep1 hsub h rawTt0; rcases h with ⟨e1, Re1, hme1, h⟩; by_cases he1 : e1 ≠ 0#32
  · rw [ite_eq_left he1] at h; by_cases hr0 : rawTt0 ≠ 0#64
    · rw [ite_eq_left hr0] at h; sym => fsteps; ftactic =>
        clear hme1; cdec hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; sym => fsteps
    · rw [ite_eq_right hr0] at h; cnot hr0; sym => fsteps
  rw [ite_eq_right he1] at h; cnot he1; by_cases hr0 : rawTt0 = 0#64
  · rw [ite_eq_left hr0] at h; subst hr0; sym => fsteps; ftactic =>
      clear hme1; cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; by_cases he2 : e2 ≠ 0#32
      · rw [ite_eq_left he2] at h; sym => fsteps
      · rw [ite_eq_right he2] at h; cnot he2; sym => fsteps
  rw [ite_eq_right hr0] at h; sym => fsteps; ftactic =>
    clear hme1; cstep1 hsub h rawTty; dsimp only [mAdoptTcRes] at h
    rcases h with ⟨e1, Re1, hme1, h⟩; by_cases he1 : e1 ≠ 0#32
    · rw [ite_eq_left he1] at h; by_cases hr1 : rawTty ≠ 0#64
      · rw [ite_eq_left hr1] at h; sym => fsteps; ftactic =>
          clear hme1; cdec hsub h; rcases h with ⟨e2, Re2, hme2, h⟩
          sym => fsteps; ftactic => clear hme2; cdec hsub h; sym => fsteps
      · rw [ite_eq_right hr1] at h; cnot hr1; sym => fsteps; ftactic =>
          clear hme1; cdec hsub h; sym => fsteps
    rw [ite_eq_right he1] at h; cnot he1; by_cases hr1 : rawTty = 0#64
    · rw [ite_eq_left hr1] at h; subst hr1; sym => fsteps; ftactic =>
        clear hme1; cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; by_cases he2 : e2 ≠ 0#32
        · rw [ite_eq_left he2] at h; sym => fsteps; ftactic =>
            clear hme2; cdec hsub h; sym => fsteps
        · rw [ite_eq_right he2] at h; cnot he2; sym => fsteps; ftactic =>
            clear hme2; cdec hsub h; sym => fsteps
    rw [ite_eq_right hr1] at h; sym => fsteps; ftactic =>
      clear hme1; cstepE hsub h okU ul errU; cases okU
      · simp only [↓reduceIte] at h; sym => fsteps; ftactic =>
          cdec hsub h; cdec hsub h; sym => fsteps
      simp only [Bool.true_eq_false, ↓reduceIte] at h; cases ul
      · simp only [↓reduceIte] at h; sym => fsteps; ftactic =>
          cdec hsub h; cdec hsub h; sym => fsteps
      simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps; ftactic =>
        cstep1 hsub h rawSty; dsimp only [mAdoptTcRes] at h
        rcases h with ⟨e1, Re1, hme1, h⟩; by_cases he1 : e1 ≠ 0#32
        · rw [ite_eq_left he1] at h; by_cases hr2 : rawSty ≠ 0#64
          · rw [ite_eq_left hr2] at h; sym => fsteps; ftactic =>
              clear hme1; cdec hsub h; rcases h with ⟨e2, Re2, hme2, h⟩
              sym => fsteps; ftactic => clear hme2; cdec hsub h; cdec hsub h; sym => fsteps
          · rw [ite_eq_right hr2] at h; cnot hr2; sym => fsteps; ftactic =>
              clear hme1; cdec hsub h; cdec hsub h; sym => fsteps
        rw [ite_eq_right he1] at h; cnot he1; by_cases hr2 : rawSty = 0#64
        · rw [ite_eq_left hr2] at h; subst hr2; sym => fsteps; ftactic =>
            clear hme1; cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; by_cases he2 : e2 ≠ 0#32
            · rw [ite_eq_left he2] at h; sym => fsteps; ftactic =>
                clear hme2; cdec hsub h; cdec hsub h; sym => fsteps
            · rw [ite_eq_right he2] at h; cnot he2; sym => fsteps; ftactic =>
                clear hme2; cdec hsub h; cdec hsub h; sym => fsteps
        rw [ite_eq_right hr2] at h; sym => fsteps; ftactic =>
          clear hme1; cstepE hsub h ok r err; cdec hsub h; cdec hsub h; cdec hsub h; sym => fsteps

theorem lean__tc_try_unfold_proj_app_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcTryUnfoldProjAppSpec Γc xs m Q X →
      Func.wp Γ lean__tc_try_unfold_proj_app.body xs m Q X := by
  dsimp [lean__tc_try_unfold_proj_app]; rintro ⟨rt, tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_try_unfold_proj_app_body; dsimp only [leanTcTryUnfoldProjAppSpec] at h
  cstep1 hsub h f; cstep1 hsub h ft; by_cases hft : ft ≠ 11#32
  · rw [ite_eq_left hft] at h; sym => fsteps
  rw [ite_eq_right hft] at h; cnot hft; sym => fsteps; ftactic =>
    cstep1 hsub h rawEn; dsimp only [mAdoptTcRes] at h
    rcases h with ⟨e1, Re1, hme1, h⟩; by_cases he1 : e1 ≠ 0#32
    · rw [ite_eq_left he1] at h; by_cases hr0 : rawEn ≠ 0#64
      · rw [ite_eq_left hr0] at h; sym => fsteps; ftactic =>
          clear hme1; cdec hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; sym => fsteps
      · rw [ite_eq_right hr0] at h; cnot hr0; sym => fsteps
    rw [ite_eq_right he1] at h; cnot he1; by_cases hr0 : rawEn = 0#64
    · rw [ite_eq_left hr0] at h; subst hr0; sym => fsteps; ftactic =>
        clear hme1; cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; by_cases he2 : e2 ≠ 0#32
        · rw [ite_eq_left he2] at h; sym => fsteps
        · rw [ite_eq_right he2] at h; cnot he2; sym => fsteps
    rw [ite_eq_right hr0] at h; sym =>
      fsteps
      · ftactic =>
          clear hme1; rw [ite_eq_left (by assumption)] at h; cdec hsub h; sym => fsteps
      · ftactic =>
          clear hme1; rw [ite_eq_right (by assumption)] at h
          rcases h with ⟨st, R1, hm1, pool, R2, hm2, h⟩; dsimp only at h
          sym => fsteps; ftactic =>
            clear hm1 hm2; cstep1 hsub h eqv; by_cases he2 : eqv = 2#32
            · rw [ite_eq_left he2] at h; subst he2; sym => fsteps; ftactic =>
                cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; by_cases he2' : e2 ≠ 0#32
                · rw [ite_eq_left he2'] at h; sym => fsteps; ftactic =>
                    clear hme2; cdec hsub h; sym => fsteps
                · rw [ite_eq_right he2'] at h; cnot he2'; sym => fsteps; ftactic =>
                    clear hme2; cdec hsub h; sym => fsteps
            rw [ite_eq_right he2] at h; by_cases he0 : eqv = 0#32
            · rw [ite_eq_left he0] at h; subst he0; sym => fsteps
            · rw [ite_eq_right he0] at h; sym => fsteps; ftactic => cdec hsub h; sym => fsteps

theorem lean__tc_try_string_lit_expansion_core_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcTryStrLitExpSpec Γc xs m Q X →
      Func.wp Γ lean__tc_try_string_lit_expansion_core.body xs m Q X := by
  dsimp [lean__tc_try_string_lit_expansion_core]; rintro ⟨rt, tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_try_string_lit_expansion_core_body
  dsimp only [leanTcTryStrLitExpSpec] at h
  cstep1 hsub h tt; by_cases htt : tt ≠ 9#32
  · rw [ite_eq_left htt] at h; sym => fsteps
  rw [ite_eq_right htt] at h; cnot htt; sym => fsteps; ftactic =>
    cstep1 hsub h l; cstep1 hsub h lt; by_cases hlt : lt ≠ 1#32
    · rw [ite_eq_left hlt] at h; sym => fsteps
    rw [ite_eq_right hlt] at h; cnot hlt; sym => fsteps; ftactic =>
      cstep1 hsub h iso; by_cases hiso : iso = 0#32
      · rw [ite_eq_left hiso] at h; subst hiso; sym => fsteps
      rw [ite_eq_right hiso] at h; sym => fsteps; ftactic =>
        cstep1 hsub h scRaw; dsimp only [mAdoptExpr] at h; by_cases hsc : scRaw = 0#64
        · rw [ite_eq_left hsc] at h; subst hsc; sym => fsteps; ftactic =>
            cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; by_cases he2 : e2 ≠ 0#32
            · rw [ite_eq_left he2] at h; sym => fsteps
            · rw [ite_eq_right he2] at h; cnot he2; sym => fsteps
        rw [ite_eq_right hsc] at h; sym => fsteps; ftactic =>
          cstep1 hsub h wscRaw; dsimp only [mAdoptTcRes] at h
          rcases h with ⟨e1, Re1, hme1, h⟩; by_cases he1 : e1 ≠ 0#32
          · rw [ite_eq_left he1] at h; by_cases hr0 : wscRaw ≠ 0#64
            · rw [ite_eq_left hr0] at h; sym => fsteps; ftactic =>
                clear hme1; cdec hsub h; rcases h with ⟨e2, Re2, hme2, h⟩
                sym => fsteps; ftactic => clear hme2; cdec hsub h; sym => fsteps
            · rw [ite_eq_right hr0] at h; cnot hr0; sym => fsteps; ftactic =>
                clear hme1; cdec hsub h; sym => fsteps
          rw [ite_eq_right he1] at h; cnot he1; by_cases hr0 : wscRaw = 0#64
          · rw [ite_eq_left hr0] at h; subst hr0; sym => fsteps; ftactic =>
              clear hme1; cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; by_cases he2 : e2 ≠ 0#32
              · rw [ite_eq_left he2] at h; sym => fsteps; ftactic =>
                  clear hme2; cdec hsub h; sym => fsteps
              · rw [ite_eq_right he2] at h; cnot he2; sym => fsteps; ftactic =>
                  clear hme2; cdec hsub h; sym => fsteps
          rw [ite_eq_right hr0] at h; sym => fsteps; ftactic =>
            clear hme1; cstepE hsub h ok eq err; cases ok
            · simp only [↓reduceIte] at h; sym => fsteps; ftactic =>
                cdec hsub h; cdec hsub h; sym => fsteps
            simp only [Bool.true_eq_false, ↓reduceIte] at h; cases eq <;>
              (sym => fsteps; ftactic => cdec hsub h; cdec hsub h; sym => fsteps)

theorem lean__tc_quick_is_def_eq_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcQuickIsDefEqSpec Γc xs m Q X →
      Func.wp Γ lean__tc_quick_is_def_eq.body xs m Q X := by
  dsimp [lean__tc_quick_is_def_eq]; rintro ⟨rt, tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_quick_is_def_eq_body; dsimp only [leanTcQuickIsDefEqSpec] at h
  by_cases hts : t = s
  · rw [ite_eq_left hts] at h; subst hts; sym => fsteps
  rw [ite_eq_right hts] at h; rcases h with ⟨st, R1, hm1, pool, R2, hm2, h⟩
  sym => fsteps; ftactic =>
    clear hm1 hm2; cstep1 hsub h eqv; by_cases he2 : eqv = 2#32
    · rw [ite_eq_left he2] at h; subst he2; sym => fsteps; ftactic =>
        cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; by_cases he2' : e2 ≠ 0#32
        · rw [ite_eq_left he2'] at h; sym => fsteps
        · rw [ite_eq_right he2'] at h; cnot he2'; sym => fsteps
    rw [ite_eq_right he2] at h; by_cases he0 : eqv ≠ 0#32
    · rw [ite_eq_left he0] at h; sym => fsteps
    rw [ite_eq_right he0] at h; cnot he0; dsimp only [leanTcQuickAfterEqv] at h
    rcases h with ⟨st2, R3, hm3, pool2, R4, hm4, h⟩; sym => fsteps; ftactic =>
      clear hm3 hm4; cstep1 hsub h sc; by_cases hsc2 : sc = 2#32
      · rw [ite_eq_left hsc2] at h; subst hsc2; sym => fsteps; ftactic =>
          cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; by_cases he2' : e2 ≠ 0#32
          · rw [ite_eq_left he2'] at h; sym => fsteps
          · rw [ite_eq_right he2'] at h; cnot he2'; sym => fsteps
      rw [ite_eq_right hsc2] at h; by_cases hsc0 : sc ≠ 0#32
      · rw [ite_eq_left hsc0] at h; sym => fsteps
      rw [ite_eq_right hsc0] at h; cnot hsc0; sym => fsteps; ftactic =>
        cstep1 hsub h tk
        refine wp_join_group (ts := []) (fun () m' => Q (true, 2#32, 0#32, ()) m')
          (fun _ _ _ hq => by sym => fsteps) ?_
        intro Ju hJu; cstep1 hsub h sk; by_cases hks : tk = sk
        · rw [ite_eq_left hks] at h; subst hks
          by_cases hlam : tk = 6#32 ∨ tk = 7#32
          · rw [ite_eq_left hlam] at h; rcases hlam with rfl | rfl <;>
              (sym => fsteps; ftactic =>
                cstepE hsub h ok r err; cases ok
                · simp only [↓reduceIte] at h; sym => fsteps
                · simp only [Bool.true_eq_false, ↓reduceIte] at h; cases r <;> (sym => fsteps))
          rw [ite_eq_right hlam] at h
          have h6 : tk ≠ 6#32 := fun hx => hlam (Or.inl hx)
          have h7 : tk ≠ 7#32 := fun hx => hlam (Or.inr hx)
          by_cases h3 : tk = 3#32
          · rw [ite_eq_left h3] at h; subst h3; rcases h with ⟨st3, R5, hm5, pool3, R6, hm6, h⟩
            sym => fsteps; ftactic =>
              clear hm5 hm6; cstep1 hsub h u1; cstep1 hsub h u2; cstep1 hsub h r
              by_cases hr2 : r = 2#32
              · rw [ite_eq_left hr2] at h; subst hr2; sym => fsteps; ftactic =>
                  cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; by_cases he2' : e2 ≠ 0#32
                  · rw [ite_eq_left he2'] at h; sym => fsteps
                  · rw [ite_eq_right he2'] at h; cnot he2'; sym => fsteps
              rw [ite_eq_right hr2] at h; by_cases hr0 : r ≠ 0#32
              · rw [ite_eq_left hr0] at h; sym => fsteps
              · rw [ite_eq_right hr0] at h; cnot hr0; sym => fsteps
          rw [ite_eq_right h3] at h; by_cases h10 : tk = 10#32
          · rw [ite_eq_left h10] at h; subst h10; sym => fsteps; ftactic =>
              cstep1 hsub h t1; cstep1 hsub h s1; cstepE hsub h ok r err; cases ok
              · simp only [↓reduceIte] at h; sym => fsteps
              · simp only [Bool.true_eq_false, ↓reduceIte] at h; cases r <;> (sym => fsteps)
          rw [ite_eq_right h10] at h; by_cases h9 : tk = 9#32
          · rw [ite_eq_left h9] at h; subst h9; rcases h with ⟨st3, R5, hm5, pool3, R6, hm6, h⟩
            sym => fsteps; ftactic =>
              clear hm5 hm6; cstep1 hsub h l1; cstep1 hsub h l2; cstep1 hsub h leq
              by_cases hl0 : leq ≠ 0#32
              · rw [ite_eq_left hl0] at h; sym => fsteps
              · rw [ite_eq_right hl0] at h; cnot hl0; sym => fsteps
          rw [ite_eq_right h9] at h; sym => fsteps
        · rw [ite_eq_right hks] at h; sym => fsteps

-- Thin `extern "C"` wrapper WP proofs for `DefEq.lean` Part 2 (`5` fns)
theorem lk_tc_is_def_eq_proof_irrel_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcIsDefEqProofIrrelSpec Γc xs m Q X →
      Func.wp Γ lk_tc_is_def_eq_proof_irrel.body xs m Q X := by
  dsimp [lk_tc_is_def_eq_proof_irrel]; rintro ⟨tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_is_def_eq_proof_irrel_body
  dsimp only [lkTcIsDefEqProofIrrelSpec, cWrapExpU] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepE hsub h ok v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps

theorem lk_tc_is_def_eq_unit_like_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcIsDefEqUnitLikeSpec Γc xs m Q X →
      Func.wp Γ lk_tc_is_def_eq_unit_like.body xs m Q X := by
  dsimp [lk_tc_is_def_eq_unit_like]; rintro ⟨tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_is_def_eq_unit_like_body
  dsimp only [lkTcIsDefEqUnitLikeSpec, cWrapExpB] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepE hsub h ok v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h; cases v <;> (sym => fsteps)

theorem lk_tc_try_unfold_proj_app_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcTryUnfoldProjAppSpec Γc xs m Q X →
      Func.wp Γ lk_tc_try_unfold_proj_app.body xs m Q X := by
  dsimp [lk_tc_try_unfold_proj_app]; rintro ⟨tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_try_unfold_proj_app_body
  dsimp only [lkTcTryUnfoldProjAppSpec, cWrapExpOE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepOE hsub h ok hv v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h; cases hv
      · simp only [↓reduceIte] at h; sym => fsteps
      · simp only [Bool.true_eq_false, ↓reduceIte] at h
        sym => fsteps; ftactic => cdec hsub h; sym => fsteps

theorem lk_tc_try_string_lit_expansion_core_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcTryStrLitExpSpec Γc xs m Q X →
      Func.wp Γ lk_tc_try_string_lit_expansion_core.body xs m Q X := by
  dsimp [lk_tc_try_string_lit_expansion_core]; rintro ⟨tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_try_string_lit_expansion_core_body
  dsimp only [lkTcTryStrLitExpSpec, cWrapExpU] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepE hsub h ok v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps

theorem lk_tc_quick_is_def_eq_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcQuickIsDefEqSpec Γc xs m Q X →
      Func.wp Γ lk_tc_quick_is_def_eq.body xs m Q X := by
  dsimp [lk_tc_quick_is_def_eq]; rintro ⟨tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_quick_is_def_eq_body; dsimp only [lkTcQuickIsDefEqSpec, cWrapExpU] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepE hsub h ok v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps

/-! ## 2. Closed Cyclic `54`-Function `ModuleRecOk` & `Env.sound_rec` Certificate -/

/-- All `54` WP-verified core cyclic `TypeChecker` functions (`27` `c0++1` `namespace lean`
implementations + `27` pinned `extern "C"` C-ABI wrappers) across `Whnf`, `Infer`, `Recursor`,
and `DefEq`. -/
@[expose] def lkTcCoreRecFns : List Fn :=
  [ lean__tc_ensure_sort_core, lean__tc_ensure_pi_core, lean__tc_ensure_sort, lean__tc_ensure_pi
  , lean__tc_ensure_type, lean__tc_is_prop, lean__tc_whnf_fvar, lean__tc_reduce_proj
  , lean__tc_whnf_core, lean__tc_whnf
  , lk_tc_ensure_sort_core, lk_tc_ensure_pi_core, lk_tc_ensure_sort, lk_tc_ensure_pi
  , lk_tc_ensure_type, lk_tc_is_prop, lk_tc_whnf_fvar, lk_tc_reduce_proj
  , lk_tc_whnf_core, lk_tc_whnf
  , lean__tc_infer_fvar, lean__tc_infer_lit, lean__tc_infer_constant, lean__tc_infer_type_core
  , lean__tc_infer, lean__tc_check
  , lk_tc_infer_fvar, lk_tc_infer_lit, lk_tc_infer_constant, lk_tc_infer_type_core
  , lk_tc_infer, lk_tc_check
  , lean__tc_reduce_recursor, lean__tc_quot_reduce_rec, lean__tc_mk_nullary_cnstr
  , lk_tc_reduce_recursor, lk_tc_quot_reduce_rec, lk_tc_mk_nullary_cnstr
  , lean__tc_is_def_eq_args, lean__tc_is_def_eq_proof_irrel, lean__tc_is_def_eq_offset
  , lean__tc_is_def_eq_unit_like, lean__tc_try_unfold_proj_app
  , lean__tc_try_string_lit_expansion_core, lean__tc_quick_is_def_eq, lean__tc_is_def_eq
  , lk_tc_is_def_eq_args, lk_tc_is_def_eq_proof_irrel, lk_tc_is_def_eq_offset
  , lk_tc_is_def_eq_unit_like, lk_tc_try_unfold_proj_app
  , lk_tc_try_string_lit_expansion_core, lk_tc_quick_is_def_eq, lk_tc_is_def_eq ]

/-- External callee declarations referenced by `lkTcCoreRecFns`. -/
@[expose] def lkTcCoreRecExterns : List Extern :=
  let e := Extern.mk
  [ e "lk_obj_tag" t1 [i32], e "lk_inc" t1 [], e "lk_dec" t2 [i32]
  , e "lk_ctor_get" [i64, i32] t1, e "lk_nat_size_in_bytes" t1 t1
  , e "lk_list_head" t1 t1, e "lk_list_tail" t1 t1, e "lk_level_mk_succ" t2 t1
  , e "lk_level_normalizes_to_zero" t2 [i32], e "lk_level_is_equivalent" t4 [i32]
  , e "lk_expr_has_loose_bvars" t1 [i32], e "lk_lit_eq" t3 [i32]
  , e "lk_expr_mk_sort" t2 t1, e "lk_expr_mk_const" t3 t1, e "lk_expr_mk_app" t3 t1
  , e "lk_lit_type" t2 t1, e "lk_expr_get_app_fn" t1 t1, e "lk_expr_get_app_num_args" t1 t1
  , e "lk_expr_eqv" t4 [i32], e "lk_expr_instantiate_lparams" t5 t1
  , e "lk_defn_val_safety" t1 [i32], e "lk_induct_val_ctors" t1 t1
  , e "lk_cinfo_val" t1 t1, e "lk_cinfo_lparams" t1 t1, e "lk_cinfo_type" t1 t1
  , e "lk_list_length" t1 t1, e "lk_cinfo_is_unsafe" t1 [i32], e "lk_cinfo_is_defn" t1 [i32]
  , e "lk_env_is_quot_init" t1 [i32], e "lk_env_find_rt" t4 t1
  , e "lk_str_lit_to_ctor" t2 t1, e "lk_is_str_oflist_app" t1 [i32]
  , e "lk_expr_map_find" t4 t1, e "lk_expr_map_insert" t5 [i32]
  , e "lk_expr_pset_contains" t5 [i32], e "lk_expr_pset_insert" t5 [i32]
  , e "lk_lctx_find_decl_fvar" t2 t1, e "lk_lctx_is_let_fvar" t2 [i32]
  , e "lk_lctx_whnf_fvar" t2 t1
  , e "lk_tc_u64_vec_free" t2 [], e "lk_tc_u64_vec_alloc" t3 t1, e "lk_tc_u64_vec_fill_fwd" t3 t1
  , e "lk_tc_set_err" [i64, i32, i64, i64, i64] [], e "lk_tc_sync_env" t1 []
  , e "lk_tc_mk_app_slice" t5 t1, e "lk_tc_is_quot_name" t1 [i32]
  , e "lk_tc_to_proj_idx" t1 t1, e "lk_tc_is_nat_zero" t1 [i32], e "lk_tc_is_nat_succ" t2 t1
  , e "lk_tc_check_level" t2 [i32], e "lk_tc_check_nat_size" t2 [i32]
  , e "lk_tc_unfold_definition" t2 t1, e "lk_tc_accel_dispatch" t2 t1
  , e "lean__tc_inductive_reduce_rec" t3bb tExpOE
  , e "lean__tc_reduce_proj_core" t5 tExpOE
  , e "lean__tc_whnf_core_cached" t3bbb tExpE
  , e "lean__tc_reduce_nat" t3 tExpOE
  , e "lean__tc_infer_lambda" t3b tExpE, e "lean__tc_infer_pi" t3b tExpE
  , e "lean__tc_infer_app" t3b tExpE, e "lean__tc_infer_let" t3b tExpE
  , e "lean__tc_infer_proj" t3b tExpE
  , e "lean__tc_is_def_eq_binding" t4 tExpB, e "lean__tc_is_unit_like" t3 tExpB
  , e "lean__tc_is_def_eq_core" t4 tExpB ]

/-- Cyclic `54`-function core `c0++1` `TypeChecker` module for `LinkRec.ModuleRecOk`. -/
@[expose] def lkTcCoreRecMod : LeanQbe.T.Module :=
  { fns := lkTcCoreRecFns, externs := lkTcCoreRecExterns, exits := [] }

theorem lkTcCoreRecMod_checkCyclic : checkCyclic lkTcCoreRecMod = true := by t_kernel_rfl

private theorem lkTcCoreRecMod_fns_wf_cons {f : Fn} {fs : List Fn}
    (hf : f.Wf) (hfs : ∀ g ∈ fs, g.Wf) : ∀ g ∈ f :: fs, g.Wf :=
  List.forall_mem_cons.mpr ⟨hf, hfs⟩

theorem lkTcCoreRecMod_fns_wf : ∀ fn ∈ lkTcCoreRecMod.fns, fn.Wf := by
  let c := @lkTcCoreRecMod_fns_wf_cons
  exact c lean__tc_ensure_sort_core_wf <| c lean__tc_ensure_pi_core_wf <|
    c lean__tc_ensure_sort_wf <| c lean__tc_ensure_pi_wf <| c lean__tc_ensure_type_wf <|
    c lean__tc_is_prop_wf <| c lean__tc_whnf_fvar_wf <| c lean__tc_reduce_proj_wf <|
    c lean__tc_whnf_core_wf <| c lean__tc_whnf_wf <| c lk_tc_ensure_sort_core_wf <|
    c lk_tc_ensure_pi_core_wf <| c lk_tc_ensure_sort_wf <| c lk_tc_ensure_pi_wf <|
    c lk_tc_ensure_type_wf <| c lk_tc_is_prop_wf <| c lk_tc_whnf_fvar_wf <|
    c lk_tc_reduce_proj_wf <| c lk_tc_whnf_core_wf <| c lk_tc_whnf_wf <|
    c lean__tc_infer_fvar_wf <| c lean__tc_infer_lit_wf <| c lean__tc_infer_constant_wf <|
    c lean__tc_infer_type_core_wf <| c lean__tc_infer_wf <| c lean__tc_check_wf <|
    c lk_tc_infer_fvar_wf <| c lk_tc_infer_lit_wf <| c lk_tc_infer_constant_wf <|
    c lk_tc_infer_type_core_wf <| c lk_tc_infer_wf <| c lk_tc_check_wf <|
    c lean__tc_reduce_recursor_wf <| c lean__tc_quot_reduce_rec_wf <|
    c lean__tc_mk_nullary_cnstr_wf <| c lk_tc_reduce_recursor_wf <|
    c lk_tc_quot_reduce_rec_wf <| c lk_tc_mk_nullary_cnstr_wf <|
    c lean__tc_is_def_eq_args_wf <| c lean__tc_is_def_eq_proof_irrel_wf <|
    c lean__tc_is_def_eq_offset_wf <| c lean__tc_is_def_eq_unit_like_wf <|
    c lean__tc_try_unfold_proj_app_wf <| c lean__tc_try_string_lit_expansion_core_wf <|
    c lean__tc_quick_is_def_eq_wf <| c lean__tc_is_def_eq_wf <| c lk_tc_is_def_eq_args_wf <|
    c lk_tc_is_def_eq_proof_irrel_wf <| c lk_tc_is_def_eq_offset_wf <|
    c lk_tc_is_def_eq_unit_like_wf <| c lk_tc_try_unfold_proj_app_wf <|
    c lk_tc_try_string_lit_expansion_core_wf <| c lk_tc_quick_is_def_eq_wf <|
    c lk_tc_is_def_eq_wf fun _ h => by cases h

/-- One-step specification environment mapping all `54` `lkTcCoreRecFns` to their CPS specs over
callee environment `Γc`. -/
@[expose] def lkTcCoreStepEnv (Γc : Env) : Env := fun f as bs xs m Q X =>
  match f, as, bs with
  | "lean__tc_ensure_sort_core", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bits 64, .bits 32] => leanTcEnsureSortCoreSpec Γc xs m Q X
  | "lean__tc_ensure_pi_core", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bits 64, .bits 32] => leanTcEnsurePiCoreSpec Γc xs m Q X
  | "lean__tc_ensure_sort", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bits 64, .bits 32] => leanTcEnsureSortSpec Γc xs m Q X
  | "lean__tc_ensure_pi", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bits 64, .bits 32] => leanTcEnsurePiSpec Γc xs m Q X
  | "lean__tc_ensure_type", [.bits 64, .bits 64, .bits 64],
      [.bool, .bits 64, .bits 32] => leanTcEnsureTypeSpec Γc xs m Q X
  | "lean__tc_is_prop", [.bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 32] => leanTcIsPropSpec Γc xs m Q X
  | "lean__tc_whnf_fvar", [.bits 64, .bits 64, .bits 64, .bool, .bool],
      [.bool, .bits 64, .bits 32] => leanTcWhnfFvarSpec Γc xs m Q X
  | "lean__tc_reduce_proj", [.bits 64, .bits 64, .bits 64, .bool, .bool],
      [.bool, .bool, .bits 64, .bits 32] => leanTcReduceProjSpec Γc xs m Q X
  | "lean__tc_whnf_core", [.bits 64, .bits 64, .bits 64, .bool, .bool],
      [.bool, .bits 64, .bits 32] => leanTcWhnfCoreSpec Γc xs m Q X
  | "lean__tc_whnf", [.bits 64, .bits 64, .bits 64],
      [.bool, .bits 64, .bits 32] => leanTcWhnfSpec Γc xs m Q X
  | "lk_tc_ensure_sort_core", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      lkTcEnsureSortCoreSpec Γc xs m Q X
  | "lk_tc_ensure_pi_core", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      lkTcEnsurePiCoreSpec Γc xs m Q X
  | "lk_tc_ensure_sort", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      lkTcEnsureSortSpec Γc xs m Q X
  | "lk_tc_ensure_pi", [.bits 64, .bits 64, .bits 64], [.bits 64] => lkTcEnsurePiSpec Γc xs m Q X
  | "lk_tc_ensure_type", [.bits 64, .bits 64], [.bits 64] => lkTcEnsureTypeSpec Γc xs m Q X
  | "lk_tc_is_prop", [.bits 64, .bits 64], [.bits 32] => lkTcIsPropSpec Γc xs m Q X
  | "lk_tc_whnf_fvar", [.bits 64, .bits 64, .bits 32, .bits 32], [.bits 64] =>
      lkTcWhnfFvarSpec Γc xs m Q X
  | "lk_tc_reduce_proj", [.bits 64, .bits 64, .bits 32, .bits 32], [.bits 64] =>
      lkTcReduceProjSpec Γc xs m Q X
  | "lk_tc_whnf_core", [.bits 64, .bits 64, .bits 32, .bits 32], [.bits 64] =>
      lkTcWhnfCoreSpec Γc xs m Q X
  | "lk_tc_whnf", [.bits 64, .bits 64], [.bits 64] => lkTcWhnfSpec Γc xs m Q X
  | "lean__tc_infer_fvar", [.bits 64, .bits 64, .bits 64],
      [.bool, .bits 64, .bits 32] => leanTcInferFvarSpec Γc xs m Q X
  | "lean__tc_infer_lit", [.bits 64, .bits 64, .bits 64],
      [.bool, .bits 64, .bits 32] => leanTcInferLitSpec Γc xs m Q X
  | "lean__tc_infer_constant", [.bits 64, .bits 64, .bits 64, .bool],
      [.bool, .bits 64, .bits 32] => leanTcInferConstantSpec Γc xs m Q X
  | "lean__tc_infer_type_core", [.bits 64, .bits 64, .bits 64, .bool],
      [.bool, .bits 64, .bits 32] => leanTcInferTypeCoreSpec Γc xs m Q X
  | "lean__tc_infer", [.bits 64, .bits 64, .bits 64],
      [.bool, .bits 64, .bits 32] => leanTcInferSpec Γc xs m Q X
  | "lean__tc_check", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bits 64, .bits 32] => leanTcCheckSpec Γc xs m Q X
  | "lk_tc_infer_fvar", [.bits 64, .bits 64], [.bits 64] => lkTcInferFvarSpec Γc xs m Q X
  | "lk_tc_infer_lit", [.bits 64, .bits 64], [.bits 64] => lkTcInferLitSpec Γc xs m Q X
  | "lk_tc_infer_constant", [.bits 64, .bits 64, .bits 32], [.bits 64] =>
      lkTcInferConstantSpec Γc xs m Q X
  | "lk_tc_infer_type_core", [.bits 64, .bits 64, .bits 32], [.bits 64] =>
      lkTcInferTypeCoreSpec Γc xs m Q X
  | "lk_tc_infer", [.bits 64, .bits 64], [.bits 64] => lkTcInferSpec Γc xs m Q X
  | "lk_tc_check", [.bits 64, .bits 64, .bits 64], [.bits 64] => lkTcCheckSpec Γc xs m Q X
  | "lean__tc_reduce_recursor", [.bits 64, .bits 64, .bits 64, .bool, .bool],
      [.bool, .bool, .bits 64, .bits 32] => leanTcReduceRecursorSpec Γc xs m Q X
  | "lean__tc_quot_reduce_rec", [.bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 64, .bits 32] => leanTcQuotReduceRecSpec Γc xs m Q X
  | "lean__tc_mk_nullary_cnstr", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 64, .bits 32] => leanTcMkNullaryCnstrSpec Γc xs m Q X
  | "lk_tc_reduce_recursor", [.bits 64, .bits 64, .bits 32, .bits 32], [.bits 64] =>
      lkTcReduceRecursorSpec Γc xs m Q X
  | "lk_tc_quot_reduce_rec", [.bits 64, .bits 64], [.bits 64] => lkTcQuotReduceRecSpec Γc xs m Q X
  | "lk_tc_mk_nullary_cnstr", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      lkTcMkNullaryCnstrSpec Γc xs m Q X
  | "lean__tc_is_def_eq_args", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 32] => leanTcIsDefEqArgsSpec Γc xs m Q X
  | "lean__tc_is_def_eq_proof_irrel", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bits 32, .bits 32] => leanTcIsDefEqProofIrrelSpec Γc xs m Q X
  | "lean__tc_is_def_eq_offset", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bits 32, .bits 32] => leanTcIsDefEqOffsetSpec Γc xs m Q X
  | "lean__tc_is_def_eq_unit_like", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 32] => leanTcIsDefEqUnitLikeSpec Γc xs m Q X
  | "lean__tc_try_unfold_proj_app", [.bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 64, .bits 32] => leanTcTryUnfoldProjAppSpec Γc xs m Q X
  | "lean__tc_try_string_lit_expansion_core", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bits 32, .bits 32] => leanTcTryStrLitExpSpec Γc xs m Q X
  | "lean__tc_quick_is_def_eq", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bits 32, .bits 32] => leanTcQuickIsDefEqSpec Γc xs m Q X
  | "lean__tc_is_def_eq", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 32] => leanTcIsDefEqSpec Γc xs m Q X
  | "lk_tc_is_def_eq_args", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      lkTcIsDefEqArgsSpec Γc xs m Q X
  | "lk_tc_is_def_eq_proof_irrel", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      lkTcIsDefEqProofIrrelSpec Γc xs m Q X
  | "lk_tc_is_def_eq_offset", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      lkTcIsDefEqOffsetSpec Γc xs m Q X
  | "lk_tc_is_def_eq_unit_like", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      lkTcIsDefEqUnitLikeSpec Γc xs m Q X
  | "lk_tc_try_unfold_proj_app", [.bits 64, .bits 64], [.bits 64] =>
      lkTcTryUnfoldProjAppSpec Γc xs m Q X
  | "lk_tc_try_string_lit_expansion_core", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      lkTcTryStrLitExpSpec Γc xs m Q X
  | "lk_tc_quick_is_def_eq", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      lkTcQuickIsDefEqSpec Γc xs m Q X
  | "lk_tc_is_def_eq", [.bits 64, .bits 64, .bits 64], [.bits 32] => lkTcIsDefEqSpec Γc xs m Q X
  | _, _, _ => False

/-- Fuel-indexed mutually recursive specification family for `lkTcCoreRecMod` over `Γext`. -/
@[expose] def lkTcCoreRecEnv (Γext : Env) : Nat → Env
  | 0 => fun _ _ _ _ _ _ _ => False
  | k + 1 =>
    let Γprev : Env := fun f as bs xs m Q X =>
      ((f, as, bs) ∈ lkTcCoreRecMod.fns.map Fn.sig ∧ lkTcCoreRecEnv Γext k f as bs xs m Q X) ∨
      ((f, as, bs) ∈ lkTcCoreRecMod.externs.map Extern.sig ∧ Γext f as bs xs m Q X)
    lkTcCoreStepEnv Γprev

private theorem modRecOk_cons {Γ S : Env} {f : Fn} {fs : List Fn}
    (hf : ∀ xs m Q X, S f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hfs : ∀ g ∈ fs, ∀ xs m Q X, S g.name g.as g.rs xs m Q X → Func.wp Γ g.body xs m Q X) :
    ∀ g ∈ f :: fs, ∀ xs m Q X, S g.name g.as g.rs xs m Q X → Func.wp Γ g.body xs m Q X :=
  fun _ hg => (List.mem_cons.mp hg).elim (fun h => h ▸ hf) (hfs _)

/-- **Closed `54`-Function Cyclic `LinkRec.ModuleRecOk` Certificate (`<= std3`, `0` `sorry`)!** -/
theorem lkTcCoreRecMod_moduleRecOk (Γext : Env) :
    ModuleRecOk (lkTcCoreRecEnv Γext) Γext lkTcCoreRecMod := by
  refine moduleRecOk_of_step lkTcCoreRecMod_checkCyclic lkTcCoreRecMod_fns_wf ?_
  intro k fn hfn Γ hrec hext xs m Q X hspec
  cases k with
  | zero => exact hspec.elim
  | succ k =>
    let Γp : Env := fun f as bs xs m Q X =>
      ((f, as, bs) ∈ lkTcCoreRecMod.fns.map Fn.sig ∧ lkTcCoreRecEnv Γext k f as bs xs m Q X) ∨
      ((f, as, bs) ∈ lkTcCoreRecMod.externs.map Extern.sig ∧ Γext f as bs xs m Q X)
    have hs : EnvSub Γp Γ := by
      rintro f as bs xs' m' Q' X' (⟨hsig, hg⟩ | ⟨hsig, hg⟩)
      · obtain ⟨g, hgmem, hgeq⟩ := List.mem_map.mp hsig
        cases hgeq; exact hrec g hgmem k (Nat.lt_succ_self k) xs' m' Q' X' hg
      · obtain ⟨ex, hexm, heeq⟩ := List.mem_map.mp hsig
        cases heeq; exact hext ex hexm xs' m' Q' X' hg
    let c := @modRecOk_cons Γ (lkTcCoreStepEnv Γp)
    exact (c (lean__tc_ensure_sort_core_wp Γ Γp hs) <| c (lean__tc_ensure_pi_core_wp Γ Γp hs) <|
      c (lean__tc_ensure_sort_wp Γ Γp hs) <| c (lean__tc_ensure_pi_wp Γ Γp hs) <|
      c (lean__tc_ensure_type_wp Γ Γp hs) <| c (lean__tc_is_prop_wp Γ Γp hs) <|
      c (lean__tc_whnf_fvar_wp Γ Γp hs) <| c (lean__tc_reduce_proj_wp Γ Γp hs) <|
      c (lean__tc_whnf_core_wp Γ Γp hs) <| c (lean__tc_whnf_wp Γ Γp hs) <|
      c (lk_tc_ensure_sort_core_wp Γ Γp hs) <| c (lk_tc_ensure_pi_core_wp Γ Γp hs) <|
      c (lk_tc_ensure_sort_wp Γ Γp hs) <| c (lk_tc_ensure_pi_wp Γ Γp hs) <|
      c (lk_tc_ensure_type_wp Γ Γp hs) <| c (lk_tc_is_prop_wp Γ Γp hs) <|
      c (lk_tc_whnf_fvar_wp Γ Γp hs) <| c (lk_tc_reduce_proj_wp Γ Γp hs) <|
      c (lk_tc_whnf_core_wp Γ Γp hs) <| c (lk_tc_whnf_wp Γ Γp hs) <|
      c (lean__tc_infer_fvar_wp Γ Γp hs) <| c (lean__tc_infer_lit_wp Γ Γp hs) <|
      c (lean__tc_infer_constant_wp Γ Γp hs) <| c (lean__tc_infer_type_core_wp Γ Γp hs) <|
      c (lean__tc_infer_wp Γ Γp hs) <| c (lean__tc_check_wp Γ Γp hs) <|
      c (lk_tc_infer_fvar_wp Γ Γp hs) <| c (lk_tc_infer_lit_wp Γ Γp hs) <|
      c (lk_tc_infer_constant_wp Γ Γp hs) <| c (lk_tc_infer_type_core_wp Γ Γp hs) <|
      c (lk_tc_infer_wp Γ Γp hs) <| c (lk_tc_check_wp Γ Γp hs) <|
      c (lean__tc_reduce_recursor_wp Γ Γp hs) <| c (lean__tc_quot_reduce_rec_wp Γ Γp hs) <|
      c (lean__tc_mk_nullary_cnstr_wp Γ Γp hs) <| c (lk_tc_reduce_recursor_wp Γ Γp hs) <|
      c (lk_tc_quot_reduce_rec_wp Γ Γp hs) <| c (lk_tc_mk_nullary_cnstr_wp Γ Γp hs) <|
      c (lean__tc_is_def_eq_args_wp Γ Γp hs) <| c (lean__tc_is_def_eq_proof_irrel_wp Γ Γp hs) <|
      c (lean__tc_is_def_eq_offset_wp Γ Γp hs) <| c (lean__tc_is_def_eq_unit_like_wp Γ Γp hs) <|
      c (lean__tc_try_unfold_proj_app_wp Γ Γp hs) <|
      c (lean__tc_try_string_lit_expansion_core_wp Γ Γp hs) <|
      c (lean__tc_quick_is_def_eq_wp Γ Γp hs) <| c (lean__tc_is_def_eq_wp Γ Γp hs) <|
      c (lk_tc_is_def_eq_args_wp Γ Γp hs) <| c (lk_tc_is_def_eq_proof_irrel_wp Γ Γp hs) <|
      c (lk_tc_is_def_eq_offset_wp Γ Γp hs) <| c (lk_tc_is_def_eq_unit_like_wp Γ Γp hs) <|
      c (lk_tc_try_unfold_proj_app_wp Γ Γp hs) <|
      c (lk_tc_try_string_lit_expansion_core_wp Γ Γp hs) <|
      c (lk_tc_quick_is_def_eq_wp Γ Γp hs) <|
      c (lk_tc_is_def_eq_wp Γ Γp hs) fun _ h => by cases h) fn hfn xs m Q X hspec

/-- Closed `Env.ofModuleRec` soundness for all `54` cyclic `TypeChecker` functions. -/
theorem lkTcCoreRecMod_sound_rec (Γext : Env) :
    ∀ fn ∈ lkTcCoreRecMod.fns, ∀ xs m Q X,
      Env.ofModuleRec lkTcCoreRecMod (lkTcCoreRecEnv Γext) Γext fn.name fn.as fn.rs xs m Q X →
      Func.wp (Env.ofModuleRec lkTcCoreRecMod (lkTcCoreRecEnv Γext) Γext) fn.body xs m Q X :=
  Env.sound_rec (lkTcCoreRecMod_moduleRecOk Γext)

/-- Strong-induction unfolding soundness (`Env.unfoldRecAt`) for `lkTcCoreRecMod`. -/
theorem lkTcCoreRecMod_sound_rec_unfold (Γext : Env) :
    ∀ (k : Nat) (fn : Fn), fn ∈ lkTcCoreRecMod.fns → ∀ xs m Q X,
      lkTcCoreRecEnv Γext k fn.name fn.as fn.rs xs m Q X →
      Env.unfoldRecAt lkTcCoreRecMod Γext k fn.name fn.as fn.rs xs m Q X :=
  Env.sound_rec_unfold (lkTcCoreRecMod_moduleRecOk Γext)

/-! ## 3. Direct Semantic CIC Soundness Bridges (`11` Bridges: `c0++1` → `SpecVEnv`) -/

private theorem envSub_refl (Γ : Env) : EnvSub Γ Γ := fun _ _ _ _ _ _ _ h => h

/-- Extend callee environment `Γ` with the genuine `Func.wp Γ` semantics of `fn.body` so thin
`extern "C"` wrappers invoke the real verified `c0++1` implementation without assuming it! -/
@[expose] def envWithImpl (Γ : Env) (fn : Fn) : Env := fun f as bs xs m Q X =>
  (f = fn.name ∧ ∃ (has : as = fn.as) (hbs : bs = fn.rs),
    Func.wp Γ fn.body (has ▸ xs) m (fun r => Q (hbs ▸ r)) X) ∨ Γ f as bs xs m Q X

private theorem envWithImpl_self {Γ : Env} {fn : Fn} {xs : Tup Val fn.as} {m : Mem 64}
    {Q : Post fn.rs} {X : XPost} (h : Func.wp Γ fn.body xs m Q X) :
    envWithImpl Γ fn fn.name fn.as fn.rs xs m Q X :=
  Or.inl ⟨rfl, rfl, rfl, h⟩

/-- Callee soundness interface relating `c0++1` `TypeChecker` callees in `Γ` to `SpecVEnv` typing
(`HasType`, `IsDefEq`, `IsUnitLike`, `TcCheckRule`, `TrExprS`) under a fuel-indexed heap invariant
`inv k m`. -/
structure TcCicCalleeSound (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName) (Δ : VLCtx)
    (tc : BitVec 64) (inv : Nat → Mem 64 → Prop)
    (denE : BitVec 64 → LkExpr → Prop) (denV : BitVec 64 → VExpr → Prop)
    (denU : BitVec 64 → VLevel → Prop) (Γ : Env) : Prop where
  inv_mono : ∀ {k1 k2 m}, k1 ≤ k2 → inv k1 m → inv k2 m
  inv_ptrs : ∀ k m, inv k m →
    ∃ st R1, (cell64 tc st ⋆ R1) m ∧
    ∃ rt R2, (cell64 st rt ⋆ R2) m ∧
    ∃ pool R3, (cell64 (st + 8#64) pool ⋆ R3) m ∧
    ∃ envP R4, (cell64 (st + 16#64) envP ⋆ R4) m ∧ True
  inv_err : ∀ k m, inv k m → ∃ err R, (cell (t := i32) (tc + 72#64) err ⋆ R) m
  inv_hooks : ∀ k m, inv k m → ∃ hooks R, (cell64 (tc + 104#64) hooks ⋆ R) m
  inv_fuel : ∀ k m, inv k m →
    ∃ fl R, (cell64 (tc + 64#64) fl ⋆ R) m ∧ fl.toNat ≤ k ∧
      (fl ≠ 0#64 → ∀ m', (cell64 (tc + 64#64) (fl - 1#64) ⋆ R) m' → inv (fl.toNat - 1) m')
  inv_rec : ∀ k m, inv k m →
    ∃ rd maxRd fl R,
      (cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆ cell64 (tc + 64#64) fl ⋆ R) m ∧
      (rd.ult maxRd = true → fl ≠ 0#64 →
        ∀ m1, (cell64 (tc + 48#64) (rd + 1#64) ⋆ cell64 (tc + 56#64) maxRd ⋆
               cell64 (tc + 64#64) (fl - 1#64) ⋆ R) m1 → inv k m1)
  inv_rec_exit : ∀ k m, inv k m →
    ∃ rd R, (cell64 (tc + 48#64) rd ⋆ R) m ∧
      ∀ m', (cell64 (tc + 48#64) (rd - 1#64) ⋆ R) m' → inv k m'
  inc_ok : ∀ k o m (Q : Post []), inv k m → (∀ m', inv k m' → Q () m') →
    Γ "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_ok : ∀ k rt o m (Q : Post [i32]), inv k m → (∀ r m', inv k m' → Q r m') →
    Γ "lk_dec" t2 [i32] (rt, o, ()) m Q (fun _ _ _ _ => False)
  setErr_ok : ∀ k c e1 e2 nm m (Q : Post []), inv k m → (∀ m', inv k m' → Q () m') →
    Γ "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (tc, c, e1, e2, nm, ()) m Q
      (fun _ _ _ _ => False)
  syncEnv_ok : ∀ k m (Q : Post []), inv k m → (∀ m', inv k m' → Q () m') →
    Γ "lk_tc_sync_env" t1 [] (tc, ()) m Q (fun _ _ _ _ => False)
  hasLooseBvars_ok : ∀ k e m (Q : Post [i32]), inv k m → (∀ r m', inv k m' → Q r m') →
    Γ "lk_expr_has_loose_bvars" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  mapInsert_ok : ∀ k rt pool mp kE v m (Q : Post [i32]), inv k m → (∀ r m', inv k m' → Q r m') →
    Γ "lk_expr_map_insert" t5 [i32] (rt, pool, mp, kE, v, ()) m Q (fun _ _ _ _ => False)
  psetInsert_ok : ∀ k rt pool ps a b m (Q : Post [i32]), inv k m → (∀ r m', inv k m' → Q r m') →
    Γ "lk_expr_pset_insert" t5 [i32] (rt, pool, ps, a, b, ()) m Q (fun _ _ _ _ => False)
  isLetFvar_ok : ∀ k lctx e m (Q : Post [i32]), inv k m → (∀ r m', inv k m' → Q r m') →
    Γ "lk_lctx_is_let_fvar" t2 [i32] (lctx, e, ()) m Q (fun _ _ _ _ => False)
  isQuotInit_ok : ∀ k envP m (Q : Post [i32]), inv k m →
    (∀ qi m', inv k m' → (qi ≠ 0#32 → lkenv.quotInit = true) → Q (qi, ()) m') →
    Γ "lk_env_is_quot_init" t1 [i32] (envP, ()) m Q (fun _ _ _ _ => False)
  tag_ok : ∀ k e m (Q : Post [i32]), inv k m →
    (∀ t m', inv k m' →
      (t = 3#32 → ∀ e', denV e e' → ∃ u', e' = .sort u' ∧ u'.WF lps.length) →
      (t = 10#32 → ∀ eE, denE e eE → ∃ md ch, eE = .mdata md ch) → Q (t, ()) m') →
    Γ "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  ctorGet_sort : ∀ k s u' m (Q : Post t1), inv k m → denV s (.sort u') →
    (∀ u m', inv k m' → denU u u' → Q (u, ()) m') →
    Γ "lk_ctor_get" [i64, i32] t1 (s, 0#32, ()) m Q (fun _ _ _ _ => False)
  ctorGet_mdata : ∀ k e md ch m (Q : Post t1), inv k m → denE e (.mdata md ch) →
    (∀ chP m', inv k m' → denE chP ch → Q (chP, ()) m') →
    Γ "lk_ctor_get" [i64, i32] t1 (e, 1#32, ()) m Q (fun _ _ _ _ => False)
  normZero_ok : ∀ k rt u u' m (Q : Post [i32]), inv k m → denU u u' →
    (∀ z m', inv k m' → (z ≠ 2#32 → z ≠ 0#32 → u'.IsZero) → Q (z, ()) m') →
    Γ "lk_level_normalizes_to_zero" t2 [i32] (rt, u, ()) m Q (fun _ _ _ _ => False)
  inferCore_sound : ∀ k rt e io eE (P : Mem 64 → Prop) m (Q : Post tExpE),
    inv k m → P m → denE e eE →
    (∀ ok r err m', inv k m' → P m' →
      (ok = true → ∃ rE, denE r rE ∧ TcCheckRule env lkenv lps Δ eE rE) →
      Q (ok, r, err, ()) m') →
    Γ "lean__tc_infer_type_core" t3b tExpE (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  infer_sound : ∀ k e eE m (Q : Post t1), inv k m → denE e eE →
    (∀ r m', inv k m' →
      (r ≠ 0#64 → ∃ rE, denE r rE ∧ TcCheckRule env lkenv lps Δ eE rE ∧
        ∃ e' r' u, TrExprS env lkenv lps Δ eE e' ∧ TrExprS env lkenv lps Δ rE r' ∧
          env.HasType lps.length Δ.toVCtx e' r' ∧
          env.HasType lps.length Δ.toVCtx r' (.sort u) ∧
          denV e e' ∧ denV r r') → Q (r, ()) m') →
    Γ "lk_tc_infer" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  ensureSortCore_sound : ∀ k rt e e' s m (Q : Post tExpE), inv k m → denV e e' →
    (∀ ok r err m', inv k m' →
      (ok = true → ∃ u' w, u'.WF lps.length ∧ denV r (.sort u') ∧
        env.IsDefEq lps.length Δ.toVCtx e' (.sort u') (.sort w)) → Q (ok, r, err, ()) m') →
    Γ "lean__tc_ensure_sort_core" t4 tExpE (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False)
  ensureSort_sound : ∀ k rt e e' s m (Q : Post tExpE), inv k m → denV e e' →
    (∀ ok r err m', inv k m' →
      (ok = true → ∃ u' w, u'.WF lps.length ∧ denV r (.sort u') ∧
        env.IsDefEq lps.length Δ.toVCtx e' (.sort u') (.sort w)) → Q (ok, r, err, ()) m') →
    Γ "lean__tc_ensure_sort" t4 tExpE (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False)
  isProp_sound : ∀ k p p' m (Q : Post [i32]), inv k m → denV p p' →
    (∀ res m', inv k m' →
      (res = 1#32 → ∃ u1, u1.WF lps.length ∧ u1.IsZero ∧
        env.HasType lps.length Δ.toVCtx p' (.sort u1)) → Q (res, ()) m') →
    Γ "lk_tc_is_prop" t2 [i32] (tc, p, ()) m Q (fun _ _ _ _ => False)
  isUnitLike_sound : ∀ k rt ty ty' m (Q : Post tExpB), inv k m → denV ty ty' →
    (∀ ok res err m', inv k m' →
      (ok = true → res = true → env.IsUnitLike lps.length Δ.toVCtx ty') →
      Q (ok, res, err, ()) m') →
    Γ "lean__tc_is_unit_like" t3 tExpB (rt, tc, ty, ()) m Q (fun _ _ _ _ => False)
  defEq_sound : ∀ k rt a b a' b' T m (Q : Post tExpB), inv k m → denV a a' → denV b b' →
    env.HasType lps.length Δ.toVCtx a' T →
    (∀ ok res err m', inv k m' →
      (ok = true → res = true → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
      Q (ok, res, err, ()) m') →
    Γ "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False)
  defEqCore_sound : ∀ k rt a b a' b' T m (Q : Post tExpB), inv k m → denV a a' → denV b b' →
    env.HasType lps.length Δ.toVCtx a' T →
    (∀ ok res err m', inv k m' →
      (ok = true → res = true → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
      Q (ok, res, err, ()) m') →
    Γ "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False)
  whnf_sound : ∀ k rt e e' A m (Q : Post tExpE), inv k m → denV e e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ ok r err m', inv k m' →
      (ok = true → ∃ r', denV r r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m') →
    Γ "lean__tc_whnf" t3 tExpE (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  lkWhnf_sound : ∀ k e e' A m (Q : Post t1), inv k m → denV e e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ r m', inv k m' →
      (r ≠ 0#64 → ∃ r', denV r r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (r, ()) m') →
    Γ "lk_tc_whnf" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  whnfCore_sound : ∀ k rt e e' A cr cp m (Q : Post tExpE), inv k m → denV e e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ ok r err m', inv k m' →
      (ok = true → ∃ r', denV r r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m') →
    Γ "lean__tc_whnf_core" t3bb tExpE (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False)
  mapFind_whnf_sound : ∀ k rt pool mp e e' A m (Q : Post t1), inv k m → denV e e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ hit m', inv k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 → ∃ r', denV hit r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (hit, ()) m') →
    Γ "lk_expr_map_find" t4 t1 (rt, pool, mp, e, ()) m Q (fun _ _ _ _ => False)
  accel_sound : ∀ k e e' A m (Q : Post t1), inv k m → denV e e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ ar m', inv k m' → (ar ≠ 0#64 → ∃ r', denV ar r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (ar, ()) m') →
    Γ "lk_tc_accel_dispatch" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  reduceNat_sound : ∀ k rt e e' A m (Q : Post tExpOE), inv k m → denV e e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ ok hasV v err m', inv k m' →
      (ok = true → hasV = true → ∃ r', denV v r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (ok, hasV, v, err, ()) m') →
    Γ "lean__tc_reduce_nat" t3 tExpOE (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  unfoldDef_sound : ∀ k e e' A m (Q : Post t1), inv k m → denV e e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ nxt m', inv k m' →
      (nxt ≠ 0#64 → ∃ r', denV nxt r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (nxt, ()) m') →
    Γ "lk_tc_unfold_definition" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  quotRec_sound : ∀ k rt e e' A m (Q : Post tExpOE), inv k m → denV e e' → lkenv.quotInit = true →
    (∀ ok hasV qr err m', inv k m' →
      (ok = true → hasV = true → ∃ r', denV qr r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (ok, hasV, qr, err, ()) m') →
    Γ "lean__tc_quot_reduce_rec" t3 tExpOE (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  inductRec_sound : ∀ k rt e e' A cr cp m (Q : Post tExpOE), inv k m → denV e e' →
    (∀ ok hasV ir err m', inv k m' →
      (ok = true → hasV = true → ∃ r', denV ir r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (ok, hasV, ir, err, ()) m') →
    Γ "lean__tc_inductive_reduce_rec" t3bb tExpOE (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False)

private theorem tcFail_inv {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    {k : Nat} {c : BitVec 32} {e1 e2 nm : BitVec 64} {m : Mem 64}
    {cont : BitVec 32 → Mem 64 → Prop}
    (hm : inv k m) (hcont : ∀ ec m', inv k m' → cont ec m') :
    mTcFail Γ tc c e1 e2 nm cont m := by
  dsimp only [mTcFail]
  exact cCall_intro (hs.setErr_ok k c e1 e2 nm m _ hm fun m1 hm1 =>
    let ⟨err, R, hme⟩ := hs.inv_err k m1 hm1
    ⟨err, R, hme, hcont _ m1 hm1⟩)

private theorem tcEnsureErr_withImpl {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ) {fn : Fn}
    {k : Nat} {c : BitVec 32} {m : Mem 64} {cont : Mem 64 → Prop}
    (hm : inv k m) (hcont : ∀ m', inv k m' → cont m') :
    mTcEnsureErr (envWithImpl Γ fn) tc c cont m := by
  obtain ⟨err, R, hme⟩ := hs.inv_err k m hm
  refine ⟨err, R, hme, ?_⟩; dsimp only
  by_cases h : err = 0#32 ∧ c ≠ 0#32
  · rw [ite_eq_left h]
    exact cCall_intro (Or.inr (hs.setErr_ok k c 0#64 0#64 0#64 m _ hm hcont))
  · rw [ite_eq_right h]; exact hcont m hm

private theorem tcAdoptRes_inv {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    {k : Nat} {rt raw : BitVec 64} {m : Mem 64}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hm : inv k m) (herr : ∀ ec m', inv k m' → onErr ec m')
    (hok : raw ≠ 0#64 → onOk raw m) :
    mAdoptTcRes Γ rt tc raw onErr onOk m := by
  obtain ⟨e1, R1, hme1⟩ := hs.inv_err k m hm
  refine ⟨e1, R1, hme1, ?_⟩; dsimp only
  by_cases he : e1 ≠ 0#32
  · rw [ite_eq_left he]
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]
      exact cCall_intro (hs.dec_ok k rt raw m _ hm fun _ m2 hm2 =>
        let ⟨e2, R2, hme2⟩ := hs.inv_err k m2 hm2; ⟨e2, R2, hme2, herr e2 m2 hm2⟩)
    · rw [ite_eq_right hr]; exact herr e1 m hm
  · rw [ite_eq_right he]
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]; exact tcFail_inv hs hm herr
    · rw [ite_eq_right hr0]; exact hok hr0

private theorem tcAdoptOptRes_inv {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    {k : Nat} {rt raw : BitVec 64} {m : Mem 64}
    {onErr : BitVec 32 → Mem 64 → Prop} {onNone : Mem 64 → Prop}
    {onSome : BitVec 64 → Mem 64 → Prop}
    (hm : inv k m) (herr : ∀ ec m', inv k m' → onErr ec m')
    (hnone : onNone m) (hsome : raw ≠ 0#64 → onSome raw m) :
    mAdoptTcOptRes Γ rt tc raw onErr onNone onSome m := by
  obtain ⟨e1, R1, hme1⟩ := hs.inv_err k m hm
  refine ⟨e1, R1, hme1, ?_⟩; dsimp only
  by_cases he : e1 ≠ 0#32
  · rw [ite_eq_left he]
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]
      exact cCall_intro (hs.dec_ok k rt raw m _ hm fun _ m2 hm2 =>
        let ⟨e2, R2, hme2⟩ := hs.inv_err k m2 hm2; ⟨e2, R2, hme2, herr e2 m2 hm2⟩)
    · rw [ite_eq_right hr]; exact herr e1 m hm
  · rw [ite_eq_right he]
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]; exact hnone
    · rw [ite_eq_right hr0]; exact hsome hr0

private theorem tcWrapExpE_lift {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    (fn : Fn) {k : Nat} {mkArgs : BitVec 64 → Tup Val fn.as} {m : Mem 64}
    {P : BitVec 64 → Prop} {Q : Post [i64]} (X : XPost) (hrs : fn.rs = tExpE) (hm : inv k m)
    (hQ : ∀ r m', inv k m' → (r ≠ 0#64 → P r) → Q (r, ()) m')
    (hbody : ∀ rt, Func.wp Γ fn.body (mkArgs rt) m
      (fun r m' => inv k m' ∧ ((hrs ▸ r).1 = true → P (hrs ▸ r).2.1)) (fun _ _ _ _ => False)) :
    cWrapExpE (envWithImpl Γ fn) fn.name fn.as tc mkArgs m Q X := by
  rcases fn with ⟨nm, as, rs, body⟩; dsimp only at hrs mkArgs hbody ⊢; subst hrs
  obtain ⟨st, R1, h1, rt, R2, h2, _, _, _, _, _, _, _⟩ := hs.inv_ptrs k m hm
  refine ⟨st, R1, h1, rt, R2, h2,
    cCall_mono (cCall_intro (envWithImpl_self (hbody rt))) fun ⟨ok, v, err, ⟨⟩⟩ m1 ⟨hm1, hok⟩ => ?_⟩
  cases ok
  · simp only [↓reduceIte]
    exact tcEnsureErr_withImpl hs hm1 fun m' hm' => hQ 0#64 m' hm' fun h0 => (h0 rfl).elim
  · simp only [Bool.true_eq_false, ↓reduceIte]
    exact cCall_intro (Or.inr (hs.dec_ok k rt 1#64 m1 _ hm1 fun _ m' hm' =>
      hQ v m' hm' fun _ => hok rfl))

private theorem tcWrapExpOE_lift {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    (fn : Fn) {k : Nat} {mkArgs : BitVec 64 → Tup Val fn.as} {m : Mem 64}
    {P : BitVec 64 → Prop} {Q : Post [i64]} (X : XPost) (hrs : fn.rs = tExpOE) (hm : inv k m)
    (hQ : ∀ r m', inv k m' → (r ≠ 0#64 → P r) → Q (r, ()) m')
    (hbody : ∀ rt, Func.wp Γ fn.body (mkArgs rt) m
      (fun r m' => inv k m' ∧ ((hrs ▸ r).1 = true → (hrs ▸ r).2.1 = true → P (hrs ▸ r).2.2.1))
      (fun _ _ _ _ => False)) :
    cWrapExpOE (envWithImpl Γ fn) fn.name fn.as tc mkArgs m Q X := by
  rcases fn with ⟨nm, as, rs, body⟩; dsimp only at hrs mkArgs hbody ⊢; subst hrs
  obtain ⟨st, R1, h1, rt, R2, h2, _, _, _, _, _, _, _⟩ := hs.inv_ptrs k m hm
  refine ⟨st, R1, h1, rt, R2, h2,
    cCall_mono (cCall_intro (envWithImpl_self (hbody rt)))
      fun ⟨ok, hasV, v, err, ⟨⟩⟩ m1 ⟨hm1, hok⟩ => ?_⟩
  cases ok
  · simp only [↓reduceIte]
    exact tcEnsureErr_withImpl hs hm1 fun m' hm' => hQ 0#64 m' hm' fun h0 => (h0 rfl).elim
  · simp only [Bool.true_eq_false, ↓reduceIte]
    cases hasV
    · simp only [↓reduceIte]; exact hQ 0#64 m1 hm1 fun h0 => (h0 rfl).elim
    · simp only [Bool.true_eq_false, ↓reduceIte]
      exact cCall_intro (Or.inr (hs.dec_ok k rt 1#64 m1 _ hm1 fun _ m' hm' =>
        hQ v m' hm' fun _ => hok rfl rfl))

private theorem tcWrapExpB_lift {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    (fn : Fn) {k : Nat} {mkArgs : BitVec 64 → Tup Val fn.as} {m : Mem 64}
    {P : Prop} (X : XPost) (hrs : fn.rs = tExpB) (hm : inv k m)
    (hbody : ∀ rt, Func.wp Γ fn.body (mkArgs rt) m
      (fun r m' => inv k m' ∧ ((hrs ▸ r).1 = true → (hrs ▸ r).2.1 = true → P))
      (fun _ _ _ _ => False)) :
    cWrapExpB (envWithImpl Γ fn) fn.name fn.as tc mkArgs m
      (fun (res, ()) m' => inv k m' ∧ (res = 1#32 → P)) X := by
  rcases fn with ⟨nm, as, rs, body⟩; dsimp only at hrs mkArgs hbody ⊢; subst hrs
  obtain ⟨st, R1, h1, rt, R2, h2, _, _, _, _, _, _, _⟩ := hs.inv_ptrs k m hm
  refine ⟨st, R1, h1, rt, R2, h2,
    cCall_mono (cCall_intro (envWithImpl_self (hbody rt))) fun ⟨ok, v, err, ⟨⟩⟩ m1 ⟨hm1, hok⟩ => ?_⟩
  cases ok
  · simp only [↓reduceIte]
    exact tcEnsureErr_withImpl hs hm1 fun m' hm' => ⟨hm', fun h1' => by cases h1'⟩
  · simp only [Bool.true_eq_false, ↓reduceIte]
    cases v
    · exact ⟨hm1, fun h1' => by cases h1'⟩
    · exact ⟨hm1, fun _ => hok rfl rfl⟩

private theorem tcWrapExpU_lift {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    (fn : Fn) {k : Nat} {mkArgs : BitVec 64 → Tup Val fn.as} {m : Mem 64}
    {P : Prop} (X : XPost) (hrs : fn.rs = tExpU) (hm : inv k m)
    (hbody : ∀ rt, Func.wp Γ fn.body (mkArgs rt) m
      (fun r m' => inv k m' ∧ ((hrs ▸ r).1 = true → (hrs ▸ r).2.1 = 1#32 → P))
      (fun _ _ _ _ => False)) :
    cWrapExpU (envWithImpl Γ fn) fn.name fn.as tc mkArgs m
      (fun (res, ()) m' => inv k m' ∧ (res = 1#32 → P)) X := by
  rcases fn with ⟨nm, as, rs, body⟩; dsimp only at hrs mkArgs hbody ⊢; subst hrs
  obtain ⟨st, R1, h1, rt, R2, h2, _, _, _, _, _, _, _⟩ := hs.inv_ptrs k m hm
  refine ⟨st, R1, h1, rt, R2, h2,
    cCall_mono (cCall_intro (envWithImpl_self (hbody rt))) fun ⟨ok, v, err, ⟨⟩⟩ m1 ⟨hm1, hok⟩ => ?_⟩
  cases ok
  · simp only [↓reduceIte]
    exact tcEnsureErr_withImpl hs hm1 fun m' hm' => ⟨hm', fun h1' => by cases h1'⟩
  · simp only [Bool.true_eq_false, ↓reduceIte]
    exact ⟨hm1, fun hv => hok rfl hv⟩

/-- **Semantic Bridge 1 (`lk_tc_infer` → `TrTyping`):** any non-zero return of `lk_tc_infer`
(stepping through `lean__tc_infer`) implies `TrTyping env lkenv lps Δ eE rE` via
`TcCheckRule.sound`! -/
theorem lk_tc_infer_sound_trTyping {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    {k : Nat} {e : BitVec 64} {eE : LkExpr} {m : Mem 64} {X : XPost}
    (hm : inv k m) (hd : denE e eE) :
    Func.wp (envWithImpl Γ lean__tc_infer) lk_tc_infer.body (tc, e, ()) m
      (fun (r, ()) m' => inv k m' ∧ (r ≠ 0#64 → ∃ rE, denE r rE ∧ TrTyping env lkenv lps Δ eE rE))
      X := by
  refine lk_tc_infer_wp _ _ (envSub_refl _) _ m _ X ?_
  dsimp only [lkTcInferSpec]
  refine tcWrapExpE_lift hs lean__tc_infer X rfl hm (fun _ _ hm' h => ⟨hm', h⟩) fun rt => ?_
  refine lean__tc_infer_wp Γ Γ (envSub_refl Γ) _ m _ _ ?_
  dsimp only [leanTcInferSpec]
  exact cCall_intro (hs.inferCore_sound k rt e true eE (fun _ => True) m _ hm trivial hd
    fun ok r err m' hm' _ hok =>
      ⟨hm', fun h => let ⟨rE, hdr, hchk⟩ := hok h; ⟨rE, hdr, hchk.sound⟩⟩)

/-- **Semantic Bridge 2 (`lk_tc_check` → `TrTyping`):** `lk_tc_check` (stepping through
`lean__tc_check`) restores `tc->lparams` and any non-zero return implies `TrTyping` via
`TcCheckRule.sound`! -/
theorem lk_tc_check_sound_trTyping {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    {k : Nat} {e lparams prevLp : BitVec 64} {eE : LkExpr} {R : Mem 64 → Prop} {m : Mem 64}
    {X : XPost} (hm0 : inv k m) (hlp : (cell64 (tc + 40#64) prevLp ⋆ R) m)
    (hinv1 : ∀ m1, (cell64 (tc + 40#64) lparams ⋆ R) m1 → inv k m1)
    (hinv2 : ∀ m2, (cell64 (tc + 40#64) prevLp ⋆ R) m2 → inv k m2) (hd : denE e eE) :
    Func.wp (envWithImpl Γ lean__tc_check) lk_tc_check.body (tc, e, lparams, ()) m
      (fun (r, ()) m' => inv k m' ∧
        (r ≠ 0#64 → ∃ rE, denE r rE ∧ TrTyping env lkenv lps Δ eE rE)) X := by
  refine lk_tc_check_wp _ _ (envSub_refl _) _ m _ X ?_
  dsimp only [lkTcCheckSpec]
  refine tcWrapExpE_lift hs lean__tc_check X rfl hm0 (fun _ _ hm' h => ⟨hm', h⟩) fun rt => ?_
  refine lean__tc_check_wp Γ Γ (envSub_refl Γ) _ m _ _ ⟨prevLp, R, hlp, fun m1 hm1 => ?_⟩
  refine cCall_intro (hs.inferCore_sound k rt e false eE
    (fun m' => (cell64 (tc + 40#64) lparams ⋆ R) m') m1 _ (hinv1 m1 hm1) hm1 hd ?_)
  intro ok r err m2 _ hm2 hok
  exact ⟨lparams, R, hm2, fun m3 hm3 =>
    ⟨hinv2 m3 hm3, fun h => let ⟨rE, hdr, hchk⟩ := hok h; ⟨rE, hdr, hchk.sound⟩⟩⟩

/-- **Semantic Bridge 3 (`.mvar` Rejection):** `lk_tc_infer_type_core` (stepping through
`lean__tc_infer_type_core`) on `LK_EXPR_MVAR` (`tag = 2#32`) ALWAYS returns `0#64` (setting
`LK_ERR_OTHER = 13#32` on cache miss), directly matching `tc_check_mvar_rejected`! -/
theorem lk_tc_infer_type_core_mvar_rejected {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    {k : Nat} {e : BitVec 64} {io : BitVec 32} {id : LkName} {m : Mem 64} {X : XPost}
    (hm : inv k m)
    (hmiss : ∀ rt pool cache m', inv k m' →
      Γ "lk_expr_map_find" t4 t1 (rt, pool, cache, e, ()) m'
        (fun (hit, ()) m'' => (hit = 0#64 ∨ hit = 2#64) ∧ inv k m'') (fun _ _ _ _ => False))
    (htag : ∀ m', inv k m' →
      Γ "lk_obj_tag" t1 [i32] (e, ()) m' (fun (t, ()) m'' => t = 2#32 ∧ inv k m'')
        (fun _ _ _ _ => False)) :
    Func.wp (envWithImpl Γ lean__tc_infer_type_core) lk_tc_infer_type_core.body (tc, e, io, ()) m
      (fun (r, ()) m' => r = 0#64 ∧ inv k m') X ∧
    (∀ ty, ¬ TcCheckRule env lkenv lps Δ (.mvar id) ty) := by
  refine ⟨?_, fun _ => tc_check_mvar_rejected⟩
  refine lk_tc_infer_type_core_wp _ _ (envSub_refl _) _ m _ X ?_
  obtain ⟨st, R1, h1, rt, R2, h2, _, _, _, _, _, _, _⟩ := hs.inv_ptrs k m hm
  have hbody : Func.wp Γ lean__tc_infer_type_core.body (rt, tc, e, decide (io ≠ 0#32), ()) m
      (fun res m' => res.1 = false ∧ inv k m') (fun _ _ _ _ => False) := by
    refine lean__tc_infer_type_core_wp Γ Γ (envSub_refl Γ) _ m _ _ ?_
    dsimp only [leanTcInferTypeCoreSpec]
    refine cCall_intro (hs.hasLooseBvars_ok k e m _ hm fun (hlb, ()) m1 hm1 => ?_); dsimp only
    by_cases hlb0 : hlb ≠ 0#32
    · rw [ite_eq_left hlb0]; exact tcFail_inv hs hm1 fun _ m' hm' => ⟨rfl, hm'⟩
    rw [ite_eq_right hlb0]
    have hfail : ∀ m', inv k m' →
        mTcErrCode Γ tc 14#32 (fun _ m'' => false = false ∧ inv k m'') m' := fun m' hm' => by
      obtain ⟨e1, Re1, hme1⟩ := hs.inv_err k m' hm'
      refine ⟨e1, Re1, hme1, ?_⟩; dsimp only
      by_cases he : e1 ≠ 0#32
      · rw [ite_eq_left he]; exact ⟨rfl, hm'⟩
      · rw [ite_eq_right he]; exact tcFail_inv hs hm' fun _ m'' hm'' => ⟨rfl, hm''⟩
    obtain ⟨e0, Re0, hme0⟩ := hs.inv_err k m1 hm1
    refine ⟨e0, Re0, hme0, ?_⟩; dsimp only
    by_cases he0 : e0 ≠ 0#32
    · rw [ite_eq_left he0]; exact hfail m1 hm1
    rw [ite_eq_right he0]
    obtain ⟨rd, maxRd, fl, Rr, hmr, hokR⟩ := hs.inv_rec k m1 hm1
    refine ⟨rd, maxRd, fl, Rr, hmr, ?_⟩
    by_cases hult : rd.ult maxRd = false
    · rw [ite_eq_left hult]
      exact cCall_intro (hs.setErr_ok k 14#32 0#64 0#64 0#64 m1 _ hm1 hfail)
    rw [ite_eq_right hult]
    have hultT : rd.ult maxRd = true := by cases h : rd.ult maxRd <;> simp_all
    by_cases hfl : fl = 0#64
    · rw [ite_eq_left hfl]
      exact cCall_intro (hs.setErr_ok k 17#32 0#64 0#64 0#64 m1 _ hm1 hfail)
    rw [ite_eq_right hfl]; intro m2 hm2
    have hm2' : inv k m2 := hokR hultT hfl m2 hm2
    refine cCall_intro (hs.syncEnv_ok k m2 _ hm2' fun m3 hm3 => ?_)
    obtain ⟨st3, Rs3, hms3, _, _, _, pool3, Rp3, hmp3, _, _, _, _⟩ := hs.inv_ptrs k m3 hm3
    refine ⟨st3, Rs3, hms3, pool3, Rp3, hmp3, ?_⟩; dsimp only [leanTcInferCoreCache]
    have hexit : ∀ m', inv k m' → scopedRecDepthExit tc (fun m'' => false = false ∧ inv k m'') m' :=
      fun m' hm' => let ⟨rd', R', hm', hdec⟩ := hs.inv_rec_exit k m' hm'
        ⟨rd', R', hm', fun m'' hm'' => ⟨rfl, hdec m'' hm''⟩⟩
    refine cCall_mono (cCall_intro (hmiss rt pool3 _ m3 hm3))
      fun ⟨hit, ⟨⟩⟩ m4 ⟨hhit, hm4⟩ => ?_; dsimp only
    rcases hhit with rfl | rfl
    · rw [ite_eq_right (by decide : (0#64 : BitVec 64) ≠ 2#64),
        ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) ≠ 0#64))]
      refine cCall_mono (cCall_intro (htag m4 hm4)) fun ⟨t, ⟨⟩⟩ m5 ⟨ht, hm5⟩ => ?_
      dsimp only; rw [ht]
      rw [ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 9#32),
        ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 10#32),
        ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 11#32),
        ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 1#32),
        ite_eq_left (Or.inl rfl)]
      exact tcFail_inv hs hm5 fun _ m6 hm6 =>
        cCall_intro (hs.dec_ok k rt 1#64 m6 _ hm6 fun _ m7 hm7 => hexit m7 hm7)
    · rw [ite_eq_left rfl]; exact tcFail_inv hs hm4 fun _ m5 hm5 => hexit m5 hm5
  refine ⟨st, R1, h1, rt, R2, h2,
    cCall_mono (cCall_intro (envWithImpl_self hbody)) fun ⟨ok, v, err, ⟨⟩⟩ m1 ⟨hok, hm1⟩ => ?_⟩
  subst hok; dsimp only; rw [ite_eq_left rfl]
  exact tcEnsureErr_withImpl hs hm1 fun m' hm' => ⟨rfl, hm'⟩

/-- **Semantic Bridge 4 (`lk_tc_ensure_sort_core` → `VEnv.HasType ... (.sort u)`):** non-zero
return (stepping through `lean__tc_ensure_sort_core`) implies
`VEnv.HasType lps.length Δ.toVCtx x' (.sort u')` via `VEnv.IsDefEq`! -/
theorem lk_tc_ensure_sort_sound_hasType {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    {k : Nat} {e s : BitVec 64} {x' e' : VExpr} {w : VLevel} {m : Mem 64} {X : XPost}
    (hm : inv k m) (hd : denV e e') (hx : env.HasType lps.length Δ.toVCtx x' e')
    (heT : env.HasType lps.length Δ.toVCtx e' (.sort w)) :
    Func.wp (envWithImpl Γ lean__tc_ensure_sort_core) lk_tc_ensure_sort_core.body (tc, e, s, ()) m
      (fun (r, ()) m' => inv k m' ∧
        (r ≠ 0#64 → ∃ u', u'.WF lps.length ∧ denV r (.sort u') ∧
          env.HasType lps.length Δ.toVCtx x' (.sort u'))) X := by
  refine lk_tc_ensure_sort_core_wp _ _ (envSub_refl _) _ m _ X ?_
  dsimp only [lkTcEnsureSortCoreSpec]
  refine tcWrapExpE_lift hs lean__tc_ensure_sort_core X rfl hm (fun _ _ hm' h => ⟨hm', h⟩)
    fun rt => ?_
  refine lean__tc_ensure_sort_core_wp Γ Γ (envSub_refl Γ) _ m _ _ ?_
  dsimp only [leanTcEnsureSortCoreSpec]
  refine cCall_intro (hs.tag_ok k e m _ hm fun t m1 hm1 h3 _ => ?_); dsimp only
  by_cases ht : t = 3#32
  · rw [ite_eq_left ht]; obtain ⟨u', rfl, hwf⟩ := h3 ht e' hd
    exact cCall_intro (hs.inc_ok k e m1 _ hm1 fun m2 hm2 => ⟨hm2, fun _ => ⟨u', hwf, hd, hx⟩⟩)
  · rw [ite_eq_right ht]
    refine cCall_intro (hs.whnf_sound k rt e e' (.sort w) m1 _ hm1 hd heT
      fun ok nw err m2 hm2 hnw => ?_); dsimp only
    cases ok
    · simp only [↓reduceIte]; exact ⟨hm2, fun h => by cases h⟩
    · simp only [Bool.true_eq_false, ↓reduceIte]; obtain ⟨nw', hdnw, hdeq⟩ := hnw rfl
      refine cCall_intro (hs.tag_ok k nw m2 _ hm2 fun t2 m3 hm3 h3' _ => ?_); dsimp only
      by_cases ht2 : t2 = 3#32
      · rw [ite_eq_left ht2]; obtain ⟨u', rfl, hwf⟩ := h3' ht2 nw' hdnw
        exact ⟨hm3, fun _ => ⟨u', hwf, hdnw, VEnv.HasType.defeq hdeq hx⟩⟩
      · rw [ite_eq_right ht2]
        exact tcFail_inv hs hm3 fun _ m4 hm4 =>
          cCall_intro (hs.dec_ok k rt nw m4 _ hm4 fun _ m5 hm5 => ⟨hm5, fun h => by cases h⟩)

/-- **Semantic Bridge 5 (`lk_tc_ensure_type` → `VEnv.HasType ... (.sort u)`):** non-zero return
(stepping through `lean__tc_ensure_type`) implies `∃ e' u', TrExprS ... ∧ HasType ...`! -/
theorem lk_tc_ensure_type_sound_hasType {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    {k : Nat} {e : BitVec 64} {eE : LkExpr} {m : Mem 64} {X : XPost}
    (hm : inv k m) (hd : denE e eE) :
    Func.wp (envWithImpl Γ lean__tc_ensure_type) lk_tc_ensure_type.body (tc, e, ()) m
      (fun (r, ()) m' => inv k m' ∧
        (r ≠ 0#64 → ∃ e' u', TrExprS env lkenv lps Δ eE e' ∧
          env.HasType lps.length Δ.toVCtx e' (.sort u'))) X := by
  refine lk_tc_ensure_type_wp _ _ (envSub_refl _) _ m _ X ?_
  dsimp only [lkTcEnsureTypeSpec]
  refine tcWrapExpE_lift hs lean__tc_ensure_type X rfl hm (fun _ _ hm' h => ⟨hm', h⟩) fun rt => ?_
  refine lean__tc_ensure_type_wp Γ Γ (envSub_refl Γ) _ m _ _ ?_
  dsimp only [leanTcEnsureTypeSpec]
  refine cCall_intro (hs.infer_sound k e eE m _ hm hd fun raw m1 hm1 hty => ?_)
  refine tcAdoptRes_inv hs hm1 (fun _ m' hm' => ⟨hm', fun h => by cases h⟩) (fun hraw => ?_)
  obtain ⟨_, _, _, e', r', _, htrE, _, hT, _, _, hdR⟩ := hty hraw
  refine cCall_intro (hs.ensureSortCore_sound k rt raw r' e m1 _ hm1 hdR
    fun ok s err m2 hm2 hs2 => ?_)
  exact cCall_intro (hs.dec_ok k rt raw m2 _ hm2 fun _ m3 hm3 =>
    ⟨hm3, fun hok =>
      let ⟨u', _, _, _, hdeq⟩ := hs2 hok; ⟨e', u', htrE, VEnv.HasType.defeq hdeq hT⟩⟩)

/-- **Semantic Bridge 6 (`lk_tc_is_prop` → `VEnv.HasType ... (.sort .zero)`):** `LK_TC_TRUE`
(`1#32`) return (stepping through `lean__tc_is_prop`) implies `HasType ... (.sort .zero)` via
`VLevel.IsZero` and `VEnv.HasType.sort_equiv`! -/
theorem lk_tc_is_prop_sound_prop {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    {k : Nat} {e : BitVec 64} {eE : LkExpr} {m : Mem 64} {X : XPost}
    (hm : inv k m) (hd : denE e eE) :
    Func.wp (envWithImpl Γ lean__tc_is_prop) lk_tc_is_prop.body (tc, e, ()) m
      (fun (res, ()) m' => inv k m' ∧
        (res = 1#32 → ∃ e', TrExprS env lkenv lps Δ eE e' ∧
          env.HasType lps.length Δ.toVCtx e' (.sort .zero))) X := by
  refine lk_tc_is_prop_wp _ _ (envSub_refl _) _ m _ X
    (tcWrapExpB_lift hs lean__tc_is_prop X rfl hm fun rt => ?_)
  refine lean__tc_is_prop_wp Γ Γ (envSub_refl Γ) _ m _ _ ?_
  dsimp only [leanTcIsPropSpec]
  refine cCall_intro (hs.infer_sound k e eE m _ hm hd fun raw m1 hm1 hty => ?_)
  refine tcAdoptRes_inv hs hm1 (fun _ m' hm' => ⟨hm', fun h _ => by cases h⟩) (fun hraw => ?_)
  obtain ⟨_, _, _, e', r', _, htrE, _, hT, _, _, hdR⟩ := hty hraw
  refine cCall_intro (hs.ensureSort_sound k rt raw r' raw m1 _ hm1 hdR
    fun okS s errS m2 hm2 hs2 => ?_); dsimp only
  cases okS
  · simp only [↓reduceIte]
    exact cCall_intro (hs.dec_ok k rt raw m2 _ hm2 fun _ m3 hm3 => ⟨hm3, fun h _ => by cases h⟩)
  · simp only [Bool.true_eq_false, ↓reduceIte]; obtain ⟨u', _, hwfU, hdS, hdeq⟩ := hs2 rfl
    refine cCall_intro (hs.ctorGet_sort k s u' m2 _ hm2 hdS fun u m3 hm3 hdU => ?_)
    refine cCall_intro (hs.normZero_ok k rt u u' m3 _ hm3 hdU fun z m4 hm4 hz => ?_); dsimp only
    by_cases hz2 : z = 2#32
    · rw [ite_eq_left hz2]
      exact tcFail_inv hs hm4 fun _ m5 hm5 =>
        cCall_intro (hs.dec_ok k rt s m5 _ hm5 fun _ m6 hm6 =>
          cCall_intro (hs.dec_ok k rt raw m6 _ hm6 fun _ m7 hm7 => ⟨hm7, fun h _ => by cases h⟩))
    · rw [ite_eq_right hz2]
      exact cCall_intro (hs.dec_ok k rt s m4 _ hm4 fun _ m5 hm5 =>
        cCall_intro (hs.dec_ok k rt raw m5 _ hm5 fun _ m6 hm6 => ⟨hm6, fun _ hdec =>
          ⟨e', htrE, VEnv.HasType.sort_equiv (VEnv.HasType.defeq hdeq hT)
            hwfU trivial (hz hz2 (of_decide_eq_true hdec))⟩⟩))

/-- **Semantic Bridge 7 (`lk_tc_is_def_eq_proof_irrel` → `SpecVEnv.IsDefEq`):** `LK_LBOOL_TRUE`
(`1#32`) return (stepping through `lean__tc_is_def_eq_proof_irrel`) directly invokes
`tc_defeq_proof_irrel_sound`! -/
theorem lk_tc_is_def_eq_proof_irrel_sound_isDefEq {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    {k : Nat} {t s : BitVec 64} {tE sE : LkExpr} {m : Mem 64} {X : XPost}
    (hm : inv k m) (hdt : denE t tE) (hds : denE s sE) :
    Func.wp (envWithImpl Γ lean__tc_is_def_eq_proof_irrel) lk_tc_is_def_eq_proof_irrel.body
      (tc, t, s, ()) m
      (fun (res, ()) m' => inv k m' ∧
        (res = 1#32 → ∃ t' s' p1, TrExprS env lkenv lps Δ tE t' ∧
          TrExprS env lkenv lps Δ sE s' ∧ env.IsDefEq lps.length Δ.toVCtx t' s' p1)) X := by
  refine lk_tc_is_def_eq_proof_irrel_wp _ _ (envSub_refl _) _ m _ X
    (tcWrapExpU_lift hs lean__tc_is_def_eq_proof_irrel X rfl hm fun rt => ?_)
  refine lean__tc_is_def_eq_proof_irrel_wp Γ Γ (envSub_refl Γ) _ m _ _ ?_
  dsimp only [leanTcIsDefEqProofIrrelSpec]
  refine cCall_intro (hs.infer_sound k t tE m _ hm hdt fun rawT m1 hm1 htt => ?_)
  refine tcAdoptRes_inv hs hm1 (fun _ m' hm' => ⟨hm', fun h _ => by cases h⟩) (fun hrawT => ?_)
  obtain ⟨_, _, _, t', p1, _, htrT, _, htT, _, _, hdP1⟩ := htt hrawT
  refine cCall_intro (hs.isProp_sound k rawT p1 m1 _ hm1 hdP1 fun p m2 hm2 hp => ?_); dsimp only
  by_cases hp2 : p = 2#32
  · rw [ite_eq_left hp2]
    obtain ⟨e1, Re1, hme1⟩ := hs.inv_err k m2 hm2
    refine ⟨e1, Re1, hme1, ?_⟩; dsimp only
    by_cases he1 : e1 ≠ 0#32
    · rw [ite_eq_left he1]
      exact cCall_intro (hs.dec_ok k rt rawT m2 _ hm2 fun _ m3 hm3 => ⟨hm3, fun h _ => by cases h⟩)
    · rw [ite_eq_right he1]
      exact tcFail_inv hs hm2 fun _ m3 hm3 =>
        cCall_intro (hs.dec_ok k rt rawT m3 _ hm3 fun _ m4 hm4 => ⟨hm4, fun h _ => by cases h⟩)
  · rw [ite_eq_right hp2]; by_cases hp1 : p ≠ 1#32
    · rw [ite_eq_left hp1]
      exact cCall_intro (hs.dec_ok k rt rawT m2 _ hm2 fun _ m3 hm3 =>
        ⟨hm3, fun _ hc => by cases hc⟩)
    · rw [ite_eq_right hp1]; have hp1E : p = 1#32 := Decidable.of_not_not hp1
      obtain ⟨u1, hwf1, hz1, hp1T⟩ := hp hp1E
      refine cCall_intro (hs.infer_sound k s sE m2 _ hm2 hds fun rawS m3 hm3 hst => ?_)
      refine tcAdoptRes_inv hs hm3
        (fun _ m' hm' => cCall_intro (hs.dec_ok k rt rawT m' _ hm' fun _ m4 hm4 =>
          ⟨hm4, fun h _ => by cases h⟩)) (fun hrawS => ?_)
      obtain ⟨_, _, _, s', p2, _, htrS, _, hsT, _, _, hdP2⟩ := hst hrawS
      refine cCall_intro (hs.defEq_sound k rt rawT rawS p1 p2 (.sort u1) m3 _ hm3 hdP1 hdP2 hp1T
        fun ok eq err m4 hm4 heq => ?_); dsimp only
      cases ok
      · simp only [↓reduceIte]
        exact cCall_intro (hs.dec_ok k rt rawS m4 _ hm4 fun _ m5 hm5 =>
          cCall_intro (hs.dec_ok k rt rawT m5 _ hm5 fun _ m6 hm6 => ⟨hm6, fun h _ => by cases h⟩))
      · simp only [Bool.true_eq_false, ↓reduceIte]
        exact cCall_intro (hs.dec_ok k rt rawS m4 _ hm4 fun _ m5 hm5 =>
          cCall_intro (hs.dec_ok k rt rawT m5 _ hm5 fun _ m6 hm6 => ⟨hm6, fun _ h1' => by
            cases eq
            · cases h1'
            · exact ⟨t', s', p1, htrT, htrS,
                tc_defeq_proof_irrel_sound hp1T hwf1 hz1 htT hsT (heq rfl rfl)⟩⟩))

/-- **Semantic Bridge 8 (`lk_tc_is_def_eq_unit_like` → `SpecVEnv.IsDefEq`):** `LK_TC_TRUE`
(`1#32`) return (stepping through `lean__tc_is_def_eq_unit_like`) directly invokes
`tc_defeq_unit_like_sound` using the inferred type's own sort witness `ty0 : .sort u`! -/
theorem lk_tc_is_def_eq_unit_like_sound_isDefEq {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    (hcl : env.Closed) {k : Nat} {t s : BitVec 64} {tE sE : LkExpr} {m : Mem 64} {X : XPost}
    (hm : inv k m) (hdt : denE t tE) (hds : denE s sE) :
    Func.wp (envWithImpl Γ lean__tc_is_def_eq_unit_like) lk_tc_is_def_eq_unit_like.body
      (tc, t, s, ()) m
      (fun (res, ()) m' => inv k m' ∧
        (res = 1#32 → ∃ t' s' T1, TrExprS env lkenv lps Δ tE t' ∧
          TrExprS env lkenv lps Δ sE s' ∧ env.IsDefEq lps.length Δ.toVCtx t' s' T1)) X := by
  refine lk_tc_is_def_eq_unit_like_wp _ _ (envSub_refl _) _ m _ X
    (tcWrapExpB_lift hs lean__tc_is_def_eq_unit_like X rfl hm fun rt => ?_)
  refine lean__tc_is_def_eq_unit_like_wp Γ Γ (envSub_refl Γ) _ m _ _ ?_
  dsimp only [leanTcIsDefEqUnitLikeSpec]
  refine cCall_intro (hs.infer_sound k t tE m _ hm hdt fun rawTt0 m1 hm1 htt0 => ?_)
  refine tcAdoptRes_inv hs hm1 (fun _ m' hm' => ⟨hm', fun h _ => by cases h⟩) (fun h0 => ?_)
  obtain ⟨_, _, _, t', ty0, u, htrT, _, htT, hty0Sort, _, hdTy0⟩ := htt0 h0
  refine cCall_intro (hs.lkWhnf_sound k rawTt0 ty0 (.sort u) m1 _ hm1 hdTy0 hty0Sort
    fun rawTty m2 hm2 htTy => ?_)
  refine tcAdoptRes_inv hs hm2
    (fun _ m' hm' => cCall_intro (hs.dec_ok k rt rawTt0 m' _ hm' fun _ m3 hm3 =>
      ⟨hm3, fun h _ => by cases h⟩)) (fun hty0 => ?_)
  obtain ⟨T1, hdT1, hdeqT⟩ := htTy hty0
  have htT1 : env.HasType lps.length Δ.toVCtx t' T1 := VEnv.HasType.defeq hdeqT htT
  refine cCall_intro (hs.isUnitLike_sound k rt rawTty T1 m2 _ hm2 hdT1
    fun okU ul errU m3 hm3 hul => ?_); dsimp only
  cases okU
  · simp only [↓reduceIte]
    exact cCall_intro (hs.dec_ok k rt rawTty m3 _ hm3 fun _ m4 hm4 =>
      cCall_intro (hs.dec_ok k rt rawTt0 m4 _ hm4 fun _ m5 hm5 => ⟨hm5, fun h _ => by cases h⟩))
  · simp only [Bool.true_eq_false, ↓reduceIte]; cases ul
    · simp only [↓reduceIte]
      exact cCall_intro (hs.dec_ok k rt rawTty m3 _ hm3 fun _ m4 hm4 =>
        cCall_intro (hs.dec_ok k rt rawTt0 m4 _ hm4 fun _ m5 hm5 => ⟨hm5, fun _ hc => by cases hc⟩))
    · simp only [Bool.true_eq_false, ↓reduceIte]
      refine cCall_intro (hs.infer_sound k s sE m3 _ hm3 hds fun rawSty m4 hm4 hsTy => ?_)
      refine tcAdoptRes_inv hs hm4
        (fun _ m' hm' => cCall_intro (hs.dec_ok k rt rawTty m' _ hm' fun _ m5 hm5 =>
          cCall_intro (hs.dec_ok k rt rawTt0 m5 _ hm5 fun _ m6 hm6 =>
            ⟨hm6, fun h _ => by cases h⟩))) (fun hst0 => ?_)
      obtain ⟨_, _, _, s', T2, _, htrS, _, hsT, _, _, hdT2⟩ := hsTy hst0
      refine cCall_intro (hs.defEqCore_sound k rt rawTty rawSty T1 T2 (.sort u) m4 _ hm4
        hdT1 hdT2 hdeqT.refl_r fun ok r err m5 hm5 hr => ?_)
      exact cCall_intro (hs.dec_ok k rt rawSty m5 _ hm5 fun _ m6 hm6 =>
        cCall_intro (hs.dec_ok k rt rawTty m6 _ hm6 fun _ m7 hm7 =>
          cCall_intro (hs.dec_ok k rt rawTt0 m7 _ hm7 fun _ m8 hm8 => ⟨hm8, fun hok hrT =>
            ⟨t', s', T1, htrT, htrS,
              tc_defeq_unit_like_sound hcl (hul rfl rfl) htT1 hsT (hr hok hrT)⟩⟩)))

/-- **Semantic Bridge 9 (`lk_tc_is_def_eq` → `SpecVEnv.IsDefEq`):** `LK_TC_TRUE` (`1#32`) return
(stepping through `lean__tc_is_def_eq`) implies `SpecVEnv.IsDefEq lps.length Δ.toVCtx t' s' A`! -/
theorem lk_tc_is_def_eq_sound_isDefEq {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    {k : Nat} {t s : BitVec 64} {t' s' A : VExpr} {m : Mem 64} {X : XPost}
    (hm : inv k m) (hdt : denV t t') (hds : denV s s')
    (htT : env.HasType lps.length Δ.toVCtx t' A) :
    Func.wp (envWithImpl Γ lean__tc_is_def_eq) lk_tc_is_def_eq.body (tc, t, s, ()) m
      (fun (res, ()) m' => inv k m' ∧
        (res = 1#32 → env.IsDefEq lps.length Δ.toVCtx t' s' A)) X := by
  refine lk_tc_is_def_eq_wp _ _ (envSub_refl _) _ m _ X
    (tcWrapExpB_lift hs lean__tc_is_def_eq X rfl hm fun rt => ?_)
  refine lean__tc_is_def_eq_wp Γ Γ (envSub_refl Γ) _ m _ _ ?_
  dsimp only [leanTcIsDefEqSpec]
  refine cCall_intro (hs.defEqCore_sound k rt t s t' s' A m _ hm hdt hds htT
    fun ok r err m1 hm1 hr => ?_); dsimp only
  cases ok
  · simp only [↓reduceIte]; exact ⟨hm1, fun h _ => by cases h⟩
  · simp only [Bool.true_eq_false, ↓reduceIte]; cases r
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hm1, fun _ h => by cases h⟩
    · simp only [↓reduceIte]
      obtain ⟨st, R1, h1', _, _, _, pool, R3, h3', _, _, _, _⟩ := hs.inv_ptrs k m1 hm1
      refine ⟨st, R1, h1', pool, R3, h3',
        cCall_intro (hs.psetInsert_ok k rt pool (st + 160#64) t s m1 _ hm1
          fun (ins, ()) m2 hm2 => ?_)⟩; dsimp only
      by_cases hi2 : ins = 2#32
      · rw [ite_eq_left hi2]; exact tcFail_inv hs hm2 fun _ m3 hm3 => ⟨hm3, fun h _ => by cases h⟩
      · rw [ite_eq_right hi2]; exact ⟨hm2, fun _ _ => hr rfl rfl⟩

private theorem lean_whnf_loop_sound_aux {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    {rt st pool e : BitVec 64} {e' A : VExpr} {Q : Post tExpE} (kOut : Nat) (k : Nat)
    (hk : k ≤ kOut) (t : BitVec 64) (t' : VExpr) (m : Mem 64)
    (hm : inv k m) (hdt : denV t t') (hdeq : env.IsDefEq lps.length Δ.toVCtx e' t' A)
    (hQ : ∀ ok r err m', inv kOut m' →
      (ok = true → ∃ r', denV r r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m') :
    leanTcWhnfLoop Γ rt tc st pool e Q (k + 1) t m := by
  have htT : env.HasType lps.length Δ.toVCtx t' A := hdeq.refl_r
  dsimp only [leanTcWhnfLoop]
  refine cCall_intro (hs.whnfCore_sound k rt t t' A false false m _ hm hdt htT
    fun ok1 t1 err1 m1 hm1 ht1 => ?_); dsimp only
  cases ok1
  · simp only [↓reduceIte]
    exact cCall_intro (hs.dec_ok k rt t m1 _ hm1 fun _ m2 hm2 =>
      hQ false 0#64 err1 m2 (hs.inv_mono hk hm2) fun h => by cases h)
  · simp only [Bool.true_eq_false, ↓reduceIte]; obtain ⟨t1', hdt1, hdeq1⟩ := ht1 rfl
    have hdeqE1 : env.IsDefEq lps.length Δ.toVCtx e' t1' A := .trans hdeq hdeq1
    refine cCall_intro (hs.reduceNat_sound k rt t1 t1' A m1 _ hm1 hdt1 hdeqE1.refl_r
      fun okN hasV v errN m2 hm2 hv => ?_); dsimp only
    cases okN
    · simp only [↓reduceIte]
      exact cCall_intro (hs.dec_ok k rt t1 m2 _ hm2 fun _ m3 hm3 =>
        cCall_intro (hs.dec_ok k rt t m3 _ hm3 fun _ m4 hm4 =>
          hQ false 0#64 errN m4 (hs.inv_mono hk hm4) fun h => by cases h))
    · simp only [Bool.true_eq_false, ↓reduceIte]; cases hasV
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine cCall_intro (hs.unfoldDef_sound k t1 t1' A m2 _ hm2 hdt1 hdeqE1.refl_r
          fun rawU m3 hm3 hnxt => ?_)
        refine tcAdoptOptRes_inv hs hm3
          (fun ec m' hm' => cCall_intro (hs.dec_ok k rt t1 m' _ hm' fun _ m4 hm4 =>
            cCall_intro (hs.dec_ok k rt t m4 _ hm4 fun _ m5 hm5 =>
              hQ false 0#64 ec m5 (hs.inv_mono hk hm5) fun h => by cases h))) ?_ (fun hn0 => ?_)
        · refine cCall_intro (hs.mapInsert_ok k rt pool (st + 112#64) e t1 m3 _ hm3
            fun (ins, ()) m4 hm4 => ?_); dsimp only
          by_cases hi2 : ins = 2#32
          · rw [ite_eq_left hi2]
            exact tcFail_inv hs hm4 fun ec m5 hm5 =>
              cCall_intro (hs.dec_ok k rt t1 m5 _ hm5 fun _ m6 hm6 =>
                cCall_intro (hs.dec_ok k rt t m6 _ hm6 fun _ m7 hm7 =>
                  hQ false 0#64 ec m7 (hs.inv_mono hk hm7) fun h => by cases h))
          · rw [ite_eq_right hi2]
            exact cCall_intro (hs.dec_ok k rt t m4 _ hm4 fun _ m5 hm5 =>
              hQ true t1 0#32 m5 (hs.inv_mono hk hm5) fun _ => ⟨t1', hdt1, hdeqE1⟩)
        · obtain ⟨nxt', hdnxt, hdeqn⟩ := hnxt hn0
          obtain ⟨fl, Rfl, hmfl, hfle, hupd⟩ := hs.inv_fuel k m3 hm3
          refine ⟨fl, Rfl, hmfl, ?_⟩
          by_cases hfl0 : fl = 0#64
          · rw [ite_eq_left hfl0]
            exact tcFail_inv hs hm3 fun ec m4 hm4 =>
              cCall_intro (hs.dec_ok k rt rawU m4 _ hm4 fun _ m5 hm5 =>
                cCall_intro (hs.dec_ok k rt t1 m5 _ hm5 fun _ m6 hm6 =>
                  cCall_intro (hs.dec_ok k rt t m6 _ hm6 fun _ m7 hm7 =>
                    hQ false 0#64 ec m7 (hs.inv_mono hk hm7) fun h => by cases h)))
          · rw [ite_eq_right hfl0]; intro m4 hm4
            have hkpos : 0 < k := by
              have : fl.toNat ≠ 0 := fun hz => hfl0 (BitVec.eq_of_toNat_eq hz); omega
            cases k with
            | zero => omega
            | succ k' =>
              have hm4k : inv k' m4 := hs.inv_mono (by omega) (hupd hfl0 m4 hm4)
              exact cCall_intro (hs.dec_ok k' rt t m4 _ hm4k fun _ m5 hm5 =>
                cCall_intro (hs.dec_ok k' rt 1#64 m5 _ hm5 fun _ m6 hm6 =>
                  cCall_intro (hs.dec_ok k' rt t1 m6 _ hm6 fun _ m7 hm7 =>
                    lean_whnf_loop_sound_aux hs kOut k' (Nat.le_of_succ_le hk)
                      rawU nxt' m7 hm7 hdnxt (.trans hdeqE1 hdeqn) hQ)))
      · simp only [↓reduceIte]; obtain ⟨v', hdv, hdeqv⟩ := hv rfl rfl
        refine cCall_intro (hs.mapInsert_ok k rt pool (st + 112#64) e v m2 _ hm2
          fun (ins, ()) m3 hm3 => ?_); dsimp only
        by_cases hi2 : ins = 2#32
        · rw [ite_eq_left hi2]
          exact tcFail_inv hs hm3 fun ec m4 hm4 =>
            cCall_intro (hs.dec_ok k rt v m4 _ hm4 fun _ m5 hm5 =>
              cCall_intro (hs.dec_ok k rt t1 m5 _ hm5 fun _ m6 hm6 =>
                cCall_intro (hs.dec_ok k rt t m6 _ hm6 fun _ m7 hm7 =>
                  hQ false 0#64 ec m7 (hs.inv_mono hk hm7) fun h => by cases h)))
        · rw [ite_eq_right hi2]
          exact cCall_intro (hs.dec_ok k rt t1 m3 _ hm3 fun _ m4 hm4 =>
            cCall_intro (hs.dec_ok k rt t m4 _ hm4 fun _ m5 hm5 =>
              hQ true v 0#32 m5 (hs.inv_mono hk hm5) fun _ => ⟨v', hdv, .trans hdeqE1 hdeqv⟩))
termination_by k

/-- **Semantic Bridge 10 (`lk_tc_whnf` → `SpecVEnv.IsDefEq`):** covers easy tags (refl),
`mdata` stripping (via `tc_whnf_mdata_sound`), `whnf_cache` hits, Mode-V `AccelHook` at `whnf`
entry (paired with `tc_whnf_accel_preserves_trExpr`), and the fuel-indexed `whnf_core` →
`reduce_nat` → `unfold_definition` loop (non-vacuous for arbitrary `k` and `tc->fuel > 0`!)! -/
theorem lk_tc_whnf_sound_isDefEq {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    {k : Nat} {e : BitVec 64} {eE : LkExpr} {e' A : VExpr} {m : Mem 64} {X : XPost}
    (hm : inv k m) (hdE : denE e eE) (hdV : denV e e')
    (htrE : TrExprS env lkenv lps Δ eE e') (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hdenLink : ∀ chP ch, denE chP ch → TrExprS env lkenv lps Δ ch e' → denV chP e') :
    Func.wp (envWithImpl Γ lean__tc_whnf) lk_tc_whnf.body (tc, e, ()) m
      (fun (r, ()) m' => inv k m' ∧
        (r ≠ 0#64 → ∃ r', denV r r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A)) X := by
  refine lk_tc_whnf_wp _ _ (envSub_refl _) _ m _ X ?_
  dsimp only [lkTcWhnfSpec]
  refine tcWrapExpE_lift hs lean__tc_whnf X rfl hm (fun _ _ hm' h => ⟨hm', h⟩) fun rt => ?_
  refine lean__tc_whnf_wp Γ Γ (envSub_refl Γ) _ m _ _ ?_
  dsimp only [leanTcWhnfSpec]
  obtain ⟨err0, R0, hme0⟩ := hs.inv_err k m hm
  refine ⟨err0, R0, hme0, ?_⟩; dsimp only
  by_cases herr0 : err0 ≠ 0#32
  · rw [ite_eq_left herr0]; exact ⟨hm, fun h => by cases h⟩
  · rw [ite_eq_right herr0]
    refine cCall_intro (hs.tag_ok k e m _ hm fun tag m1 hm1 _ hmdTag => ?_); dsimp only
    have hafter : ∀ m2, inv k m2 → leanTcWhnfAfterFvar Γ rt tc e
        (fun res m' => inv k m' ∧ (res.1 = true → ∃ r', denV res.2.1 r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A)) m2 := by
      intro m2 hm2; dsimp only [leanTcWhnfAfterFvar]
      refine cCall_intro (hs.syncEnv_ok k m2 _ hm2 fun m3 hm3 => ?_)
      obtain ⟨st, R1, h1, _, _, _, pool, R3, h3, _, _, _, _⟩ := hs.inv_ptrs k m3 hm3
      refine ⟨st, R1, h1, pool, R3, h3,
        cCall_intro (hs.mapFind_whnf_sound k rt pool (st + 112#64) e e' A m3 _ hm3 hdV heT
          fun hit m4 hm4 hhit => ?_)⟩; dsimp only
      by_cases h2' : hit = 2#64
      · rw [ite_eq_left h2']; exact tcFail_inv hs hm4 fun _ m5 hm5 => ⟨hm5, fun h => by cases h⟩
      · rw [ite_eq_right h2']; by_cases hh0 : hit ≠ 0#64
        · rw [ite_eq_left hh0]; obtain ⟨r', hdr', hdeq'⟩ := hhit h2' hh0
          exact cCall_intro (hs.inc_ok k hit m4 _ hm4 fun m5 hm5 =>
            ⟨hm5, fun _ => ⟨r', hdr', hdeq'⟩⟩)
        · rw [ite_eq_right hh0]
          have hrunLoop : ∀ m5, inv k m5 →
              scopedRecDepthEnter Γ tc
                (mTcErrCode Γ tc 14#32 (fun _ m' => inv k m' ∧ (false = true →
                  ∃ r', denV 0#64 r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A)))
                (cInc Γ e (fun m6 => ∃ n, leanTcWhnfLoop Γ rt tc st pool e
                  (fun res m' => scopedRecDepthExit tc (fun m'' => inv k m'' ∧
                    (res.1 = true → ∃ r', denV res.2.1 r' ∧
                      env.IsDefEq lps.length Δ.toVCtx e' r' A)) m') n e m6)) m5 := fun m5 hm5 => by
            have hfail : ∀ m', inv k m' →
                mTcErrCode Γ tc 14#32 (fun _ m'' => inv k m'' ∧ (false = true →
                  ∃ r', denV 0#64 r' ∧
                    env.IsDefEq lps.length Δ.toVCtx e' r' A)) m' := fun m' hm' => by
              obtain ⟨e1, Re1, hme1⟩ := hs.inv_err k m' hm'
              refine ⟨e1, Re1, hme1, ?_⟩; dsimp only
              by_cases he : e1 ≠ 0#32
              · rw [ite_eq_left he]; exact ⟨hm', fun h => by cases h⟩
              · rw [ite_eq_right he]
                exact tcFail_inv hs hm' fun _ m'' hm'' => ⟨hm'', fun h => by cases h⟩
            dsimp only [scopedRecDepthEnter]
            obtain ⟨e0, Re0, hme0⟩ := hs.inv_err k m5 hm5
            refine ⟨e0, Re0, hme0, ?_⟩; dsimp only
            by_cases he0 : e0 ≠ 0#32
            · rw [ite_eq_left he0]; exact hfail m5 hm5
            rw [ite_eq_right he0]
            obtain ⟨rd, maxRd, fl, Rr, hmr, hokR⟩ := hs.inv_rec k m5 hm5
            refine ⟨rd, maxRd, fl, Rr, hmr, ?_⟩
            by_cases hult : rd.ult maxRd = false
            · rw [ite_eq_left hult]
              exact cCall_intro (hs.setErr_ok k 14#32 0#64 0#64 0#64 m5 _ hm5 hfail)
            rw [ite_eq_right hult]
            have hultT : rd.ult maxRd = true := by cases h : rd.ult maxRd <;> simp_all
            by_cases hfl : fl = 0#64
            · rw [ite_eq_left hfl]
              exact cCall_intro (hs.setErr_ok k 17#32 0#64 0#64 0#64 m5 _ hm5 hfail)
            rw [ite_eq_right hfl]; intro m5' hm5'
            have hm5k : inv k m5' := hokR hultT hfl m5' hm5'
            refine cCall_intro (hs.inc_ok k e m5' _ hm5k fun m6 hm6 =>
              ⟨k + 1, lean_whnf_loop_sound_aux hs k k (Nat.le_refl k) e e' m6 hm6 hdV heT
                (Q := fun res m' => scopedRecDepthExit tc (fun m'' => inv k m'' ∧
                  (res.1 = true → ∃ r', denV res.2.1 r' ∧
                    env.IsDefEq lps.length Δ.toVCtx e' r' A)) m') ?_⟩)
            intro ok r err m' hm' hr
            obtain ⟨rd', R', hm'r, hdec⟩ := hs.inv_rec_exit k m' hm'
            exact ⟨rd', R', hm'r, fun m'' hm'' => ⟨hdec m'' hm'', hr⟩⟩
          obtain ⟨hooks, Rhk, hmhk⟩ := hs.inv_hooks k m4 hm4
          refine ⟨hooks, Rhk, hmhk, ?_⟩; dsimp only
          by_cases hhk : hooks ≠ 0#64
          · rw [ite_eq_left hhk]
            refine cCall_intro (hs.accel_sound k e e' A m4 _ hm4 hdV heT fun rawA m5 hm5 har => ?_)
            refine tcAdoptOptRes_inv hs hm5 (fun _ m' hm' => ⟨hm', fun h => by cases h⟩)
              (hrunLoop m5 hm5) (fun har0 => ?_)
            obtain ⟨r', hdr', hdeq'⟩ := har har0
            refine cCall_intro (hs.mapInsert_ok k rt pool (st + 112#64) e rawA m5 _ hm5
              fun (ins, ()) m6 hm6 => ?_); dsimp only
            by_cases hi2 : ins = 2#32
            · rw [ite_eq_left hi2]
              exact tcFail_inv hs hm6 fun _ m7 hm7 =>
                cCall_intro (hs.dec_ok k rt rawA m7 _ hm7 fun _ m8 hm8 =>
                  ⟨hm8, fun h => by cases h⟩)
            · rw [ite_eq_right hi2]; exact ⟨hm6, fun _ => ⟨r', hdr', hdeq'⟩⟩
          · rw [ite_eq_right hhk]; exact hrunLoop m4 hm4
    by_cases heasy : tag = 0#32 ∨ tag = 3#32 ∨ tag = 2#32 ∨ tag = 7#32 ∨ tag = 9#32
    · rw [ite_eq_left heasy]
      exact cCall_intro (hs.inc_ok k e m1 _ hm1 fun m2 hm2 => ⟨hm2, fun _ => ⟨e', hdV, heT⟩⟩)
    · rw [ite_eq_right heasy]; by_cases hmd : tag = 10#32
      · rw [ite_eq_left hmd]; obtain ⟨md, ch, rfl⟩ := hmdTag hmd eE hdE
        have htrCh : TrExprS env lkenv lps Δ ch e' := tc_whnf_mdata_sound htrE
        refine cCall_intro (hs.ctorGet_mdata k e md ch m1 _ hm1 hdE fun chP m2 hm2 hdCh => ?_)
        exact cCall_intro (hs.whnf_sound k rt chP e' A m2 _ hm2 (hdenLink chP ch hdCh htrCh) heT
          fun ok r err m3 hm3 hr => ⟨hm3, hr⟩)
      · rw [ite_eq_right hmd]; by_cases hfv : tag = 1#32
        · rw [ite_eq_left hfv]
          refine cCall_intro (hs.isLetFvar_ok k (tc + 8#64) e m1 _ hm1 fun (il, ()) m2 hm2 => ?_)
          dsimp only; by_cases hil : il = 0#32
          · rw [ite_eq_left hil]
            exact cCall_intro (hs.inc_ok k e m2 _ hm2 fun m3 hm3 => ⟨hm3, fun _ => ⟨e', hdV, heT⟩⟩)
          · rw [ite_eq_right hil]; exact hafter m2 hm2
        · rw [ite_eq_right hfv]; exact hafter m1 hm1

/-- **Semantic Bridge 11 (`lk_tc_reduce_recursor` → `SpecVEnv.IsDefEq`):** covers both
`Quot.lift`/`Quot.ind` (backed by `tc_quot_lift_sound`/`tc_quot_ind_sound`) and inductive
$\iota$/K reduction (backed by `tc_induct_iota_sound`/`tc_induct_k_sound`)! -/
theorem lk_tc_reduce_recursor_sound_isDefEq {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    {k : Nat} {e : BitVec 64} {e' A : VExpr} {cr cp : BitVec 32} {m : Mem 64} {X : XPost}
    (hm : inv k m) (hdV : denV e e') :
    Func.wp (envWithImpl Γ lean__tc_reduce_recursor) lk_tc_reduce_recursor.body
      (tc, e, cr, cp, ()) m
      (fun (r, ()) m' => inv k m' ∧
        (r ≠ 0#64 → ∃ r', denV r r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A)) X := by
  refine lk_tc_reduce_recursor_wp _ _ (envSub_refl _) _ m _ X ?_
  dsimp only [lkTcReduceRecursorSpec]
  refine tcWrapExpOE_lift hs lean__tc_reduce_recursor X rfl hm (fun _ _ hm' h => ⟨hm', h⟩)
    fun rt => ?_
  refine lean__tc_reduce_recursor_wp Γ Γ (envSub_refl Γ) _ m _ _ ?_
  dsimp only [leanTcReduceRecursorSpec]
  obtain ⟨st, R1, h1, _, _, _, _, _, _, envP, R4, h4, _⟩ := hs.inv_ptrs k m hm
  have hind : ∀ m', inv k m' →
      cCall Γ "lean__tc_inductive_reduce_rec" t3bb tExpOE
        (rt, tc, e, decide (cr ≠ 0#32), decide (cp ≠ 0#32), ())
        (fun res m'' => inv k m'' ∧
          (res.1 = true → res.2.1 = true → ∃ r', denV res.2.2.1 r' ∧
            env.IsDefEq lps.length Δ.toVCtx e' r' A)) m' :=
    fun m' hm' => cCall_intro (hs.inductRec_sound k rt e e' A _ _ m' _ hm' hdV
      fun ok hasV ir err m'' hm'' hir => ⟨hm'', hir⟩)
  refine ⟨st, R1, h1, envP, R4, h4, ?_⟩; dsimp only
  by_cases henv : envP ≠ 0#64
  · rw [ite_eq_left henv]
    refine cCall_intro (hs.isQuotInit_ok k envP m _ hm fun qi m1 hm1 hqi => ?_); dsimp only
    by_cases hq : qi ≠ 0#32
    · rw [ite_eq_left hq]
      refine cCall_intro (hs.quotRec_sound k rt e e' A m1 _ hm1 hdV (hqi hq)
        fun ok hasV qr err m2 hm2 hqr => ?_); dsimp only
      cases ok
      · simp only [↓reduceIte]; exact ⟨hm2, fun h _ => by cases h⟩
      · simp only [Bool.true_eq_false, ↓reduceIte]; cases hasV
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hind m2 hm2
        · simp only [↓reduceIte]; exact ⟨hm2, fun _ _ => hqr rfl rfl⟩
    · rw [ite_eq_right hq]; exact hind m1 hm1
  · rw [ite_eq_right henv]; exact hind m hm

/-! ## 4. Master Certificate `LkTcCoreWpCert`, Concrete Non-Vacuity Witnesses, & `#assert_std3` -/

/-- Closed architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`) master
certificate bundling:
1. All `54` core `TypeChecker` `c0++1` (`lean__tc_*`) + `extern "C"` (`lk_tc_*`) entrypoints
   verified with FrameCalc `Func.wp Γ`,
2. Cyclic `54`-function `LinkRec.ModuleRecOk` + `Env.sound_rec` + `checkCyclic = true`,
3. Direct semantic CIC bridge linking `c0++1` WP postconditions to `TcCheckRule.sound`,
   `tc_check_mvar_rejected`, `VEnv.HasType.defeq`/`sort_equiv`, `tc_defeq_proof_irrel_sound`,
   `tc_defeq_unit_like_sound`, `tc_whnf_mdata_sound`, `tc_quot_lift_sound`/`tc_quot_ind_sound`,
   `tc_induct_iota_sound`/`tc_induct_k_sound`, and Mode-V `tc_whnf_accel_preserves_trExpr`! -/
structure LkTcCoreWpCert : Prop where
  cyclic_check : checkCyclic lkTcCoreRecMod = true
  rec_fns_count : lkTcCoreRecMod.fns.length = 54
  rec_fns_wf : ∀ fn ∈ lkTcCoreRecMod.fns, fn.Wf
  module_rec_ok : ∀ Γext, ModuleRecOk (lkTcCoreRecEnv Γext) Γext lkTcCoreRecMod
  sound_rec : ∀ Γext fn, fn ∈ lkTcCoreRecMod.fns → ∀ xs m Q X,
    Env.ofModuleRec lkTcCoreRecMod (lkTcCoreRecEnv Γext) Γext fn.name fn.as fn.rs xs m Q X →
    Func.wp (Env.ofModuleRec lkTcCoreRecMod (lkTcCoreRecEnv Γext) Γext) fn.body xs m Q X
  quot_lift_cic : ∀ {lkenv : LkEnv} {env : SpecVEnv} {U : Nat} {Γ : List VExpr} {u v : VLevel},
    TrEnv' lkenv env → lkenv.quotInit = true → u.WF U → v.WF U →
    env.IsDefEq U Γ (vQuotLiftDefEq.lhs.instL [u, v])
      (vQuotLiftDefEq.rhs.instL [u, v]) (vQuotLiftDefEq.type.instL [u, v])
  quot_ind_cic : ∀ {lkenv : LkEnv} {env : SpecVEnv} {U : Nat} {Γ : List VExpr} {u : VLevel},
    TrEnv' lkenv env → lkenv.quotInit = true → u.WF U →
    env.IsDefEq U Γ (vQuotIndDefEq.lhs.instL [u]) (vQuotIndDefEq.rhs.instL [u])
      (vQuotIndDefEq.type.instL [u])
  induct_iota_cic : ∀ {env : SpecVEnv} {U : Nat} {Γ : List VExpr} {decl : VInductDecl}
    {df : VDefEq} {ls : List VLevel},
    (∀ d ∈ decl.allDefEqs, env.defeqs d) → df ∈ decl.iotaDefEqs → ls.length = df.uvars →
    (∀ l ∈ ls, l.WF U) → env.IsDefEq U Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls)
  induct_k_cic : ∀ {env : SpecVEnv} {U : Nat} {Γ : List VExpr} {decl : VInductDecl}
    {df : VDefEq} {ls : List VLevel},
    (∀ d ∈ decl.allDefEqs, env.defeqs d) → decl.kDefEq? = some df → ls.length = df.uvars →
    (∀ l ∈ ls, l.WF U) → env.IsDefEq U Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls)
  accel_trExpr_cic : ∀ {lkenv : LkEnv} {env : SpecVEnv} {e e' : LkExpr} {e0 e'0 A : VExpr},
    TrExprS env lkenv [] .empty e e0 → TrExprS env lkenv [] .empty e' e'0 →
    env.IsDefEq 0 [] e0 e'0 A →
    TrExpr env lkenv [] .empty e e'0 ∧ lkExprIsGround e = true ∧ lkExprIsGround e' = true

theorem lkTcCoreWpCert : LkTcCoreWpCert where
  cyclic_check := lkTcCoreRecMod_checkCyclic
  rec_fns_count := by
    simp only [lkTcCoreRecMod, lkTcCoreRecFns, List.length_cons, List.length_nil]
  rec_fns_wf := lkTcCoreRecMod_fns_wf
  module_rec_ok := lkTcCoreRecMod_moduleRecOk
  sound_rec := lkTcCoreRecMod_sound_rec
  quot_lift_cic := fun htr hq hu hv => tc_quot_lift_sound htr hq hu hv
  quot_ind_cic := fun htr hq hu => tc_quot_ind_sound htr hq hu
  induct_iota_cic := fun hsub hi hlen hwf => tc_induct_iota_sound hsub hi hlen hwf
  induct_k_cic := fun hsub hk hlen hwf => tc_induct_k_sound hsub hk hlen hwf
  accel_trExpr_cic := fun h1 h2 h3 => tc_whnf_accel_preserves_trExpr h1 h2 h3

/-- **Concrete Non-Vacuity Witness 1 (`lk_tc_infer_type_core` on `LK_EXPR_SORT`, `k = 2`):**
executes `lk_tc_infer_type_core` → `lean__tc_infer_type_core` inside the closed `54`-fn cyclic
module `Env.ofModuleRec lkTcCoreRecMod` on concrete `tag = 3#32`, stepping through `ScopedRecDepth`,
cache lookup/insert, and `lk_level_mk_succ`/`lk_expr_mk_sort` to produce `Sort (succ u)`! -/
theorem nv_tc_dispatch_sort_concrete (Γext : Env) (tc st rt pool e u su rSort : BitVec 64)
    (R1 R2 R3 Re Rr : Mem 64 → Prop) (m : Mem 64) (X : XPost)
    (h1 : (cell64 tc st ⋆ R1) m) (h2 : (cell64 st rt ⋆ R2) m)
    (h3 : (cell64 (st + 8#64) pool ⋆ R3) m) (he : (cell (t := i32) (tc + 72#64) 0#32 ⋆ Re) m)
    (hrd : (cell64 (tc + 48#64) 0#64 ⋆ cell64 (tc + 56#64) 100#64 ⋆
            cell64 (tc + 64#64) 5#64 ⋆ Rr) m)
    (h1' : ∀ m', (cell64 (tc + 48#64) 1#64 ⋆ cell64 (tc + 56#64) 100#64 ⋆
                  cell64 (tc + 64#64) 4#64 ⋆ Rr) m' → (cell64 tc st ⋆ R1) m')
    (h3' : ∀ m', (cell64 (tc + 48#64) 1#64 ⋆ cell64 (tc + 56#64) 100#64 ⋆
                  cell64 (tc + 64#64) 4#64 ⋆ Rr) m' → (cell64 (st + 8#64) pool ⋆ R3) m')
    (hsu : su ≠ 0#64) (hr : rSort ≠ 0#64)
    (hhlb : Γext "lk_expr_has_loose_bvars" t1 [i32] (e, ()) m
      (fun (v, ()) m' => v = 0#32 ∧ m' = m) (fun _ _ _ _ => False))
    (hsync : ∀ m', Γext "lk_tc_sync_env" t1 [] (tc, ()) m' (fun () m'' => m'' = m')
      (fun _ _ _ _ => False))
    (hfind : ∀ m', Γext "lk_expr_map_find" t4 t1 (rt, pool, st + 64#64, e, ()) m'
      (fun (v, ()) m'' => v = 0#64 ∧ m'' = m') (fun _ _ _ _ => False))
    (htag : ∀ m', Γext "lk_obj_tag" t1 [i32] (e, ()) m'
      (fun (t, ()) m'' => t = 3#32 ∧ m'' = m') (fun _ _ _ _ => False))
    (hget : ∀ m', Γext "lk_ctor_get" [i64, i32] t1 (e, 0#32, ()) m'
      (fun (v, ()) m'' => v = u ∧ m'' = m') (fun _ _ _ _ => False))
    (hinc : ∀ m', Γext "lk_inc" t1 [] (u, ()) m' (fun () m'' => m'' = m') (fun _ _ _ _ => False))
    (hsucc : ∀ m', Γext "lk_level_mk_succ" t2 t1 (rt, u, ()) m'
      (fun (v, ()) m'' => v = su ∧ m'' = m') (fun _ _ _ _ => False))
    (hmkS : ∀ m', Γext "lk_expr_mk_sort" t2 t1 (rt, su, ()) m'
      (fun (v, ()) m'' => v = rSort ∧ m'' = m') (fun _ _ _ _ => False))
    (hdec1 : ∀ m', Γext "lk_dec" t2 [i32] (rt, 1#64, ()) m'
      (fun _ m'' => m'' = m') (fun _ _ _ _ => False))
    (hins : ∀ m', Γext "lk_expr_map_insert" t5 [i32] (rt, pool, st + 64#64, e, rSort, ()) m'
      (fun (v, ()) m'' => v = 0#32 ∧ m'' = m') (fun _ _ _ _ => False)) :
    Func.wp (Env.ofModuleRec lkTcCoreRecMod (lkTcCoreRecEnv Γext) Γext)
      lk_tc_infer_type_core.body (tc, e, 1#32, ()) m
      (fun (r, ()) m' => r = rSort ∧
        (cell64 (tc + 48#64) 0#64 ⋆ cell64 (tc + 56#64) 100#64 ⋆
         cell64 (tc + 64#64) 4#64 ⋆ Rr) m') X := by
  have hmem : lk_tc_infer_type_core ∈ lkTcCoreRecMod.fns := by simp [lkTcCoreRecMod, lkTcCoreRecFns]
  have hmemI : lean__tc_infer_type_core ∈ lkTcCoreRecMod.fns := by
    simp [lkTcCoreRecMod, lkTcCoreRecFns]
  refine lkTcCoreRecMod_sound_rec Γext lk_tc_infer_type_core hmem _ m _ X
    (Or.inl ⟨List.mem_map_of_mem hmem, 2, ?_⟩)
  refine ⟨st, R1, h1, rt, R2, h2,
    ⟨fun res m' => res = (true, rSort, 0#32, ()) ∧
      (cell64 (tc + 48#64) 0#64 ⋆ cell64 (tc + 56#64) 100#64 ⋆
       cell64 (tc + 64#64) 4#64 ⋆ Rr) m', Or.inl ⟨List.mem_map_of_mem hmemI, ?_⟩, ?_⟩⟩
  · refine ⟨_, Or.inr ⟨by decide, hhlb⟩, ?_⟩; rintro ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only
    rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32))]
    refine ⟨0#32, Re, he, ?_⟩; dsimp only
    rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32))]
    refine ⟨0#64, 100#64, 5#64, Rr, hrd, ?_⟩
    rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64).ult 100#64 = false)),
      ite_eq_right (by decide : (5#64 : BitVec 64) ≠ 0#64)]
    intro m1 hm1
    refine ⟨_, Or.inr ⟨by decide, hsync _⟩, ?_⟩; rintro ⟨⟩ _ rfl
    refine ⟨st, R1, h1' _ hm1, pool, R3, h3' _ hm1, ?_⟩; dsimp only [leanTcInferCoreCache]
    rw [ite_eq_left (by decide : decide ((1#32 : BitVec 32) ≠ 0#32) = true)]
    refine ⟨_, Or.inr ⟨by decide, hfind _⟩, ?_⟩; rintro ⟨hit, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only
    rw [ite_eq_right (by decide : (0#64 : BitVec 64) ≠ 2#64),
      ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) ≠ 0#64))]
    refine ⟨_, Or.inr ⟨by decide, htag _⟩, ?_⟩; rintro ⟨t, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only
    rw [ite_eq_right (by decide : (3#32 : BitVec 32) ≠ 9#32),
      ite_eq_right (by decide : (3#32 : BitVec 32) ≠ 10#32),
      ite_eq_right (by decide : (3#32 : BitVec 32) ≠ 11#32),
      ite_eq_right (by decide : (3#32 : BitVec 32) ≠ 1#32),
      ite_eq_right (by decide : ¬ ((3#32 : BitVec 32) = 2#32 ∨ (3#32 : BitVec 32) = 0#32)),
      ite_eq_left rfl]
    refine ⟨_, Or.inr ⟨by decide, hget _⟩, ?_⟩; rintro ⟨v0, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only
    rw [ite_eq_right (by decide : ¬ (decide ((1#32 : BitVec 32) ≠ 0#32) = false))]
    refine ⟨_, Or.inr ⟨by decide, hinc _⟩, ?_⟩; rintro ⟨⟩ _ rfl
    refine ⟨_, Or.inr ⟨by decide, hsucc _⟩, ?_⟩; rintro ⟨v1, ⟨⟩⟩ _ ⟨rfl, rfl⟩
    dsimp only [mAdoptExpr]; rw [ite_eq_right hsu]
    refine ⟨_, Or.inr ⟨by decide, hmkS _⟩, ?_⟩; rintro ⟨v2, ⟨⟩⟩ _ ⟨rfl, rfl⟩
    dsimp only [mAdoptExpr]; rw [ite_eq_right hr]
    refine ⟨_, Or.inr ⟨by decide, hdec1 _⟩, ?_⟩; rintro _ _ rfl
    refine ⟨_, Or.inr ⟨by decide, hdec1 _⟩, ?_⟩; rintro _ _ rfl
    refine ⟨_, Or.inr ⟨by decide, hins _⟩, ?_⟩; rintro ⟨v3, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only
    rw [ite_eq_right (by decide : (0#32 : BitVec 32) ≠ 2#32)]
    exact ⟨1#64, cell64 (tc + 56#64) 100#64 ⋆ cell64 (tc + 64#64) 4#64 ⋆ Rr,
      by have hm1' : (cell64 (tc + 48#64) 1#64 ⋆ cell64 (tc + 56#64) 100#64 ⋆
          cell64 (tc + 64#64) 4#64 ⋆ Rr) _ := hm1; fperm hm1',
      fun m2 hm2 => ⟨rfl, by
        have hm2' : (cell64 (tc + 48#64) 0#64 ⋆ (cell64 (tc + 56#64) 100#64 ⋆
          cell64 (tc + 64#64) 4#64 ⋆ Rr)) m2 := hm2; fperm hm2'⟩⟩
  · rintro ⟨ok, v, err, ⟨⟩⟩ m' ⟨heq, hm'⟩; cases heq; dsimp only; rw [ite_eq_right (by decide)]
    refine ⟨_, Or.inr ⟨by decide, hdec1 m'⟩, ?_⟩; rintro _ _ rfl; exact ⟨rfl, hm'⟩

/-- **Concrete Non-Vacuity Witness 2 (`lk_tc_infer_type_core` on `LK_EXPR_MVAR`, `k = 2`):**
executes `lk_tc_infer_type_core` → `lean__tc_infer_type_core` in `Env.ofModuleRec lkTcCoreRecMod`
on concrete `tag = 2#32`, setting `LK_ERR_OTHER = 13#32` and returning `0#64`! -/
theorem nv_tc_dispatch_mvar_concrete (Γext : Env) (tc st rt pool e : BitVec 64) (io : BitVec 32)
    (R1 R2 R3 Re ReErr Rr RrErr : Mem 64 → Prop) (m mErr : Mem 64) (X : XPost)
    (h1 : (cell64 tc st ⋆ R1) m) (h2 : (cell64 st rt ⋆ R2) m)
    (he : (cell (t := i32) (tc + 72#64) 0#32 ⋆ Re) m)
    (hrd : (cell64 (tc + 48#64) 0#64 ⋆ cell64 (tc + 56#64) 100#64 ⋆
            cell64 (tc + 64#64) 5#64 ⋆ Rr) m)
    (h1' : ∀ m', (cell64 (tc + 48#64) 1#64 ⋆ cell64 (tc + 56#64) 100#64 ⋆
                  cell64 (tc + 64#64) 4#64 ⋆ Rr) m' → (cell64 tc st ⋆ R1) m')
    (h3' : ∀ m', (cell64 (tc + 48#64) 1#64 ⋆ cell64 (tc + 56#64) 100#64 ⋆
                  cell64 (tc + 64#64) 4#64 ⋆ Rr) m' → (cell64 (st + 8#64) pool ⋆ R3) m')
    (heErr : (cell (t := i32) (tc + 72#64) 13#32 ⋆ ReErr) mErr)
    (hrdErr : (cell64 (tc + 48#64) 1#64 ⋆ RrErr) mErr)
    (heErr2 : ∀ m', (cell64 (tc + 48#64) 0#64 ⋆ RrErr) m' →
      (cell (t := i32) (tc + 72#64) 13#32 ⋆ ReErr) m')
    (hhlb : Γext "lk_expr_has_loose_bvars" t1 [i32] (e, ()) m
      (fun (v, ()) m' => v = 0#32 ∧ m' = m) (fun _ _ _ _ => False))
    (hsync : ∀ m', Γext "lk_tc_sync_env" t1 [] (tc, ()) m' (fun () m'' => m'' = m')
      (fun _ _ _ _ => False))
    (hfind : ∀ cache m', Γext "lk_expr_map_find" t4 t1 (rt, pool, cache, e, ()) m'
      (fun (v, ()) m'' => v = 0#64 ∧ m'' = m') (fun _ _ _ _ => False))
    (htag : ∀ m', Γext "lk_obj_tag" t1 [i32] (e, ()) m'
      (fun (t, ()) m'' => t = 2#32 ∧ m'' = m') (fun _ _ _ _ => False))
    (herr : ∀ m', Γext "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (tc, 13#32, e, 0#64, 0#64, ())
      m' (fun () m'' => m'' = mErr) (fun _ _ _ _ => False))
    (hdec1 : ∀ m', Γext "lk_dec" t2 [i32] (rt, 1#64, ()) m'
      (fun _ m'' => m'' = m') (fun _ _ _ _ => False)) :
    Func.wp (Env.ofModuleRec lkTcCoreRecMod (lkTcCoreRecEnv Γext) Γext)
      lk_tc_infer_type_core.body (tc, e, io, ()) m
      (fun (r, ()) m' => r = 0#64 ∧ (cell64 (tc + 48#64) 0#64 ⋆ RrErr) m') X := by
  have hmem : lk_tc_infer_type_core ∈ lkTcCoreRecMod.fns := by simp [lkTcCoreRecMod, lkTcCoreRecFns]
  have hmemI : lean__tc_infer_type_core ∈ lkTcCoreRecMod.fns := by
    simp [lkTcCoreRecMod, lkTcCoreRecFns]
  refine lkTcCoreRecMod_sound_rec Γext lk_tc_infer_type_core hmem _ m _ X
    (Or.inl ⟨List.mem_map_of_mem hmem, 2, ?_⟩)
  refine ⟨st, R1, h1, rt, R2, h2,
    ⟨fun res m' => res = (false, 0#64, 13#32, ()) ∧ (cell64 (tc + 48#64) 0#64 ⋆ RrErr) m',
     Or.inl ⟨List.mem_map_of_mem hmemI, ?_⟩, ?_⟩⟩
  · refine ⟨_, Or.inr ⟨by decide, hhlb⟩, ?_⟩; rintro ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only
    rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32))]
    refine ⟨0#32, Re, he, ?_⟩; dsimp only
    rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32))]
    refine ⟨0#64, 100#64, 5#64, Rr, hrd, ?_⟩
    rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64).ult 100#64 = false)),
      ite_eq_right (by decide : (5#64 : BitVec 64) ≠ 0#64)]
    intro m1 hm1
    refine ⟨_, Or.inr ⟨by decide, hsync _⟩, ?_⟩; rintro ⟨⟩ _ rfl
    refine ⟨st, R1, h1' _ hm1, pool, R3, h3' _ hm1, ?_⟩; dsimp only [leanTcInferCoreCache]
    refine ⟨_, Or.inr ⟨by decide, hfind _ _⟩, ?_⟩; rintro ⟨hit, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only
    rw [ite_eq_right (by decide : (0#64 : BitVec 64) ≠ 2#64),
      ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) ≠ 0#64))]
    refine ⟨_, Or.inr ⟨by decide, htag _⟩, ?_⟩; rintro ⟨t, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only
    rw [ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 9#32),
      ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 10#32),
      ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 11#32),
      ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 1#32),
      ite_eq_left (Or.inl rfl)]
    refine ⟨_, Or.inr ⟨by decide, herr _⟩, ?_⟩; rintro ⟨⟩ _ rfl
    refine ⟨13#32, ReErr, heErr, ?_⟩; dsimp only
    rw [ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)]
    refine ⟨_, Or.inr ⟨by decide, hdec1 _⟩, ?_⟩; rintro _ _ rfl
    exact ⟨1#64, RrErr, hrdErr, fun m2 hm2 => ⟨rfl, by simpa using hm2⟩⟩
  · rintro ⟨ok, v, err, ⟨⟩⟩ m' ⟨heq, hm'⟩; cases heq; dsimp only; rw [ite_eq_left rfl]
    refine ⟨13#32, ReErr, heErr2 m' hm', ?_⟩; dsimp only
    rw [ite_eq_right (by decide : ¬ ((13#32 : BitVec 32) = 0#32 ∧ (13#32 : BitVec 32) ≠ 0#32))]
    exact ⟨rfl, hm'⟩

/-- **Concrete Non-Vacuity Witness 3 (`lk_tc_ensure_sort` on `LK_EXPR_SORT`, multi-step `k = 3`):**
executes `lk_tc_ensure_sort` → `lean__tc_ensure_sort` → `lean__tc_ensure_sort_core` inside
`Env.ofModuleRec lkTcCoreRecMod` on concrete `tag = 3#32`, returning `e`! -/
theorem nv_tc_ensure_sort_concrete (Γext : Env) (tc st rt e s : BitVec 64)
    (R1 R2 : Mem 64 → Prop) (m : Mem 64) (X : XPost)
    (h1 : (cell64 tc st ⋆ R1) m) (h2 : (cell64 st rt ⋆ R2) m)
    (htag : Γext "lk_obj_tag" t1 [i32] (e, ()) m (fun (t, ()) m' => t = 3#32 ∧ m' = m)
      (fun _ _ _ _ => False))
    (hinc : Γext "lk_inc" t1 [] (e, ()) m (fun () m' => m' = m) (fun _ _ _ _ => False))
    (hdec1 : Γext "lk_dec" t2 [i32] (rt, 1#64, ()) m (fun _ m' => m' = m) (fun _ _ _ _ => False)) :
    Func.wp (Env.ofModuleRec lkTcCoreRecMod (lkTcCoreRecEnv Γext) Γext)
      lk_tc_ensure_sort.body (tc, e, s, ()) m (fun (r, ()) m' => r = e ∧ m' = m) X := by
  have hmem : lk_tc_ensure_sort ∈ lkTcCoreRecMod.fns := by simp [lkTcCoreRecMod, lkTcCoreRecFns]
  have hmemL : lean__tc_ensure_sort ∈ lkTcCoreRecMod.fns := by simp [lkTcCoreRecMod, lkTcCoreRecFns]
  have hmemC : lean__tc_ensure_sort_core ∈ lkTcCoreRecMod.fns := by
    simp [lkTcCoreRecMod, lkTcCoreRecFns]
  refine lkTcCoreRecMod_sound_rec Γext lk_tc_ensure_sort hmem _ m _ X
    (Or.inl ⟨List.mem_map_of_mem hmem, 3, ?_⟩)
  refine ⟨st, R1, h1, rt, R2, h2,
    ⟨fun res m' => res = (true, e, 0#32, ()) ∧ m' = m, Or.inl ⟨List.mem_map_of_mem hmemL, ?_⟩, ?_⟩⟩
  · refine ⟨fun res m' => res = (true, e, 0#32, ()) ∧ m' = m,
      Or.inl ⟨List.mem_map_of_mem hmemC, ?_⟩, fun _ _ h => h⟩
    refine ⟨_, Or.inr ⟨by decide, htag⟩, ?_⟩; rintro ⟨t, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only
    rw [ite_eq_left rfl]
    refine ⟨_, Or.inr ⟨by decide, hinc⟩, ?_⟩; rintro ⟨⟩ _ rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨ok, v, err, ⟨⟩⟩ m' ⟨heq, rfl⟩; cases heq; dsimp only; rw [ite_eq_right (by decide)]
    refine ⟨_, Or.inr ⟨by decide, hdec1⟩, ?_⟩; rintro _ _ rfl; exact ⟨rfl, rfl⟩

/-! ### Concrete Non-Vacuity Witnesses 4 & 5: Non-Vacuous `unit_like` & Non-Zero-Fuel `whnf` -/

/-- Concrete addresses & object handles for the non-vacuous `envEq` (`envEq.Closed`) model. -/
@[expose] def nvTc : BitVec 64 := 0x1000#64
@[expose] def nvSt : BitVec 64 := 0x1080#64
@[expose] def nvRt : BitVec 64 := 0x3000#64
@[expose] def nvPool : BitVec 64 := 0x4000#64
@[expose] def nvHVal : BitVec 64 := 0x5000#64
@[expose] def nvHTy : BitVec 64 := 0x5010#64
@[expose] def nvHApp : BitVec 64 := 0x5020#64

/-- Concrete `Prop`-typed unit-like type `∀ p : Prop, p → p : Prop` and proof `λ p h => h`. -/
@[expose] def nvPropIdTyE : LkExpr :=
  .forallE (lkStrName1 "p") (.sort .zero)
    (.forallE (lkStrName1 "h") (.bvar 0) (.bvar 1) .default) .default

@[expose] def nvPropIdTyV : VExpr := .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))

@[expose] def nvPropIdValE : LkExpr :=
  .lam (lkStrName1 "p") (.sort .zero)
    (.lam (lkStrName1 "h") (.bvar 0) (.bvar 0) .default) .default

@[expose] def nvPropIdValV : VExpr := .lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))

/-- Concrete `letE` term `let x : (∀ p : Prop, p → p) := (λ p h => h); x` (`tag = 8#32`,
`LK_EXPR_LETE`), ζ-translating to `nvPropIdValV` via `tc_whnf_zeta_let_sound`. -/
@[expose] def nvLetE : LkExpr :=
  .letE (lkStrName1 "x") nvPropIdTyE nvPropIdValE (.bvar 0) false

/-- Concrete 152-byte heap image at `nvTc = 0x1000` with `tc->rec_depth = 0`,
`tc->max_rec_depth = 100`, and `tc->fuel = fl` (`fl = 5#64 > 0`). -/
@[expose] def nvMemBytes (fl : BitVec 64) : List UInt8 :=
  Int.toBytes 8 nvSt.toInt ++ List.replicate 40 0 ++
  Int.toBytes 8 (0#64 : BitVec 64).toInt ++ Int.toBytes 8 (100#64 : BitVec 64).toInt ++
  Int.toBytes 8 fl.toInt ++ Int.toBytes 4 (0#32 : BitVec 32).toInt ++ List.replicate 28 0 ++
  Int.toBytes 8 (0#64 : BitVec 64).toInt ++ List.replicate 16 0 ++
  Int.toBytes 8 nvRt.toInt ++ Int.toBytes 8 nvPool.toInt ++
  Int.toBytes 8 (0#64 : BitVec 64).toInt

/-- Concrete fuel-indexed heap invariant `nvTcInv k m` (`tc->fuel ≤ k`). -/
@[expose] def nvTcPad : Mem 64 → Prop :=
  bytes (nvTc + 8#64) (List.replicate 40 0) ⋆
  bytes (nvTc + 76#64) (List.replicate 28 0) ⋆
  bytes (nvTc + 112#64) (List.replicate 16 0)

@[expose] def nvTcInv (k : Nat) (m : Mem 64) : Prop :=
  ∃ fl rd : BitVec 64, fl.toNat ≤ k ∧
    (cell64 nvTc nvSt ⋆ cell64 nvSt nvRt ⋆ cell64 (nvSt + 8#64) nvPool ⋆
     cell64 (nvSt + 16#64) 0#64 ⋆ cell (t := i32) (nvTc + 72#64) 0#32 ⋆
     cell64 (nvTc + 104#64) 0#64 ⋆ cell64 (nvTc + 48#64) rd ⋆
     cell64 (nvTc + 56#64) 100#64 ⋆ cell64 (nvTc + 64#64) fl ⋆ nvTcPad) m

@[expose] def nvDenE (p : BitVec 64) (e : LkExpr) : Prop :=
  (p = nvHVal ∧ e = nvPropIdValE) ∨ (p = nvHTy ∧ e = nvPropIdTyE) ∨ (p = nvHApp ∧ e = nvLetE)

@[expose] def nvDenV (p : BitVec 64) (v : VExpr) : Prop :=
  (p = nvHVal ∧ v = nvPropIdValV) ∨ (p = nvHTy ∧ v = nvPropIdTyV) ∨ (p = nvHApp ∧ v = nvPropIdValV)

@[expose] def nvDenU (_ : BitVec 64) (_ : VLevel) : Prop := False

/-- Concrete callee environment over `envEq` returning real non-zero / `true` results
(`lk_tc_infer → nvHTy`, `lean__tc_is_unit_like → (true, true, 0)`,
`lean__tc_is_def_eq_core → (true, true, 0)`, `tag(nvHApp) = 8#32`,
`lk_tc_unfold_definition(nvHApp) = nvHVal` triggering real fuel decrement `5#64 → 4#64`!). -/
@[expose] def nvΓ : Env := fun f as bs xs m Q _ =>
  match f, as, bs with
  | "lk_inc", [.bits 64], [] => Q () m
  | "lk_dec", [.bits 64, .bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_tc_set_err", [.bits 64, .bits 32, .bits 64, .bits 64, .bits 64], [] => Q () m
  | "lk_tc_sync_env", [.bits 64], [] => Q () m
  | "lk_expr_has_loose_bvars", [.bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_expr_map_insert", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      Q (0#32, ()) m
  | "lk_expr_pset_insert", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      Q (0#32, ()) m
  | "lk_lctx_is_let_fvar", [.bits 64, .bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_env_is_quot_init", [.bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_obj_tag", [.bits 64], [.bits 32] =>
      let e := xs.1
      Q (if e = nvHApp then 8#32 else if e = nvHVal then 6#32
         else if e = nvHTy then 7#32 else 0#32, ()) m
  | "lk_ctor_get", [.bits 64, .bits 32], [.bits 64] => Q (0#64, ()) m
  | "lk_level_normalizes_to_zero", [.bits 64, .bits 64], [.bits 32] => Q (0#32, ()) m
  | "lean__tc_infer_type_core", [.bits 64, .bits 64, .bits 64, .bool],
      [.bool, .bits 64, .bits 32] => Q (false, 0#64, 13#32, ()) m
  | "lk_tc_infer", [.bits 64, .bits 64], [.bits 64] =>
      Q (if xs.2.1 = nvHVal then nvHTy else 0#64, ()) m
  | "lean__tc_ensure_sort_core", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bits 64, .bits 32] => Q (false, 0#64, 13#32, ()) m
  | "lean__tc_ensure_sort", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bits 64, .bits 32] => Q (false, 0#64, 13#32, ()) m
  | "lk_tc_is_prop", [.bits 64, .bits 64], [.bits 32] => Q (0#32, ()) m
  | "lean__tc_is_unit_like", [.bits 64, .bits 64, .bits 64], [.bool, .bool, .bits 32] =>
      Q (true, decide (xs.2.2.1 = nvHTy), 0#32, ()) m
  | "lean__tc_is_def_eq", [.bits 64, .bits 64, .bits 64, .bits 64], [.bool, .bool, .bits 32] =>
      Q (true, false, 0#32, ()) m
  | "lean__tc_is_def_eq_core", [.bits 64, .bits 64, .bits 64, .bits 64], [.bool, .bool, .bits 32] =>
      Q (true, decide (xs.2.2.1 = nvHTy ∧ xs.2.2.2.1 = nvHTy), 0#32, ()) m
  | "lean__tc_whnf", [.bits 64, .bits 64, .bits 64], [.bool, .bits 64, .bits 32] =>
      Q (false, 0#64, 13#32, ()) m
  | "lk_tc_whnf", [.bits 64, .bits 64], [.bits 64] =>
      Q (if xs.2.1 = nvHTy then nvHTy else 0#64, ()) m
  | "lean__tc_whnf_core", [.bits 64, .bits 64, .bits 64, .bool, .bool],
      [.bool, .bits 64, .bits 32] =>
      let e := xs.2.2.1
      Q (if e = nvHApp then (true, nvHApp, 0#32, ())
         else if e = nvHVal then (true, nvHVal, 0#32, ())
         else (false, 0#64, 13#32, ())) m
  | "lk_expr_map_find", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | "lk_tc_accel_dispatch", [.bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | "lean__tc_reduce_nat", [.bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 64, .bits 32] => Q (true, false, 0#64, 0#32, ()) m
  | "lk_tc_unfold_definition", [.bits 64, .bits 64], [.bits 64] =>
      Q (if xs.2.1 = nvHApp then nvHVal else 0#64, ()) m
  | "lean__tc_quot_reduce_rec", [.bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 64, .bits 32] => Q (true, false, 0#64, 0#32, ()) m
  | "lean__tc_inductive_reduce_rec", [.bits 64, .bits 64, .bits 64, .bool, .bool],
      [.bool, .bool, .bits 64, .bits 32] => Q (true, false, 0#64, 0#32, ()) m
  | _, _, _ => False

private theorem nvPropIdTy_hasType : envEq.HasType 0 [] nvPropIdTyV (.sort .zero) := by
  have hS : envEq.HasType 0 [] (.sort .zero) (.sort (.succ .zero)) := VEnv.HasType.sort trivial
  have h0 : envEq.HasType 0 [.sort .zero] (.bvar 0) (.sort .zero) :=
    VEnv.HasType.bvar (by simpa [VExpr.liftN] using (VLookup.zero : VLookup [.sort .zero] 0 _))
  have h1 : envEq.HasType 0 [.bvar 0, .sort .zero] (.bvar 1) (.sort .zero) :=
    VEnv.HasType.bvar (by
      simpa [VExpr.liftN] using (VLookup.succ VLookup.zero : VLookup [.bvar 0, .sort .zero] 1 _))
  have hPi : envEq.HasType 0 [] nvPropIdTyV (.sort (.imax (.succ .zero) (.imax .zero .zero))) :=
    VEnv.HasType.forallE hS (VEnv.HasType.forallE h0 h1)
  exact VEnv.HasType.sort_equiv hPi ⟨trivial, trivial, trivial⟩ trivial (fun _ => rfl)

private theorem nvPropIdVal_hasType : envEq.HasType 0 [] nvPropIdValV nvPropIdTyV := by
  have hS : envEq.HasType 0 [] (.sort .zero) (.sort (.succ .zero)) := VEnv.HasType.sort trivial
  have h0 : envEq.HasType 0 [.sort .zero] (.bvar 0) (.sort .zero) :=
    VEnv.HasType.bvar (by simpa [VExpr.liftN] using (VLookup.zero : VLookup [.sort .zero] 0 _))
  have hId : envEq.HasType 0 [.bvar 0, .sort .zero] (.bvar 0) (.bvar 1) :=
    VEnv.HasType.bvar (by
      simpa [VExpr.liftN] using (VLookup.zero : VLookup [.bvar 0, .sort .zero] 0 _))
  exact VEnv.HasType.lam hS (VEnv.HasType.lam h0 hId)

private theorem nvPropIdTy_tr : TrExprS envEq {} [] .empty nvPropIdTyE nvPropIdTyV :=
  .forallE (.sort rfl) (.forallE (.bvar rfl) (.bvar rfl))

private theorem nvPropIdVal_tr : TrExprS envEq {} [] .empty nvPropIdValE nvPropIdValV :=
  .lam (.sort rfl) (.lam (.bvar rfl) (.bvar rfl))

private theorem nvLet_tr : TrExprS envEq {} [] .empty nvLetE nvPropIdValV :=
  tc_whnf_zeta_let_sound nvPropIdTy_tr nvPropIdVal_tr nvPropIdTy_hasType nvPropIdVal_hasType
    (.bvar rfl)

private theorem nvPropIdVal_check : TcCheckRule envEq {} [] .empty nvPropIdValE nvPropIdTyE := by
  have hS : envEq.HasType 0 [] (.sort .zero) (.sort (.succ .zero)) := VEnv.HasType.sort trivial
  have h0 : envEq.HasType 0 [.sort .zero] (.bvar 0) (.sort .zero) :=
    VEnv.HasType.bvar (by simpa [VExpr.liftN] using (VLookup.zero : VLookup [.sort .zero] 0 _))
  have hId : envEq.HasType 0 [.bvar 0, .sort .zero] (.bvar 0) (.bvar 1) :=
    VEnv.HasType.bvar (by
      simpa [VExpr.liftN] using (VLookup.zero : VLookup [.bvar 0, .sort .zero] 0 _))
  exact .lam (.sort rfl) (.lam (.bvar rfl) (.bvar rfl)) (.forallE (.bvar rfl) (.bvar rfl)) hS
    (VEnv.HasType.lam h0 hId)

private theorem eq_sep_append {a : BitVec 64} {b1 b2 : List UInt8}
    (hfit : b1.length + b2.length ≤ 2 ^ 64) {P Q : Mem 64 → Prop}
    (h1 : Eq (b1.At a) = P) (h2 : Eq (b2.At (a + BitVec.ofNat 64 b1.length)) = Q) :
    Eq ((b1 ++ b2).At a) = (P ⋆ Q) := by
  rw [eq_append_At a b1 b2 hfit, h1, h2]

/-- Constructive proof that `nvTcInv fl.toNat ((nvMemBytes fl).At nvTc)` is inhabited for ANY
concrete fuel `fl : BitVec 64` (including non-zero `fl = 5#64`)! -/
theorem nv_tc_mem_inv (fl : BitVec 64) : nvTcInv fl.toNat ((nvMemBytes fl).At nvTc) := by
  refine ⟨fl, 0#64, Nat.le_refl _, ?_⟩
  have h8 : ∀ v : BitVec 64, (Int.toBytes 8 v.toInt).length = 8 := fun v => Int.toBytes_length 8 _
  have h4 : (Int.toBytes 4 (0#32 : BitVec 32).toInt).length = 4 := Int.toBytes_length 4 _
  have hc64 : ∀ a v, Eq ((Int.toBytes 8 v.toInt).At a) = cell64 a v := fun _ _ => rfl
  have hc32 : Eq ((Int.toBytes 4 (0#32 : BitVec 32).toInt).At (nvTc + 72#64)) =
      cell (t := i32) (nvTc + 72#64) 0#32 := by unfold cell; rfl
  have hb : ∀ a bs, Eq (bs.At a) = bytes a bs := fun _ _ => rfl
  have h0 : Eq ((nvMemBytes fl).At nvTc) =
      (cell64 nvTc nvSt ⋆ (bytes (nvTc + 8#64) (List.replicate 40 0) ⋆
       (cell64 (nvTc + 48#64) 0#64 ⋆ (cell64 (nvTc + 56#64) 100#64 ⋆
       (cell64 (nvTc + 64#64) fl ⋆ (cell (t := i32) (nvTc + 72#64) 0#32 ⋆
       (bytes (nvTc + 76#64) (List.replicate 28 0) ⋆ (cell64 (nvTc + 104#64) 0#64 ⋆
       (bytes (nvTc + 112#64) (List.replicate 16 0) ⋆
       (cell64 nvSt nvRt ⋆ (cell64 (nvSt + 8#64) nvPool ⋆
        cell64 (nvSt + 16#64) 0#64))))))))))) := by
    unfold nvMemBytes; simp only [List.append_assoc]
    refine eq_sep_append (by simp [h8]) (hc64 _ _) ?_; simp only [h8]
    refine eq_sep_append (by simp [h8]) (hb _ _) ?_
    simp only [List.length_replicate, show nvTc + 8#64 + 40#64 = nvTc + 48#64 by decide]
    refine eq_sep_append (by simp [h8]) (hc64 _ _) ?_
    simp only [h8, show nvTc + 48#64 + 8#64 = nvTc + 56#64 by decide]
    refine eq_sep_append (by simp [h8]) (hc64 _ _) ?_
    simp only [h8, show nvTc + 56#64 + 8#64 = nvTc + 64#64 by decide]
    refine eq_sep_append (by simp [h8]) (hc64 _ _) ?_
    simp only [h8, show nvTc + 64#64 + 8#64 = nvTc + 72#64 by decide]
    refine eq_sep_append (by simp [h8]) hc32 ?_
    simp only [h4, show nvTc + 72#64 + 4#64 = nvTc + 76#64 by decide]
    refine eq_sep_append (by simp [h8]) (hb _ _) ?_
    simp only [List.length_replicate, show nvTc + 76#64 + 28#64 = nvTc + 104#64 by decide]
    refine eq_sep_append (by simp [h8]) (hc64 _ _) ?_
    simp only [h8, show nvTc + 104#64 + 8#64 = nvTc + 112#64 by decide]
    refine eq_sep_append (by simp [h8]) (hb _ _) ?_
    simp only [List.length_replicate, show nvTc + 112#64 + 16#64 = nvSt by decide]
    refine eq_sep_append (by simp [h8]) (hc64 _ _) ?_; simp only [h8]
    refine eq_sep_append (by simp [h8]) (hc64 _ _) ?_
    simp only [h8, show nvSt + 8#64 + 8#64 = nvSt + 16#64 by decide]; exact hc64 _ _
  have hm := mem_at_cast h0; unfold nvTcPad; fperm hm

private theorem bv_sub1_toNat {fl : BitVec 64} (hne : fl ≠ 0#64) :
    (fl - 1#64).toNat = fl.toNat - 1 := by
  have hpos : 0 < fl.toNat := by
    have : fl.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz); omega
  rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
  simp only [BitVec.toNat_ofNat, Nat.one_mod]

private abbrev nvCore (fl rd : BitVec 64) : Mem 64 → Prop :=
  cell64 (nvTc + 48#64) rd ⋆ cell64 (nvTc + 56#64) 100#64 ⋆ cell64 (nvTc + 64#64) fl ⋆ nvTcPad
private abbrev nvHdr : Mem 64 → Prop :=
  cell64 nvTc nvSt ⋆ cell64 nvSt nvRt ⋆ cell64 (nvSt + 8#64) nvPool ⋆ cell64 (nvSt + 16#64) 0#64

/-- Concrete zero-hypothesis proof that `(envEq, nvTcInv, nvDenE, nvDenV, nvDenU, nvΓ)` satisfies
`TcCicCalleeSound`! -/
theorem nv_tc_concrete_callee_sound :
    TcCicCalleeSound envEq {} [] .empty nvTc nvTcInv nvDenE nvDenV nvDenU nvΓ where
  inv_mono := fun hle ⟨fl, rd, hf, hm⟩ => ⟨fl, rd, Nat.le_trans hf hle, hm⟩
  inv_ptrs := fun _ m ⟨fl, rd, _, hm⟩ =>
    ⟨nvSt, cell64 nvSt nvRt ⋆ cell64 (nvSt + 8#64) nvPool ⋆ cell64 (nvSt + 16#64) 0#64 ⋆
       cell (t := i32) (nvTc + 72#64) 0#32 ⋆ cell64 (nvTc + 104#64) 0#64 ⋆ nvCore fl rd,
       by fperm hm,
     nvRt, cell64 nvTc nvSt ⋆ cell64 (nvSt + 8#64) nvPool ⋆ cell64 (nvSt + 16#64) 0#64 ⋆
       cell (t := i32) (nvTc + 72#64) 0#32 ⋆ cell64 (nvTc + 104#64) 0#64 ⋆ nvCore fl rd,
       by fperm hm,
     nvPool, cell64 nvTc nvSt ⋆ cell64 nvSt nvRt ⋆ cell64 (nvSt + 16#64) 0#64 ⋆
       cell (t := i32) (nvTc + 72#64) 0#32 ⋆ cell64 (nvTc + 104#64) 0#64 ⋆ nvCore fl rd,
       by fperm hm,
     0#64, cell64 nvTc nvSt ⋆ cell64 nvSt nvRt ⋆ cell64 (nvSt + 8#64) nvPool ⋆
       cell (t := i32) (nvTc + 72#64) 0#32 ⋆ cell64 (nvTc + 104#64) 0#64 ⋆ nvCore fl rd,
       by fperm hm, trivial⟩
  inv_err := fun _ m ⟨fl, rd, _, hm⟩ =>
    ⟨0#32, nvHdr ⋆ cell64 (nvTc + 104#64) 0#64 ⋆ nvCore fl rd, by fperm hm⟩
  inv_hooks := fun _ m ⟨fl, rd, _, hm⟩ =>
    ⟨0#64, nvHdr ⋆ cell (t := i32) (nvTc + 72#64) 0#32 ⋆ nvCore fl rd, by fperm hm⟩
  inv_fuel := fun _ m ⟨fl, rd, hfle, hm⟩ =>
    ⟨fl, nvHdr ⋆ cell (t := i32) (nvTc + 72#64) 0#32 ⋆ cell64 (nvTc + 104#64) 0#64 ⋆
      cell64 (nvTc + 48#64) rd ⋆ cell64 (nvTc + 56#64) 100#64 ⋆ nvTcPad, by fperm hm, hfle,
      fun hne m' hm' =>
        ⟨fl - 1#64, rd, by rw [bv_sub1_toNat hne]; exact Nat.le_refl _, by fperm hm'⟩⟩
  inv_rec := fun _ m ⟨fl, rd, hfle, hm⟩ =>
    ⟨rd, 100#64, fl, nvHdr ⋆ cell (t := i32) (nvTc + 72#64) 0#32 ⋆
      cell64 (nvTc + 104#64) 0#64 ⋆ nvTcPad, by fperm hm,
      fun _ hne m' hm' => ⟨fl - 1#64, rd + 1#64, by rw [bv_sub1_toNat hne]; omega, by fperm hm'⟩⟩
  inv_rec_exit := fun _ m ⟨fl, rd, hfle, hm⟩ =>
    ⟨rd, nvHdr ⋆ cell (t := i32) (nvTc + 72#64) 0#32 ⋆ cell64 (nvTc + 104#64) 0#64 ⋆
      cell64 (nvTc + 56#64) 100#64 ⋆ cell64 (nvTc + 64#64) fl ⋆ nvTcPad, by fperm hm,
      fun m' hm' => ⟨fl, rd - 1#64, hfle, by fperm hm'⟩⟩
  inc_ok := fun _ _ _ _ hm hQ => hQ _ hm
  dec_ok := fun _ _ _ _ _ hm hQ => hQ _ _ hm
  setErr_ok := fun _ _ _ _ _ _ _ hm hQ => hQ _ hm
  syncEnv_ok := fun _ _ _ hm hQ => hQ _ hm
  hasLooseBvars_ok := fun _ _ _ _ hm hQ => hQ _ _ hm
  mapInsert_ok := fun _ _ _ _ _ _ _ _ hm hQ => hQ _ _ hm
  psetInsert_ok := fun _ _ _ _ _ _ _ _ hm hQ => hQ _ _ hm
  isLetFvar_ok := fun _ _ _ _ _ hm hQ => hQ _ _ hm
  isQuotInit_ok := fun _ _ _ _ hm hQ => hQ _ _ hm (fun h => absurd rfl h)
  tag_ok := fun _ _ _ _ hm hQ => hQ _ _ hm
    (fun h3 _ _ => by
      dsimp only at h3
      split at h3; · exact absurd h3 (by decide)
      split at h3; · exact absurd h3 (by decide)
      split at h3 <;> exact absurd h3 (by decide))
    (fun h10 _ _ => by
      dsimp only at h10
      split at h10; · exact absurd h10 (by decide)
      split at h10; · exact absurd h10 (by decide)
      split at h10 <;> exact absurd h10 (by decide))
  ctorGet_sort := fun _ _ _ _ _ _ hd => by rcases hd with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  ctorGet_mdata := fun _ _ _ _ _ _ _ hd => by rcases hd with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  normZero_ok := fun _ _ _ _ _ _ _ hd => hd.elim
  inferCore_sound := fun _ _ _ _ _ _ _ _ hm hP _ hQ => hQ _ _ _ _ hm hP (fun h => by cases h)
  infer_sound := fun _ e eE _ _ hm hd hQ => hQ _ _ hm fun hne => by
    by_cases hv : e = nvHVal
    · subst hv; rw [ite_eq_left rfl]
      rcases hd with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨nvPropIdTyE, Or.inr (Or.inl ⟨rfl, rfl⟩), nvPropIdVal_check,
          nvPropIdValV, nvPropIdTyV, .zero, nvPropIdVal_tr, nvPropIdTy_tr,
          nvPropIdVal_hasType, nvPropIdTy_hasType, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · cases h
      · cases h
    · rw [ite_eq_right hv] at hne; exact (hne rfl).elim
  ensureSortCore_sound := fun _ _ _ _ _ _ _ hm _ hQ => hQ _ _ _ _ hm (fun h => by cases h)
  ensureSort_sound := fun _ _ _ _ _ _ _ hm _ hQ => hQ _ _ _ _ hm (fun h => by cases h)
  isProp_sound := fun _ _ _ _ _ hm _ hQ => hQ _ _ hm (fun h => by cases h)
  isUnitLike_sound := fun _ _ ty ty' _ _ hm hd hQ => hQ _ _ _ _ hm fun _ hdec => by
    have hty : ty = nvHTy := of_decide_eq_true hdec; subst hty
    rcases hd with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
    · cases h
    · exact VEnv.IsUnitLike.prop nvPropIdTy_hasType
    · cases h
  defEq_sound := fun _ _ _ _ _ _ _ _ _ hm _ _ _ hQ => hQ _ _ _ _ hm (fun _ h => by cases h)
  defEqCore_sound := fun _ _ a b a' b' T _ _ hm hda hdb haT hQ => hQ _ _ _ _ hm fun _ hdec => by
    obtain ⟨rfl, rfl⟩ := of_decide_eq_true hdec
    rcases hda with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
    · cases h
    · rcases hdb with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
      · cases h
      · exact haT
      · cases h
    · cases h
  whnf_sound := fun _ _ _ _ _ _ _ hm _ _ hQ => hQ _ _ _ _ hm (fun h => by cases h)
  lkWhnf_sound := fun _ e e' A _ _ hm hd hT hQ => hQ _ _ hm fun hne => by
    by_cases hty : e = nvHTy
    · subst hty; rw [ite_eq_left rfl]; exact ⟨e', hd, hT⟩
    · rw [ite_eq_right hty] at hne; exact (hne rfl).elim
  whnfCore_sound := fun _ _ e e' A _ _ m Q hm hd hT hQ => by
    change Q (if e = nvHApp then (true, nvHApp, 0#32, ())
      else if e = nvHVal then (true, nvHVal, 0#32, ()) else (false, 0#64, 13#32, ())) m
    by_cases ha : e = nvHApp
    · subst ha; rw [ite_eq_left rfl]; exact hQ _ _ _ _ hm fun _ => ⟨e', hd, hT⟩
    · rw [ite_eq_right ha]
      by_cases hv : e = nvHVal
      · subst hv; rw [ite_eq_left rfl]; exact hQ _ _ _ _ hm fun _ => ⟨e', hd, hT⟩
      · rw [ite_eq_right hv]; exact hQ _ _ _ _ hm fun h => by cases h
  mapFind_whnf_sound := fun _ _ _ _ _ _ _ _ _ hm _ _ hQ => hQ _ _ hm (fun _ h0 => absurd rfl h0)
  accel_sound := fun _ _ _ _ _ _ hm _ _ hQ => hQ _ _ hm (fun h => absurd rfl h)
  reduceNat_sound := fun _ _ _ _ _ _ _ hm _ _ hQ => hQ _ _ _ _ _ hm (fun _ h => by cases h)
  unfoldDef_sound := fun _ e e' A _ _ hm hd hT hQ => hQ _ _ hm fun hne => by
    by_cases ha : e = nvHApp
    · subst ha; rw [ite_eq_left rfl]
      rcases hd with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
      · cases h
      · cases h
      · exact ⟨nvPropIdValV, Or.inl ⟨rfl, rfl⟩, hT⟩
    · rw [ite_eq_right ha] at hne; exact (hne rfl).elim
  quotRec_sound := fun _ _ _ _ _ _ _ hm _ hq => by cases hq
  inductRec_sound := fun _ _ _ _ _ _ _ _ _ hm _ hQ => hQ _ _ _ _ _ hm (fun _ h => by cases h)

/-- **Concrete Non-Vacuity Witness 4 (`nv_tc_is_def_eq_unit_like_sound`):** genuinely instantiates
`lk_tc_is_def_eq_unit_like_sound_isDefEq` (stepping through BOTH `lk_tc_is_def_eq_unit_like.body`
and `lean__tc_is_def_eq_unit_like.body`!) on the real closed environment `envEq` (`nv_eq_wf.closed`)
at concrete memory `(nvMemBytes 5#64).At nvTc` (`tc->fuel = 5#64`) with `nvPropIdValE : nvPropIdTyE`
(a real `Prop`-typed unit-like type)! -/
theorem nv_tc_is_def_eq_unit_like_sound (X : XPost) :
    Func.wp (envWithImpl nvΓ lean__tc_is_def_eq_unit_like) lk_tc_is_def_eq_unit_like.body
      (nvTc, nvHVal, nvHVal, ()) ((nvMemBytes 5#64).At nvTc)
      (fun (res, ()) m' => nvTcInv 5 m' ∧
        (res = 1#32 → ∃ t' s' T1, TrExprS envEq {} [] .empty nvPropIdValE t' ∧
          TrExprS envEq {} [] .empty nvPropIdValE s' ∧ envEq.IsDefEq 0 [] t' s' T1)) X :=
  lk_tc_is_def_eq_unit_like_sound_isDefEq nv_tc_concrete_callee_sound nv_eq_wf.closed
    (nv_tc_mem_inv 5#64) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)

/-- **Concrete Non-Vacuity Witness 5 (`nv_tc_whnf_sound_nonzero_fuel`):** genuinely instantiates
`lk_tc_whnf_sound_isDefEq` (stepping through BOTH `lk_tc_whnf.body` and `lean__tc_whnf.body`!) on
the real closed environment `envEq` at **concrete non-zero fuel `fl = 5#64 > 0`**
(`(nvMemBytes 5#64).At nvTc`, `nvTcInv 5`), entering the `while (true)` loop on `nvLetE`
(`tag = 8#32`, `LK_EXPR_LETE`), taking a real `unfold_definition` step that decrements `tc->fuel`
(`5#64 → 4#64`), and preserving `envEq.IsDefEq 0 [] nvPropIdValV r' nvPropIdTyV`! -/
theorem nv_tc_whnf_sound_nonzero_fuel (X : XPost) :
    Func.wp (envWithImpl nvΓ lean__tc_whnf) lk_tc_whnf.body (nvTc, nvHApp, ())
      ((nvMemBytes 5#64).At nvTc)
      (fun (r, ()) m' => nvTcInv 5 m' ∧
        (r ≠ 0#64 → ∃ r', nvDenV r r' ∧ envEq.IsDefEq 0 [] nvPropIdValV r' nvPropIdTyV)) X :=
  lk_tc_whnf_sound_isDefEq nv_tc_concrete_callee_sound (nv_tc_mem_inv 5#64)
    (Or.inr (Or.inr ⟨rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    nvLet_tr nvPropIdVal_hasType
    (fun _ _ hd htr => by
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · cases htr
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩))

end

private theorem lkTcCoreWp2_std3_bundle : True := by
  let _ := @lkTcCoreRecMod_checkCyclic; let _ := @lkTcCoreRecMod_fns_wf
  let _ := @lkTcCoreRecMod_moduleRecOk; let _ := @lkTcCoreRecMod_sound_rec
  let _ := @lkTcCoreRecMod_sound_rec_unfold; let _ := @lk_tc_infer_sound_trTyping
  let _ := @lk_tc_check_sound_trTyping; let _ := @lk_tc_infer_type_core_mvar_rejected
  let _ := @lk_tc_ensure_sort_sound_hasType; let _ := @lk_tc_ensure_type_sound_hasType
  let _ := @lk_tc_is_prop_sound_prop; let _ := @lk_tc_is_def_eq_proof_irrel_sound_isDefEq
  let _ := @lk_tc_is_def_eq_unit_like_sound_isDefEq; let _ := @lk_tc_is_def_eq_sound_isDefEq
  let _ := @lk_tc_whnf_sound_isDefEq; let _ := @lk_tc_reduce_recursor_sound_isDefEq
  let _ := @lkTcCoreWpCert; let _ := @nv_tc_dispatch_sort_concrete
  let _ := @nv_tc_dispatch_mvar_concrete; let _ := @nv_tc_ensure_sort_concrete
  let _ := @nv_tc_is_def_eq_unit_like_sound; let _ := @nv_tc_whnf_sound_nonzero_fuel
  trivial

#assert_std3 lkTcCoreWp2_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
