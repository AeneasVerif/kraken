/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.MainLinkGen
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp3
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Wave 4e Phase 2 `Env/InductiveNested` 25/25 `ModuleOkRoInd` Closure (`Env/InductiveNestedWp4`)

Architecture-isolated (`0` ISA imports, `0` `Accel/` imports, `XPost := False`, `<= std3`, `0`
`sorry`) FrameCalc V2.10 WP proofs closing the final `5` uncertified `Env/InductiveNested`
`c0++1` functions and composing the closed `25/25` `ModuleOkRoInd` certificate over
`lkIndNested_fns`:
- `lean__elim_nested_inductive_result__restore_nested_step`,
- `lean__elim_nested_inductive_result__restore_nested`,
- `lean__elim_nested_inductive_result__process_rec`,
- `lean__elim_nested_inductive_result__post_checks` (genuine `Func.wpRoInd` with `3` `callInd`s),
- `lean__env_add_inductive`,
plus closed `25/25` `ModuleOkRoInd`, concrete finite `Mem 64` non-vacuity witnesses (`nv_*`),
unified `LkIndNestedWp2Cert`, and `#assert_std3`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp4

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open scoped LeanQbe.T.FC

-- Architecture & Accel isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / Accel imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "Env.InductiveNestedWp4 leaked forbidden imports: {bad.toList}"

local macro "pure_ops" : tactic =>
  `(tactic| repeat first
      | apply wp_add64 | apply wp_sub64 | apply wp_mul64
      | apply wp_shl64_1 | apply wp_shl64_4 | apply wp_shl64
      | apply wp_shl32 | apply wp_or32 | apply wp_trunc64_32)

local macro "cstep1" hsub:ident hs:ident v:ident : tactic =>
  `(tactic| (pure_ops; refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨$v, ⟨⟩⟩ _ $hs))

local macro "cstep0" hsub:ident hs:ident : tactic =>
  `(tactic| ((repeat apply wp_add64); refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨⟩ _ $hs))

local macro "cdec" hsub:ident hs:ident : tactic =>
  `(tactic| (apply wp_cDec $hsub; exact $hs; clear $hs; rintro _ _ $hs))

local macro "cdec_many" hsub:ident hs:ident : tactic =>
  `(tactic| ((try dsimp +zetaDelta only [cDecMany] at $hs:ident); repeat cdec $hsub $hs))

local macro "cstepE" hsub:ident hs:ident ok:ident v:ident err:ident : tactic =>
  `(tactic| ((repeat apply wp_add64); refine wp_cCall $hsub $hs ?_
             clear $hs; rintro ⟨$ok, $v, $err, ⟨⟩⟩ _ $hs))

local macro "cstepOE" hsub:ident hs:ident ok:ident hv:ident v:ident err:ident : tactic =>
  `(tactic| ((repeat apply wp_add64); refine wp_cCall $hsub $hs ?_
             clear $hs; rintro ⟨$ok, $hv, $v, $err, ⟨⟩⟩ _ $hs))

local macro "cstepV" hsub:ident hs:ident ok:ident err:ident : tactic =>
  `(tactic| ((repeat apply wp_add64); refine wp_cCall $hsub $hs ?_
             clear $hs; rintro ⟨$ok, $err, ⟨⟩⟩ _ $hs))

local macro "cstepOpt" hsub:ident hs:ident hv:ident v:ident : tactic =>
  `(tactic| ((repeat apply wp_add64); refine wp_cCall $hsub $hs ?_
             clear $hs; rintro ⟨$hv, $v, ⟨⟩⟩ _ $hs))

local macro "mrd" hs:ident v:ident : tactic =>
  `(tactic| ((repeat first | apply wp_add64 | apply wp_mul64 | apply wp_shl64_4); first
      | (refine wp_mRd64 $hs (hk := ?_); clear $hs; intro $v $hs)
      | (refine wp_mRd32 $hs (hk := ?_); clear $hs; intro $v $hs)))

local macro "mwr" hs:ident : tactic =>
  `(tactic| ((repeat first | apply wp_add64 | apply wp_mul64 | apply wp_shl64_4); first
      | (refine wp_mWr64 $hs (hk := ?_); clear $hs; intro _ $hs)
      | (refine wp_mWr32 $hs (hk := ?_); clear $hs; intro _ $hs)))

local macro "err_dtor" : tactic =>
  `(tactic| (refine wp_jnz_f rfl ?_; apply wp_err_dtor; rotate_left; exact rfl; intro _))

local macro "ok_move" : tactic =>
  `(tactic| (refine wp_jnz_t rfl ?_; apply wp_move_ok; rotate_left; exact rfl; intro _))

/-! ## 1. `restore_nested_step`, `restore_nested`, `process_rec` (`3` Functions) -/

public section

/-- Constructor-head branch of `elim_nested_inductive_result::restore_nested_step`. -/
@[expose] def lkRestoreNestedStepCtor (Γc : Env)
    (rt st ctx e fnNm auxI aIdx2 : BitVec 64) (Q : Post tExpOE) (m : Mem 64) : Prop :=
  cCall1 Γc "lk_ind_objvec_new" t1 i64 (rt, ()) (fun args m1 =>
    if args = 0#64 then Q (false, false, 0#64, 1#32, ()) m1
    else
      cCall1 Γc "lk_ind_get_app_args" t3 i64 (rt, e, args, ()) (fun ga m2 =>
        if ga = 0#64 then cDelVec Γc rt args (fun m' => Q (false, false, 0#64, 1#32, ()) m') m2
        else
          mRd64 (args + 8#64) (fun aSz =>
          mRd64 (st + 136#64) (fun pSz m3 =>
            if aSz.ult pSz = true then
              cDelVec Γc rt args (fun m' => Q (false, false, 0#64, 17#32, ()) m') m3
            else
              mRd64 (st + 8#64) (fun pool2 =>
              mRd64 (st + 152#64) (fun neD =>
              mRd64 (neD + aIdx2 * 8#64) (fun ne =>
              mRd64 (st + 136#64) (fun pSz2 =>
              mRd64 (st + 128#64) (fun pD =>
              cCall1 Γc "lk_expr_abstract" t5 i64 (rt, pool2, ne, pSz2, pD, ()) (fun abs m4 =>
                if abs = 0#64 then
                  cDelVec Γc rt args (fun m' => Q (false, false, 0#64, 1#32, ()) m') m4
                else
                  mRd64 (ctx + 16#64) (fun fv1 =>
                  mRd64 (fv1 + 8#64) (fun fvSz =>
                  mRd64 (ctx + 16#64) (fun fv2 =>
                  mRd64 fv2 (fun fvD =>
                  cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, abs, fvSz, fvD, ())
                    (fun iExpr m5 =>
                      if iExpr = 0#64 then
                        cDec Γc rt abs (cDelVec Γc rt args
                          (fun m' => Q (false, false, 0#64, 1#32, ()) m')) m5
                      else
                        cCall1 Γc "lk_ind_objvec_new" t1 i64 (rt, ()) (fun iArgs m6 =>
                          if iArgs = 0#64 then
                            cDecMany Γc rt [iExpr, abs] (cDelVec Γc rt args
                              (fun m' => Q (false, false, 0#64, 1#32, ()) m')) m6
                          else
                            let clI (ec : BitVec 32) (m' : Mem 64) : Prop :=
                              cDelVec Γc rt iArgs (cDecMany Γc rt [iExpr, abs] (cDelVec Γc rt args
                                (fun m'' => Q (false, false, 0#64, ec, ()) m''))) m'
                            cCall1 Γc "lk_ind_get_app_args" t3 i64 (rt, iExpr, iArgs, ())
                              (fun iFn m7 =>
                                if iFn = 0#64 then clI 1#32 m7
                                else cTag Γc iFn (fun iTag m8 =>
                                  if iTag ≠ 4#32 then clI 17#32 m8
                                  else
                                    mRd64 (st + 8#64) (fun pool3 =>
                                    cGet Γc iFn 0#32 (fun iNm =>
                                    cCall1 Γc "lk_name_replace_prefix" t5 i64
                                      (rt, pool3, fnNm, auxI, iNm, ()) (fun cNm m9 =>
                                        if cNm = 0#64 then clI 1#32 m9
                                        else
                                          cGet Γc iFn 1#32 (fun iLvls =>
                                          cInc Γc iLvls (cCall1 Γc "lk_expr_mk_const" t3 i64
                                            (rt, cNm, iLvls, ()) (fun c0 m10 =>
                                              if c0 = 0#64 then cDec Γc rt 1#64 (clI 1#32) m10
                                              else
                                                mRd64 (iArgs + 8#64) (fun iaSz =>
                                                mRd64 iArgs (fun iaD =>
                                                cCall1 Γc "lk_ind_mk_app_n" t4 i64
                                                  (rt, c0, iaSz, iaD, ()) (fun res m11 =>
                                                    if res = 0#64 then
                                                      cDecMany Γc rt [1#64, 1#64] (clI 1#32) m11
                                                    else
                                                      mRd64 (args + 8#64) (fun aSz2 =>
                                                      mRd64 (st + 136#64) (fun pSz3 m12 =>
                                                        let extra := aSz2 - pSz3
                                                        let retOk (out : BitVec 64) (m' : Mem 64) :=
                                                          cDecMany Γc rt [1#64, 1#64]
                                                            (cDelVec Γc rt iArgs
                                                              (cDecMany Γc rt [iExpr, abs]
                                                                (cDelVec Γc rt args (fun m'' =>
                                                                  Q (true, true, out, 0#32, ())
                                                                    m'')))) m'
                                                        if (0#64 : BitVec 64).ult extra = true then
                                                          mRd64 args (fun aD =>
                                                          mRd64 (st + 136#64) (fun pSz4 =>
                                                          cCall1 Γc "lk_ind_mk_app_n" t4 i64
                                                            (rt, res, extra, aD + pSz4 * 8#64, ())
                                                            (fun res2 m13 =>
                                                              if res2 = 0#64 then
                                                                cDecMany Γc rt [1#64, 1#64, 1#64]
                                                                  (clI 1#32) m13
                                                              else cDec Γc rt 1#64 (retOk res2)
                                                                m13))) m12
                                                        else retOk res m12)) m11))) m10)))
                                          m9))) m8) m7) m6) m5))))) m4)))))) m3)) m2) m1) m

/-- Fallthrough body of `elim_nested_inductive_result::restore_nested_step` after aux-rec check. -/
@[expose] def lkRestoreNestedStepBody (Γc : Env) (rt st ctx e : BitVec 64)
    (Q : Post tExpOE) (m : Mem 64) : Prop :=
  cCall1 Γc "lk_expr_get_app_fn" t1 i64 (e, ()) (fun fn =>
  cTag Γc fn (fun ft m1 =>
    if ft ≠ 4#32 then Q (true, false, 0#64, 0#32, ()) m1
    else
      cGet Γc fn 0#32 (fun fnNm =>
      cCall Γc "lean__elim_nested_inductive_result__find_aux_idx" t3 tOpt64 (rt, st, fnNm, ())
        (fun (hasA, aIdx, ()) m2 =>
          if hasA = true then
            cCall1 Γc "lk_ind_objvec_new" t1 i64 (rt, ()) (fun args m3 =>
              if args = 0#64 then Q (false, false, 0#64, 1#32, ()) m3
              else
                cCall1 Γc "lk_ind_get_app_args" t3 i64 (rt, e, args, ()) (fun ga m4 =>
                  if ga = 0#64 then
                    cDelVec Γc rt args (fun m5 => Q (false, false, 0#64, 1#32, ()) m5) m4
                  else
                    mRd64 (args + 8#64) (fun aSz =>
                    mRd64 (st + 136#64) (fun pSz m5 =>
                      if aSz.ult pSz = true then
                        cDelVec Γc rt args (fun m6 => Q (false, false, 0#64, 17#32, ()) m6) m5
                      else
                        mRd64 (st + 8#64) (fun pool =>
                        mRd64 (st + 152#64) (fun neD =>
                        mRd64 (neD + aIdx * 8#64) (fun ne =>
                        mRd64 (st + 136#64) (fun pSz2 =>
                        mRd64 (st + 128#64) (fun pD =>
                        cCall1 Γc "lk_expr_abstract" t5 i64 (rt, pool, ne, pSz2, pD, ())
                          (fun abs m6 =>
                            if abs = 0#64 then
                              cDelVec Γc rt args (fun m7 => Q (false, false, 0#64, 1#32, ()) m7) m6
                            else
                              mRd64 (ctx + 16#64) (fun fv1 =>
                              mRd64 (fv1 + 8#64) (fun fvSz =>
                              mRd64 (ctx + 16#64) (fun fv2 =>
                              mRd64 fv2 (fun fvD =>
                              cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, abs, fvSz, fvD, ())
                                (fun res m7 =>
                                  if res = 0#64 then
                                    cDec Γc rt abs (cDelVec Γc rt args
                                      (fun m8 => Q (false, false, 0#64, 1#32, ()) m8)) m7
                                  else
                                    mRd64 (args + 8#64) (fun aSz2 =>
                                    mRd64 (st + 136#64) (fun pSz3 m8 =>
                                      let extra := aSz2 - pSz3
                                      let retOk (out : BitVec 64) (m9 : Mem 64) : Prop :=
                                        cDec Γc rt abs (cDelVec Γc rt args
                                          (fun m10 => Q (true, true, out, 0#32, ()) m10)) m9
                                      if (0#64 : BitVec 64).ult extra = true then
                                        mRd64 args (fun aD =>
                                        mRd64 (st + 136#64) (fun pSz4 =>
                                        cCall1 Γc "lk_ind_mk_app_n" t4 i64
                                          (rt, res, extra, aD + pSz4 * 8#64, ()) (fun res2 m9 =>
                                            if res2 = 0#64 then
                                              cDecMany Γc rt [1#64, abs] (cDelVec Γc rt args
                                                (fun m10 => Q (false, false, 0#64, 1#32, ()) m10))
                                                m9
                                            else cDec Γc rt 1#64 (retOk res2) m9))) m8
                                      else retOk res m8)) m7))))) m6)))))) m5)) m4) m3) m2
          else
            mRd64 (st + 8#64) (fun pool =>
            mRd64 (ctx + 8#64) (fun auxEnv =>
            cCall1 Γc "lk_env_find_rt" t4 i64 (rt, pool, auxEnv, fnNm, ()) (fun ci m3 =>
              if ci = 0#64 then Q (true, false, 0#64, 0#32, ()) m3
              else
                cCall1 Γc "lk_cinfo_is_ctor" t1 i32 (ci, ()) (fun isC m4 =>
                  if isC = 0#32 then Q (true, false, 0#64, 0#32, ()) m4
                  else
                    cCall1 Γc "lk_cinfo_val" t1 i64 (ci, ()) (fun cv =>
                    cCall1 Γc "lk_ctor_val_induct" t1 i64 (cv, ()) (fun auxI =>
                    cCall Γc "lean__elim_nested_inductive_result__find_aux_idx" t3 tOpt64
                      (rt, st, auxI, ()) (fun (hasA2, aIdx2, ()) m5 =>
                        if hasA2 = false then Q (true, false, 0#64, 0#32, ()) m5
                        else lkRestoreNestedStepCtor Γc rt st ctx e fnNm auxI aIdx2 Q m5)))
                      m4) m3))) m2)) m1)) m

/-- Exact exit-free WP contract for `elim_nested_inductive_result::restore_nested_step`. -/
@[expose] def lkRestoreNestedStepSpec (Γc : Env) : Spec t4 tExpOE :=
  fun (rt, st, ctx, e, ()) m Q _ =>
    let kBody := lkRestoreNestedStepBody Γc rt st ctx e Q
    mRd32 (ctx + 24#64) (fun isRec m1 =>
      if isRec ≠ 0#32 then
        cTag Γc e (fun tag m2 =>
          if tag = 4#32 then
            cGet Γc e 0#32 (fun nm =>
            cCall Γc "lean__elim_nested_inductive_result__find_aux_rec_idx" t3 tOpt64
              (rt, st, nm, ()) (fun (hasIdx, idx, ()) m3 =>
                if hasIdx = true then
                  mRd64 (st + 248#64) (fun d =>
                  mRd64 (d + idx * 8#64) (fun newNm =>
                  cInc Γc newNm (cGet Γc e 1#32 (fun lvls =>
                  cInc Γc lvls (cCall1 Γc "lk_expr_mk_const" t3 i64 (rt, newNm, lvls, ())
                    (fun r m4 =>
                      if r = 0#64 then Q (false, false, 0#64, 1#32, ()) m4
                      else Q (true, true, r, 0#32, ()) m4)))))) m3
                else kBody m3)) m2
          else kBody m2) m1
      else kBody m1) m

theorem lean__elim_nested_inductive_result__restore_nested_step_wp (Γ Γc : Env)
    (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkRestoreNestedStepSpec Γc xs m Q X →
      Func.wp Γ lean__elim_nested_inductive_result__restore_nested_step.body xs m Q X := by
  dsimp [lean__elim_nested_inductive_result__restore_nested_step]
  rintro ⟨rt, st, ctx, e, ⟨⟩⟩ m Q X hs
  unfold Func.wp lean__elim_nested_inductive_result__restore_nested_step_body
  dsimp only [lkRestoreNestedStepSpec] at hs
  refine wp_join_0 (α := Unit) (fun _ => lkRestoreNestedStepBody Γc rt st ctx e Q)
    (fun _ _ _ hB => ?_) (fun _ hJb => ?_)
  rotate_left
  · mrd hs isRec; apply wp_ne32; by_cases hir : isRec ≠ 0#32
    · rw [ite_eq_left hir] at hs; refine wp_jnz_t (by simp [hir]) ?_
      cstep1 hsub hs tag; apply wp_eq32; by_cases ht4 : tag = 4#32
      · rw [ite_eq_left ht4] at hs; refine wp_jnz_t (by simp [ht4]) ?_
        cstep1 hsub hs nm; cstepOpt hsub hs hasIdx idx; cases hasIdx
        · simp only [Bool.false_eq_true, ↓reduceIte] at hs; exact wp_jnz_f rfl (hJb () _ hs)
        simp only [↓reduceIte] at hs; refine wp_jnz_t rfl ?_
        mrd hs d; mrd hs newNm; cstep0 hsub hs; cstep1 hsub hs lvls; cstep0 hsub hs
        refine wp_try_adopt_step hsub hs
          (fun _ _ hs => by rw [ite_eq_left rfl] at hs; err_dtor; exact hs)
          (fun r _ _ hr hs => by rw [ite_eq_right hr] at hs; ok_move; exact hs)
      · rw [ite_eq_right ht4] at hs; exact wp_jnz_f (by simp [ht4]) (hJb () _ hs)
    · rw [ite_eq_right hir] at hs; exact wp_jnz_f (by simp [hir]) (hJb () _ hs)
  dsimp only [lkRestoreNestedStepBody] at hB
  cstep1 hsub hB fn; cstep1 hsub hB ft; apply wp_eq32
  by_cases hft : ft ≠ 4#32
  · rw [ite_eq_left hft] at hB; exact wp_jnz_f (by simp [hft]) hB
  rw [ite_eq_right hft] at hB; have h4 : ft = 4#32 := Decidable.of_not_not hft; subst h4
  refine wp_jnz_t rfl ?_; cstep1 hsub hB fnNm; cstepOpt hsub hB hasA aIdx
  cases hasA
  · simp only [Bool.false_eq_true, ↓reduceIte] at hB; refine wp_jnz_f rfl ?_
    mrd hB pool; mrd hB auxEnv; cstep1 hsub hB ci
    refine wp_join_0 (α := Unit) (fun _ m' => Q (true, false, 0#64, 0#32, ()) m')
      (fun _ _ _ h => h) fun _ hJno => ?_
    apply wp_eq64; by_cases hci : ci = 0#64
    · rw [ite_eq_left hci] at hB; exact wp_jnz_t (by simp [hci]) (hJno () _ hB)
    rw [ite_eq_right hci] at hB; refine wp_jnz_f (by simp [hci]) ?_
    cstep1 hsub hB isC; apply wp_ne32; by_cases hic : isC = 0#32
    · rw [ite_eq_left hic] at hB; exact wp_jnz_f (by simp [hic]) (hJno () _ hB)
    rw [ite_eq_right hic] at hB; refine wp_jnz_t (by simp [hic]) ?_
    cstep1 hsub hB cv; cstep1 hsub hB auxI; cstepOpt hsub hB hasA2 aIdx2
    cases hasA2
    · simp only [↓reduceIte] at hB; exact wp_jnz_f rfl (hJno () _ hB)
    simp only [Bool.true_eq_false, ↓reduceIte] at hB; refine wp_jnz_t rfl ?_; clear hJno
    dsimp only [lkRestoreNestedStepCtor] at hB
    refine wp_vec_new_group hsub hB
      (fun _ _ hB => by rw [ite_eq_left rfl] at hB; err_dtor; exact hB)
      (fun args _ _ ha0 hB => ?_)
    rw [ite_eq_right ha0] at hB; ok_move; cstep1 hsub hB ga; apply wp_eq64
    by_cases hga : ga = 0#64
    · rw [ite_eq_left hga] at hB; refine wp_jnz_t (by simp [hga]) ?_; cstep0 hsub hB; exact hB
    rw [ite_eq_right hga] at hB; refine wp_jnz_f (by simp [hga]) ?_
    mrd hB aSz; mrd hB pSz; apply wp_ult64; by_cases hlt : aSz.ult pSz = true
    · rw [ite_eq_left hlt] at hB; refine wp_jnz_t hlt ?_; cstep0 hsub hB; exact hB
    rw [ite_eq_right hlt] at hB; refine wp_jnz_f (Bool.eq_false_iff.mpr hlt) ?_
    mrd hB pool2; mrd hB neD; mrd hB ne; mrd hB pSz2; mrd hB pD
    refine wp_try_adopt_step hsub hB
      (fun _ _ hB => by rw [ite_eq_left rfl] at hB; err_dtor; cstep0 hsub hB; exact hB)
      (fun abs _ _ hab hB => ?_)
    rw [ite_eq_right hab] at hB; ok_move
    mrd hB fv1; mrd hB fvSz; mrd hB fv2; mrd hB fvD
    refine wp_try_adopt_step hsub hB
      (fun _ _ hB => by
        rw [ite_eq_left rfl] at hB; err_dtor; cdec hsub hB; cstep0 hsub hB; exact hB)
      (fun iExpr _ _ hie hB => ?_)
    rw [ite_eq_right hie] at hB; ok_move
    refine wp_vec_new_group hsub hB
      (fun _ _ hB => by
        rw [ite_eq_left rfl] at hB; err_dtor; cdec_many hsub hB; cstep0 hsub hB; exact hB)
      (fun iArgs _ _ hia hB => ?_)
    rw [ite_eq_right hia] at hB; ok_move; cstep1 hsub hB iFn; apply wp_eq64
    by_cases hif : iFn = 0#64
    · rw [ite_eq_left hif] at hB; refine wp_jnz_t (by simp [hif]) ?_
      cstep0 hsub hB; cdec_many hsub hB; cstep0 hsub hB; exact hB
    rw [ite_eq_right hif] at hB; refine wp_jnz_f (by simp [hif]) ?_
    cstep1 hsub hB iTag; apply wp_eq32; by_cases hit : iTag ≠ 4#32
    · rw [ite_eq_left hit] at hB; refine wp_jnz_f (by simp [hit]) ?_
      cstep0 hsub hB; cdec_many hsub hB; cstep0 hsub hB; exact hB
    rw [ite_eq_right hit] at hB; have hi4 : iTag = 4#32 := Decidable.of_not_not hit; subst hi4
    refine wp_jnz_t rfl ?_; mrd hB pool3; cstep1 hsub hB iNm
    refine wp_try_adopt_step hsub hB
      (fun _ _ hB => by
        rw [ite_eq_left rfl] at hB; err_dtor; cstep0 hsub hB; cdec_many hsub hB; cstep0 hsub hB
        exact hB)
      (fun cNm _ _ hcn hB => ?_)
    rw [ite_eq_right hcn] at hB; ok_move; cstep1 hsub hB iLvls; cstep0 hsub hB
    refine wp_try_adopt_step hsub hB
      (fun _ _ hB => by
        rw [ite_eq_left rfl] at hB; err_dtor; cdec hsub hB; cstep0 hsub hB
        cdec_many hsub hB; cstep0 hsub hB; exact hB)
      (fun c0 _ _ hc0 hB => ?_)
    rw [ite_eq_right hc0] at hB; ok_move; mrd hB iaSz; mrd hB iaD
    refine wp_try_adopt_step hsub hB
      (fun _ _ hB => by
        rw [ite_eq_left rfl] at hB; err_dtor; cdec_many hsub hB; cstep0 hsub hB
        cdec_many hsub hB; cstep0 hsub hB; exact hB)
      (fun res _ _ hres hB => ?_)
    rw [ite_eq_right hres] at hB; ok_move; mrd hB aSz2; mrd hB pSz3; apply wp_sub64
    refine wp_join_1a (t := i64) (fun out : BitVec 64 => out)
      (fun out m' => cDecMany Γc rt [1#64, 1#64] (cDelVec Γc rt iArgs
        (cDecMany Γc rt [iExpr, abs] (cDelVec Γc rt args
          (fun m19 => Q (true, true, out, 0#32, ()) m19)))) m')
      (fun _ out _ hO => by
        cdec_many hsub hO; cstep0 hsub hO; cdec_many hsub hO; cstep0 hsub hO; exact hO)
      fun _ hJo => ?_
    apply wp_ugt64; by_cases hex : (0#64 : BitVec 64).ult (aSz2 - pSz3) = true
    · rw [ite_eq_left hex] at hB; refine wp_jnz_t hex ?_; mrd hB aD; mrd hB pSz4; pure_ops
      refine wp_try_adopt_step hsub hB
        (fun _ _ hB => by
          rw [ite_eq_left rfl] at hB; err_dtor; cdec_many hsub hB; cstep0 hsub hB
          cdec_many hsub hB; cstep0 hsub hB; exact hB)
        (fun res2 _ _ hr2 hB => ?_)
      rw [ite_eq_right hr2] at hB; ok_move
      refine wp_move_assign hsub hB fun _ _ hB => ?_; exact hJo res2 _ hB
    · rw [ite_eq_right hex] at hB
      exact wp_jnz_f (Bool.eq_false_iff.mpr hex) (hJo res _ hB)
  · simp only [↓reduceIte] at hB; refine wp_jnz_t rfl ?_
    refine wp_vec_new_group hsub hB
      (fun _ _ hB => by rw [ite_eq_left rfl] at hB; err_dtor; exact hB)
      (fun args _ _ ha0 hB => ?_)
    rw [ite_eq_right ha0] at hB; ok_move; cstep1 hsub hB ga; apply wp_eq64
    by_cases hga : ga = 0#64
    · rw [ite_eq_left hga] at hB; refine wp_jnz_t (by simp [hga]) ?_; cstep0 hsub hB; exact hB
    rw [ite_eq_right hga] at hB; refine wp_jnz_f (by simp [hga]) ?_
    mrd hB aSz; mrd hB pSz; apply wp_ult64; by_cases hlt : aSz.ult pSz = true
    · rw [ite_eq_left hlt] at hB; refine wp_jnz_t hlt ?_; cstep0 hsub hB; exact hB
    rw [ite_eq_right hlt] at hB; refine wp_jnz_f (Bool.eq_false_iff.mpr hlt) ?_
    mrd hB pool; mrd hB neD; mrd hB ne; mrd hB pSz2; mrd hB pD
    refine wp_try_adopt_step hsub hB
      (fun _ _ hB => by rw [ite_eq_left rfl] at hB; err_dtor; cstep0 hsub hB; exact hB)
      (fun abs _ _ hab hB => ?_)
    rw [ite_eq_right hab] at hB; ok_move
    mrd hB fv1; mrd hB fvSz; mrd hB fv2; mrd hB fvD
    refine wp_try_adopt_step hsub hB
      (fun _ _ hB => by
        rw [ite_eq_left rfl] at hB; err_dtor; cdec hsub hB; cstep0 hsub hB; exact hB)
      (fun res _ _ hres hB => ?_)
    rw [ite_eq_right hres] at hB; ok_move; mrd hB aSz2; mrd hB pSz3; apply wp_sub64
    refine wp_join_1a (t := i64) (fun out : BitVec 64 => out)
      (fun out m' => cDec Γc rt abs (cDelVec Γc rt args
        (fun m10 => Q (true, true, out, 0#32, ()) m10)) m')
      (fun _ out _ hO => by cdec hsub hO; cstep0 hsub hO; exact hO) fun _ hJo => ?_
    apply wp_ugt64; by_cases hex : (0#64 : BitVec 64).ult (aSz2 - pSz3) = true
    · rw [ite_eq_left hex] at hB; refine wp_jnz_t hex ?_; mrd hB aD; mrd hB pSz4; pure_ops
      refine wp_try_adopt_step hsub hB
        (fun _ _ hB => by
          rw [ite_eq_left rfl] at hB; err_dtor; cdec_many hsub hB; cstep0 hsub hB; exact hB)
        (fun res2 _ _ hr2 hB => ?_)
      rw [ite_eq_right hr2] at hB; ok_move
      refine wp_move_assign hsub hB fun _ _ hB => ?_; exact hJo res2 _ hB
    · rw [ite_eq_right hex] at hB
      exact wp_jnz_f (Bool.eq_false_iff.mpr hex) (hJo res _ hB)

/-- Callback CPS of `elim_nested_inductive_result::restore_nested` inside `replace_tpl_all`. -/
@[expose] def lkRestoreNestedCb (Γc : Env) (rt ctx cur : BitVec 64)
    (K : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  mRd64 ctx (fun st =>
  cCall Γc "lean__elim_nested_inductive_result__restore_nested_step" t4 tExpOE
    (rt, st, ctx, cur, ()) (fun (ok, hasV, v, err, ()) m1 =>
      if ok = false then mWr32 (ctx + 28#64) err (K 2#64) m1
      else if hasV = true then cDec Γc rt 1#64 (K v) m1
      else K 0#64 m1)) m

/-- Parameter-peeling loop + `replace_tpl_all` + binder re-abstraction in `restore_nested`. -/
@[expose] def lkRestoreNestedLoop (Γc : Env) (rt st auxEnv lc fvars : BitVec 64)
    (isRec : BitVec 32) (isPi : Bool) (Q : Post tExpE) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, cur, i, m =>
    let clean (ec : BitVec 32) (m' : Mem 64) : Prop :=
      cDec Γc rt cur (cDelVec Γc rt fvars (cDelLctx Γc rt lc
        (fun m1 => Q (false, 0#64, ec, ()) m1))) m'
    mRd64 (st + 136#64) (fun np m1 =>
      i.ult np = false ∧
      cMalloc Γc rt 32#64 (fun ctx m2 =>
        if ctx = 0#64 then clean 1#32 m2
        else
          mWr64 ctx st (mWr64 (ctx + 8#64) auxEnv (mWr64 (ctx + 16#64) fvars
            (mWr32 (ctx + 24#64) isRec (mWr32 (ctx + 28#64) 0#32
              (mReplaceTplAll Γc rt cur (lkRestoreNestedCb Γc rt ctx) (fun res m3 =>
                if res = 0#64 then
                  mRd32 (ctx + 28#64) (fun ec m4 =>
                    if ec ≠ 0#32 then
                      mRd32 (ctx + 28#64) (fun ec2 => cFree Γc rt ctx (clean ec2)) m4
                    else cFree Γc rt ctx (clean 1#32) m4) m3
                else
                  let mkFn := if isPi then "lk_lctx_mk_pi" else "lk_lctx_mk_lambda"
                  mRd64 (fvars + 8#64) (fun fSz =>
                  mRd64 fvars (fun fD =>
                  mLctxMkBinder Γc mkFn rt lc fSz fD res
                    (fun ec => cDec Γc rt res (cFree Γc rt ctx (clean ec)))
                    (fun out => cDec Γc rt res (cFree Γc rt ctx (cDec Γc rt cur
                      (cDelVec Γc rt fvars (cDelLctx Γc rt lc
                        (fun m4 => Q (true, out, 0#32, ()) m4)))))))) m3)))))) m2) m1) m
  | n + 1, cur, i, m =>
    let clean (ec : BitVec 32) (m' : Mem 64) : Prop :=
      cDec Γc rt cur (cDelVec Γc rt fvars (cDelLctx Γc rt lc
        (fun m1 => Q (false, 0#64, ec, ()) m1))) m'
    mRd64 (st + 136#64) (fun np m1 =>
      i.ult np = true ∧
      cTag Γc cur (fun tag m2 =>
        if tag = 6#32 ∨ tag = 7#32 then
          cGet Γc cur 0#32 (fun bn =>
          cGet Γc cur 1#32 (fun bd =>
          cCall1 Γc "lk_expr_binder_info" t1 i32 (cur, ()) (fun bi =>
          cCall1 Γc "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] i64
            (rt, lc, st + 32#64, bn, bd, bi, ()) (fun fv m3 =>
              if fv = 0#64 then clean 1#32 m3
              else
                cCall1 Γc "lk_ind_objvec_push_owned" t3 i32 (rt, fvars, fv, ()) (fun okP m4 =>
                  if okP = 0#32 then cDec Γc rt 1#64 (clean 1#32) m4
                  else
                    cGet Γc cur 2#32 (fun body =>
                    cCall1 Γc "lk_expr_instantiate1" t3 i64 (rt, body, fv, ()) (fun nxt m5 =>
                      if nxt = 0#64 then cDec Γc rt 1#64 (clean 1#32) m5
                      else cDecMany Γc rt [cur, 1#64]
                        (lkRestoreNestedLoop Γc rt st auxEnv lc fvars isRec isPi Q n nxt
                          (i + 1#64)) m5)) m4) m3)))) m2
        else clean 17#32 m2) m1) m

/-- Exact exit-free WP contract for `elim_nested_inductive_result::restore_nested`. -/
@[expose] def lkRestoreNestedSpec (Γc : Env) : Spec [i64, i64, i64, i64, i32] tExpE :=
  fun (rt, st, e, auxEnv, isRec, ()) m Q _ =>
    mRd64 (st + 8#64) (fun pool =>
    cMalloc Γc rt 24#64 (fun lc m1 =>
      if lc = 0#64 then Q (false, 0#64, 1#32, ()) m1
      else
        cCall0 Γc "lk_lctx_init" t2 (lc, pool, ()) (fun m2 =>
          cCall1 Γc "lk_ind_objvec_new" t1 i64 (rt, ()) (fun fvars m3 =>
            if fvars = 0#64 then
              cDelLctx Γc rt lc (fun m4 => Q (false, 0#64, 1#32, ()) m4) m3
            else
              cTag Γc e (fun t0 =>
              cInc Γc e (fun m4 =>
                ∃ fuel : Nat,
                  lkRestoreNestedLoop Γc rt st auxEnv lc fvars isRec (decide (t0 = 7#32))
                    Q fuel e 0#64 m4)) m3) m2) m1)) m

theorem lean__elim_nested_inductive_result__restore_nested_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkRestoreNestedSpec Γc xs m Q X →
      Func.wp Γ lean__elim_nested_inductive_result__restore_nested.body xs m Q X := by
  dsimp [lean__elim_nested_inductive_result__restore_nested]
  rintro ⟨rt, st, e, auxEnv, isRec, ⟨⟩⟩ m Q X hs
  unfold Func.wp lean__elim_nested_inductive_result__restore_nested_body
  dsimp only [lkRestoreNestedSpec] at hs
  mrd hs pool
  refine wp_lctx_new1 hsub hs (fun _ _ hs => by err_dtor; exact hs) (fun lc _ _ _ hs => ?_)
  ok_move
  refine wp_vec_new_group hsub hs
    (fun _ _ hs => by rw [ite_eq_left rfl] at hs; err_dtor; cstep0 hsub hs; exact hs)
    (fun fvars _ _ hfv hs => ?_)
  rw [ite_eq_right hfv] at hs; ok_move
  cstep1 hsub hs t0; apply wp_eq32; cstep0 hsub hs; rcases hs with ⟨fuel, hL0⟩
  let isPi := decide (t0 = 7#32)
  refine wp_while_1 (ts := t2) (α := Nat × BitVec 64 × BitVec 64)
    (fun s => (s.2.1, s.2.2, ())) (fun s => s.1)
    (fun s m' => lkRestoreNestedLoop Γc rt st auxEnv lc fvars isRec isPi Q s.1 s.2.1 s.2.2 m')
    (fun _L hL => hL (fuel, e, 0#64) _ hL0) fun _L ⟨n, cur, i⟩ _ hInv ih => ?_
  cases n with
  | zero =>
    clear ih; dsimp only [lkRestoreNestedLoop] at hInv; mrd hInv np
    rcases hInv with ⟨hF, hInv⟩; apply wp_ult64; refine wp_jnz_f hF ?_
    refine wp_raw_alloc_group hsub hInv
      (fun _ _ hInv => by
        rw [ite_eq_left rfl] at hInv; err_dtor; cdec hsub hInv; cstep0 hsub hInv; cstep0 hsub hInv
        exact hInv)
      (fun ctx _ _ hc0 hInv => ?_)
    rw [ite_eq_right hc0] at hInv; ok_move
    mwr hInv; mwr hInv; mwr hInv; mwr hInv; mwr hInv
    let clean (ec : BitVec 32) (m' : Mem 64) : Prop :=
      cDec Γc rt cur (cDelVec Γc rt fvars (cDelLctx Γc rt lc
        (fun m1 => Q (false, 0#64, ec, ()) m1))) m'
    refine wp_join_1a (t := i64) (fun res : BitVec 64 => res)
      (fun res m3 =>
        if res = 0#64 then
          mRd32 (ctx + 28#64) (fun ec m4 =>
            if ec ≠ 0#32 then mRd32 (ctx + 28#64) (fun ec2 => cFree Γc rt ctx (clean ec2)) m4
            else cFree Γc rt ctx (clean 1#32) m4) m3
        else
          let mkFn := if isPi then "lk_lctx_mk_pi" else "lk_lctx_mk_lambda"
          mRd64 (fvars + 8#64) (fun fSz => mRd64 fvars (fun fD =>
            mLctxMkBinder Γc mkFn rt lc fSz fD res
              (fun ec => cDec Γc rt res (cFree Γc rt ctx (clean ec)))
              (fun out => cDec Γc rt res (cFree Γc rt ctx (cDec Γc rt cur
                (cDelVec Γc rt fvars (cDelLctx Γc rt lc
                  (fun m4 => Q (true, out, 0#32, ()) m4)))))))) m3)
      (fun _ res _ hR => ?_) (fun kOut hKout => ?_)
    · apply wp_eq64; by_cases hr0 : res = 0#64
      · rw [ite_eq_left hr0] at hR; refine wp_jnz_t (by simp [hr0]) ?_
        refine wp_join_1a (t := i32) (fun ec : BitVec 32 => ec)
          (fun ec m' => cFree Γc rt ctx (clean ec) m')
          (fun _ ec _ hF => by
            cstep0 hsub hF; cdec hsub hF; cstep0 hsub hF; cstep0 hsub hF; exact hF)
          fun _ hJec => ?_
        mrd hR ec; apply wp_ne32; by_cases hec : ec ≠ 0#32
        · rw [ite_eq_left hec] at hR; refine wp_jnz_t (by simp [hec]) ?_
          mrd hR ec2; exact hJec ec2 _ hR
        · rw [ite_eq_right hec] at hR; exact wp_jnz_f (by simp [hec]) (hJec 1#32 _ hR)
      rw [ite_eq_right hr0] at hR; refine wp_jnz_f (by simp [hr0]) ?_
      cases hpi : isPi
      · rw [hpi] at hR; simp only [Bool.false_eq_true, ↓reduceIte] at hR
        refine wp_jnz_f hpi ?_; mrd hR fSz; mrd hR fD
        refine wp_ind_lctx_mk_group hsub hR
          (fun ec _ _ hE => by
            err_dtor; cdec hsub hE; cstep0 hsub hE; cdec hsub hE; cstep0 hsub hE; cstep0 hsub hE
            exact hE)
          (fun out _ _ _ hO => by
            ok_move; cdec hsub hO; cstep0 hsub hO; cdec hsub hO; cstep0 hsub hO; cstep0 hsub hO
            exact hO)
      · rw [hpi] at hR; simp only [↓reduceIte] at hR
        refine wp_jnz_t hpi ?_; mrd hR fSz; mrd hR fD
        refine wp_ind_lctx_mk_group hsub hR
          (fun ec _ _ hE => by
            err_dtor; cdec hsub hE; cstep0 hsub hE; cdec hsub hE; cstep0 hsub hE; cstep0 hsub hE
            exact hE)
          (fun out _ _ _ hO => by
            ok_move; cdec hsub hO; cstep0 hsub hO; cdec hsub hO; cstep0 hsub hO; cstep0 hsub hO
            exact hO)
    · apply wp_replace_tpl_all hsub; · exact hInv
      · exact hKout
      intro stRep K m' J hCb hJ
      dsimp only [lkRestoreNestedCb] at hCb
      mrd hCb st'; cstepOE hsub hCb ok hasV v err
      cases ok
      · simp only [↓reduceIte] at hCb; refine wp_jnz_f rfl ?_; mwr hCb
        refine wp_join_0 (α := Unit) (fun _ => K 2#64) (fun _ _ _ h => hJ 2#64 _ h) fun _ hJd => ?_
        exact wp_jnz_f rfl (hJd () _ hCb)
      simp only [Bool.true_eq_false, ↓reduceIte] at hCb; refine wp_jnz_t rfl ?_
      refine wp_join_1 (ts := tExpOE) (fun s : Bool × Bool × BitVec 64 × BitVec 32 =>
          (s.1, s.2.1, s.2.2.1, s.2.2.2, ()))
        (fun s m'' => s = (false, false, 0#64, 0#32) ∧
          (if hasV = true then cDec Γc rt 1#64 (K v) m'' else K 0#64 m''))
        (fun _ _ _ ⟨rfl, hH⟩ => ?_)
        (fun _ hJm => wp_jnz_t rfl (hJm (false, false, 0#64, 0#32) _ ⟨rfl, hCb⟩))
      cases hasV
      · simp only [Bool.false_eq_true, ↓reduceIte] at hH; refine wp_jnz_f rfl ?_
        refine wp_join_0 (α := Unit) (fun _ => K 0#64) (fun _ _ _ h => hJ 0#64 _ h) fun _ hJd => ?_
        exact wp_jnz_f rfl (hJd () _ hH)
      · simp only [↓reduceIte] at hH; refine wp_jnz_t rfl ?_; cdec hsub hH; exact hJ v _ hH
  | succ n' =>
    dsimp only [lkRestoreNestedLoop] at hInv; mrd hInv np
    rcases hInv with ⟨hT, hInv⟩; apply wp_ult64; refine wp_jnz_t hT ?_
    cstep1 hsub hInv tag
    refine wp_join_1a (t := .bool) (fun b : Bool => b)
      (fun b m2 =>
        if b then
          cGet Γc cur 0#32 (fun bn => cGet Γc cur 1#32 (fun bd =>
          cCall1 Γc "lk_expr_binder_info" t1 i32 (cur, ()) (fun bi =>
          cCall1 Γc "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] i64
            (rt, lc, st + 32#64, bn, bd, bi, ()) (fun fv m3 =>
              if fv = 0#64 then cDec Γc rt cur (cDelVec Γc rt fvars (cDelLctx Γc rt lc
                (fun m' => Q (false, 0#64, 1#32, ()) m'))) m3
              else cCall1 Γc "lk_ind_objvec_push_owned" t3 i32 (rt, fvars, fv, ()) (fun okP m4 =>
                if okP = 0#32 then cDec Γc rt 1#64 (cDec Γc rt cur (cDelVec Γc rt fvars
                  (cDelLctx Γc rt lc (fun m' => Q (false, 0#64, 1#32, ()) m')))) m4
                else cGet Γc cur 2#32 (fun body =>
                  cCall1 Γc "lk_expr_instantiate1" t3 i64 (rt, body, fv, ()) (fun nxt m5 =>
                    if nxt = 0#64 then cDec Γc rt 1#64 (cDec Γc rt cur (cDelVec Γc rt fvars
                      (cDelLctx Γc rt lc (fun m' => Q (false, 0#64, 1#32, ()) m')))) m5
                    else cDecMany Γc rt [cur, 1#64]
                      (lkRestoreNestedLoop Γc rt st auxEnv lc fvars isRec isPi Q n' nxt
                        (i + 1#64)) m5)) m4) m3)))) m2
        else cDec Γc rt cur (cDelVec Γc rt fvars (cDelLctx Γc rt lc
          (fun m' => Q (false, 0#64, 17#32, ()) m'))) m2)
      (fun _ b _ hB => ?_) (fun _ hJb => ?_)
    rotate_left
    · clear ih; apply wp_eq32; by_cases h6 : tag = 6#32
      · rw [ite_eq_left (Or.inl h6)] at hInv; exact wp_jnz_t (by simp [h6]) (hJb true _ hInv)
      refine wp_jnz_f (by simp [h6]) ?_; apply wp_eq32; by_cases h7 : tag = 7#32
      · rw [ite_eq_left (Or.inr h7)] at hInv; exact wp_jnz_t (by simp [h7]) (hJb true _ hInv)
      rw [ite_eq_right (by intro h; rcases h with h | h <;> contradiction)] at hInv
      exact wp_jnz_f (by simp [h7]) (hJb false _ hInv)
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hB; clear ih; refine wp_jnz_f rfl ?_
      cdec hsub hB; cstep0 hsub hB; cstep0 hsub hB; exact hB
    simp only [↓reduceIte] at hB; refine wp_jnz_t rfl ?_
    apply wp_add64; cstep1 hsub hB bn; cstep1 hsub hB bd; cstep1 hsub hB bi
    refine wp_try_adopt_step hsub hB
      (fun _ _ hB => by
        clear ih; rw [ite_eq_left rfl] at hB; err_dtor
        cdec hsub hB; cstep0 hsub hB; cstep0 hsub hB; exact hB)
      (fun fv _ _ hfv hB => ?_)
    rw [ite_eq_right hfv] at hB; ok_move
    refine wp_join_1 (ts := tExpV) (fun s : Bool × BitVec 32 => (s.1, s.2, ()))
      (fun s m' => (s = (false, 1#32) ∧ cDec Γc rt 1#64 (cDec Γc rt cur (cDelVec Γc rt fvars
          (cDelLctx Γc rt lc (fun m1 => Q (false, 0#64, 1#32, ()) m1)))) m') ∨
        (s = (true, 0#32) ∧ cGet Γc cur 2#32 (fun body =>
          cCall1 Γc "lk_expr_instantiate1" t3 i64 (rt, body, fv, ()) (fun nxt m5 =>
            if nxt = 0#64 then cDec Γc rt 1#64 (cDec Γc rt cur (cDelVec Γc rt fvars
              (cDelLctx Γc rt lc (fun m1 => Q (false, 0#64, 1#32, ()) m1)))) m5
            else cDecMany Γc rt [cur, 1#64]
              (lkRestoreNestedLoop Γc rt st auxEnv lc fvars isRec isPi Q n' nxt
                (i + 1#64)) m5)) m'))
      (fun _ ⟨okPc, _⟩ _ hPc => ?_) (fun _ hJPc => ?_)
    rotate_left
    · clear ih; cstep1 hsub hB okP; apply wp_eq32; by_cases hp : okP = 0#32
      · rw [ite_eq_left hp] at hB
        exact wp_jnz_t (by simp [hp]) (hJPc (false, 1#32) _ (Or.inl ⟨rfl, hB⟩))
      · rw [ite_eq_right hp] at hB
        exact wp_jnz_f (by simp [hp]) (hJPc (true, 0#32) _ (Or.inr ⟨rfl, hB⟩))
    rcases hPc with ⟨hEq, hE⟩ | ⟨hEq, hO⟩
    · cases hEq; clear ih; refine wp_jnz_f rfl ?_
      cdec hsub hE; cdec hsub hE; cstep0 hsub hE; cstep0 hsub hE; exact hE
    cases hEq; refine wp_jnz_t rfl ?_; cstep1 hsub hO body
    refine wp_try_adopt_step hsub hO
      (fun _ _ hO => by
        clear ih; rw [ite_eq_left rfl] at hO; err_dtor
        cdec hsub hO; cdec hsub hO; cstep0 hsub hO; cstep0 hsub hO; exact hO)
      (fun nxt _ _ hnx hO => ?_)
    rw [ite_eq_right hnx] at hO; ok_move; dsimp only [cDecMany] at hO
    refine wp_move_assign hsub hO fun _ _ hO => ?_
    apply wp_add64; cdec hsub hO
    exact ih (n', nxt, i + 1#64) _ (Nat.lt_succ_self n') hO

/-- Recursor-rule rewriting loop of `elim_nested_inductive_result::process_rec`. -/
@[expose] def lkProcessRecRulesLoop (Γc : Env)
    (rt st auxEnv origAll newRecNm ci newTy rv newRules : BitVec 64) (hasIdx : Bool)
    (Q : Post tExpV) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, rs, m =>
    (rs = 0#64 ∨ isTaggedScalar rs = true) ∧
    mRd64 (st + 8#64) (fun pool2 =>
    mRd64 (st + 16#64) (fun env2 =>
    cCall1 Γc "lk_env_contains" t3 i32 (pool2, env2, newRecNm, ()) (fun cont m1 =>
      if cont ≠ 0#32 then
        cDelVec Γc rt newRules (cDec Γc rt newTy (fun m2 => Q (false, 4#32, ()) m2)) m1
      else
        mRd64 newRules (fun nrD =>
        mRd64 (newRules + 8#64) (fun nrSz =>
        cCall1 Γc "lk_ind_vec_to_list" t3 i64 (rt, nrD, nrSz, ()) (fun rList m2 =>
          if rList = 0#64 then
            cDelVec Γc rt newRules (cDec Γc rt newTy (fun m3 => Q (false, 1#32, ()) m3)) m2
          else
            cInc Γc newRecNm (cCall1 Γc "lk_cinfo_lparams" t1 i64 (ci, ()) (fun lps =>
            cInc Γc lps (cCall1 Γc "lk_cval_mk" t4 i64 (rt, newRecNm, lps, newTy, ()) (fun cv m3 =>
              if cv = 0#64 then
                cDec Γc rt rList (cDelVec Γc rt newRules (cDec Γc rt 1#64
                  (fun m4 => Q (false, 1#32, ()) m4))) m3
              else
                cCall1 Γc "lk_rec_val_nparams" t1 i64 (rv, ()) (fun np =>
                cCall1 Γc "lk_rec_val_nindices" t1 i64 (rv, ()) (fun ni =>
                cCall1 Γc "lk_rec_val_nmotives" t1 i64 (rv, ()) (fun nm =>
                cCall1 Γc "lk_rec_val_nminors" t1 i64 (rv, ()) (fun nmi =>
                mFlag Γc "lk_rec_val_k" rv (fun f0 =>
                mFlag Γc "lk_rec_val_is_unsafe" rv (fun f1 =>
                  let flags := f0 ||| (f1 <<< (1 : Nat))
                  cInc Γc np (cInc Γc ni (cInc Γc nm (cInc Γc origAll
                    (cCall1 Γc "lk_rec_val_mk" t6 i64 (rt, cv, origAll, np, ni, nm, ())
                      (fun rv0 m4 =>
                        if rv0 = 0#64 then
                          cDecMany Γc rt [1#64, rList] (cDelVec Γc rt newRules (cDec Γc rt 1#64
                            (fun m5 => Q (false, 1#32, ()) m5))) m4
                        else
                          cInc Γc nmi (cCall1 Γc "lk_rec_val_finish" [i64, i64, i64, i64, i32] i64
                            (rt, rv0, nmi, rList, flags, ()) (fun rv1 m5 =>
                              if rv1 = 0#64 then
                                cDecMany Γc rt [1#64, 1#64, 1#64] (cDelVec Γc rt newRules
                                  (cDec Γc rt 1#64 (fun m6 => Q (false, 1#32, ()) m6))) m5
                              else
                                cCall1 Γc "lk_cinfo_mk_rec" t2 i64 (rt, rv1, ()) (fun newCi m6 =>
                                  if newCi = 0#64 then
                                    cDecMany Γc rt [1#64, 1#64, 1#64, 1#64] (cDelVec Γc rt newRules
                                      (cDec Γc rt 1#64 (fun m7 => Q (false, 1#32, ()) m7))) m6
                                  else
                                    cCall Γc "lean__elim_nested_inductive_result__add_const_tracked"
                                      t4 tExpV (rt, st, newCi, newRecNm, ()) (fun (okA, errA, ())
                                      m7 =>
                                        if okA = false then
                                          cDecMany Γc rt [newCi, 1#64, 1#64, 1#64, 1#64]
                                            (cDelVec Γc rt newRules (cDec Γc rt 1#64
                                              (fun m8 => Q (false, errA, ()) m8))) m7
                                        else
                                          cCall1 Γc "lk_ind_objvec_push_borrowed" t3 i32
                                            (rt, st + 272#64, newRecNm, ()) (fun okP m8 =>
                                              cDecMany Γc rt [newCi, 1#64, 1#64, 1#64, 1#64]
                                                (cDelVec Γc rt newRules (cDec Γc rt 1#64 (fun m9 =>
                                                  if okP = 0#32 then Q (false, 1#32, ()) m9
                                                  else Q (true, 0#32, ()) m9))) m8) m7) m6) m5))
                            m4))))))))))) m3)))) m2))) m1))) m
  | n + 1, rs, m =>
    rs ≠ 0#64 ∧ isTaggedScalar rs = false ∧
    cCall1 Γc "lk_list_head" t1 i64 (rs, ()) (fun rule =>
    cCall1 Γc "lk_rec_rule_rhs" t1 i64 (rule, ()) (fun rhs0 =>
    cCall Γc "lean__elim_nested_inductive_result__restore_nested" [i64, i64, i64, i64, i32] tExpE
      (rt, st, rhs0, auxEnv, 1#32, ()) (fun (okR, newRhs, errR, ()) m1 =>
        if okR = false then
          cDelVec Γc rt newRules (cDec Γc rt newTy (fun m2 => Q (false, errR, ()) m2)) m1
        else
          cCall1 Γc "lk_rec_rule_ctor" t1 i64 (rule, ()) (fun c0 m2 =>
            let kCtor (newCtor : BitVec 64) (m3 : Mem 64) : Prop :=
              cCall1 Γc "lk_rec_rule_nfields" t1 i64 (rule, ()) (fun nf =>
              cInc Γc nf (cCall1 Γc "lk_rec_rule_mk" t4 i64 (rt, newCtor, nf, newRhs, ())
                (fun nr m4 =>
                  if nr = 0#64 then
                    cDecMany Γc rt [1#64, 1#64] (cDelVec Γc rt newRules (cDec Γc rt newTy
                      (fun m5 => Q (false, 1#32, ()) m5))) m4
                  else
                    cCall1 Γc "lk_ind_objvec_push_owned" t3 i32 (rt, newRules, nr, ())
                      (fun okP m5 =>
                        if okP = 0#32 then
                          cDecMany Γc rt [1#64, 1#64, 1#64] (cDelVec Γc rt newRules
                            (cDec Γc rt newTy
                            (fun m6 => Q (false, 1#32, ()) m6))) m5
                        else
                          cCall1 Γc "lk_list_tail" t1 i64 (rs, ()) (fun rs' =>
                            cDecMany Γc rt [1#64, 1#64, 1#64]
                              (lkProcessRecRulesLoop Γc rt st auxEnv origAll newRecNm ci newTy rv
                                newRules hasIdx Q n rs')) m5) m4))) m3
            if hasIdx then
              cCall Γc "lean__elim_nested_inductive_result__restore_constructor_name" t4 tExpE
                (rt, st, auxEnv, c0, ()) (fun (okC, c1, errC, ()) m3 =>
                  if okC = false then
                    cDecMany Γc rt [1#64, newRhs] (cDelVec Γc rt newRules (cDec Γc rt newTy
                      (fun m4 => Q (false, errC, ()) m4))) m3
                  else cDec Γc rt 1#64 (kCtor c1) m3) m2
            else cInc Γc c0 (cDec Γc rt 1#64 (kCtor c0)) m2) m1))) m

/-- Exact exit-free WP contract for `elim_nested_inductive_result::process_rec`. -/
@[expose] def lkProcessRecSpec (Γc : Env) : Spec t5 tExpV :=
  fun (rt, st, auxEnv, auxRecNm, origAll, ()) m Q _ =>
    cCall Γc "lean__elim_nested_inductive_result__find_aux_rec_idx" t3 tOpt64 (rt, st, auxRecNm, ())
      (fun (hasIdx, idx, ()) m1 =>
        let kNm (newRecNm : BitVec 64) (m2 : Mem 64) : Prop :=
          mRd64 (st + 8#64) (fun pool =>
          cCall1 Γc "lk_env_find_rt" t4 i64 (rt, pool, auxEnv, auxRecNm, ()) (fun ci m3 =>
            if ci = 0#64 then Q (false, 17#32, ()) m3
            else
              cCall1 Γc "lk_cinfo_is_rec" t1 i32 (ci, ()) (fun isR m4 =>
                if isR = 0#32 then Q (false, 17#32, ()) m4
                else
                  cCall1 Γc "lk_cinfo_type" t1 i64 (ci, ()) (fun rty0 =>
                  cCall Γc "lean__elim_nested_inductive_result__restore_nested"
                    [i64, i64, i64, i64, i32] tExpE (rt, st, rty0, auxEnv, 1#32, ())
                    (fun (okT, newTy, errT, ()) m5 =>
                      if okT = false then Q (false, errT, ()) m5
                      else
                        cCall1 Γc "lk_cinfo_val" t1 i64 (ci, ()) (fun rv =>
                        cCall1 Γc "lk_ind_objvec_new" t1 i64 (rt, ()) (fun newRules m6 =>
                          if newRules = 0#64 then
                            cDec Γc rt newTy (fun m7 => Q (false, 1#32, ()) m7) m6
                          else
                            cCall1 Γc "lk_rec_val_rules" t1 i64 (rv, ()) (fun rs0 m7 =>
                              ∃ fuel : Nat,
                                lkProcessRecRulesLoop Γc rt st auxEnv origAll newRecNm ci newTy rv
                                  newRules hasIdx Q fuel rs0 m7) m6)) m5)) m4) m3)) m2
        if hasIdx then
          mRd64 (st + 248#64) (fun d => mRd64 (d + idx * 8#64) (fun nm => kNm nm)) m1
        else kNm auxRecNm m1) m

theorem lean__elim_nested_inductive_result__process_rec_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkProcessRecSpec Γc xs m Q X →
      Func.wp Γ lean__elim_nested_inductive_result__process_rec.body xs m Q X := by
  dsimp [lean__elim_nested_inductive_result__process_rec]
  rintro ⟨rt, st, auxEnv, auxRecNm, origAll, ⟨⟩⟩ m Q X hs
  unfold Func.wp lean__elim_nested_inductive_result__process_rec_body
  dsimp only [lkProcessRecSpec] at hs
  cstepOpt hsub hs hasIdx idx
  refine wp_join_1a (t := i64) (fun nm : BitVec 64 => nm)
    (fun newRecNm m2 =>
      mRd64 (st + 8#64) (fun pool =>
      cCall1 Γc "lk_env_find_rt" t4 i64 (rt, pool, auxEnv, auxRecNm, ()) (fun ci m3 =>
        if ci = 0#64 then Q (false, 17#32, ()) m3
        else cCall1 Γc "lk_cinfo_is_rec" t1 i32 (ci, ()) (fun isR m4 =>
          if isR = 0#32 then Q (false, 17#32, ()) m4
          else cCall1 Γc "lk_cinfo_type" t1 i64 (ci, ()) (fun rty0 =>
            cCall Γc "lean__elim_nested_inductive_result__restore_nested"
              [i64, i64, i64, i64, i32] tExpE (rt, st, rty0, auxEnv, 1#32, ())
              (fun (okT, newTy, errT, ()) m5 =>
                if okT = false then Q (false, errT, ()) m5
                else cCall1 Γc "lk_cinfo_val" t1 i64 (ci, ()) (fun rv =>
                  cCall1 Γc "lk_ind_objvec_new" t1 i64 (rt, ()) (fun newRules m6 =>
                    if newRules = 0#64 then
                      cDec Γc rt newTy (fun m7 => Q (false, 1#32, ()) m7) m6
                    else cCall1 Γc "lk_rec_val_rules" t1 i64 (rv, ()) (fun rs0 m7 =>
                      ∃ fuel : Nat, lkProcessRecRulesLoop Γc rt st auxEnv origAll newRecNm ci newTy
                        rv newRules hasIdx Q fuel rs0 m7) m6)) m5)) m4) m3)) m2)
    (fun _ newRecNm _ hN => ?_) (fun _ hJnm => ?_)
  rotate_left
  · cases hasIdx
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs; exact wp_jnz_f rfl (hJnm auxRecNm _ hs)
    · simp only [↓reduceIte] at hs; refine wp_jnz_t rfl ?_; mrd hs d; mrd hs nm; exact hJnm nm _ hs
  mrd hN pool; cstep1 hsub hN ci; apply wp_eq64
  by_cases hci : ci = 0#64
  · rw [ite_eq_left hci] at hN; exact wp_jnz_t (by simp [hci]) hN
  rw [ite_eq_right hci] at hN; refine wp_jnz_f (by simp [hci]) ?_
  cstep1 hsub hN isR; apply wp_ne32; by_cases hir : isR = 0#32
  · rw [ite_eq_left hir] at hN; exact wp_jnz_f (by simp [hir]) hN
  rw [ite_eq_right hir] at hN; refine wp_jnz_t (by simp [hir]) ?_
  cstep1 hsub hN rty0; cstepE hsub hN okT newTy errT
  cases okT
  · simp only [↓reduceIte] at hN; err_dtor; exact hN
  simp only [Bool.true_eq_false, ↓reduceIte] at hN; ok_move
  cstep1 hsub hN rv
  refine wp_vec_new_group hsub hN
    (fun _ _ hN => by rw [ite_eq_left rfl] at hN; err_dtor; cdec hsub hN; exact hN)
    (fun newRules _ _ hnr hN => ?_)
  rw [ite_eq_right hnr] at hN; ok_move; cstep1 hsub hN rs0; rcases hN with ⟨fuel, hL0⟩
  refine wp_while_1 (ts := t1) (α := Nat × BitVec 64) (fun s => (s.2, ())) (fun s => s.1)
    (fun s m' => lkProcessRecRulesLoop Γc rt st auxEnv origAll newRecNm ci newTy rv newRules
      hasIdx Q s.1 s.2 m')
    (fun _L hL => hL (fuel, rs0) _ hL0) fun _L ⟨n, rs⟩ _ hInv ih => ?_
  cases n with
  | zero =>
    clear ih; rcases hInv with ⟨hnil, hInv⟩
    refine wp_is_cons (b := false) hnil fun _ => ?_; refine wp_jnz_f rfl ?_
    mrd hInv pool2; mrd hInv env2; cstep1 hsub hInv cont; apply wp_ne32
    by_cases hc : cont ≠ 0#32
    · rw [ite_eq_left hc] at hInv; refine wp_jnz_t (by simp [hc]) ?_
      cstep0 hsub hInv; cdec hsub hInv; exact hInv
    rw [ite_eq_right hc] at hInv; refine wp_jnz_f (by simp [hc]) ?_
    mrd hInv nrD; mrd hInv nrSz
    refine wp_try_adopt_step hsub hInv
      (fun _ _ hInv => by
        rw [ite_eq_left rfl] at hInv; err_dtor; cstep0 hsub hInv; cdec hsub hInv; exact hInv)
      (fun rList _ _ hrl hInv => ?_)
    rw [ite_eq_right hrl] at hInv; ok_move
    cstep0 hsub hInv; cstep1 hsub hInv lps; cstep0 hsub hInv
    refine wp_try_adopt_step hsub hInv
      (fun _ _ hInv => by
        rw [ite_eq_left rfl] at hInv; err_dtor
        cdec hsub hInv; cstep0 hsub hInv; cdec hsub hInv; exact hInv)
      (fun cv _ _ hcv hInv => ?_)
    rw [ite_eq_right hcv] at hInv; ok_move
    cstep1 hsub hInv np; cstep1 hsub hInv ni; cstep1 hsub hInv nm; cstep1 hsub hInv nmi
    refine wp_jflag hsub hInv fun _ f0 _ hInv => ?_
    refine wp_jflag hsub hInv fun _ f1 _ hInv => ?_; pure_ops
    cstep0 hsub hInv; cstep0 hsub hInv; cstep0 hsub hInv; cstep0 hsub hInv
    refine wp_try_adopt_step hsub hInv
      (fun _ _ hInv => by
        rw [ite_eq_left rfl] at hInv; err_dtor
        cdec_many hsub hInv; cstep0 hsub hInv; cdec hsub hInv; exact hInv)
      (fun rv0 _ _ hrv0 hInv => ?_)
    rw [ite_eq_right hrv0] at hInv; ok_move; cstep0 hsub hInv
    refine wp_try_adopt_step hsub hInv
      (fun _ _ hInv => by
        rw [ite_eq_left rfl] at hInv; err_dtor
        cdec_many hsub hInv; cstep0 hsub hInv; cdec hsub hInv; exact hInv)
      (fun rv1 _ _ hrv1 hInv => ?_)
    rw [ite_eq_right hrv1] at hInv; ok_move
    refine wp_try_adopt_step hsub hInv
      (fun _ _ hInv => by
        rw [ite_eq_left rfl] at hInv; err_dtor
        cdec_many hsub hInv; cstep0 hsub hInv; cdec hsub hInv; exact hInv)
      (fun newCi _ _ hnc hInv => ?_)
    rw [ite_eq_right hnc] at hInv; ok_move
    cstepV hsub hInv okA errA; cases okA
    · simp only [↓reduceIte] at hInv; refine wp_jnz_f rfl ?_
      cdec_many hsub hInv; cstep0 hsub hInv; cdec hsub hInv; exact hInv
    simp only [Bool.true_eq_false, ↓reduceIte] at hInv; refine wp_jnz_t rfl ?_
    cstep1 hsub hInv okP; apply wp_eq32; by_cases hp : okP = 0#32
    · refine wp_jnz_t (by simp [hp]) ?_; cdec_many hsub hInv; cstep0 hsub hInv; cdec hsub hInv
      rw [ite_eq_left hp] at hInv; exact hInv
    · refine wp_jnz_f (by simp [hp]) ?_; cdec_many hsub hInv; cstep0 hsub hInv; cdec hsub hInv
      rw [ite_eq_right hp] at hInv; exact hInv
  | succ n' =>
    rcases hInv with ⟨hne, hns, hInv⟩
    refine wp_is_cons (b := true) ⟨hne, hns⟩ fun _ => ?_; refine wp_jnz_t rfl ?_
    cstep1 hsub hInv rule; cstep1 hsub hInv rhs0; cstepE hsub hInv okR newRhs errR
    cases okR
    · simp only [↓reduceIte] at hInv; clear ih; err_dtor
      cstep0 hsub hInv; cdec hsub hInv; exact hInv
    simp only [Bool.true_eq_false, ↓reduceIte] at hInv; ok_move; cstep1 hsub hInv c0
    refine wp_join_1a (t := i64) (fun nc : BitVec 64 => nc)
      (fun newCtor m3 =>
        cCall1 Γc "lk_rec_rule_nfields" t1 i64 (rule, ()) (fun nf =>
        cInc Γc nf (cCall1 Γc "lk_rec_rule_mk" t4 i64 (rt, newCtor, nf, newRhs, ()) (fun nr m4 =>
          if nr = 0#64 then
            cDecMany Γc rt [1#64, 1#64] (cDelVec Γc rt newRules (cDec Γc rt newTy
              (fun m5 => Q (false, 1#32, ()) m5))) m4
          else cCall1 Γc "lk_ind_objvec_push_owned" t3 i32 (rt, newRules, nr, ()) (fun okP m5 =>
            if okP = 0#32 then
              cDecMany Γc rt [1#64, 1#64, 1#64] (cDelVec Γc rt newRules (cDec Γc rt newTy
                (fun m6 => Q (false, 1#32, ()) m6))) m5
            else cCall1 Γc "lk_list_tail" t1 i64 (rs, ()) (fun rs' =>
              cDecMany Γc rt [1#64, 1#64, 1#64] (lkProcessRecRulesLoop Γc rt st auxEnv origAll
                newRecNm ci newTy rv newRules hasIdx Q n' rs')) m5) m4))) m3)
      (fun _ newCtor _ hK => ?_) (fun _ hJnc => ?_)
    rotate_left
    · clear ih; cases hasIdx
      · simp only [Bool.false_eq_true, ↓reduceIte] at hInv; refine wp_jnz_f rfl ?_
        cstep0 hsub hInv; refine wp_move_assign hsub hInv fun _ _ hInv => ?_; exact hJnc c0 _ hInv
      · simp only [↓reduceIte] at hInv; refine wp_jnz_t rfl ?_; cstepE hsub hInv okC c1 errC
        cases okC
        · simp only [↓reduceIte] at hInv; err_dtor; cdec_many hsub hInv; cstep0 hsub hInv
          cdec hsub hInv; exact hInv
        simp only [Bool.true_eq_false, ↓reduceIte] at hInv; ok_move
        refine wp_move_assign hsub hInv fun _ _ hInv => ?_; exact hJnc c1 _ hInv
    cstep1 hsub hK nf; cstep0 hsub hK
    refine wp_try_adopt_step hsub hK
      (fun _ _ hK => by
        clear ih; rw [ite_eq_left rfl] at hK; err_dtor
        cdec_many hsub hK; cstep0 hsub hK; cdec hsub hK; exact hK)
      (fun nr _ _ hnr hK => ?_)
    rw [ite_eq_right hnr] at hK; ok_move
    refine wp_join_1 (ts := tExpV) (fun s : Bool × BitVec 32 => (s.1, s.2, ()))
      (fun s m' => (s = (false, 1#32) ∧ cDecMany Γc rt [1#64, 1#64, 1#64] (cDelVec Γc rt newRules
          (cDec Γc rt newTy (fun m6 => Q (false, 1#32, ()) m6))) m') ∨
        (s = (true, 0#32) ∧ cCall1 Γc "lk_list_tail" t1 i64 (rs, ()) (fun rs' =>
          cDecMany Γc rt [1#64, 1#64, 1#64] (lkProcessRecRulesLoop Γc rt st auxEnv origAll
            newRecNm ci newTy rv newRules hasIdx Q n' rs')) m'))
      (fun _ ⟨okPc, _⟩ _ hPc => ?_) (fun _ hJPc => ?_)
    rotate_left
    · clear ih; cstep1 hsub hK okP; apply wp_eq32; by_cases hp : okP = 0#32
      · rw [ite_eq_left hp] at hK
        exact wp_jnz_t (by simp [hp]) (hJPc (false, 1#32) _ (Or.inl ⟨rfl, hK⟩))
      · rw [ite_eq_right hp] at hK
        exact wp_jnz_f (by simp [hp]) (hJPc (true, 0#32) _ (Or.inr ⟨rfl, hK⟩))
    rcases hPc with ⟨hEq, hE⟩ | ⟨hEq, hO⟩
    · cases hEq; clear ih; refine wp_jnz_f rfl ?_
      cdec_many hsub hE; cstep0 hsub hE; cdec hsub hE; exact hE
    · cases hEq; refine wp_jnz_t rfl ?_; cstep1 hsub hO rs'; cdec_many hsub hO
      exact ih (n', rs') _ (Nat.lt_succ_self n') hO

/-! ## 2. `post_checks` (`Func.wpRoInd` Indirect TC Checks) & `lean__env_add_inductive` -/

/-- `wpRoInd` version of `wp_while_1` for `post_checks`. -/
theorem wpRoInd_while_1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {ts rs : List Ty} {α : Type}
    (vals : α → Tup Val ts) (mfun : α → Nat) (Inv : α → Mem 64 → Prop)
    {Q : Post rs} {X : XPost} {m0 : Mem 64}
    {blk : Tup Cont [ts] → Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (hentry : ∀ (L : Cont ts), (∀ a m, Inv a m → L (vals a) m) →
      wpRoInd ro Γ Ψ Q X (entry (L, ())) m0)
    (hstep : ∀ (L : Cont ts) (a : α) (m : Mem 64), Inv a m →
      (∀ a' m', mfun a' < mfun a → Inv a' m' → L (vals a') m') →
      wpRoInd ro Γ Ψ Q X (blk (L, ()) (vals a)) m) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) (fun J => .cons (blk J) .nil) entry) m0 :=
  wpRoInd_while_record_memN vals mfun Inv hentry hstep

/-- `wpRoInd` single-block join combinator. -/
theorem wpRoInd_join_1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {ts rs : List Ty} {α : Type}
    (vals : α → Tup Val ts) (Inv : α → Mem 64 → Prop)
    {Q : Post rs} {X : XPost} {m0 : Mem 64}
    {blk : Tup Cont [ts] → Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (hbody : ∀ (J : Cont ts) (a : α) (m : Mem 64), Inv a m →
      wpRoInd ro Γ Ψ Q X (blk (J, ()) (vals a)) m)
    (hentry : ∀ (J : Cont ts), (∀ a m, Inv a m → J (vals a) m) →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m0) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) (fun J => .cons (blk J) .nil) entry) m0 :=
  wpRoInd_while_1 vals (fun _ => 0) Inv hentry fun J a m ha _ => hbody J a m ha

theorem wpRoInd_add64 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {a b : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wpRoInd ro Γ Ψ Q X (k (a.val + b.val, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (Op.mk (.add i64) (a, b, ())) k) m := h

theorem wpRoInd_mul64 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {a b : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wpRoInd ro Γ Ψ Q X (k (a.val * b.val, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (Op.mk (.mul i64) (a, b, ())) k) m := h

theorem wpRoInd_eq64 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {a b : Arg Val i64}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (h : wpRoInd ro Γ Ψ Q X (k (decide (a.val = b.val), ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (Op.mk (.eq i64) (a, b, ())) k) m := h

theorem wpRoInd_ne64 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {a b : Arg Val i64}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (h : wpRoInd ro Γ Ψ Q X (k (decide (a.val ≠ b.val), ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (Op.mk (.ne i64) (a, b, ())) k) m := h

theorem wpRoInd_ult64 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {a b : Arg Val i64}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (h : wpRoInd ro Γ Ψ Q X (k (a.val.ult b.val, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (Op.mk (.ult i64) (a, b, ())) k) m := h

theorem wpRoInd_and64 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {a b : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wpRoInd ro Γ Ψ Q X (k (a.val &&& b.val, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (Op.mk (.and i64) (a, b, ())) k) m := h

theorem wpRoInd_jnz_t {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (hc : c.val = true) (ht : wpRoInd ro Γ Ψ Q X t m) :
    wpRoInd ro Γ Ψ Q X (.jnz c t e) m :=
  ⟨fun _ => ht, fun hf => absurd (hc.symm.trans hf) (by decide)⟩

theorem wpRoInd_jnz_f {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (hc : c.val = false) (he : wpRoInd ro Γ Ψ Q X e m) :
    wpRoInd ro Γ Ψ Q X (.jnz c t e) m :=
  ⟨fun ht => absurd (hc.symm.trans ht) (by decide), fun _ => he⟩

theorem wpRoInd_mRd64 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {a : Arg Val i64} {p : BitVec 64}
    {k : BitVec 64 → Expr Val Cont rs} {K : BitVec 64 → Mem 64 → Prop} (h : mRd64 p K m)
    (heq : a.val = p := by first | rfl | exact BitVec.add_zero _)
    (hk : ∀ v, K v m → wpRoInd ro Γ Ψ Q X (k v) m) :
    wpRoInd ro Γ Ψ Q X (.load i64 a k) m := by
  rcases h with ⟨v, _, hm, hK⟩
  exact ⟨v, loadVal_roLoadMem_of_mem (heq ▸ loadVal_cell64 hm), hk v hK⟩

theorem wpRoInd_mRd32 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {a : Arg Val i64} {p : BitVec 64}
    {k : BitVec 32 → Expr Val Cont rs} {K : BitVec 32 → Mem 64 → Prop} (h : mRd32 p K m)
    (heq : a.val = p := by first | rfl | exact BitVec.add_zero _)
    (hk : ∀ v, K v m → wpRoInd ro Γ Ψ Q X (k v) m) :
    wpRoInd ro Γ Ψ Q X (.load i32 a k) m := by
  rcases h with ⟨v, _, hm, hK⟩
  exact ⟨v, loadVal_roLoadMem_of_mem (heq ▸ loadVal_cell (by decide) hm), hk v hK⟩

theorem wpRoInd_is_cons {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {xs : Arg Val i64} {b : Bool}
    {blk : Tup Cont [[.bool]] → Tup Val [.bool] → Expr Val Cont rs}
    (hb : if b then xs.val ≠ 0#64 ∧ isTaggedScalar xs.val = false
          else xs.val = 0#64 ∨ isTaggedScalar xs.val = true)
    (hbody : ∀ J : Cont [.bool], wpRoInd ro Γ Ψ Q X (blk (J, ()) (b, ())) m) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [[.bool]]) (fun J => .cons (blk J) .nil) fun J =>
      .let_ (Op.mk (.ne i64) (xs, .imm 0#64, ())) fun c1 =>
        .jnz (.var c1.1)
          (.let_ (Op.mk (.and i64) (xs, .imm 1#64, ())) fun a1 =>
            .let_ (Op.mk (.eq i64) (.var a1.1, .imm 0#64, ())) fun c2 =>
              .jnz (.var c2.1) (.jump J.1 (.imm true, ())) (.jump J.1 (.imm false, ())))
          (.jump J.1 (.imm false, ()))) m := by
  refine wpRoInd_join_1 (ts := [.bool]) (fun x : Bool => (x, ()))
    (fun x m' => x = b ∧ m' = m) (fun J _ _ ⟨rfl, rfl⟩ => hbody J) fun J hJ => ?_
  cases b
  · rcases hb with h0 | hsc
    · apply wpRoInd_ne64; exact wpRoInd_jnz_f (by simp [h0]) (hJ false m ⟨rfl, rfl⟩)
    · have hand := bv64_and1_ne_of_scalarN2 hsc
      apply wpRoInd_ne64; by_cases h0 : xs.val = 0#64
      · exact wpRoInd_jnz_f (by simp [h0]) (hJ false m ⟨rfl, rfl⟩)
      · refine wpRoInd_jnz_t (by simp [h0]) ?_; apply wpRoInd_and64; apply wpRoInd_eq64
        exact wpRoInd_jnz_f (by simp [hand]) (hJ false m ⟨rfl, rfl⟩)
  · rcases hb with ⟨hne, hns⟩; have hand := bv64_and1_eq_of_not_scalarN2 hns
    apply wpRoInd_ne64; refine wpRoInd_jnz_t (by simp [hne]) ?_
    apply wpRoInd_and64; apply wpRoInd_eq64
    exact wpRoInd_jnz_t (by simp [hand]) (hJ true m ⟨rfl, rfl⟩)

/-- Indirect `m_s.ops->check_fn(ctx, env, elctx, tl, e, lparams)` CPS check for `post_checks`. -/
@[expose] def mPostCheckInd (Γc : Env) (Ψ : CodeSpecEnv)
    (rt st elctx expr lps : BitVec 64) (errCode : BitVec 32) (Q : Post tExpV)
    (KOk : Mem 64 → Prop) (m : Mem 64) : Prop :=
  mRd64 (st + 24#64) (fun ops1 =>
  mRd64 (ops1 + 16#64) (fun checkFn =>
  mRd64 (st + 24#64) (fun ops2 =>
  mRd64 (ops2 + 48#64) (fun ctx =>
  mRd64 (st + 16#64) (fun env =>
  mRd32 (st + 92#64) (fun tl =>
  cCallInd Ψ checkFn [i64, i64, i64, i32, i64, i64] t1 (ctx, env, elctx, tl, expr, lps, ())
    (fun (r, ()) m1 =>
      if r = 0#64 then cDelLctx Γc rt elctx (fun m2 => Q (false, errCode, ()) m2) m1
      else cDec Γc rt r KOk m1))))))) m

/-- Recursor-rule `check_fn` loop inside `elim_nested_inductive_result::post_checks`. -/
@[expose] def lkPostChecksRulesLoop (Γc : Env) (Ψ : CodeSpecEnv)
    (rt st elctx rlps : BitVec 64) (Q : Post tExpV) (KDone : Mem 64 → Prop) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, rs, m => (rs = 0#64 ∨ isTaggedScalar rs = true) ∧ KDone m
  | n + 1, rs, m =>
    rs ≠ 0#64 ∧ isTaggedScalar rs = false ∧
    mRd64 (st + 24#64) (fun ops1 =>
    mRd64 (ops1 + 16#64) (fun checkFn =>
    mRd64 (st + 24#64) (fun ops2 =>
    mRd64 (ops2 + 48#64) (fun ctx =>
    mRd64 (st + 16#64) (fun env =>
    mRd32 (st + 92#64) (fun tl =>
    cCall1 Γc "lk_list_head" t1 i64 (rs, ()) (fun rule =>
    cCall1 Γc "lk_rec_rule_rhs" t1 i64 (rule, ()) (fun rhs =>
    cCallInd Ψ checkFn [i64, i64, i64, i32, i64, i64] t1 (ctx, env, elctx, tl, rhs, rlps, ())
      (fun (r, ()) m1 =>
        if r = 0#64 then cDelLctx Γc rt elctx (fun m2 => Q (false, 15#32, ()) m2) m1
        else cDec Γc rt r (cCall1 Γc "lk_list_tail" t1 i64 (rs, ()) (fun rs' =>
          lkPostChecksRulesLoop Γc Ψ rt st elctx rlps Q KDone n rs')) m1))))))))) m

/-- Recursor vector `check_fn` loop inside `elim_nested_inductive_result::post_checks`. -/
@[expose] def lkPostChecksRecsLoop (Γc : Env) (Ψ : CodeSpecEnv)
    (rt st elctx : BitVec 64) (Q : Post tExpV) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, k, m =>
    mRd64 (st + 280#64) (fun rkSz m1 =>
      k.ult rkSz = false ∧ cDelLctx Γc rt elctx (fun m2 => Q (true, 0#32, ()) m2) m1) m
  | n + 1, k, m =>
    mRd64 (st + 280#64) (fun rkSz m1 =>
      k.ult rkSz = true ∧
      mRd64 (st + 8#64) (fun pool =>
      mRd64 (st + 16#64) (fun env =>
      mRd64 (st + 272#64) (fun rkD =>
      mRd64 (rkD + k * 8#64) (fun rn =>
      cCall1 Γc "lk_env_find_rt" t4 i64 (rt, pool, env, rn, ()) (fun ci m2 =>
        if ci = 0#64 then cDelLctx Γc rt elctx (fun m3 => Q (false, 17#32, ()) m3) m2
        else
          cCall1 Γc "lk_cinfo_lparams" t1 i64 (ci, ()) (fun rlps =>
          mRd64 (st + 24#64) (fun ops1 =>
          mRd64 (ops1 + 16#64) (fun checkFn =>
          mRd64 (st + 24#64) (fun ops2 =>
          mRd64 (ops2 + 48#64) (fun ctx =>
          mRd64 (st + 16#64) (fun env2 =>
          mRd32 (st + 92#64) (fun tl =>
          cCall1 Γc "lk_cinfo_type" t1 i64 (ci, ()) (fun rty =>
          cCallInd Ψ checkFn [i64, i64, i64, i32, i64, i64] t1 (ctx, env2, elctx, tl, rty, rlps, ())
            (fun (r, ()) m3 =>
              if r = 0#64 then cDelLctx Γc rt elctx (fun m4 => Q (false, 15#32, ()) m4) m3
              else
                cDec Γc rt r (cCall1 Γc "lk_cinfo_val" t1 i64 (ci, ()) (fun rv =>
                cCall1 Γc "lk_rec_val_rules" t1 i64 (rv, ()) (fun rs0 m4 =>
                  ∃ fuelR : Nat, lkPostChecksRulesLoop Γc Ψ rt st elctx rlps Q
                    (lkPostChecksRecsLoop Γc Ψ rt st elctx Q n (k + 1#64)) fuelR rs0 m4)))
                  m3)))))))))
            m2))))) m1) m

/-- Constructor `check_fn` inner loop inside `elim_nested_inductive_result::post_checks`. -/
@[expose] def lkPostChecksCtorsLoop (Γc : Env) (Ψ : CodeSpecEnv)
    (rt st elctx lps : BitVec 64) (Q : Post tExpV) (KDone : Mem 64 → Prop) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, cs, m => (cs = 0#64 ∨ isTaggedScalar cs = true) ∧ KDone m
  | n + 1, cs, m =>
    cs ≠ 0#64 ∧ isTaggedScalar cs = false ∧
    cCall1 Γc "lk_list_head" t1 i64 (cs, ()) (fun cd =>
    cCall1 Γc "lk_ctor_decl_name" t1 i64 (cd, ()) (fun cn =>
    mRd64 (st + 8#64) (fun pool =>
    mRd64 (st + 16#64) (fun env =>
    cCall1 Γc "lk_env_find_rt" t4 i64 (rt, pool, env, cn, ()) (fun ci m1 =>
      if ci = 0#64 then cDelLctx Γc rt elctx (fun m2 => Q (false, 17#32, ()) m2) m1
      else
        mRd64 (st + 24#64) (fun ops1 =>
        mRd64 (ops1 + 16#64) (fun checkFn =>
        mRd64 (st + 24#64) (fun ops2 =>
        mRd64 (ops2 + 48#64) (fun ctx =>
        mRd64 (st + 16#64) (fun env2 =>
        mRd32 (st + 92#64) (fun tl =>
        cCall1 Γc "lk_cinfo_type" t1 i64 (ci, ()) (fun cty =>
        cCallInd Ψ checkFn [i64, i64, i64, i32, i64, i64] t1 (ctx, env2, elctx, tl, cty, lps, ())
          (fun (r, ()) m2 =>
            if r = 0#64 then cDelLctx Γc rt elctx (fun m3 => Q (false, 14#32, ()) m3) m2
            else cDec Γc rt r (cCall1 Γc "lk_list_tail" t1 i64 (cs, ()) (fun cs' =>
              lkPostChecksCtorsLoop Γc Ψ rt st elctx lps Q KDone n cs')) m2)))))))) m1))))) m

/-- Outer inductive-types loop inside `elim_nested_inductive_result::post_checks`. -/
@[expose] def lkPostChecksTypesLoop (Γc : Env) (Ψ : CodeSpecEnv)
    (rt st elctx lps : BitVec 64) (Q : Post tExpV) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, ts, m =>
    (ts = 0#64 ∨ isTaggedScalar ts = true) ∧
    ∃ fuelK : Nat, lkPostChecksRecsLoop Γc Ψ rt st elctx Q fuelK 0#64 m
  | n + 1, ts, m =>
    ts ≠ 0#64 ∧ isTaggedScalar ts = false ∧
    cCall1 Γc "lk_list_head" t1 i64 (ts, ()) (fun it =>
    cCall1 Γc "lk_indtype_ctors" t1 i64 (it, ()) (fun cs0 m1 =>
      ∃ fuelC : Nat, lkPostChecksCtorsLoop Γc Ψ rt st elctx lps Q
        (cCall1 Γc "lk_list_tail" t1 i64 (ts, ()) (fun ts' =>
          lkPostChecksTypesLoop Γc Ψ rt st elctx lps Q n ts')) fuelC cs0 m1)) m

/-- Exact exit-free `Func.wpRoInd` contract for `elim_nested_inductive_result::post_checks`. -/
@[expose] def lkPostChecksSpec (Γc : Env) (Ψ : CodeSpecEnv) : Spec t3 tExpV :=
  fun (rt, st, origDecl, ()) m Q _ =>
    cCall1 Γc "lk_decl_induct_lparams" t1 i64 (origDecl, ()) (fun lps =>
    mRd64 (st + 8#64) (fun pool =>
    cMalloc Γc rt 24#64 (fun lc m1 =>
      if lc = 0#64 then Q (false, 1#32, ()) m1
      else
        cCall0 Γc "lk_lctx_init" t2 (lc, pool, ()) (fun m2 =>
          cCall1 Γc "lk_decl_induct_types" t1 i64 (origDecl, ()) (fun ts0 m3 =>
            ∃ fuelT : Nat, lkPostChecksTypesLoop Γc Ψ rt st lc lps Q fuelT ts0 m3) m2) m1))) m

theorem lean__elim_nested_inductive_result__post_checks_wp (ro : RoState) (Γ Γc : Env)
    (Ψ : CodeSpecEnv) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkPostChecksSpec Γc Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__elim_nested_inductive_result__post_checks.body xs m Q X := by
  dsimp [lean__elim_nested_inductive_result__post_checks]
  rintro ⟨rt, st, origDecl, ⟨⟩⟩ m Q X hs
  unfold Func.wpRoInd lean__elim_nested_inductive_result__post_checks_body
  dsimp only [lkPostChecksSpec] at hs
  refine wpRoInd_cCall hsub hs ?_; rintro ⟨lps, ⟨⟩⟩ _ hs
  apply wpRoInd_add64; refine wpRoInd_mRd64 hs (hk := ?_); clear hs; intro pool hs
  refine wpRoInd_join_1 (ts := tExpE) (fun s : Bool × BitVec 64 × BitVec 32 =>
      (s.1, s.2.1, s.2.2, ()))
    (fun s m' => (s = (false, 0#64, 1#32) ∧ Q (false, 1#32, ()) m') ∨
      (s.1 = true ∧ s.2.1 ≠ 0#64 ∧ s.2.2 = 0#32 ∧
        cCall1 Γc "lk_decl_induct_types" t1 i64 (origDecl, ()) (fun ts0 m3 =>
          ∃ fuelT : Nat, lkPostChecksTypesLoop Γc Ψ rt st s.2.1 lps Q fuelT ts0 m3) m'))
    (fun _ ⟨ok, elctx, ec⟩ _ hL => ?_) (fun _ hJlc => ?_)
  rotate_left
  · refine wpRoInd_cCall hsub hs ?_; rintro ⟨raw, ⟨⟩⟩ _ hs
    apply wpRoInd_eq64; by_cases h0 : raw = 0#64
    · rw [ite_eq_left h0] at hs; subst h0
      exact wpRoInd_jnz_t rfl (hJlc (false, 0#64, 1#32) _ (Or.inl ⟨rfl, hs⟩))
    · rw [ite_eq_right h0] at hs; refine wpRoInd_jnz_f (by simp [h0]) ?_
      refine wpRoInd_cCall hsub hs ?_; rintro ⟨⟩ _ hs
      exact hJlc (true, raw, 0#32) _ (Or.inr ⟨rfl, h0, rfl, hs⟩)
  rcases hL with ⟨hEq, hE⟩ | ⟨rfl, _, rfl, hO⟩
  · cases hEq; refine wpRoInd_jnz_f rfl ?_
    refine wpRoInd_join_1 (ts := []) (fun _ : Unit => ()) (fun _ m' => Q (false, 1#32, ()) m')
      (fun _ _ _ h => h) fun _ hJd => wpRoInd_jnz_f rfl (hJd () _ hE)
  refine wpRoInd_jnz_t rfl ?_
  refine wpRoInd_join_1 (ts := tExpE) (fun s : Bool × BitVec 64 × BitVec 32 =>
      (s.1, s.2.1, s.2.2, ()))
    (fun s m' => s = (false, 0#64, 0#32) ∧
      cCall1 Γc "lk_decl_induct_types" t1 i64 (origDecl, ()) (fun ts0 m3 =>
        ∃ fuelT : Nat, lkPostChecksTypesLoop Γc Ψ rt st elctx lps Q fuelT ts0 m3) m')
    (fun _ _ _ ⟨rfl, hT⟩ => ?_)
    (fun _ hJm => wpRoInd_jnz_t rfl (hJm (false, 0#64, 0#32) _ ⟨rfl, hO⟩))
  refine wpRoInd_cCall hsub hT ?_; rintro ⟨ts0, ⟨⟩⟩ _ ⟨fuelT, hT0⟩
  refine wpRoInd_while_1 (ts := t1) (α := Nat × BitVec 64) (fun s => (s.2, ())) (fun s => s.1)
    (fun s m' => lkPostChecksTypesLoop Γc Ψ rt st elctx lps Q s.1 s.2 m')
    (fun _L hL => hL (fuelT, ts0) _ hT0) fun _L ⟨nt, ts⟩ _ hT ihT => ?_
  cases nt with
  | zero =>
    clear ihT; rcases hT with ⟨hnil, fuelK, hK0⟩
    refine wpRoInd_is_cons (b := false) hnil fun _ => ?_; refine wpRoInd_jnz_f rfl ?_
    refine wpRoInd_while_1 (ts := t1) (α := Nat × BitVec 64) (fun s => (s.2, ())) (fun s => s.1)
      (fun s m' => lkPostChecksRecsLoop Γc Ψ rt st elctx Q s.1 s.2 m')
      (fun _LK hLK => hLK (fuelK, 0#64) _ hK0) fun _LK ⟨nk, k⟩ _ hK ihK => ?_
    cases nk with
    | zero =>
      clear ihK; apply wpRoInd_add64; refine wpRoInd_mRd64 hK (hk := ?_); clear hK
      intro rkSz ⟨hF, hK⟩; apply wpRoInd_ult64; refine wpRoInd_jnz_f hF ?_
      refine wpRoInd_cCall hsub hK ?_; rintro ⟨⟩ _ hK; exact hK
    | succ nk' =>
      apply wpRoInd_add64; refine wpRoInd_mRd64 hK (hk := ?_); clear hK
      intro rkSz ⟨hT', hK⟩; apply wpRoInd_ult64; refine wpRoInd_jnz_t hT' ?_
      apply wpRoInd_add64; refine wpRoInd_mRd64 hK (hk := ?_); clear hK; intro pool2 hK
      apply wpRoInd_add64; refine wpRoInd_mRd64 hK (hk := ?_); clear hK; intro env2 hK
      apply wpRoInd_add64; refine wpRoInd_mRd64 hK (hk := ?_); clear hK; intro rkD hK
      apply wpRoInd_mul64; apply wpRoInd_add64
      refine wpRoInd_mRd64 hK (hk := ?_); clear hK; intro rn hK
      refine wpRoInd_cCall hsub hK ?_; rintro ⟨ci, ⟨⟩⟩ _ hK; apply wpRoInd_eq64
      by_cases hci : ci = 0#64
      · rw [ite_eq_left hci] at hK; clear ihK; refine wpRoInd_jnz_t (by simp [hci]) ?_
        refine wpRoInd_cCall hsub hK ?_; rintro ⟨⟩ _ hK; exact hK
      rw [ite_eq_right hci] at hK; refine wpRoInd_jnz_f (by simp [hci]) ?_
      refine wpRoInd_cCall hsub hK ?_; rintro ⟨rlps, ⟨⟩⟩ _ hK
      apply wpRoInd_add64; refine wpRoInd_mRd64 hK (hk := ?_); clear hK; intro ops1 hK
      apply wpRoInd_add64; refine wpRoInd_mRd64 hK (hk := ?_); clear hK; intro checkFn hK
      apply wpRoInd_add64; refine wpRoInd_mRd64 hK (hk := ?_); clear hK; intro ops2 hK
      apply wpRoInd_add64; refine wpRoInd_mRd64 hK (hk := ?_); clear hK; intro ctx hK
      apply wpRoInd_add64; refine wpRoInd_mRd64 hK (hk := ?_); clear hK; intro env3 hK
      apply wpRoInd_add64; refine wpRoInd_mRd32 hK (hk := ?_); clear hK; intro tl hK
      refine wpRoInd_cCall hsub hK ?_; rintro ⟨rty, ⟨⟩⟩ _ hK
      refine wpRoInd_cCallInd hK ?_; rintro ⟨r, ⟨⟩⟩ _ hK; dsimp only at hK; apply wpRoInd_eq64
      by_cases hr : r = 0#64
      · rw [ite_eq_left hr] at hK; clear ihK; refine wpRoInd_jnz_t (by simp [hr]) ?_
        refine wpRoInd_cCall hsub hK ?_; rintro ⟨⟩ _ hK; exact hK
      rw [ite_eq_right hr] at hK; refine wpRoInd_jnz_f (by simp [hr]) ?_
      refine wpRoInd_cCall hsub hK ?_; rintro _ _ hK
      refine wpRoInd_cCall hsub hK ?_; rintro ⟨rv, ⟨⟩⟩ _ hK
      refine wpRoInd_cCall hsub hK ?_; rintro ⟨rs0, ⟨⟩⟩ _ ⟨fuelR, hR0⟩
      refine wpRoInd_while_1 (ts := t1) (α := Nat × BitVec 64) (fun s => (s.2, ())) (fun s => s.1)
        (fun s m' => lkPostChecksRulesLoop Γc Ψ rt st elctx rlps Q
          (lkPostChecksRecsLoop Γc Ψ rt st elctx Q nk' (k + 1#64)) s.1 s.2 m')
        (fun _LR hLR => hLR (fuelR, rs0) _ hR0) fun _LR ⟨nr, rs⟩ _ hR ihR => ?_
      cases nr with
      | zero =>
        clear ihR; rcases hR with ⟨hnr, hNext⟩
        refine wpRoInd_is_cons (b := false) hnr fun _ => ?_; refine wpRoInd_jnz_f rfl ?_
        apply wpRoInd_add64; exact ihK (nk', k + 1#64) _ (Nat.lt_succ_self nk') hNext
      | succ nr' =>
        clear ihK; rcases hR with ⟨hre, hrs, hR⟩
        refine wpRoInd_is_cons (b := true) ⟨hre, hrs⟩ fun _ => ?_; refine wpRoInd_jnz_t rfl ?_
        apply wpRoInd_add64; refine wpRoInd_mRd64 hR (hk := ?_); clear hR; intro ops3 hR
        apply wpRoInd_add64; refine wpRoInd_mRd64 hR (hk := ?_); clear hR; intro checkFn2 hR
        apply wpRoInd_add64; refine wpRoInd_mRd64 hR (hk := ?_); clear hR; intro ops4 hR
        apply wpRoInd_add64; refine wpRoInd_mRd64 hR (hk := ?_); clear hR; intro ctx2 hR
        apply wpRoInd_add64; refine wpRoInd_mRd64 hR (hk := ?_); clear hR; intro env4 hR
        apply wpRoInd_add64; refine wpRoInd_mRd32 hR (hk := ?_); clear hR; intro tl2 hR
        refine wpRoInd_cCall hsub hR ?_; rintro ⟨rule, ⟨⟩⟩ _ hR
        refine wpRoInd_cCall hsub hR ?_; rintro ⟨rhs, ⟨⟩⟩ _ hR
        refine wpRoInd_cCallInd hR ?_; rintro ⟨rr, ⟨⟩⟩ _ hR; dsimp only at hR; apply wpRoInd_eq64
        by_cases hrr : rr = 0#64
        · rw [ite_eq_left hrr] at hR; clear ihR; refine wpRoInd_jnz_t (by simp [hrr]) ?_
          refine wpRoInd_cCall hsub hR ?_; rintro ⟨⟩ _ hR; exact hR
        rw [ite_eq_right hrr] at hR; refine wpRoInd_jnz_f (by simp [hrr]) ?_
        refine wpRoInd_cCall hsub hR ?_; rintro _ _ hR
        refine wpRoInd_cCall hsub hR ?_; rintro ⟨rs', ⟨⟩⟩ _ hR
        exact ihR (nr', rs') _ (Nat.lt_succ_self nr') hR
  | succ nt' =>
    rcases hT with ⟨hne, hns, hT⟩
    refine wpRoInd_is_cons (b := true) ⟨hne, hns⟩ fun _ => ?_; refine wpRoInd_jnz_t rfl ?_
    refine wpRoInd_cCall hsub hT ?_; rintro ⟨it, ⟨⟩⟩ _ hT
    refine wpRoInd_cCall hsub hT ?_; rintro ⟨cs0, ⟨⟩⟩ _ ⟨fuelC, hC0⟩
    refine wpRoInd_while_1 (ts := t1) (α := Nat × BitVec 64) (fun s => (s.2, ())) (fun s => s.1)
      (fun s m' => lkPostChecksCtorsLoop Γc Ψ rt st elctx lps Q
        (cCall1 Γc "lk_list_tail" t1 i64 (ts, ()) (fun ts' =>
          lkPostChecksTypesLoop Γc Ψ rt st elctx lps Q nt' ts')) s.1 s.2 m')
      (fun _LC hLC => hLC (fuelC, cs0) _ hC0) fun _LC ⟨nc, cs⟩ _ hC ihC => ?_
    cases nc with
    | zero =>
      clear ihC; rcases hC with ⟨hnc, hNext⟩
      refine wpRoInd_is_cons (b := false) hnc fun _ => ?_; refine wpRoInd_jnz_f rfl ?_
      refine wpRoInd_cCall hsub hNext ?_; rintro ⟨ts', ⟨⟩⟩ _ hNext
      exact ihT (nt', ts') _ (Nat.lt_succ_self nt') hNext
    | succ nc' =>
      clear ihT; rcases hC with ⟨hce, hcs, hC⟩
      refine wpRoInd_is_cons (b := true) ⟨hce, hcs⟩ fun _ => ?_; refine wpRoInd_jnz_t rfl ?_
      refine wpRoInd_cCall hsub hC ?_; rintro ⟨cd, ⟨⟩⟩ _ hC
      refine wpRoInd_cCall hsub hC ?_; rintro ⟨cn, ⟨⟩⟩ _ hC
      apply wpRoInd_add64; refine wpRoInd_mRd64 hC (hk := ?_); clear hC; intro pool1 hC
      apply wpRoInd_add64; refine wpRoInd_mRd64 hC (hk := ?_); clear hC; intro env1 hC
      refine wpRoInd_cCall hsub hC ?_; rintro ⟨ci, ⟨⟩⟩ _ hC; apply wpRoInd_eq64
      by_cases hci : ci = 0#64
      · rw [ite_eq_left hci] at hC; clear ihC; refine wpRoInd_jnz_t (by simp [hci]) ?_
        refine wpRoInd_cCall hsub hC ?_; rintro ⟨⟩ _ hC; exact hC
      rw [ite_eq_right hci] at hC; refine wpRoInd_jnz_f (by simp [hci]) ?_
      apply wpRoInd_add64; refine wpRoInd_mRd64 hC (hk := ?_); clear hC; intro ops1 hC
      apply wpRoInd_add64; refine wpRoInd_mRd64 hC (hk := ?_); clear hC; intro checkFn hC
      apply wpRoInd_add64; refine wpRoInd_mRd64 hC (hk := ?_); clear hC; intro ops2 hC
      apply wpRoInd_add64; refine wpRoInd_mRd64 hC (hk := ?_); clear hC; intro ctx hC
      apply wpRoInd_add64; refine wpRoInd_mRd64 hC (hk := ?_); clear hC; intro env2 hC
      apply wpRoInd_add64; refine wpRoInd_mRd32 hC (hk := ?_); clear hC; intro tl hC
      refine wpRoInd_cCall hsub hC ?_; rintro ⟨cty, ⟨⟩⟩ _ hC
      refine wpRoInd_cCallInd hC ?_; rintro ⟨r, ⟨⟩⟩ _ hC; dsimp only at hC; apply wpRoInd_eq64
      by_cases hr : r = 0#64
      · rw [ite_eq_left hr] at hC; clear ihC; refine wpRoInd_jnz_t (by simp [hr]) ?_
        refine wpRoInd_cCall hsub hC ?_; rintro ⟨⟩ _ hC; exact hC
      rw [ite_eq_right hr] at hC; refine wpRoInd_jnz_f (by simp [hr]) ?_
      refine wpRoInd_cCall hsub hC ?_; rintro _ _ hC
      refine wpRoInd_cCall hsub hC ?_; rintro ⟨cs', ⟨⟩⟩ _ hC
      exact ihC (nc', cs') _ (Nat.lt_succ_self nc') hC

/-- Rollback + RAII cleanup suffix of `lean__env_add_inductive` (`ScopedEnvRollback` + `aux_env` +
`aux_decl` + `st`). -/
@[expose] def mEnvRollback (Γc : Env) (rt pool env st auxEnv decl' : BitVec 64)
    (doErase : Bool) (res : Tup Val tExpV) (Q : Post tExpV) (m : Mem 64) : Prop :=
  let kAfter (m1 : Mem 64) : Prop :=
    cCall0 Γc "lk_nested_env_delete" t2 (rt, auxEnv, ())
      (cDec Γc rt decl' (cCall0 Γc "lk_nested_state_destroy" [i64, i32] (st, 0#32, ())
        (fun m2 => Q res m2))) m1
  if doErase then cCall0 Γc "lk_env_erase_vec" t4 (rt, pool, env, st + 296#64, ()) kAfter m
  else kAfter m

private theorem wp_rollback_ret {Γ Γc : Env} (hsub : EnvSub Γc Γ) {Q : Post tExpV} {X : XPost}
    {m : Mem 64} {rt pool env st auxEnv decl' added : Arg Val i64} {bFlag : BitVec 32}
    {okA : Arg Val .bool} {ecA : Arg Val i32}
    (hs : mEnvRollback Γc rt.val pool.val env.val st.val auxEnv.val decl'.val
      (decide (bFlag = 0#32)) (okA.val, ecA.val, ()) Q m)
    (hadd : added.val = st.val + 296#64 := by rfl) :
    wp Γ Q X (.group (sig := [[]])
      (fun _ => .cons (fun _ =>
        .call "lk_nested_env_delete" (as := t2) (bs := []) (rt, auxEnv, ()) fun _ =>
          .call "lk_dec" (as := t2) (bs := [i32]) (rt, decl', ()) fun _ =>
            .call "lk_nested_state_destroy" (as := [i64, i32]) (bs := []) (st, .imm 0#32, ())
              fun _ => .ret (okA, ecA, ())) .nil)
      fun J =>
        .let_ (Op.mk (.eq i32) (.imm bFlag, .imm 0#32, ())) fun c =>
          .jnz (.var c.1)
            (.call "lk_env_erase_vec" (as := t4) (bs := []) (rt, pool, env, added, ()) fun _ =>
              .jump J.1 ())
            (.jump J.1 ())) m := by
  dsimp only [mEnvRollback] at hs
  refine wp_join_0 (α := Unit) (fun _ =>
    cCall0 Γc "lk_nested_env_delete" t2 (rt.val, auxEnv.val, ())
      (cDec Γc rt.val decl'.val (cCall0 Γc "lk_nested_state_destroy" [i64, i32] (st.val, 0#32, ())
        (fun m2 => Q (okA.val, ecA.val, ()) m2))))
    (fun _ _ _ hA => by cstep0 hsub hA; cdec hsub hA; cstep0 hsub hA; exact hA) fun _ hJ => ?_
  apply wp_eq32; by_cases hb : bFlag = 0#32
  · simp only [hb, decide_true, ↓reduceIte] at hs; refine wp_jnz_t (by simp [hb]) ?_
    rw [← hadd] at hs; cstep0 hsub hs; exact hJ () _ hs
  · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte] at hs
    exact wp_jnz_f (by simp [hb]) (hJ () _ hs)

/-- Pass 2 aux-recursor vector loop + Pass 3 `post_checks` + commit of `lean__env_add_inductive`. -/
@[expose] def lkEnvAddIndAuxRecsLoop (Γc : Env)
    (rt pool env decl st auxEnv decl' allNms : BitVec 64)
    (Q : Post tExpV) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, ai, m =>
    mRd64 (st + 232#64) (fun sz m1 =>
      ai.ult sz = false ∧
      cCall Γc "lean__elim_nested_inductive_result__post_checks" t3 tExpV (rt, st, decl, ())
        (fun (okP, errP, ()) m2 =>
          if okP = false then
            cDec Γc rt allNms (mEnvRollback Γc rt pool env st auxEnv decl' true
              (false, errP, ()) Q) m2
          else
            mRd64 (st + 296#64) (fun addD => mRd64 (st + 304#64) (fun addSz =>
              cCall Γc "lk_env_update_clean_induct_block" t5 [i32] (rt, pool, env, addD, addSz, ())
                (fun _ => cDec Γc rt allNms
                  (mEnvRollback Γc rt pool env st auxEnv decl' false
                    (true, 0#32, ()) Q)))) m2) m1) m
  | n + 1, ai, m =>
    mRd64 (st + 232#64) (fun sz m1 =>
      ai.ult sz = true ∧
      mRd64 (st + 224#64) (fun d =>
      mRd64 (d + ai * 8#64) (fun rnm =>
      cCall Γc "lean__elim_nested_inductive_result__process_rec" t5 tExpV
        (rt, st, auxEnv, rnm, allNms, ()) (fun (okP, errP, ()) m2 =>
          if okP = false then
            cDec Γc rt allNms
              (mEnvRollback Γc rt pool env st auxEnv decl' true (false, errP, ()) Q) m2
          else lkEnvAddIndAuxRecsLoop Γc rt pool env decl st auxEnv decl' allNms Q n (ai + 1#64)
            m2))) m1) m

/-- Pass 2 constructor-restoration inner loop of `lean__env_add_inductive`. -/
@[expose] def lkEnvAddIndPass2CtorsLoop (Γc : Env)
    (rt pool env st auxEnv decl' allNms : BitVec 64) (Q : Post tExpV) (KDone : Mem 64 → Prop) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, cs, m => (cs = 0#64 ∨ isTaggedScalar cs = true) ∧ KDone m
  | n + 1, cs, m =>
    cs ≠ 0#64 ∧ isTaggedScalar cs = false ∧
    let rb (ec : BitVec 32) (m' : Mem 64) : Prop :=
      cDec Γc rt allNms (mEnvRollback Γc rt pool env st auxEnv decl' true (false, ec, ()) Q) m'
    cCall1 Γc "lk_list_head" t1 i64 (cs, ()) (fun cnm =>
    cCall1 Γc "lk_env_find_rt" t4 i64 (rt, pool, auxEnv, cnm, ()) (fun cci m1 =>
      if cci = 0#64 then rb 17#32 m1
      else
        cCall1 Γc "lk_cinfo_is_ctor" t1 i32 (cci, ()) (fun isC m2 =>
          if isC = 0#32 then rb 17#32 m2
          else
            cCall1 Γc "lk_env_contains" t3 i32 (pool, env, cnm, ()) (fun cont m3 =>
              if cont ≠ 0#32 then rb 4#32 m3
              else
                cCall1 Γc "lk_cinfo_type" t1 i64 (cci, ()) (fun cty0 =>
                cCall Γc "lean__elim_nested_inductive_result__restore_nested"
                  [i64, i64, i64, i64, i32] tExpE (rt, st, cty0, auxEnv, 0#32, ())
                  (fun (okR, newCty, errR, ()) m4 =>
                    if okR = false then rb errR m4
                    else
                      cCall1 Γc "lk_cinfo_val" t1 i64 (cci, ()) (fun cv =>
                      cCall1 Γc "lk_ctor_val_induct" t1 i64 (cv, ()) (fun cind =>
                      cCall1 Γc "lk_ctor_val_cidx" t1 i64 (cv, ()) (fun ccidx =>
                      cCall1 Γc "lk_ctor_val_nparams" t1 i64 (cv, ()) (fun cnp =>
                      cCall1 Γc "lk_ctor_val_nfields" t1 i64 (cv, ()) (fun cnf =>
                      cInc Γc cnm (cCall1 Γc "lk_cinfo_lparams" t1 i64 (cci, ()) (fun clps =>
                      cInc Γc clps (cCall1 Γc "lk_cval_mk" t4 i64 (rt, cnm, clps, newCty, ())
                        (fun ccval m5 =>
                          if ccval = 0#64 then cDec Γc rt 1#64 (rb 1#32) m5
                          else
                            cInc Γc cind (cInc Γc ccidx (cInc Γc cnp (cInc Γc cnf
                              (cCall1 Γc "lk_ctor_val_mk" t6 i64
                                (rt, ccval, cind, ccidx, cnp, cnf, ()) (fun ncv m6 =>
                                  if ncv = 0#64 then cDecMany Γc rt [1#64, 1#64] (rb 1#32) m6
                                  else
                                    mFlag Γc "lk_ctor_val_is_unsafe" cv (fun isU =>
                                    cCall1 Γc "lk_ctor_val_set_unsafe" [i64, i32] i64 (ncv, isU, ())
                                      (fun ncvR =>
                                      cCall1 Γc "lk_cinfo_mk_ctor" t2 i64 (rt, ncvR, ())
                                        (fun ncci m7 =>
                                          if ncci = 0#64 then
                                            cDecMany Γc rt [1#64, 1#64, 1#64] (rb 1#32) m7
                                          else
                                            cCall Γc
                                            "lean__elim_nested_inductive_result__add_const_tracked"
                                              t4 tExpV (rt, st, ncci, cnm, ())
                                              (fun (okA, errA, ()) m8 =>
                                                if okA = false then
                                                  cDecMany Γc rt [ncci, 1#64, 1#64, 1#64] (rb errA)
                                                    m8
                                                else
                                                  cCall1 Γc "lk_list_tail" t1 i64 (cs, ())
                                                    (fun cs' =>
                                                      cDecMany Γc rt [ncci, 1#64, 1#64, 1#64]
                                                        (lkEnvAddIndPass2CtorsLoop Γc rt pool env st
                                                          auxEnv decl' allNms Q KDone n cs')) m8)
                                              m7))) m6))))) m5))))))))) m4)) m3) m2) m1)) m

/-- Pass 2 outer inductive loop of `lean__env_add_inductive`. -/
@[expose] def lkEnvAddIndPass2Loop (Γc : Env)
    (rt pool env decl st auxEnv decl' allNms : BitVec 64) (Q : Post tExpV) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, ts, m =>
    (ts = 0#64 ∨ isTaggedScalar ts = true) ∧
    ∃ fuelA : Nat,
      lkEnvAddIndAuxRecsLoop Γc rt pool env decl st auxEnv decl' allNms Q fuelA 0#64 m
  | n + 1, ts, m =>
    ts ≠ 0#64 ∧ isTaggedScalar ts = false ∧
    let rb (ec : BitVec 32) (m' : Mem 64) : Prop :=
      cDec Γc rt allNms (mEnvRollback Γc rt pool env st auxEnv decl' true (false, ec, ()) Q) m'
    cCall1 Γc "lk_list_head" t1 i64 (ts, ()) (fun it =>
    cCall1 Γc "lk_indtype_name" t1 i64 (it, ()) (fun inm =>
    cCall1 Γc "lk_env_find_rt" t4 i64 (rt, pool, auxEnv, inm, ()) (fun ici m1 =>
      if ici = 0#64 then rb 17#32 m1
      else
        cCall1 Γc "lk_cinfo_is_induct" t1 i32 (ici, ()) (fun isI m2 =>
          if isI = 0#32 then rb 17#32 m2
          else
            cCall1 Γc "lk_cinfo_val" t1 i64 (ici, ()) (fun iv =>
            cCall1 Γc "lk_induct_val_ctors" t1 i64 (iv, ()) (fun cs0 m3 =>
              ∃ fuelC : Nat,
                lkEnvAddIndPass2CtorsLoop Γc rt pool env st auxEnv decl' allNms Q (fun m4 =>
                  cCall1 Γc "lk_mk_rec_name" t2 i64 (rt, inm, ()) (fun rnm m5 =>
                    if rnm = 0#64 then rb 1#32 m5
                    else
                      cCall Γc "lean__elim_nested_inductive_result__process_rec" t5 tExpV
                        (rt, st, auxEnv, rnm, allNms, ()) (fun (okP, errP, ()) m6 =>
                          if okP = false then cDec Γc rt rnm (rb errP) m6
                          else
                            cCall1 Γc "lk_list_tail" t1 i64 (ts, ()) (fun ts' =>
                              cDec Γc rt rnm (lkEnvAddIndPass2Loop Γc rt pool env decl st auxEnv
                                decl' allNms Q n ts')) m6) m5) m4) fuelC cs0 m3)) m2) m1))) m

/-- Pass 1 7-flag `InductiveVal` restoration loop of `lean__env_add_inductive`. -/
@[expose] def lkEnvAddIndPass1Loop (Γc : Env)
    (rt pool env decl st auxEnv decl' allNms : BitVec 64) (Q : Post tExpV) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, ts, m =>
    (ts = 0#64 ∨ isTaggedScalar ts = true) ∧
    cCall Γc "lean__elim_nested_inductive_result__check_aux2nested_params" t3 tExpV
      (rt, st, decl, ()) (fun (okC, errC, ()) m1 =>
        if okC = false then
          cDec Γc rt allNms
            (mEnvRollback Γc rt pool env st auxEnv decl' true (false, errC, ()) Q) m1
        else
          cCall1 Γc "lk_decl_induct_types" t1 i64 (decl, ()) (fun ts2 m2 =>
            ∃ fuel2 : Nat,
              lkEnvAddIndPass2Loop Γc rt pool env decl st auxEnv decl' allNms Q fuel2 ts2 m2) m1) m
  | n + 1, ts, m =>
    ts ≠ 0#64 ∧ isTaggedScalar ts = false ∧
    let rb (ec : BitVec 32) (m' : Mem 64) : Prop :=
      cDec Γc rt allNms (mEnvRollback Γc rt pool env st auxEnv decl' true (false, ec, ()) Q) m'
    cCall1 Γc "lk_list_head" t1 i64 (ts, ()) (fun it =>
    cCall1 Γc "lk_indtype_name" t1 i64 (it, ()) (fun inm =>
    cCall1 Γc "lk_env_find_rt" t4 i64 (rt, pool, auxEnv, inm, ()) (fun ici m1 =>
      if ici = 0#64 then rb 17#32 m1
      else
        cCall1 Γc "lk_cinfo_is_induct" t1 i32 (ici, ()) (fun isI m2 =>
          if isI = 0#32 then rb 17#32 m2
          else
            cCall1 Γc "lk_env_contains" t3 i32 (pool, env, inm, ()) (fun cont m3 =>
              if cont ≠ 0#32 then rb 4#32 m3
              else
                cCall1 Γc "lk_cinfo_val" t1 i64 (ici, ()) (fun iv =>
                cCall1 Γc "lk_induct_val_nparams" t1 i64 (iv, ()) (fun inp =>
                cCall1 Γc "lk_induct_val_nindices" t1 i64 (iv, ()) (fun ini =>
                cCall1 Γc "lk_induct_val_ctors" t1 i64 (iv, ()) (fun ictors =>
                cCall1 Γc "lk_induct_val_nnested" t1 i64 (iv, ()) (fun inn =>
                mFlag Γc "lk_induct_val_is_rec" iv (fun f0 =>
                mFlag Γc "lk_induct_val_is_unsafe" iv (fun f1 =>
                mFlag Γc "lk_induct_val_is_impredicative" iv (fun f2 =>
                mFlag Γc "lk_induct_val_is_k" iv (fun f3 =>
                mFlag Γc "lk_induct_val_has_projections" iv (fun f4 =>
                mFlag Γc "lk_induct_val_has_eta" iv (fun f5 =>
                mFlag Γc "lk_induct_val_has_large_elim" iv (fun f6 =>
                  let fl := (((((f0 ||| (f1 <<< (1 : Nat))) ||| (f2 <<< (2 : Nat))) |||
                    (f3 <<< (3 : Nat))) ||| (f4 <<< (4 : Nat))) ||| (f5 <<< (5 : Nat))) |||
                    (f6 <<< (6 : Nat))
                  cInc Γc inm (cCall1 Γc "lk_cinfo_lparams" t1 i64 (ici, ()) (fun lps =>
                  cInc Γc lps (cCall1 Γc "lk_cinfo_type" t1 i64 (ici, ()) (fun ity =>
                  cInc Γc ity (cCall1 Γc "lk_cval_mk" t4 i64 (rt, inm, lps, ity, ()) (fun cv m4 =>
                    if cv = 0#64 then rb 1#32 m4
                    else
                      cInc Γc inp (cInc Γc ini (cInc Γc ictors (cInc Γc allNms
                        (cCall1 Γc "lk_induct_val_mk" t6 i64 (rt, cv, inp, ini, allNms, ictors, ())
                          (fun niv0 m5 =>
                            if niv0 = 0#64 then cDec Γc rt 1#64 (rb 1#32) m5
                            else
                              cInc Γc inn (cCall1 Γc "lk_induct_val_finish" [i64, i64, i64, i32] i64
                                (rt, niv0, inn, fl, ()) (fun niv m6 =>
                                  if niv = 0#64 then cDecMany Γc rt [1#64, 1#64] (rb 1#32) m6
                                  else
                                    cCall1 Γc "lk_cinfo_mk_induct" t2 i64 (rt, niv, ())
                                      (fun nci m7 =>
                                        if nci = 0#64 then
                                          cDecMany Γc rt [1#64, 1#64, 1#64] (rb 1#32) m7
                                        else
                                          cCall Γc
                                            "lean__elim_nested_inductive_result__add_const_tracked"
                                            t4 tExpV (rt, st, nci, inm, ())
                                            (fun (okA, errA, ()) m8 =>
                                              if okA = false then
                                                cDecMany Γc rt [nci, 1#64, 1#64, 1#64] (rb errA) m8
                                              else
                                                cCall1 Γc "lk_list_tail" t1 i64 (ts, ()) (fun ts' =>
                                                  cDecMany Γc rt [nci, 1#64, 1#64, 1#64]
                                                    (lkEnvAddIndPass1Loop Γc rt pool env decl st
                                                      auxEnv decl' allNms Q n ts')) m8) m7) m6))
                              m5))))) m4)))))))))))))))))) m3) m2) m1))) m

/-- Exact exit-free WP contract for `lean__env_add_inductive`. -/
@[expose] def lkLeanEnvAddInductiveSpec (Γc : Env) : Spec t5 tExpV :=
  fun (rt, pool, env, decl, ops, ()) m Q _ =>
    if env = 0#64 ∨ ops = 0#64 ∨ decl = 0#64 then Q (false, 2#32, ()) m
    else
      cCall1 Γc "lk_is_scalar" t1 i32 (decl, ()) (fun isSc m1 =>
        if isSc ≠ 0#32 then Q (false, 2#32, ()) m1
        else
          cCall1 Γc "lk_decl_kind" t1 i32 (decl, ()) (fun dk m2 =>
            if dk ≠ 6#32 then Q (false, 2#32, ()) m2
            else
              cCall1 Γc "lk_decl_induct_nparams" t1 i64 (decl, ()) (fun np =>
              cCall1 Γc "lk_is_scalar" t1 i32 (np, ()) (fun npSc m3 =>
                if npSc = 0#32 then Q (false, 2#32, ()) m3
                else
                  cCall Γc "lean__precheck_decl" t3 tExpV (rt, pool, decl, ())
                    (fun (okPre, errPre, ()) m4 =>
                      if okPre = false then Q (false, errPre, ()) m4
                      else
                        cCall1 Γc "lk_nested_state_new" t5 i64 (rt, pool, env, decl, ops, ())
                          (fun st m5 =>
                            if st = 0#64 then Q (false, 1#32, ()) m5
                            else
                              cCall Γc "lean__elim_nested_inductive_fn__run" t2 tExpE (rt, st, ())
                                (fun (okR, decl', errR, ()) m6 =>
                                  if okR = false then
                                    cCall0 Γc "lk_nested_state_destroy" [i64, i32] (st, 0#32, ())
                                      (fun m7 => Q (false, errR, ()) m7) m6
                                  else
                                    mRd64 (st + 184#64) (fun nnested m7 =>
                                      if nnested = 0#64 then
                                        cCall Γc "lean__add_inductive_core" t6 tExpV
                                          (rt, pool, env, decl', 0#64, ops, ())
                                          (fun (okC, errC, ()) m8 =>
                                            cDec Γc rt decl' (cCall0 Γc "lk_nested_state_destroy"
                                              [i64, i32] (st, 0#32, ()) (fun m9 =>
                                                if okC = false then Q (false, errC, ()) m9
                                                else Q (true, 0#32, ()) m9)) m8) m7
                                      else
                                        cCall1 Γc "lk_env_clone_for_nested" t3 i64
                                          (rt, pool, env, ()) (fun auxEnv m8 =>
                                            if auxEnv = 0#64 then
                                              cDec Γc rt decl' (cCall0 Γc "lk_nested_state_destroy"
                                                [i64, i32] (st, 0#32, ())
                                                (fun m9 => Q (false, 1#32, ()) m9)) m8
                                            else
                                              cCall Γc "lean__add_inductive_core" t6 tExpV
                                                (rt, pool, auxEnv, decl', nnested, ops, ())
                                                (fun (okC, errC, ()) m9 =>
                                                  if okC = false then
                                                    cCall0 Γc "lk_nested_env_delete" t2
                                                      (rt, auxEnv, ()) (cDec Γc rt decl'
                                                        (cCall0 Γc "lk_nested_state_destroy"
                                                          [i64, i32] (st, 0#32, ()) (fun m10 =>
                                                            Q (false, errC, ()) m10))) m9
                                                  else
                                                    cCall Γc
                                          "lean__elim_nested_inductive_result__mk_aux_rec_name_map"
                                                      t4 tExpV (rt, st, auxEnv, decl, ())
                                                      (fun (okM, errM, ()) m10 =>
                                                        if okM = false then
                                                          mEnvRollback Γc rt pool env st auxEnv
                                                            decl' true (false, errM, ()) Q m10
                                                        else
                                                          cCall Γc "lean__orig_all_names_list"
                                                            t2 tExpE (rt, decl, ())
                                                            (fun (okA, allNms, errA, ()) m11 =>
                                                              if okA = false then
                                                                mEnvRollback Γc rt pool env st
                                                                  auxEnv decl' true
                                                                  (false, errA, ()) Q m11
                                                              else
                                                                cCall1 Γc "lk_decl_induct_types"
                                                                  t1 i64 (decl, ()) (fun ts0 m12 =>
                                                                    ∃ fuel1 : Nat,
                                                                      lkEnvAddIndPass1Loop Γc rt
                                                                        pool env decl st auxEnv
                                                                        decl' allNms Q fuel1 ts0
                                                                        m12) m11) m10) m9) m8) m7)
                                m6) m5) m4) m3)) m2) m1) m

theorem lean__env_add_inductive_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkLeanEnvAddInductiveSpec Γc xs m Q X →
      Func.wp Γ lean__env_add_inductive.body xs m Q X := by
  dsimp [lean__env_add_inductive]; rintro ⟨rt, pool, env, decl, ops, ⟨⟩⟩ m Q X hs
  unfold Func.wp lean__env_add_inductive_body; dsimp only [lkLeanEnvAddInductiveSpec] at hs
  apply wp_eq64; by_cases he : env = 0#64
  · rw [ite_eq_left (Or.inl he)] at hs; exact wp_jnz_t (by simp [he]) hs
  refine wp_jnz_f (by simp [he]) ?_; apply wp_eq64; by_cases ho : ops = 0#64
  · rw [ite_eq_left (Or.inr (Or.inl ho))] at hs; exact wp_jnz_t (by simp [ho]) hs
  refine wp_jnz_f (by simp [ho]) ?_; apply wp_eq64; by_cases hd : decl = 0#64
  · rw [ite_eq_left (Or.inr (Or.inr hd))] at hs; exact wp_jnz_t (by simp [hd]) hs
  rw [ite_eq_right (by intro h; rcases h with h | h | h <;> contradiction)] at hs
  refine wp_jnz_f (by simp [hd]) ?_; cstep1 hsub hs isSc; apply wp_ne32
  by_cases hsc : isSc ≠ 0#32
  · rw [ite_eq_left hsc] at hs; exact wp_jnz_t (by simp [hsc]) hs
  rw [ite_eq_right hsc] at hs; refine wp_jnz_f (by simp [hsc]) ?_; cstep1 hsub hs dk; apply wp_ne32
  by_cases hdk : dk ≠ 6#32
  · rw [ite_eq_left hdk] at hs; exact wp_jnz_t (by simp [hdk]) hs
  rw [ite_eq_right hdk] at hs; refine wp_jnz_f (by simp [hdk]) ?_
  cstep1 hsub hs np; cstep1 hsub hs npSc; apply wp_eq32; by_cases hnp : npSc = 0#32
  · rw [ite_eq_left hnp] at hs; exact wp_jnz_t (by simp [hnp]) hs
  rw [ite_eq_right hnp] at hs; refine wp_jnz_f (by simp [hnp]) ?_
  cstepV hsub hs okPre errPre; cases okPre
  · simp only [↓reduceIte] at hs; exact wp_jnz_f rfl hs
  simp only [Bool.true_eq_false, ↓reduceIte] at hs; refine wp_jnz_t rfl ?_
  cstep1 hsub hs st; apply wp_eq64; by_cases hst : st = 0#64
  · rw [ite_eq_left hst] at hs; exact wp_jnz_t (by simp [hst]) hs
  rw [ite_eq_right hst] at hs; refine wp_jnz_f (by simp [hst]) ?_
  cstepE hsub hs okR decl' errR; cases okR
  · simp only [↓reduceIte] at hs; err_dtor; cstep0 hsub hs; exact hs
  simp only [Bool.true_eq_false, ↓reduceIte] at hs; ok_move
  mrd hs nnested; apply wp_eq64; by_cases hnn : nnested = 0#64
  · rw [ite_eq_left hnn] at hs; refine wp_jnz_t (by simp [hnn]) ?_
    cstepV hsub hs okC errC; cases okC
    · simp only [↓reduceIte] at hs; refine wp_jnz_f rfl ?_; cdec hsub hs; cstep0 hsub hs; exact hs
    · simp only [Bool.true_eq_false, ↓reduceIte] at hs; refine wp_jnz_t rfl ?_
      cdec hsub hs; cstep0 hsub hs; exact hs
  rw [ite_eq_right hnn] at hs; refine wp_jnz_f (by simp [hnn]) ?_
  cstep1 hsub hs auxEnv; apply wp_eq64; by_cases hae : auxEnv = 0#64
  · rw [ite_eq_left hae] at hs; refine wp_jnz_t (by simp [hae]) ?_
    cdec hsub hs; cstep0 hsub hs; exact hs
  rw [ite_eq_right hae] at hs; refine wp_jnz_f (by simp [hae]) ?_
  cstepV hsub hs okC errC; cases okC
  · simp only [↓reduceIte] at hs; refine wp_jnz_f rfl ?_
    cstep0 hsub hs; cdec hsub hs; cstep0 hsub hs; exact hs
  simp only [Bool.true_eq_false, ↓reduceIte] at hs; refine wp_jnz_t rfl ?_
  apply wp_add64; cstepV hsub hs okM errM; cases okM
  · simp only [↓reduceIte] at hs; refine wp_jnz_f rfl ?_; exact wp_rollback_ret hsub hs
  simp only [Bool.true_eq_false, ↓reduceIte] at hs; refine wp_jnz_t rfl ?_
  cstepE hsub hs okA allNms errA; cases okA
  · simp only [↓reduceIte] at hs; err_dtor; exact wp_rollback_ret hsub hs
  simp only [Bool.true_eq_false, ↓reduceIte] at hs; ok_move
  cstep1 hsub hs ts0; rcases hs with ⟨fuel1, h10⟩
  refine wp_while_1 (ts := t1) (α := Nat × BitVec 64) (fun s => (s.2, ())) (fun s => s.1)
    (fun s m' => lkEnvAddIndPass1Loop Γc rt pool env decl st auxEnv decl' allNms Q s.1 s.2 m')
    (fun _L hL => hL (fuel1, ts0) _ h10) fun _L ⟨n1, ts⟩ _ h1 ih1 => ?_
  cases n1 with
  | zero =>
    clear ih1; rcases h1 with ⟨hnil, h1⟩
    refine wp_is_cons (b := false) hnil fun _ => ?_; refine wp_jnz_f rfl ?_
    cstepV hsub h1 okCk errCk; cases okCk
    · simp only [↓reduceIte] at h1; refine wp_jnz_f rfl ?_
      cdec hsub h1; exact wp_rollback_ret hsub h1
    simp only [Bool.true_eq_false, ↓reduceIte] at h1; refine wp_jnz_t rfl ?_
    cstep1 hsub h1 ts2; rcases h1 with ⟨fuel2, h20⟩
    refine wp_while_1 (ts := t1) (α := Nat × BitVec 64) (fun s => (s.2, ())) (fun s => s.1)
      (fun s m' => lkEnvAddIndPass2Loop Γc rt pool env decl st auxEnv decl' allNms Q s.1 s.2 m')
      (fun _L2 hL2 => hL2 (fuel2, ts2) _ h20) fun _L2 ⟨n2, ts2c⟩ _ h2 ih2 => ?_
    cases n2 with
    | zero =>
      clear ih2; rcases h2 with ⟨hnil2, fuelA, hA0⟩
      refine wp_is_cons (b := false) hnil2 fun _ => ?_; refine wp_jnz_f rfl ?_
      refine wp_while_1 (ts := t1) (α := Nat × BitVec 64) (fun s => (s.2, ())) (fun s => s.1)
        (fun s m' => lkEnvAddIndAuxRecsLoop Γc rt pool env decl st auxEnv decl' allNms Q s.1 s.2 m')
        (fun _LA hLA => hLA (fuelA, 0#64) _ hA0) fun _LA ⟨na, ai⟩ _ hA ihA => ?_
      cases na with
      | zero =>
        clear ihA; mrd hA sz; rcases hA with ⟨hF, hA⟩; apply wp_ult64; refine wp_jnz_f hF ?_
        cstepV hsub hA okP errP; cases okP
        · simp only [↓reduceIte] at hA; refine wp_jnz_f rfl ?_
          cdec hsub hA; exact wp_rollback_ret hsub hA
        · simp only [Bool.true_eq_false, ↓reduceIte] at hA; refine wp_jnz_t rfl ?_
          mrd hA addD; mrd hA addSz; refine wp_cCall hsub hA ?_; clear hA; rintro _ _ hA
          cdec hsub hA; exact wp_rollback_ret hsub hA
      | succ na' =>
        mrd hA sz; rcases hA with ⟨hT, hA⟩; apply wp_ult64; refine wp_jnz_t hT ?_
        mrd hA d; mrd hA rnm; cstepV hsub hA okP errP; cases okP
        · simp only [↓reduceIte] at hA; clear ihA; refine wp_jnz_f rfl ?_
          cdec hsub hA; exact wp_rollback_ret hsub hA
        · simp only [Bool.true_eq_false, ↓reduceIte] at hA; refine wp_jnz_t rfl ?_
          apply wp_add64; exact ihA (na', ai + 1#64) _ (Nat.lt_succ_self na') hA
    | succ n2' =>
      rcases h2 with ⟨hne2, hns2, h2⟩
      refine wp_is_cons (b := true) ⟨hne2, hns2⟩ fun _ => ?_; refine wp_jnz_t rfl ?_
      cstep1 hsub h2 it; cstep1 hsub h2 inm; cstep1 hsub h2 ici
      refine wp_join_0 (α := Unit) (fun _ => cDec Γc rt allNms
          (mEnvRollback Γc rt pool env st auxEnv decl' true (false, 17#32, ()) Q))
        (fun _ _ _ hE => by clear ih2; cdec hsub hE; exact wp_rollback_ret hsub hE)
        fun _ hJe => ?_
      apply wp_eq64; by_cases hi0 : ici = 0#64
      · rw [ite_eq_left hi0] at h2; clear ih2; exact wp_jnz_t (by simp [hi0]) (hJe () _ h2)
      rw [ite_eq_right hi0] at h2; refine wp_jnz_f (by simp [hi0]) ?_
      cstep1 hsub h2 isI; apply wp_ne32; by_cases his : isI = 0#32
      · rw [ite_eq_left his] at h2; clear ih2; exact wp_jnz_f (by simp [his]) (hJe () _ h2)
      rw [ite_eq_right his] at h2; refine wp_jnz_t (by simp [his]) ?_; clear hJe
      cstep1 hsub h2 iv; cstep1 hsub h2 cs0; rcases h2 with ⟨fuelC, hC0⟩
      refine wp_while_1 (ts := t1) (α := Nat × BitVec 64) (fun s => (s.2, ())) (fun s => s.1)
        (fun s m' => lkEnvAddIndPass2CtorsLoop Γc rt pool env st auxEnv decl' allNms Q (fun m4 =>
          cCall1 Γc "lk_mk_rec_name" t2 i64 (rt, inm, ()) (fun rnm m5 =>
            if rnm = 0#64 then cDec Γc rt allNms
              (mEnvRollback Γc rt pool env st auxEnv decl' true (false, 1#32, ()) Q) m5
            else cCall Γc "lean__elim_nested_inductive_result__process_rec" t5 tExpV
              (rt, st, auxEnv, rnm, allNms, ()) (fun (okP, errP, ()) m6 =>
                if okP = false then cDec Γc rt rnm (cDec Γc rt allNms
                  (mEnvRollback Γc rt pool env st auxEnv decl' true (false, errP, ()) Q)) m6
                else cCall1 Γc "lk_list_tail" t1 i64 (ts2c, ()) (fun ts' =>
                  cDec Γc rt rnm (lkEnvAddIndPass2Loop Γc rt pool env decl st auxEnv decl' allNms
                    Q n2' ts')) m6) m5) m4) s.1 s.2 m')
        (fun _LC hLC => hLC (fuelC, cs0) _ hC0) fun _LC ⟨nc, cs⟩ _ hC ihC => ?_
      cases nc with
      | zero =>
        clear ihC; rcases hC with ⟨hnc, hD⟩
        refine wp_is_cons (b := false) hnc fun _ => ?_; refine wp_jnz_f rfl ?_
        refine wp_try_adopt_step hsub hD
          (fun _ _ hD => by
            clear ih2; rw [ite_eq_left rfl] at hD; err_dtor
            cdec hsub hD; exact wp_rollback_ret hsub hD)
          (fun rnm _ _ hrn hD => ?_)
        rw [ite_eq_right hrn] at hD; ok_move; cstepV hsub hD okP errP; cases okP
        · simp only [↓reduceIte] at hD; clear ih2; refine wp_jnz_f rfl ?_
          cdec hsub hD; cdec hsub hD; exact wp_rollback_ret hsub hD
        · simp only [Bool.true_eq_false, ↓reduceIte] at hD; refine wp_jnz_t rfl ?_
          cstep1 hsub hD ts'; cdec hsub hD; exact ih2 (n2', ts') _ (Nat.lt_succ_self n2') hD
      | succ nc' =>
        clear ih2; rcases hC with ⟨hce, hcs, hC⟩
        refine wp_is_cons (b := true) ⟨hce, hcs⟩ fun _ => ?_; refine wp_jnz_t rfl ?_
        cstep1 hsub hC cnm; cstep1 hsub hC cci
        refine wp_join_0 (α := Unit) (fun _ => cDec Γc rt allNms
            (mEnvRollback Γc rt pool env st auxEnv decl' true (false, 17#32, ()) Q))
          (fun _ _ _ hE => by clear ihC; cdec hsub hE; exact wp_rollback_ret hsub hE)
          fun _ hJe => ?_
        apply wp_eq64; by_cases hci : cci = 0#64
        · rw [ite_eq_left hci] at hC; clear ihC; exact wp_jnz_t (by simp [hci]) (hJe () _ hC)
        rw [ite_eq_right hci] at hC; refine wp_jnz_f (by simp [hci]) ?_
        cstep1 hsub hC isC; apply wp_ne32; by_cases hic : isC = 0#32
        · rw [ite_eq_left hic] at hC; clear ihC; exact wp_jnz_f (by simp [hic]) (hJe () _ hC)
        rw [ite_eq_right hic] at hC; refine wp_jnz_t (by simp [hic]) ?_; clear hJe
        cstep1 hsub hC cont; apply wp_ne32; by_cases hct : cont ≠ 0#32
        · rw [ite_eq_left hct] at hC; clear ihC; refine wp_jnz_t (by simp [hct]) ?_
          cdec hsub hC; exact wp_rollback_ret hsub hC
        rw [ite_eq_right hct] at hC; refine wp_jnz_f (by simp [hct]) ?_
        cstep1 hsub hC cty0; cstepE hsub hC okR newCty errR; cases okR
        · simp only [↓reduceIte] at hC; clear ihC; err_dtor
          cdec hsub hC; exact wp_rollback_ret hsub hC
        simp only [Bool.true_eq_false, ↓reduceIte] at hC; ok_move
        cstep1 hsub hC cv; cstep1 hsub hC cind; cstep1 hsub hC ccidx
        cstep1 hsub hC cnp; cstep1 hsub hC cnf; cstep0 hsub hC; cstep1 hsub hC clps; cstep0 hsub hC
        refine wp_try_adopt_step hsub hC
          (fun _ _ hC => by
            clear ihC; rw [ite_eq_left rfl] at hC; err_dtor
            cdec hsub hC; cdec hsub hC; exact wp_rollback_ret hsub hC)
          (fun ccval _ _ hcv hC => ?_)
        rw [ite_eq_right hcv] at hC; ok_move
        cstep0 hsub hC; cstep0 hsub hC; cstep0 hsub hC; cstep0 hsub hC
        refine wp_try_adopt_step hsub hC
          (fun _ _ hC => by
            clear ihC; rw [ite_eq_left rfl] at hC; err_dtor
            cdec_many hsub hC; exact wp_rollback_ret hsub hC)
          (fun ncv _ _ hncv hC => ?_)
        rw [ite_eq_right hncv] at hC; ok_move
        refine wp_jflag hsub hC fun _ isU _ hC => ?_
        cstep1 hsub hC ncvR
        refine wp_try_adopt_step hsub hC
          (fun _ _ hC => by
            clear ihC; rw [ite_eq_left rfl] at hC; err_dtor
            cdec_many hsub hC; exact wp_rollback_ret hsub hC)
          (fun ncci _ _ hncc hC => ?_)
        rw [ite_eq_right hncc] at hC; ok_move; cstepV hsub hC okA errA; cases okA
        · simp only [↓reduceIte] at hC; clear ihC; refine wp_jnz_f rfl ?_
          cdec_many hsub hC; exact wp_rollback_ret hsub hC
        · simp only [Bool.true_eq_false, ↓reduceIte] at hC; refine wp_jnz_t rfl ?_
          cstep1 hsub hC cs'; cdec_many hsub hC
          exact ihC (nc', cs') _ (Nat.lt_succ_self nc') hC
  | succ n1' =>
    rcases h1 with ⟨hne, hns, h1⟩
    refine wp_is_cons (b := true) ⟨hne, hns⟩ fun _ => ?_; refine wp_jnz_t rfl ?_
    cstep1 hsub h1 it; cstep1 hsub h1 inm; cstep1 hsub h1 ici
    refine wp_join_0 (α := Unit) (fun _ => cDec Γc rt allNms
        (mEnvRollback Γc rt pool env st auxEnv decl' true (false, 17#32, ()) Q))
      (fun _ _ _ hE => by clear ih1; cdec hsub hE; exact wp_rollback_ret hsub hE) fun _ hJe => ?_
    apply wp_eq64; by_cases hi0 : ici = 0#64
    · rw [ite_eq_left hi0] at h1; clear ih1; exact wp_jnz_t (by simp [hi0]) (hJe () _ h1)
    rw [ite_eq_right hi0] at h1; refine wp_jnz_f (by simp [hi0]) ?_
    cstep1 hsub h1 isI; apply wp_ne32; by_cases his : isI = 0#32
    · rw [ite_eq_left his] at h1; clear ih1; exact wp_jnz_f (by simp [his]) (hJe () _ h1)
    rw [ite_eq_right his] at h1; refine wp_jnz_t (by simp [his]) ?_; clear hJe
    cstep1 hsub h1 cont; apply wp_ne32; by_cases hct : cont ≠ 0#32
    · rw [ite_eq_left hct] at h1; clear ih1; refine wp_jnz_t (by simp [hct]) ?_
      cdec hsub h1; exact wp_rollback_ret hsub h1
    rw [ite_eq_right hct] at h1; refine wp_jnz_f (by simp [hct]) ?_
    cstep1 hsub h1 iv; cstep1 hsub h1 inp; cstep1 hsub h1 ini
    cstep1 hsub h1 ictors; cstep1 hsub h1 inn
    refine wp_jflag hsub h1 fun _ f0 _ h1 => ?_
    refine wp_jflag hsub h1 fun _ f1 _ h1 => ?_; pure_ops
    refine wp_jflag hsub h1 fun _ f2 _ h1 => ?_; pure_ops
    refine wp_jflag hsub h1 fun _ f3 _ h1 => ?_; pure_ops
    refine wp_jflag hsub h1 fun _ f4 _ h1 => ?_; pure_ops
    refine wp_jflag hsub h1 fun _ f5 _ h1 => ?_; pure_ops
    refine wp_jflag hsub h1 fun _ f6 _ h1 => ?_; pure_ops
    cstep0 hsub h1; cstep1 hsub h1 lps; cstep0 hsub h1; cstep1 hsub h1 ity; cstep0 hsub h1
    refine wp_try_adopt_step hsub h1
      (fun _ _ h1 => by
        clear ih1; rw [ite_eq_left rfl] at h1; err_dtor
        cdec hsub h1; exact wp_rollback_ret hsub h1)
      (fun cv _ _ hcv h1 => ?_)
    rw [ite_eq_right hcv] at h1; ok_move
    cstep0 hsub h1; cstep0 hsub h1; cstep0 hsub h1; cstep0 hsub h1
    refine wp_try_adopt_step hsub h1
      (fun _ _ h1 => by
        clear ih1; rw [ite_eq_left rfl] at h1; err_dtor
        cdec hsub h1; cdec hsub h1; exact wp_rollback_ret hsub h1)
      (fun niv0 _ _ hnv0 h1 => ?_)
    rw [ite_eq_right hnv0] at h1; ok_move; cstep0 hsub h1
    refine wp_try_adopt_step hsub h1
      (fun _ _ h1 => by
        clear ih1; rw [ite_eq_left rfl] at h1; err_dtor
        cdec_many hsub h1; exact wp_rollback_ret hsub h1)
      (fun niv _ _ hnv h1 => ?_)
    rw [ite_eq_right hnv] at h1; ok_move
    refine wp_try_adopt_step hsub h1
      (fun _ _ h1 => by
        clear ih1; rw [ite_eq_left rfl] at h1; err_dtor
        cdec_many hsub h1; exact wp_rollback_ret hsub h1)
      (fun nci _ _ hnci h1 => ?_)
    rw [ite_eq_right hnci] at h1; ok_move; cstepV hsub h1 okA errA; cases okA
    · simp only [↓reduceIte] at h1; clear ih1; refine wp_jnz_f rfl ?_
      cdec_many hsub h1; exact wp_rollback_ret hsub h1
    · simp only [Bool.true_eq_false, ↓reduceIte] at h1; refine wp_jnz_t rfl ?_
      cstep1 hsub h1 ts'; cdec_many hsub h1
      exact ih1 (n1', ts') _ (Nat.lt_succ_self n1') h1

end

private theorem lkIndNestedWp4_std3_bundle : True := by
  let _ := @lean__elim_nested_inductive_result__restore_nested_step_wp
  let _ := @lean__elim_nested_inductive_result__restore_nested_wp
  let _ := @lean__elim_nested_inductive_result__process_rec_wp
  let _ := @lean__elim_nested_inductive_result__post_checks_wp
  let _ := @lean__env_add_inductive_wp
  trivial

#assert_std3 lkIndNestedWp4_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp4
