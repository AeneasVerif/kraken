/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckSpecs
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.Slvs2CheckSpecs
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckHelpers
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2CheckHelpers
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2Wire
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckBallMath
import LeanQbe.T.Examples.BRep.Proofs.Tier0Math
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Native.Std3Guard
meta import Lean.Elab.Command
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.BitVecHelpers

/-!
# `NumOpt.Slvs.Proofs.KrawczykCheckResGuardWp`: Unified `SLVS1`/`SLVS2` Residuals & GD&T Guards WPs

Verifies `slvs1_check_residuals` / `slvs2_check_residuals` and `slvs1_check_guards` /
`slvs2_check_guards` from a single parametric proof (`0` `wp`-unfold, `0` `cutsat`,
`0` legacy-ac, `<= std3`, `0 sorry`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.ResGuardWp

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Ref
open LeanQbe.T.Examples.NumOpt.Slvs.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Src.KrawczykCheck
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Specs
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Helpers
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2Helpers
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.BitVecHelpers
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Helpers.Kit (brep_fb64_sgn_pos_lo bv64_align8_4x
  fb64List_getD_set_ne fb64List_getD_set_self fb64_copy_sep ofInt32_ofBytes_toBytes4
  slvs1_valid_word_bounds u32_hi_eq u32_lo_eq u32_load_at_eq wp_join1_pure)

/-! ## 1. Local Parametric Body Elaborator & Scratch/Interval Micro-Helpers (`0` `cutsat`) -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let rec substE (tmpFVar symFlagFVar : Lean.Expr) (e : Lean.Expr) : Lean.Expr :=
    if e.isAppOfArity ``OfNat.ofNat 3 then
      let args := e.getAppArgs
      if args[1]!.rawNatLit? == some 160 then tmpFVar else e
    else if e.isAppOfArity ``BitVec.ofNat 2 then
      let args := e.getAppArgs
      if args[0]!.rawNatLit? == some 64 && args[1]!.rawNatLit? == some 160 then tmpFVar else e
    else match e with
    | .app f a => .app (substE tmpFVar symFlagFVar f) (substE tmpFVar symFlagFVar a)
    | .lam n t b bi =>
      .lam n (substE tmpFVar symFlagFVar t) (substE tmpFVar symFlagFVar b) bi
    | .letE n t v b nd =>
      .letE n (substE tmpFVar symFlagFVar t) (substE tmpFVar symFlagFVar v)
              (substE tmpFVar symFlagFVar b) nd
    | .mdata md b => .mdata md (substE tmpFVar symFlagFVar b)
    | .proj tn idx b => .proj tn idx (substE tmpFVar symFlagFVar b)
    | _ => e
  let bv64Ty := mkApp (Lean.mkConst ``BitVec) (mkRawNatLit 64)
  let boolTy := Lean.mkConst ``Bool
  let ns ← getCurrNamespace
  for (dstBase, srcName) in #[
    (`check_residuals_pbody, ``slvs1_check_residuals_body),
    (`check_guards_pbody, ``slvs1_check_guards_body)
  ] do
    let env ← getEnv
    let some ci := env.find? srcName | throwError "missing {srcName}"
    let some val := ci.value? | throwError "{srcName} has no value"
    let dstName := mkPrivateName env (ns ++ dstBase)
    let (ty, lam) ← liftTermElabM do
      Meta.withLocalDeclD `tmpBV bv64Ty fun tmpFVar =>
      Meta.withLocalDeclD `isV2Sym boolTy fun symFVar => do
        let body' := substE tmpFVar symFVar val
        let lam ← Meta.mkLambdaFVars #[tmpFVar, symFVar] body'
        let ty ← Meta.mkForallFVars #[tmpFVar, symFVar] ci.type
        c0ShareCommon (ty, lam)
    liftCoreM <| withoutExporting <| addDecl <| .defnDecl {
      name := dstName
      levelParams := ci.levelParams
      type := ty
      value := lam
      hints := ci.hints
      safety := .safe
    }

private def pOffVal (nTmp nv : Nat) : Nat := 16 * nTmp + slvs1Align8 (4 * nv)
private def pOffRes (nTmp nv nn : Nat) : Nat := pOffVal nTmp nv + 16 * nn
private def pOffD (nTmp nv me nn : Nat) : Nat := pOffRes nTmp nv nn + 16 * me
private def pOffJ (nTmp nv me nn : Nat) : Nat := pOffD nTmp nv me nn + 16 * nn

private def PScrMem (nTmp : Nat) (scrPtr : BitVec 64) (nv me nn : Nat) (ro : Bool)
    (tmps : List Fb64Word) (v2fWs : List (BitVec 32))
    (valWs resWs dWs jWs : List Fb64Word) : Mem 64 → Prop :=
  Fb64ArrayAt scrPtr tmps ⋆
  array (t := i32) (scrPtr + BitVec.ofNat 64 (16 * nTmp)) v2fWs ⋆
  Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffVal nTmp nv)) valWs ⋆
  Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffRes nTmp nv nn)) resWs ⋆
  (if ro then emp
   else Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffD nTmp nv me nn)) dWs ⋆
        Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffJ nTmp nv me nn)) jWs)

private theorem pScrMem_10_eq (scrPtr : BitVec 64) (P : Slvs1Problem)
    (tmps : List Fb64Word) (v2fWs : List (BitVec 32))
    (valWs resWs dWs jWs : List Fb64Word) :
    Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs =
      PScrMem 10 scrPtr P.nVars P.mEqs P.nNodes P.resOnly tmps v2fWs valWs resWs dWs jWs := rfl

private theorem pScrMem_32_eq (scrPtr : BitVec 64) (P : Slvs2Problem)
    (tmps : List Fb64Word) (v2fWs : List (BitVec 32))
    (valWs resWs dWs jWs : List Fb64Word) :
    Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs =
      PScrMem 32 scrPtr P.nVars P.mEqs P.nNodes P.resOnly tmps v2fWs valWs resWs dWs jWs := by
  unfold Slvs2ScrMem PScrMem pOffJ pOffD pOffRes pOffVal
  simp only [slvs2Fb64ArrayAt_eq]; rfl

private theorem eps_nonneg_of_header1 {ws : List (BitVec 64)} (h : slvs1CheckHeader ws = true) :
    slvs1F64IsNonneg (ws.getD 4 0#64) = true := by
  unfold slvs1CheckHeader at h
  by_cases h8 : ws.length < 8
  · rw [ite_eq_left h8] at h; cases h
  · rw [ite_eq_right h8] at h; simp only [Bool.and_eq_true] at h; exact h.1.1.2

private theorem eps_nonneg_of_header2 {ws : List (BitVec 64)} (h : slvs2CheckHeader ws = true) :
    slvs1F64IsNonneg (ws.getD 4 0#64) = true := by
  unfold slvs2CheckHeader at h
  by_cases h8 : ws.length < 8
  · rw [ite_eq_left h8] at h; cases h
  · rw [ite_eq_right h8] at h; simp only [Bool.and_eq_true] at h; exact h.1.1.2

private theorem eps_finite_of_nonneg {u : BitVec 64} (h : slvs1F64IsNonneg u = true) :
    f64BitsIsFinite u = true := by
  unfold slvs1F64IsNonneg at h; exact (Bool.and_eq_true_iff.mp h).1

private theorem eps_cap_exists {epsBits : BitVec 64} (hnn : slvs1F64IsNonneg epsBits = true) :
    ∃ cap : BitVec 64,
      f64BitsIsFinite cap = true ∧ cap >>> 63 = 0#64 ∧
      f64BitsToRat cap = f64BitsToRat epsBits := by
  unfold slvs1F64IsNonneg at hnn
  have h1 := Bool.and_eq_true_iff.mp hnn
  rcases Bool.or_eq_true_iff.mp h1.2 with hz | hs
  · refine ⟨0#64, by decide, by decide, ?_⟩
    rw [slvs1_f64BitsToRat_zero (u := epsBits) (by unfold slvs1F64IsZero; exact hz)]
    unfold f64BitsToRat; simp [f64SignBit, f64ExpBits, f64FracBits]; exact dyadicVal_zero (-1074)
  · exact ⟨epsBits, h1.1, eq_of_beq hs, rfl⟩

private theorem p_scr_focus_tmp {nTmp : Nat} {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {nv me nn : Nat} {ro : Bool} {tmps valWs resWs dWs jWs : List Fb64Word}
    {v2fWs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {k : Nat} (hk : k < tmps.length)
    (hm : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro tmps v2fWs
      valWs resWs dWs jWs ⋆ R) m) :
    ∃ F : Mem 64 → Prop,
      (Fb64Slot (scrPtr + BitVec.ofNat 64 (16 * k)) ⋆ F) m ∧
      ∀ (w' : Fb64Word) (m' : Mem 64),
        (Fb64WordAt (scrPtr + BitVec.ofNat 64 (16 * k)) w' ⋆ F) m' →
        (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro (tmps.set k w') v2fWs
          valWs resWs dWs jWs ⋆ R) m' := by
  unfold PScrMem at hm ⊢
  let rest : Mem 64 → Prop :=
    array64 inPtr ws ⋆ array (t := i32) (scrPtr + BitVec.ofNat 64 (16 * nTmp)) v2fWs ⋆
    Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffVal nTmp nv)) valWs ⋆
    Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffRes nTmp nv nn)) resWs ⋆
    (if ro then emp
     else Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffD nTmp nv me nn)) dWs ⋆
          Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffJ nTmp nv me nn)) jWs) ⋆ R
  have hm1 : (Fb64ArrayAt scrPtr tmps ⋆ rest) m := by dsimp only [rest]; fperm hm
  have hm2 := fb64ArrayAt_focus_slot hk hm1
  refine ⟨(Fb64ArrayAt scrPtr (tmps.take k) ⋆
      Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (16 * (k + 1))) (tmps.drop (k + 1))) ⋆ rest,
    hm2, fun w' m' hm' => ?_⟩
  have hm3 : (Fb64ArrayAt scrPtr (tmps.set k w') ⋆ rest) m' := fb64ArrayAt_set hk w' (by fperm hm')
  dsimp only [rest] at hm3; fperm hm3

private theorem p_scr_read_tmp {nTmp : Nat} {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {nv me nn : Nat} {ro : Bool} {tmps valWs resWs dWs jWs : List Fb64Word}
    {v2fWs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {j : Nat}
    (hm : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro tmps v2fWs
      valWs resWs dWs jWs ⋆ R) m)
    (hj : j < tmps.length) (hwf : (tmps.getD j fb64IndetWord).Wf) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (16 * j)) (tmps.getD j fb64IndetWord) := by
  unfold PScrMem at hm
  have hm' : (Fb64ArrayAt scrPtr tmps ⋆
      (array64 inPtr ws ⋆ array (t := i32) (scrPtr + BitVec.ofNat 64 (16 * nTmp)) v2fWs ⋆
       Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffVal nTmp nv)) valWs ⋆
       Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffRes nTmp nv nn)) resWs ⋆
       (if ro then emp
        else Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffD nTmp nv me nn)) dWs ⋆
             Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffJ nTmp nv me nn)) jWs) ⋆
       R)) m := by fperm hm
  exact fb64ArrayAt_reads hj hm' hwf

private theorem p_scr_read_val {nTmp : Nat} {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {nv me nn : Nat} {ro : Bool} {tmps valWs resWs dWs jWs : List Fb64Word}
    {v2fWs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {j : Nat}
    (hm : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro tmps v2fWs
      valWs resWs dWs jWs ⋆ R) m)
    (hj : j < valWs.length) (hwf : (valWs.getD j fb64IndetWord).Wf) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (pOffVal nTmp nv) + BitVec.ofNat 64 (16 * j))
      (valWs.getD j fb64IndetWord) := by
  unfold PScrMem at hm
  have hm' : (Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffVal nTmp nv)) valWs ⋆
      (array64 inPtr ws ⋆ Fb64ArrayAt scrPtr tmps ⋆
       array (t := i32) (scrPtr + BitVec.ofNat 64 (16 * nTmp)) v2fWs ⋆
       Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffRes nTmp nv nn)) resWs ⋆
       (if ro then emp
        else Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffD nTmp nv me nn)) dWs ⋆
             Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffJ nTmp nv me nn)) jWs) ⋆
       R)) m := by fperm hm
  exact fb64ArrayAt_reads hj hm' hwf

private theorem p_scr_read_res {nTmp : Nat} {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {nv me nn : Nat} {ro : Bool} {tmps valWs resWs dWs jWs : List Fb64Word}
    {v2fWs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {j : Nat}
    (hm : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro tmps v2fWs
      valWs resWs dWs jWs ⋆ R) m)
    (hj : j < resWs.length) (hwf : (resWs.getD j fb64IndetWord).Wf) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (pOffRes nTmp nv nn) + BitVec.ofNat 64 (16 * j))
      (resWs.getD j fb64IndetWord) := by
  unfold PScrMem at hm
  have hm' : (Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffRes nTmp nv nn)) resWs ⋆
      (array64 inPtr ws ⋆ Fb64ArrayAt scrPtr tmps ⋆
       array (t := i32) (scrPtr + BitVec.ofNat 64 (16 * nTmp)) v2fWs ⋆
       Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffVal nTmp nv)) valWs ⋆
       (if ro then emp
        else Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffD nTmp nv me nn)) dWs ⋆
             Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffJ nTmp nv me nn)) jWs) ⋆
       R)) m := by fperm hm
  exact fb64ArrayAt_reads hj hm' hwf

private theorem p_scr_copy_val_to_res {nTmp : Nat} {inPtr scrPtr : BitVec 64}
    {ws : List (BitVec 64)} {nv me nn : Nat} {ro : Bool}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {rt r : Nat}
    (hrt : rt < valWs.length) (hr : r < resWs.length)
    (hm : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro tmps v2fWs
      valWs resWs dWs jWs ⋆ R) m) :
    let w := valWs.getD rt fb64IndetWord
    let sp := scrPtr + BitVec.ofNat 64 (pOffVal nTmp nv) + BitVec.ofNat 64 (16 * rt)
    let dp := scrPtr + BitVec.ofNat 64 (pOffRes nTmp nv nn) + BitVec.ofNat 64 (16 * r)
    let m1 := storeMem m i64 dp w.mid_m
    let m2 := storeMem m1 i32 (dp + 8#64) w.rad_m
    let m3 := storeMem m2 i32 (dp + 12#64) w.exp
    loadVal m i64 sp = some w.mid_m ∧
    storeOk m i64 dp ∧
    loadVal m1 i32 (sp + 8#64) = some w.rad_m ∧
    storeOk m1 i32 (dp + 8#64) ∧
    loadVal m2 i32 (sp + 12#64) = some w.exp ∧
    storeOk m2 i32 (dp + 12#64) ∧
    (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro tmps v2fWs
      valWs (resWs.set r w) dWs jWs ⋆ R) m3 := by
  have hget : valWs.getD rt fb64IndetWord = valWs[rt]'hrt := by simp [List.getD, hrt]
  unfold PScrMem at hm ⊢
  let vp := scrPtr + BitVec.ofNat 64 (pOffVal nTmp nv)
  let rp := scrPtr + BitVec.ofNat 64 (pOffRes nTmp nv nn)
  rw [fb64ArrayAt_split valWs rt hrt, fb64ArrayAt_split resWs r hr] at hm
  let rest : Mem 64 → Prop :=
    Fb64ArrayAt vp (valWs.take rt) ⋆
    Fb64ArrayAt (vp + BitVec.ofNat 64 (16 * (rt + 1))) (valWs.drop (rt + 1)) ⋆
    Fb64ArrayAt rp (resWs.take r) ⋆
    Fb64ArrayAt (rp + BitVec.ofNat 64 (16 * (r + 1))) (resWs.drop (r + 1)) ⋆
    array64 inPtr ws ⋆ Fb64ArrayAt scrPtr tmps ⋆
    array (t := i32) (scrPtr + BitVec.ofNat 64 (16 * nTmp)) v2fWs ⋆
    (if ro then emp
     else Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffD nTmp nv me nn)) dWs ⋆
          Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffJ nTmp nv me nn)) jWs) ⋆ R
  have hm1 : (Fb64WordAt (vp + BitVec.ofNat 64 (16 * rt)) (valWs[rt]'hrt) ⋆
      Fb64WordAt (rp + BitVec.ofNat 64 (16 * r)) (resWs[r]'hr) ⋆ rest) m := by
    dsimp only [vp, rp, rest]; fperm hm
  have hm2 : (Fb64WordAt (vp + BitVec.ofNat 64 (16 * rt)) (valWs[rt]'hrt) ⋆
      Fb64Slot (rp + BitVec.ofNat 64 (16 * r)) ⋆ rest) m := by
    have h0 : (Fb64WordAt (rp + BitVec.ofNat 64 (16 * r)) (resWs[r]'hr) ⋆
        (Fb64WordAt (vp + BitVec.ofNat 64 (16 * rt)) (valWs[rt]'hrt) ⋆ rest)) m := by fperm hm1
    have h1 := fb64WordAt_to_slot h0
    fperm h1
  obtain ⟨h0, h1, h2, h3, h4, h5, hm3⟩ := fb64_copy_sep hm2
  rw [hget]
  refine ⟨h0, h1, h2, h3, h4, h5, ?_⟩
  have hrSet : (Fb64ArrayAt rp (resWs.set r (valWs[rt]'hrt)) ⋆
      (Fb64WordAt (vp + BitVec.ofNat 64 (16 * rt)) (valWs[rt]'hrt) ⋆
       Fb64ArrayAt vp (valWs.take rt) ⋆
       Fb64ArrayAt (vp + BitVec.ofNat 64 (16 * (rt + 1))) (valWs.drop (rt + 1)) ⋆
       array64 inPtr ws ⋆ Fb64ArrayAt scrPtr tmps ⋆
       array (t := i32) (scrPtr + BitVec.ofNat 64 (16 * nTmp)) v2fWs ⋆
       (if ro then emp
        else Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffD nTmp nv me nn)) dWs ⋆
             Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffJ nTmp nv me nn)) jWs) ⋆
       R)) (storeMem (storeMem
         (storeMem m i64 (rp + BitVec.ofNat 64 (16 * r)) (valWs[rt]'hrt).mid_m)
         i32 (rp + BitVec.ofNat 64 (16 * r) + 8#64) (valWs[rt]'hrt).rad_m)
         i32 (rp + BitVec.ofNat 64 (16 * r) + 12#64) (valWs[rt]'hrt).exp) := by
    refine fb64ArrayAt_set hr (valWs[rt]'hrt) ?_
    dsimp only [rest] at hm3; fperm hm3
  rw [fb64ArrayAt_split valWs rt hrt]; dsimp only [vp, rp] at hrSet ⊢; fperm hrSet

private theorem align8_ge_self (x : Nat) : x ≤ slvs1Align8 x := by
  unfold slvs1Align8; c0_grind

private theorem u32_word_bound {w0 n wsLen : Nat} (hle : w0 + slvs1Align8 (4 * n) / 8 ≤ wsLen)
    {j : Nat} (hj : j < n) : 2 * w0 + j < 2 * wsLen := by
  have ha8 := slvs1Align8_div8_mul8 (4 * n)
  have haG := align8_ge_self (4 * n)
  c0_grind

private theorem lt_of_le_ne {a b : Nat} (hle : a < b + 1) (hne : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hle) hne

private theorem wGuard_sub_add_nv (a nv : Nat) : (a + nv) - nv + nv = a + nv := by
  rw [Nat.add_sub_cancel]

private theorem wGuard_off_false (nn nc mU32 nv me : Nat) :
    8 * (8 + 2 * nn + nc + 2 * mU32 + nv + me + me * me) =
      8 * ((8 + 2 * nn + nc + 2 * mU32 + nv + me + me * me + nv) - nv) := by
  rw [Nat.add_sub_cancel]

private theorem wGuard_off_true (nn nc mU32 nv me : Nat) :
    8 * (8 + 2 * nn + nc + 2 * mU32 + nv + me) =
      8 * ((8 + 2 * nn + nc + 2 * mU32 + nv + me + 0 + nv) - nv) := by
  rw [Nat.add_zero, Nat.add_sub_cancel]

private theorem wGuard_sum_assoc (nn nc mU32 nv me rm : Nat) :
    (8 + 2 * nn + nc + mU32 + mU32 + nv + me + rm) + nv =
      8 + 2 * nn + nc + 2 * mU32 + nv + me + rm + nv := by
  c0_grind

private theorem wb_bounds {nn nc mU32 nv me rm gx gg wsLen : Nat}
    (h : 8 + 2 * nn + nc + mU32 + mU32 + nv + me + rm + gx + gg = wsLen) :
    8 ≤ wsLen ∧
    8 + 2 * nn + nc + mU32 ≤ wsLen ∧
    8 + 2 * nn + nc + 2 * mU32 + nv + me + rm + gx + gg = wsLen := by
  have h1 : 8 ≤ 8 + 2 * nn + nc + mU32 :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right 8 _) (Nat.le_add_right _ _))
      (Nat.le_add_right _ _)
  have h2 : 8 + 2 * nn + nc + mU32 ≤ 8 + 2 * nn + nc + mU32 + mU32 + nv + me + rm + gx + gg :=
    Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans
      (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _))
      (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  refine ⟨h ▸ Nat.le_trans h1 h2, h ▸ h2, ?_⟩
  rw [← h]; c0_grind

private def f64MaxNonneg (a b : BitVec 64) : BitVec 64 :=
  let na := if (a &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64 then 0#64 else a
  let nb := if (b &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64 then 0#64 else b
  if nb ≤ na then na else nb

private theorem f64MaxNonneg_sound {a b : BitVec 64}
    (haF : f64BitsIsFinite a = true) (haS : a >>> 63 = 0#64)
    (hbF : f64BitsIsFinite b = true) (hbS : b >>> 63 = 0#64) :
    f64BitsIsFinite (f64MaxNonneg a b) = true ∧ (f64MaxNonneg a b) >>> 63 = 0#64 ∧
    f64BitsToRat a ≤ f64BitsToRat (f64MaxNonneg a b) ∧
    f64BitsToRat b ≤ f64BitsToRat (f64MaxNonneg a b) ∧
    (f64BitsToRat (f64MaxNonneg a b) = f64BitsToRat a ∨
     f64BitsToRat (f64MaxNonneg a b) = f64BitsToRat b) :=
  slvs1_f64_max_nonneg_sound haF haS hbF hbS

private theorem wp_f64_max_nonneg_pure {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {cur val : BitVec 64} {m : Mem 64} {cont : Tup Val [i64] → Expr Val Cont rs}
    (hCont : wp Γ Q X (cont (f64MaxNonneg cur val, ())) m) :
    wp Γ Q X (.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p7 =>
      .group (sig := [[i64]]) (fun _ => Blocks.cons (fun p8 =>
        .group (sig := [[i64]]) (fun _ => Blocks.cons cont Blocks.nil)
          (fun Js =>
            .let_ { sig := [i64, i64], code := .cmp .uge i64 .bool (by decide),
                    args := (Arg.var p7.fst, Arg.var p8.fst, PUnit.unit) } fun p =>
            .jnz (Arg.var p.fst) (.jump Js.fst (Arg.var p7.fst, PUnit.unit))
              (.jump Js.fst (Arg.var p8.fst, PUnit.unit)))) Blocks.nil)
        (fun Js =>
          .let_ { sig := [i64, i64], code := .and i64,
                  args := (Arg.var val, Arg.imm 9223372036854775807, PUnit.unit) } fun p8 =>
          .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool (by decide),
                  args := (Arg.var p8.fst, Arg.imm 0, PUnit.unit) } fun p9 =>
          .jnz (Arg.var p9.fst) (.jump Js.fst (Arg.imm 0, PUnit.unit))
            (.jump Js.fst (Arg.var val, PUnit.unit)))) Blocks.nil)
      (fun Js =>
        .let_ { sig := [i64, i64], code := .and i64,
                args := (Arg.var cur, Arg.imm 9223372036854775807, PUnit.unit) } fun p =>
        .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool (by decide),
                args := (Arg.var p.fst, Arg.imm 0, PUnit.unit) } fun p =>
        .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm 0, PUnit.unit))
          (.jump Js.fst (Arg.var cur, PUnit.unit)))) m := by
  let na : BitVec 64 := if (cur &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64 then 0#64 else cur
  let nb : BitVec 64 := if (val &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64 then 0#64 else val
  let res : BitVec 64 := f64MaxNonneg cur val
  refine wp_join1_pure na (fun _ => ?_) (fun J1 hJ1 => ?_)
  · refine wp_join1_pure nb (fun _ => ?_) (fun J2 hJ2 => ?_)
    · refine wp_join1_pure res (fun _ => hCont) (fun J3 hJ3 => ?_)
      sym =>
        fsteps
        · tactic =>
            rw [show na = res from (ite_eq_left (BitVec.le_def.mpr (by assumption))).symm]
            exact hJ3
        · tactic =>
            rw [show nb = res from (ite_eq_right (show ¬(nb ≤ na) by
              rw [BitVec.le_def]; exact by assumption)).symm]
            exact hJ3
    · sym =>
        fsteps
        · tactic =>
            rw [show (0 : BitVec 64) = nb from (ite_eq_left (by assumption)).symm]
            exact hJ2
        · tactic => rw [show val = nb from (ite_eq_right (by assumption)).symm]; exact hJ2
  · sym =>
      fsteps
      · tactic => rw [show (0 : BitVec 64) = na from (ite_eq_left (by assumption)).symm]; exact hJ1
      · tactic => rw [show cur = na from (ite_eq_right (by assumption)).symm]; exact hJ1

/-! ## 2. Unified Parametric `check_residuals` WP (`0` `wp`-unfold, `0` `cutsat`) -/

private theorem check_residuals_core_wp (Γ : Env) (nTmp : Nat) (isV2 : Bool)
    (hnTmp3 : 3 ≤ nTmp)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hAbsHi : Γ.Has "slvs_ball_abs_hi" slvsBallAbsHiSpec)
    (hAbsBits : Γ.Has "slvs_ball_abs_hi_f64_bits" slvsBallAbsHiF64BitsSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hNonneg : Γ.Has "slvs_ball_nonneg" slvsBallNonnegSpec)
    (inPtr scrPtr outPtr : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (ws outWs : List (BitVec 64)) (nv me nn nc : Nat) (ro : Bool) (epsRes : Rat)
    (eqRoots : Fin me → Fin nn)
    (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
    (R : Mem 64 → Prop)
    (hm : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro tmps v2fWs valWs resWs dWs jWs ⋆
      array64 outPtr outWs ⋆ R) m)
    (hnv : nv ≤ 2048) (hme : me ≤ 2048) (hnn : nn ≤ 65536) (hnc : nc ≤ 65536)
    (hepsRes : 0 ≤ epsRes)
    (hWs8 : 8 ≤ ws.length)
    (hWsLenGe : 8 + 2 * nn + nc + slvs1Align8 (4 * me) / 8 ≤ ws.length)
    (hNvEq : slvs1GetU32 ws 0 3 = nv)
    (hMeEq : slvs1GetU32 ws 0 4 = me)
    (hNnEq : slvs1GetU32 ws 0 5 = nn)
    (hNcEq : slvs1GetU32 ws 0 6 = nc)
    (hEpsNN : slvs1F64IsNonneg (ws.getD 4 0#64) = true)
    (hEpsEq : epsRes = f64BitsToRat (ws.getD 4 0#64))
    (hEqRt : ∀ r : Fin me, (eqRoots r).val = slvs1GetU32 ws (8 + 2 * nn + nc) r.val)
    (htL : tmps.length = nTmp) (hvL : valWs.length = nn) (hrL : resWs.length = me)
    (houtL : outWs.length = 6)
    (hValOk : ∀ k : Fin nn,
      (valWs.getD k.val fb64IndetWord).Wf ∧ (valWs.getD k.val fb64IndetWord).rad_m ≠ fb64IndetRad)
    (hQ : ∀ (rc : BitVec 64) (tmps' resWs' : List Fb64Word) (outWs' : List (BitVec 64))
      (m' : Mem 64),
      rc ≠ slvs1OkKrawczyk → rc ≠ slvs1OkResidual →
      tmps'.length = nTmp → resWs'.length = me → outWs'.length = 6 →
      outWs'.getD 0 0#64 = outWs.getD 0 0#64 →
      outWs'.getD 1 0#64 = outWs.getD 1 0#64 →
      outWs'.getD 3 0#64 = outWs.getD 3 0#64 →
      outWs'.getD 4 0#64 = outWs.getD 4 0#64 →
      outWs'.getD 5 0#64 = outWs.getD 5 0#64 →
      (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro tmps' v2fWs valWs resWs' dWs jWs ⋆
        array64 outPtr outWs' ⋆ R) m' →
      (rc = 0#64 →
        let maxBits := outWs'.getD 2 0#64
        f64BitsIsFinite maxBits = true ∧ maxBits >>> 63 = 0#64 ∧
        0 ≤ f64BitsToRat maxBits ∧ f64BitsToRat maxBits ≤ epsRes ∧
        (∀ r : Fin me,
          resWs'.getD r.val fb64IndetWord = valWs.getD (eqRoots r).val fb64IndetWord ∧
          (fb64ToKrawIv (valWs.getD (eqRoots r).val fb64IndetWord)).absMax ≤
            f64BitsToRat maxBits)) →
      Q (rc, ()) m') :
    Func.wp Γ (check_residuals_pbody (BitVec.ofNat 64 (16 * nTmp)) isV2)
      (inPtr, scrPtr, outPtr, ()) m Q X := by
  dsimp only [Func.wp, check_residuals_pbody]
  have hEpsFin := eps_finite_of_nonneg hEpsNN
  obtain ⟨capBits, hCapF, hCapS, hCapEq⟩ := eps_cap_exists hEpsNN
  have hNn64 := slvsKraw_zext32_64_of_le hnn
  have hNc64 := slvsKraw_zext32_64_of_le hnc
  have hAlNv := bv64_align8_4x nv (Nat.le_trans hnv (by decide))
  let valPtr := scrPtr + BitVec.ofNat 64 (pOffVal nTmp nv)
  let resPtr := scrPtr + BitVec.ofNat 64 (pOffRes nTmp nv nn)
  have ht0 : 0 < nTmp := Nat.lt_of_lt_of_le (by decide : 0 < 3) hnTmp3
  have ht1 : 1 < nTmp := Nat.lt_of_lt_of_le (by decide : 1 < 3) hnTmp3
  have ht2 : 2 < nTmp := Nat.lt_of_lt_of_le (by decide : 2 < 3) hnTmp3
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i ldNv ldMe ldNn ldNc
      have hldNv : ldNv = BitVec.ofNat 32 nv :=
        (u32_hi_eq (k := 8 / 8) (Nat.lt_of_lt_of_le (by decide) hWs8)).trans (by rw [hNvEq])
      have hldMe : ldMe = BitVec.ofNat 32 me :=
        (u32_lo_eq (k := 16 / 8) (Nat.lt_of_lt_of_le (by decide) hWs8)).trans (by rw [hMeEq])
      have hldNn : ldNn = BitVec.ofNat 32 nn :=
        (u32_hi_eq (k := 16 / 8) (Nat.lt_of_lt_of_le (by decide) hWs8)).trans (by rw [hNnEq])
      have hldNc : ldNc = BitVec.ofNat 32 nc :=
        (u32_lo_eq (k := 24 / 8) (Nat.lt_of_lt_of_le (by decide) hWs8)).trans (by rw [hNcEq])
      rw [hldNv, hldMe, hldNn, hldNc]
      clear ldNv ldMe ldNn ldNc hldNv hldMe hldNn hldNc hNvEq hMeEq hNnEq hNcEq
      obtain ⟨F0, hS0, hU0⟩ := p_scr_focus_tmp (k := 0) (htL ▸ ht0)
        (by fperm hm : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro tmps v2fWs
          valWs resWs dWs jWs ⋆ (array64 outPtr outWs ⋆ R)) m)
      rw [show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hS0 hU0
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      have hws4 : ws[32 / 8]'(Nat.lt_of_lt_of_le (by decide) hWs8) = ws.getD 4 0#64 := by
        simp [List.getD, Nat.lt_of_lt_of_le (by decide : 4 < 8) hWs8]
      rw [hws4]
      refine hFromF64 _ m _ X ⟨F0, hS0, fun wEps m1 hwfEps hwEps _ hm1 => ?_⟩
      have hm1' : (array64 inPtr ws ⋆
          PScrMem nTmp scrPtr nv me nn ro (tmps.set 0 wEps) v2fWs valWs resWs dWs jWs ⋆
          array64 outPtr outWs ⋆ R) m1 := by
        have h := hU0 wEps m1 hm1; fperm h
      have hwEpsEnc : wEps.Encloses (CReal.ofRat epsRes) := by
        rw [hEpsEq]; exact hwEps hEpsFin
      clear hS0 hU0 hm hm1 hwEps hEpsFin hEpsNN hws4 hnv hWs8
      sym => fsteps_nogrp; ftactic =>
      floop_inv
        (inv := fun (maxBits, r, ()) ml =>
          ∃ (tmps' resWs' : List Fb64Word),
            r.toNat ≤ me ∧
            tmps'.length = nTmp ∧
            resWs'.length = me ∧
            tmps'.getD 0 fb64IndetWord = wEps ∧
            (array64 inPtr ws ⋆
              PScrMem nTmp scrPtr nv me nn ro tmps' v2fWs valWs resWs' dWs jWs ⋆
              array64 outPtr outWs ⋆ R) ml ∧
            f64BitsIsFinite maxBits = true ∧
            maxBits >>> 63 = 0#64 ∧
            0 ≤ f64BitsToRat maxBits ∧
            f64BitsToRat maxBits ≤ epsRes ∧
            ∀ k : Fin me, k.val < r.toNat →
              resWs'.getD k.val fb64IndetWord = valWs.getD (eqRoots k).val fb64IndetWord ∧
              (fb64ToKrawIv (valWs.getD (eqRoots k).val fb64IndetWord)).absMax ≤
                f64BitsToRat maxBits)
        (μ := fun (_, r, ()) => me - r.toNat)
      · fjump
        have h0rat : f64BitsToRat (0 : BitVec 64) = 0 := by
          unfold f64BitsToRat; simp [f64SignBit, f64ExpBits, f64FracBits]
          exact dyadicVal_zero (-1074)
        refine ⟨tmps.set 0 wEps, resWs, Nat.zero_le _, by rw [List.length_set, htL],
          hrL, fb64List_getD_set_self (htL ▸ ht0), hm1',
          by decide, by decide, by rw [h0rat]; decide, by rw [h0rat]; exact hepsRes,
          fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      · rename_i ih tmps' resWs' hrLe htL' hrL' htmp0 hm' hMaxF hMaxS hMaxNN hMaxLe hResPre
        have hme65 : me ≤ 65536 := Nat.le_trans hme (by decide)
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hrLt : r.toNat < me := slvsKraw_lt_of_mod32_64 hme65 (by assumption)
              let wEq := 8 + 2 * nn + nc
              have hLdRt := inBuf_load_u32_at (w0 := wEq) (j := r.toNat)
                (u32_word_bound hWsLenGe hrLt) (by fperm hm' : (array64 inPtr ws ⋆ _) _)
              have hPRt : inPtr + (64#64 + 16#64 * (BitVec.ofNat 32 nn).setWidth 64 +
                  8#64 * (BitVec.ofNat 32 nc).setWidth 64 + 4#64 * r) =
                  inPtr + BitVec.ofNat 64 (8 * wEq + 4 * r.toNat) := by
                rw [hNn64, hNc64, bv64_eq_root_off]
              rw [← hPRt] at hLdRt
              refine ⟨_, by simpa using hLdRt, ?_⟩; sym => fsteps_nogrp; ftactic =>
              let rootFin : Fin nn := eqRoots ⟨r.toNat, hrLt⟩
              have hRtEq : slvs1GetU32 ws wEq r.toNat = rootFin.val :=
                (hEqRt ⟨r.toNat, hrLt⟩).symm
              have hRtLt : rootFin.val < nn := rootFin.isLt
              have hRt64 : (BitVec.ofNat 32 (slvs1GetU32 ws wEq r.toNat)).setWidth 64 =
                  BitVec.ofNat 64 rootFin.val := by
                rw [hRtEq]; exact slvsKraw_zext32_64_of_le (Nat.le_trans (Nat.le_of_lt hRtLt) hnn)
              have hValRtOk := hValOk rootFin
              let wRt := valWs.getD rootFin.val fb64IndetWord
              have hPVrt : scrPtr + BitVec.ofNat 64 (16 * nTmp) +
                  (4 * (BitVec.ofNat 32 nv).setWidth 64 + 7 &&& ~~~7) +
                  (BitVec.ofNat 32 (slvs1GetU32 ws wEq r.toNat)).setWidth 64 * 16 =
                  valPtr + BitVec.ofNat 64 (16 * rootFin.val) := by
                rw [hAlNv, hRt64]; dsimp only [valPtr]; unfold pOffVal
                exact bv64_add_mul16_eq scrPtr (16 * nTmp) (slvs1Align8 (4 * nv)) rootFin.val
              have hPRr : scrPtr + BitVec.ofNat 64 (16 * nTmp) +
                  (4 * (BitVec.ofNat 32 nv).setWidth 64 + 7 &&& ~~~7) +
                  (BitVec.ofNat 32 nn).setWidth 64 * 16 + r * 16 =
                  resPtr + BitVec.ofNat 64 (16 * r.toNat) := by
                rw [hAlNv, hNn64]; dsimp only [resPtr]; unfold pOffRes pOffVal
                exact bv64_res_ptr_eq scrPtr (16 * nTmp) (slvs1Align8 (4 * nv)) nn r
              obtain ⟨hL0, hS0c, hL1, hS1c, hL2, hS2c, hmCpy0⟩ :=
                p_scr_copy_val_to_res (rt := rootFin.val) (r := r.toNat)
                  (hvL ▸ hRtLt) (hrL' ▸ hrLt)
                  (by fperm hm' : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro tmps' v2fWs
                    valWs resWs' dWs jWs ⋆ (array64 outPtr outWs ⋆ R)) _)
              let resWs1 := resWs'.set r.toNat wRt
              have hrL1 : resWs1.length = me := by rw [List.length_set, hrL']
              rw [← hPVrt] at hL0 hL1 hL2; rw [← hPRr] at hS0c hS1c hS2c hL1 hL2
              clear hPVrt hPRt hRtEq hRt64 hAlNv hNn64 hNc64 hWsLenGe hEqRt hvL hrL hme hnn hnc
              refine ⟨_, by simpa using hL0, ?_⟩; sym => fsteps_nogrp; ftactic =>
              refine ⟨by simpa using hS0c, ?_⟩; sym => fsteps_nogrp; ftactic =>
              refine ⟨_, by simpa using hL1, ?_⟩; sym => fsteps_nogrp; ftactic =>
              refine ⟨by simpa using hS1c, ?_⟩; sym => fsteps_nogrp; ftactic =>
              refine ⟨_, by simpa using hL2, ?_⟩; sym => fsteps_nogrp; ftactic =>
              refine ⟨by simpa using hS2c, ?_⟩; sym => fsteps_nogrp; ftactic =>
              have hRdResR := p_scr_read_res hmCpy0 (j := r.toNat) (hrL1 ▸ hrLt)
                (by rw [fb64List_getD_set_self (hrL' ▸ hrLt)]; exact hValRtOk.1)
              rw [fb64List_getD_set_self (hrL' ▸ hrLt)] at hRdResR
              obtain ⟨Ft1, hSt1, hUt1⟩ := p_scr_focus_tmp (k := 1) (htL' ▸ ht1) hmCpy0
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [hPRr]
              refine hAbsHi _ _ _ X ⟨wRt, Ft1, hRdResR, hSt1, fun wAbs mA hwfA _ hAbsOk hmA => ?_⟩
              have hmA0 := hUt1 wAbs mA hmA
              have hmA' : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro (tmps'.set 1 wAbs)
                  v2fWs valWs resWs1 dWs jWs ⋆ array64 outPtr outWs ⋆ R) mA := by fperm hmA0
              let tmps1 := tmps'.set 1 wAbs
              have htL1 : tmps1.length = nTmp := by rw [List.length_set, htL']
              have hRdResA := p_scr_read_res hmA0 (j := r.toNat) (hrL1 ▸ hrLt)
                (by rw [fb64List_getD_set_self (hrL' ▸ hrLt)]; exact hValRtOk.1)
              rw [fb64List_getD_set_self (hrL' ▸ hrLt)] at hRdResA
              clear hmCpy0 hL0 hS0c hL1 hS1c hL2 hS2c hRdResR hSt1 hUt1 hmA
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [hPRr]
              refine hAbsBits _ mA _ X ⟨wRt, _, hRdResA, hmA', fun abits _ hAbitsOk => ?_⟩
              obtain ⟨_, hAbsLeU, _, hwAbsEnc⟩ := hAbsOk hValRtOk.2
              obtain ⟨hAbitsFin, hAbitsCap⟩ := hAbitsOk hValRtOk.2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hAbF : f64BitsIsFinite abits = true := by
                      unfold f64BitsIsFinite f64ExpBits
                      exact decide_eq_true (by
                        have hlt : (abits >>> 52 &&& 2047).toNat < (2047 : BitVec 64).toNat :=
                          by assumption
                        exact hlt)
                    obtain ⟨hAbS, _, hULeAb⟩ := hAbitsFin hAbF
                    let newMaxBV : BitVec 64 := f64MaxNonneg maxBits abits
                    have hMaxNew := f64MaxNonneg_sound hMaxF hMaxS hAbF hAbS
                    refine wp_f64_max_nonneg_pure ?_
                    sym => fsteps_nogrp; ftactic =>
                    have hR0 := p_scr_read_tmp hmA0 (j := 0) (htL1 ▸ ht0)
                      (by rw [fb64List_getD_set_ne (by decide), htmp0]; exact hwfEps)
                    rw [fb64List_getD_set_ne (by decide), htmp0,
                      show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hR0
                    have hR1 := p_scr_read_tmp hmA0 (j := 1) (htL1 ▸ ht1)
                      (by rw [fb64List_getD_set_self (htL' ▸ ht1)]; exact hwfA)
                    rw [fb64List_getD_set_self (htL' ▸ ht1)] at hR1
                    obtain ⟨Ft2, hSt2, hUt2⟩ := p_scr_focus_tmp (k := 2) (htL1 ▸ ht2) hmA0
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine hSub _ mA _ X ⟨wEps, wAbs, Ft2, hR0, hR1, hSt2,
                      fun wDiff mD hwfD hdiff hmD => ?_⟩
                    have hmD0 := hUt2 wDiff mD hmD
                    have hmD' : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro
                        (tmps1.set 2 wDiff) v2fWs valWs resWs1 dWs jWs ⋆
                        array64 outPtr outWs ⋆ R) mD := by fperm hmD0
                    let tmps2 := tmps1.set 2 wDiff
                    have htL2 : tmps2.length = nTmp := by rw [List.length_set, htL1]
                    have hR2 := p_scr_read_tmp hmD0 (j := 2) (htL2 ▸ ht2)
                      (by rw [fb64List_getD_set_self (htL1 ▸ ht2)]; exact hwfD)
                    rw [fb64List_getD_set_self (htL1 ▸ ht2)] at hR2
                    clear hmD0 hmD hSt2 hUt2 hmA0 hmA' hR0 hR1
                    sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine hNonneg _ mD _ X ⟨wDiff, _, hR2, hmD', fun nnRc hnnC hnnOk => ?_⟩
                    have hStep := slvsKraw_bv64_step hrLt hme65
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          clear hm' hm1'
                          sym =>
                            fsteps
                            tactic =>
                              rename_i _ pk1 hpk1 _ pk2 hpk2 _ hmS
                              rw [hpk1, hpk2] at hmS
                              exact hQ _ tmps2 resWs1 (outWs.set 2 newMaxBV) _
                                (by decide) (by decide)
                                htL2 hrL1 (by rw [List.length_set, houtL])
                                (by simp [List.getD, houtL]) (by simp [List.getD, houtL])
                                (by simp [List.getD, houtL]) (by simp [List.getD, houtL])
                                (by simp [List.getD, houtL]) (by fperm hmS)
                                (fun h0 => absurd h0 (by decide))
                      · tactic => exact hStep.2.1
                      · tactic =>
                          have hnn1 : nnRc = 1#64 := hnnC.resolve_left (by assumption)
                          have hDiffNN := (hnnOk hnn1).2.2
                            (CReal.ofRat epsRes - CReal.ofRat
                              (dyadicVal (Int.ofNat (wRt.mid_m.toInt.natAbs +
                                wRt.rad_m.toNat)) wRt.exp.toInt))
                            (hdiff _ _ hwEpsEnc hwAbsEnc)
                          have hULeEps : dyadicVal (Int.ofNat (wRt.mid_m.toInt.natAbs +
                              wRt.rad_m.toNat)) wRt.exp.toInt ≤ epsRes := by
                            rw [← CReal.ofRat_sub] at hDiffNN
                            have hr0 := (CReal.ofRat_le_iff 0 _).mp hDiffNN; grind
                          have hAbLeEps : f64BitsToRat abits ≤ epsRes := by
                            have h1 := (hAbitsCap capBits hCapF hCapS
                              (by rw [hCapEq, ← hEpsEq]; exact hULeEps)).2
                            rwa [hCapEq, ← hEpsEq] at h1
                          have hNewMaxLeEps : f64BitsToRat newMaxBV ≤ epsRes := by
                            rcases hMaxNew.2.2.2.2 with heq | heq
                            · exact heq.symm ▸ hMaxLe
                            · exact heq.symm ▸ hAbLeEps
                          exact ⟨tmps2, resWs1, hStep.2.2, htL2, hrL1,
                            by rw [fb64List_getD_set_ne (by decide),
                               fb64List_getD_set_ne (by decide), htmp0],
                            hmD', hMaxNew.1, hMaxNew.2.1,
                            Rat.le_trans hMaxNN hMaxNew.2.2.1, hNewMaxLeEps,
                            fun k hk => by
                              rw [hStep.1] at hk
                              by_cases hke : k.val = r.toNat
                              · have hkf : k = ⟨r.toNat, hrLt⟩ := Fin.ext hke
                                rw [hkf]
                                refine ⟨fb64List_getD_set_self (hrL' ▸ hrLt),
                                  Rat.le_trans (Rat.le_trans hAbsLeU hULeAb)
                                    hMaxNew.2.2.2.1⟩
                              · have hprev := hResPre k (lt_of_le_ne hk hke)
                                exact ⟨by rw [fb64List_getD_set_ne hke]; exact hprev.1,
                                  Rat.le_trans hprev.2 hMaxNew.2.2.1⟩⟩
                · ftactic =>
                    clear hmA0 hm' hm1'
                    sym =>
                      fsteps
                      tactic =>
                        rename_i _ pk1 hpk1 _ pk2 hpk2 _ hmS
                        rw [hpk1, hpk2] at hmS
                        exact hQ _ tmps1 resWs1 (outWs.set 2 0x7FF0000000000000#64) _
                          (by decide) (by decide)
                          htL1 hrL1 (by rw [List.length_set, houtL])
                          (by simp [List.getD, houtL]) (by simp [List.getD, houtL])
                          (by simp [List.getD, houtL]) (by simp [List.getD, houtL])
                          (by simp [List.getD, houtL]) (by fperm hmS)
                          (fun h0 => absurd h0 (by decide))
          · ftactic =>
              have hrEq : r.toNat = me :=
                slvsKraw_eq_of_le_not_mod32_64 hme65 hrLe (by assumption)
              clear hm1'
              sym =>
                fsteps
                tactic =>
                  rename_i _ pk hpk _ hmS
                  rw [hpk] at hmS
                  refine hQ 0#64 tmps' resWs' (outWs.set 2 maxBits) _
                    (by decide) (by decide) htL' hrL'
                    (by rw [List.length_set, houtL])
                    (by simp [List.getD, houtL]) (by simp [List.getD, houtL])
                    (by simp [List.getD, houtL]) (by simp [List.getD, houtL])
                    (by simp [List.getD, houtL]) (by fperm hmS)
                    (fun _ => ?_)
                  have hg2 : (outWs.set 2 maxBits).getD 2 0#64 = maxBits := by
                    simp [List.getD, houtL]
                  rw [hg2]
                  exact ⟨hMaxF, hMaxS, hMaxNN, hMaxLe, fun k => hResPre k (hrEq ▸ k.isLt)⟩

public theorem slvs1_check_residuals_wp (Γ : Env)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hAbsHi : Γ.Has "slvs_ball_abs_hi" slvsBallAbsHiSpec)
    (hAbsBits : Γ.Has "slvs_ball_abs_hi_f64_bits" slvsBallAbsHiF64BitsSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hNonneg : Γ.Has "slvs_ball_nonneg" slvsBallNonnegSpec) :
    ∀ xs m Q X, slvs1CheckResidualsSpec xs m Q X →
      Func.wp Γ slvs1_check_residuals.body xs m Q X := by
  have hbody : slvs1_check_residuals.body = check_residuals_pbody 160#64 false := by c0_kernel_rfl
  rw [hbody]
  rintro ⟨inPtr, scrPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨ws, outWs, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hLens, houtL, hValOk, hQ⟩
  have hE := validInput_extract hV
  have hB := wb_bounds (slvs1_valid_word_bounds hV)
  rw [pScrMem_10_eq] at hm
  exact check_residuals_core_wp Γ 10 false (by decide) hFromF64 hAbsHi hAbsBits hSub hNonneg
    inPtr scrPtr outPtr m Q X ws outWs P.nVars P.mEqs P.nNodes P.nConsts P.resOnly P.epsRes
    P.eqRoots tmps valWs resWs dWs jWs v2fWs R hm
    P.hnVars.2 P.hmEqs.2.1 P.hnNodes.2 P.hnConsts P.hepsRes
    hB.1 hB.2.1
    hE.2.2.2.1.symm hE.2.2.2.2.1.symm hE.2.2.2.2.2.1.symm hE.2.2.2.2.2.2.1.symm
    (eps_nonneg_of_header1 hE.1) hE.2.2.2.2.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hLens.1 hLens.2.2.1 hLens.2.2.2.1 houtL
    (fun k => ⟨(hValOk k k.isLt).1, (hValOk k k.isLt).2.1⟩) hQ

public theorem slvsKraw_check_residuals_v2_wp (Γ : Env)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hAbsHi : Γ.Has "slvs_ball_abs_hi" slvs2BallAbsHiSpec)
    (hAbsBits : Γ.Has "slvs_ball_abs_hi_f64_bits" slvs2BallAbsHiF64BitsSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hNonneg : Γ.Has "slvs_ball_nonneg" slvs2BallNonnegSpec) :
    ∀ xs m Q X, slvs2CheckResidualsSpec xs m Q X →
      Func.wp Γ Src.Slvs2KrawczykCheck.slvs2_check_residuals.body xs m Q X := by
  have hbody : Src.Slvs2KrawczykCheck.slvs2_check_residuals.body =
      check_residuals_pbody 512#64 true := by c0_kernel_rfl
  rw [hbody]
  rintro ⟨inPtr, scrPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨ws, outWs, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hLens, houtL, hValOk, hQ⟩
  have hE := Slvs2Helpers.Kit.slvs2_validInput_extract hV
  have hB := wb_bounds (Slvs2Helpers.Kit.slvs1_valid_word_bounds hV)
  have hPV := Slvs2Helpers.Kit.validInput_valid hV
  rw [pScrMem_32_eq] at hm
  exact check_residuals_core_wp Γ 32 true (by decide) hFromF64 hAbsHi hAbsBits hSub hNonneg
    inPtr scrPtr outPtr m Q X ws outWs P.nVars P.mEqs P.nNodes P.nConsts P.resOnly P.epsRes
    P.eqRoots tmps valWs resWs dWs jWs v2fWs R hm
    hPV.hnVars.2 hPV.hmEqs.2.1 hPV.hnNodes.2 hPV.hnConsts hPV.hepsRes
    hB.1 hB.2.1
    hE.2.2.2.1.symm hE.2.2.2.2.1.symm hE.2.2.2.2.2.1.symm hE.2.2.2.2.2.2.1.symm
    (eps_nonneg_of_header2 hE.1) hE.2.2.2.2.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hLens.1 hLens.2.2.1 hLens.2.2.2.1 houtL
    (fun k => ⟨(hValOk k k.isLt).1, (hValOk k k.isLt).2.1⟩)
    (fun rc tmps' resWs' outWs' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hm' hok => by
      rw [← pScrMem_32_eq] at hm'
      exact hQ rc tmps' resWs' outWs' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hm' hok)

/-! ## 3. Unified Parametric `check_guards` WP (`0` `wp`-unfold, `0` `cutsat`) -/

private theorem check_guards_core_wp (Γ : Env) (nTmp : Nat) (isV2 : Bool)
    (hSgn : Γ.Has "brep_fb64_sgn" brepFb64SgnSpec)
    (inPtr scrPtr : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (ws : List (BitVec 64)) (fl nv me nn nc ng : Nat) (ro : Bool)
    (guardRoots : Fin ng → Fin nn)
    (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
    (R : Mem 64 → Prop)
    (hm : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hfl : fl < 4 ∧ ro = (fl % 2 == 1))
    (hnv : nv ≤ 2048) (hme : me ≤ 2048) (hnn : nn ≤ 65536) (hnc : nc ≤ 65536) (hngB : ng ≤ 2048)
    (hWs8 : 8 ≤ ws.length)
    (hFlEq : fl = slvs1GetU32 ws 0 2)
    (hNvEq : nv = slvs1GetU32 ws 0 3)
    (hMeEq : me = slvs1GetU32 ws 0 4)
    (hNnEq : nn = slvs1GetU32 ws 0 5)
    (hNcEq : nc = slvs1GetU32 ws 0 6)
    (hNgEq : ng = slvs1GetU32 ws 0 7)
    (hGuardWB :
      let mU32 := slvs1Align8 (4 * me) / 8
      let wGuard := 8 + 2 * nn + nc + 2 * mU32 + nv + me + (if ro then 0 else me * me) + nv
      (0 < ng → wGuard + slvs1Align8 (4 * ng) / 8 ≤ ws.length) ∧
      ∀ g : Fin ng, (guardRoots g).val =
        slvs1GetU32 ws (8 + 2 * nn + nc + mU32 + mU32 + nv + me + (if ro then 0 else me * me) + nv)
          g.val)
    (hvL : valWs.length = nn)
    (hValWf : ∀ k : Fin nn, (valWs.getD k.val fb64IndetWord).Wf)
    (hQ : ∀ rc : BitVec 64,
      rc ≠ slvs1OkKrawczyk → rc ≠ slvs1OkResidual →
      (rc = 0#64 → ∀ g : Fin ng, (0 : Rat) < (fb64ListToKrawIv valWs (guardRoots g)).lo) →
      Q (rc, ()) m) :
    Func.wp Γ (check_guards_pbody (BitVec.ofNat 64 (16 * nTmp)) isV2)
      (inPtr, scrPtr, ()) m Q X := by
  dsimp only [Func.wp, check_guards_pbody]
  have hmIn : (array64 inPtr ws ⋆ (PScrMem nTmp scrPtr nv me nn ro tmps v2fWs
      valWs resWs dWs jWs ⋆ R)) m := by fperm hm
  have h2ws : 16 ≤ 2 * ws.length := Nat.mul_le_mul_left 2 hWs8
  have hLdFl := inBuf_load_u32 (j := 2) (Nat.lt_of_lt_of_le (by decide) h2ws) hmIn
  have hLdNv := inBuf_load_u32 (j := 3) (Nat.lt_of_lt_of_le (by decide) h2ws) hmIn
  have hLdMe := inBuf_load_u32 (j := 4) (Nat.lt_of_lt_of_le (by decide) h2ws) hmIn
  have hLdNn := inBuf_load_u32 (j := 5) (Nat.lt_of_lt_of_le (by decide) h2ws) hmIn
  have hLdNc := inBuf_load_u32 (j := 6) (Nat.lt_of_lt_of_le (by decide) h2ws) hmIn
  have hLdNg := inBuf_load_u32 (j := 7) (Nat.lt_of_lt_of_le (by decide) h2ws) hmIn
  rw [← hFlEq] at hLdFl; rw [← hNvEq] at hLdNv; rw [← hMeEq] at hLdMe
  rw [← hNnEq] at hLdNn; rw [← hNcEq] at hLdNc; rw [← hNgEq] at hLdNg
  have hFl64 := slvsKraw_zext32_64_of_le (Nat.le_of_lt (Nat.lt_trans hfl.1 (by decide)))
  have hNv64 := slvsKraw_zext32_64_of_le (Nat.le_trans hnv (by decide))
  have hMe64 := slvsKraw_zext32_64_of_le (Nat.le_trans hme (by decide))
  have hNn64 := slvsKraw_zext32_64_of_le hnn
  have hNc64 := slvsKraw_zext32_64_of_le hnc
  have hng65 : ng ≤ 65536 := Nat.le_trans hngB (by decide)
  let resOnlyBV : BitVec 64 := if ro then 1#64 else 0#64
  let mU32 := slvs1Align8 (4 * me) / 8
  let wGuard := 8 + 2 * nn + nc + 2 * mU32 + nv + me + (if ro then 0 else me * me) + nv
  let offG0 : BitVec 64 := BitVec.ofNat 64 (8 * (wGuard - nv))
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ⟨_, by simpa using hLdFl, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨_, by simpa using hLdNv, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨_, by simpa using hLdMe, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨_, by simpa using hLdNn, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨_, by simpa using hLdNc, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨_, by simpa using hLdNg, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine wp_join1_pure resOnlyBV ?_ (fun J1 hJ1 => ?_)
      · intro _
        sym => fsteps_nogrp; ftactic =>
        refine wp_join1_pure offG0 ?_ (fun J2 hJ2 => ?_)
        · intro _
          sym => fsteps_nogrp; ftactic =>
          have hAlNv := bv64_align8_4x nv (Nat.le_trans hnv (by decide))
          let valPtr := scrPtr + BitVec.ofNat 64 (pOffVal nTmp nv)
          have hValPtrEq : scrPtr + BitVec.ofNat 64 (16 * nTmp) +
              (4 * (BitVec.ofNat 32 nv).setWidth 64 + 7 &&& ~~~7) = valPtr := by
            rw [hAlNv]; dsimp only [valPtr]; unfold pOffVal
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          floop_inv
            (inv := fun (g, ()) ml =>
              ml = m ∧ g.toNat ≤ ng ∧
              ∀ k : Fin ng, k.val < g.toNat →
                (0 : Rat) < (fb64ListToKrawIv valWs (guardRoots k)).lo)
            (μ := fun (g, ()) => ng - g.toNat)
          · fjump
            exact ⟨rfl, Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
          · rename_i ih hgLe hPre
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hgLt : g.toNat < ng := slvsKraw_lt_of_mod32_64 hng65 (by assumption)
                  have hgBnd : 2 * wGuard + g.toNat < 2 * ws.length :=
                    u32_word_bound (hGuardWB.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) hgLt)) hgLt
                  have hLdG := inBuf_load_u32_at (w0 := wGuard) (j := g.toNat) hgBnd hmIn
                  have hPG : inPtr + (offG0 + 8#64 * (BitVec.ofNat 32 nv).setWidth 64 +
                      4#64 * g) = inPtr + BitVec.ofNat 64 (8 * wGuard + 4 * g.toNat) := by
                    rw [hNv64]; dsimp only [offG0]
                    have hw : wGuard - nv + nv = wGuard := wGuard_sub_add_nv _ nv
                    rw [bv64_guard_idx, hw]
                  rw [← hPG] at hLdG
                  refine ⟨_, by simpa using hLdG, ?_⟩; sym => fsteps_nogrp; ftactic =>
                  let grFin : Fin nn := guardRoots ⟨g.toNat, hgLt⟩
                  have hGrEq' : slvs1GetU32 ws wGuard g.toNat = grFin.val := by
                    have h1 := hGuardWB.2 ⟨g.toNat, hgLt⟩
                    rw [wGuard_sum_assoc] at h1; exact h1.symm
                  have hGrLt : grFin.val < nn := grFin.isLt
                  have hGr64 : (BitVec.ofNat 32 (slvs1GetU32 ws wGuard g.toNat)).setWidth 64 =
                      BitVec.ofNat 64 grFin.val := by
                    rw [hGrEq']; exact slvsKraw_zext32_64_of_le (Nat.le_trans (Nat.le_of_lt hGrLt)
                      hnn)
                  have hRdGr := p_scr_read_val hm (j := grFin.val) (hvL ▸ hGrLt) (hValWf grFin)
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  have hPVg : scrPtr + BitVec.ofNat 64 (16 * nTmp) +
                      (4 * (BitVec.ofNat 32 nv).setWidth 64 + 7 &&& ~~~7) +
                      (BitVec.ofNat 32 (slvs1GetU32 ws wGuard g.toNat)).setWidth 64 * 16 =
                      valPtr + BitVec.ofNat 64 (16 * grFin.val) := by
                    rw [hValPtrEq, hGr64, bv64_mul16_comm]
                  rw [hPVg]
                  refine hSgn _ m _ X ⟨_, _, hRdGr, hm, fun rc _ hsgnP _ => ?_⟩
                  have hStep := slvsKraw_bv64_step hgLt hng65
                  sym =>
                    fsteps_nogrp
                    · tactic => decide
                    · tactic => decide
                    · tactic => exact fun h0 => absurd h0 (by decide)
                    · tactic => exact hStep.2.1
                    · tactic =>
                        have hpos := (brep_fb64_sgn_pos_lo (hsgnP hc)).2
                        exact ⟨rfl, hStep.2.2, fun k hk => by
                          rw [hStep.1] at hk
                          by_cases hke : k.val = g.toNat
                          · have hkf : k = ⟨g.toNat, hgLt⟩ := Fin.ext hke
                            rw [hkf]; exact hpos
                          · exact hPre k (lt_of_le_ne hk hke)⟩
              · tactic => decide
              · tactic => decide
              · tactic =>
                  have hgEq : g.toNat = ng :=
                    slvsKraw_eq_of_le_not_mod32_64 hng65 hgLe (by assumption)
                  exact fun _ k => hPre k (hgEq ▸ k.isLt)
        · have hAlMe := bv64_align8_4x me (Nat.le_trans hme (by decide))
          have ha8 := slvs1Align8_div8_mul8 (4 * me)
          sym =>
            fsteps
            · tactic =>
                have hroF : ro = false := bool_of_flagBV_eq hc
                have heq : 64 + 16 * (BitVec.ofNat 32 nn).setWidth 64 +
                    8 * (BitVec.ofNat 32 nc).setWidth 64 +
                    2 * (4 * (BitVec.ofNat 32 me).setWidth 64 + 7 &&& ~~~7) +
                    8 * (BitVec.ofNat 32 nv).setWidth 64 +
                    8 * (BitVec.ofNat 32 me).setWidth 64 +
                    8 * (BitVec.ofNat 32 me).setWidth 64 *
                      (BitVec.ofNat 32 me).setWidth 64 = offG0 := by
                  rw [hNn64, hNc64, hAlMe, ← ha8, hNv64, hMe64, bv64_guard_off1]
                  dsimp only [offG0, wGuard, mU32]; rw [hroF, ite_eq_right (by decide)]
                  congr 1; exact wGuard_off_false nn nc (slvs1Align8 (4 * me) / 8) nv me
                rw [heq]; exact hJ2
            · tactic =>
                have hroT : ro = true := bool_of_flagBV_ne hc
                have heq : 64 + 16 * (BitVec.ofNat 32 nn).setWidth 64 +
                    8 * (BitVec.ofNat 32 nc).setWidth 64 +
                    2 * (4 * (BitVec.ofNat 32 me).setWidth 64 + 7 &&& ~~~7) +
                    8 * (BitVec.ofNat 32 nv).setWidth 64 +
                    8 * (BitVec.ofNat 32 me).setWidth 64 = offG0 := by
                  rw [hNn64, hNc64, hAlMe, ← ha8, hNv64, hMe64, bv64_guard_off0]
                  dsimp only [offG0, wGuard, mU32]; rw [ite_eq_left hroT]
                  congr 1; exact wGuard_off_true nn nc (slvs1Align8 (4 * me) / 8) nv me
                rw [heq]; exact hJ2
      · sym =>
          fsteps
          · tactic =>
              have hroT : ro = true := by
                rw [hFl64] at hc; rw [hfl.2]; exact flags_bit1_ne_zero hfl.1 hc
              have heq : (1 : BitVec 64) = resOnlyBV := (ite_eq_left hroT).symm
              rw [heq]; exact hJ1
          · tactic =>
              have hroF : ro = false := by
                rw [hFl64] at hc; rw [hfl.2]; exact (flags_bit1_eq_zero hfl.1).mp hc
              have heq : (0 : BitVec 64) = resOnlyBV :=
                (ite_eq_right (by rw [hroF]; decide)).symm
              rw [heq]; exact hJ1

public theorem slvs1_check_guards_wp (Γ : Env)
    (hSgn : Γ.Has "brep_fb64_sgn" brepFb64SgnSpec) :
    ∀ xs m Q X, slvs1CheckGuardsSpec xs m Q X → Func.wp Γ slvs1_check_guards.body xs m Q X := by
  have hbody : slvs1_check_guards.body = check_guards_pbody 160#64 false := by c0_kernel_rfl
  rw [hbody]
  rintro ⟨inPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨ws, P, useBoxRad, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hLens, hbgT, hValOk, hQ⟩
  have hE := validInput_extract hV
  have hB := wb_bounds (slvs1_valid_word_bounds hV)
  rw [pScrMem_10_eq] at hm
  refine check_guards_core_wp Γ 10 false hSgn inPtr scrPtr m Q X ws
    P.flags P.nVars P.mEqs P.nNodes P.nConsts P.nGuards P.resOnly P.guardRoots
    tmps valWs resWs dWs jWs v2fWs R hm
    ⟨P.hflags.1, P.hflags.2.1⟩ P.hnVars.2 P.hmEqs.2.1 P.hnNodes.2 P.hnConsts (P.hnGuards.1 hbgT)
    hB.1
    hE.2.2.1 hE.2.2.2.1 hE.2.2.2.2.1 hE.2.2.2.2.2.1 hE.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.1
    ⟨fun hng0 => by
       have hWB := hB.2.2; simp only [hbgT, hng0, and_self, ↓reduceIte] at hWB
       exact hWB ▸ Nat.le_refl _,
     fun g => by
       have h1 := hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hbgT g
       rw [ite_eq_left hbgT] at h1; exact h1⟩
    hLens.2.2.1 (fun k => (hValOk k k.isLt).1) hQ

public theorem slvsKraw_check_guards_v2_wp (Γ : Env)
    (hSgn : Γ.Has "brep_fb64_sgn" brepFb64SgnSpec) :
    ∀ xs m Q X, slvs2CheckGuardsSpec xs m Q X →
      Func.wp Γ Src.Slvs2KrawczykCheck.slvs2_check_guards.body xs m Q X := by
  have hbody : Src.Slvs2KrawczykCheck.slvs2_check_guards.body =
      check_guards_pbody 512#64 true := by c0_kernel_rfl
  rw [hbody]
  rintro ⟨inPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨ws, P, useBoxRad, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hLens, hbgT, hValOk, hQ⟩
  have hE := Slvs2Helpers.Kit.slvs2_validInput_extract hV
  have hB := wb_bounds (Slvs2Helpers.Kit.slvs1_valid_word_bounds hV)
  have hPV := Slvs2Helpers.Kit.validInput_valid hV
  rw [pScrMem_32_eq] at hm
  refine check_guards_core_wp Γ 32 true hSgn inPtr scrPtr m Q X ws
    P.flags P.nVars P.mEqs P.nNodes P.nConsts P.nGuards P.resOnly P.guardRoots
    tmps valWs resWs dWs jWs v2fWs R hm
    ⟨hPV.hflags.1, hPV.hflags.2.1⟩ hPV.hnVars.2 hPV.hmEqs.2.1 hPV.hnNodes.2 hPV.hnConsts
    (hPV.hnGuards.1 hbgT) hB.1
    hE.2.2.1 hE.2.2.2.1 hE.2.2.2.2.1 hE.2.2.2.2.2.1 hE.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.1
    ⟨fun hng0 => by
       have hWB := hB.2.2; simp only [hbgT, hng0, and_self, ↓reduceIte] at hWB
       exact hWB ▸ Nat.le_refl _,
     fun g => by
       have h1 := hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hbgT g
       rw [ite_eq_left hbgT] at h1; exact h1⟩
    hLens.2.2.1 (fun k => (hValOk k k.isLt).1) hQ

#assert_std3 slvs1_check_residuals_wp
#assert_std3 slvsKraw_check_residuals_v2_wp
#assert_std3 slvs1_check_guards_wp
#assert_std3 slvsKraw_check_guards_v2_wp

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.ResGuardWp
