/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckSpecs
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.Slvs2CheckSpecs
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckHelpers
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2Wire
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2CheckHelpers
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckBallMath
import LeanQbe.T.Examples.BRep.Proofs.Tier0Math
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import Lean.Elab.Command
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
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.BitVecHelpers

/-!
# `NumOpt.Slvs.Proofs.KrawczykCheckAdWp`: FrameCalc V2.8 WPs for Forward-Mode Slope AD

Verifies the `3` forward-mode algebraic-slope AD functions (`slvs1_ad_node`, `slvs1_ad_column`,
`slvs1_ad_jacobian`) producing `DagStrictValIvOk` + `DagSlopeIvOk` (using 2-point convexity
`fb64_sqr_encloses_mul_nonzero` for `DIV`!). 100% FrameCalc V2.8 (`<= std3`, `0 sorry`, zero
`bv_omega`, zero `sep_ac`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.AdWp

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
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2Helpers (slvs2Fb64ArrayAt_set
  slvs2Fb64ArrayAt_split slvs2ValPrefixOk_full_to_dagValIvOk)
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.BitVecHelpers
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Helpers.Kit (ad_node_a_off ad_node_b_word ad_node_op_le_8
  ad_node_op_of_eq ad_node_op_word ad_node_val_ptr_eq brep_fb64_sgn_pos_lo bv64_align8_4x
  f64_one_bits_rat fb64List_getD_set_ne fb64List_getD_set_self fb64_copy_sep
  ofInt32_ofBytes_toBytes4 scr_focus_tmp scr_read_tmp scr_read_tmp_set0_after1 scr_read_tmp_set_self
  scr_read_val slvs1_valid_word_bounds u32_hi_eq_at u32_lo_eq_at u32_load_at_eq wp_join0_jump)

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
    | .lit (.strVal s) =>
      if s == "slvs1_ad_node" || s == "slvs1_ad_column" then
        let s2 := "slvs2_" ++ (s.drop 6).toString
        mkApp4 (Lean.mkConst ``cond [.one]) (Lean.mkConst ``String)
          symFlagFVar (mkStrLit s2) (mkStrLit s)
      else e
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
    (`ad_column_pbody, ``slvs1_ad_column_body),
    (`ad_jacobian_pbody, ``slvs1_ad_jacobian_body)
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

/-! ## 1. Private Join, Pointer, Scratch-Memory & 2-Point Slope Helpers -/

private theorem div_hnz_of_krawIv {wb : Fb64Word}
    (h : (0 : Rat) < (fb64ToKrawIv wb).lo ∨ (fb64ToKrawIv wb).hi < (0 : Rat)) :
    Int.ofNat wb.rad_m.toNat < wb.mid_m.toInt ∨
      wb.mid_m.toInt < -(Int.ofNat wb.rad_m.toNat) := by
  unfold fb64ToKrawIv at h; dsimp only at h
  rcases h with hpos | hneg
  · left
    rw [dyadicVal_eq_zpow] at hpos
    have hp : (0 : Rat) < (2 : Rat) ^ wb.exp.toInt := Rat.zpow_pos (by decide)
    exact Classical.byContradiction fun hle => by
      have hmi : wb.mid_m.toInt - Int.ofNat wb.rad_m.toNat ≤ 0 := by grind
      have hmr : ((wb.mid_m.toInt - Int.ofNat wb.rad_m.toNat : Int) : Rat) ≤ (0 : Int) :=
        Rat.intCast_le_intCast.mpr hmi
      have hmul := Rat.mul_le_mul_of_nonneg_right hmr (Rat.le_of_lt hp)
      rw [show ((0 : Int) : Rat) = 0 from rfl, Rat.zero_mul] at hmul
      grind
  · right
    rw [dyadicVal_eq_zpow] at hneg
    have hp : (0 : Rat) < (2 : Rat) ^ wb.exp.toInt := Rat.zpow_pos (by decide)
    exact Classical.byContradiction fun hge => by
      have hmi : (0 : Int) ≤ wb.mid_m.toInt + Int.ofNat wb.rad_m.toNat := by grind
      have hmr : ((0 : Int) : Rat) ≤ ((wb.mid_m.toInt + Int.ofNat wb.rad_m.toNat : Int) : Rat) :=
        Rat.intCast_le_intCast.mpr hmi
      have hmul := Rat.mul_le_mul_of_nonneg_right hmr (Rat.le_of_lt hp)
      rw [show ((0 : Int) : Rat) = 0 from rfl, Rat.zero_mul] at hmul
      grind

private theorem adPrefixOk_set_at {P : Slvs1Problem} {valWs dWs : List Fb64Word}
    {targetVar : Fin P.nVars} {i : Nat} {w : Fb64Word}
    (hi : i < P.nNodes) (hpre : AdPrefixOk P valWs dWs targetVar i)
    (hcur : SlopeNodeOkAt P valWs (dWs.set i w) targetVar ⟨i, hi⟩) :
    AdPrefixOk P valWs (dWs.set i w) targetVar (i + 1) := by
  intro k hkLt
  by_cases heq : k.val = i
  · have hkeq : k = ⟨i, hi⟩ := Fin.ext heq; rw [hkeq]; exact hcur
  · have hkPre : k.val < i := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hkLt) heq
    have hold := hpre k hkPre
    have hnd := P.hnodes k
    have hwk : (dWs.set i w).getD k.val fb64IndetWord = dWs.getD k.val fb64IndetWord :=
      fb64List_getD_set_ne heq
    have hivK : fb64ListToKrawIv (dWs.set i w) k = fb64ListToKrawIv dWs k := by
      unfold fb64ListToKrawIv; rw [hwk]
    unfold SlopeNodeOkAt at hold ⊢
    dsimp only at hold ⊢
    rw [hwk, hivK]
    refine ⟨hold.1, hold.2.1, ?_⟩
    have hm := hold.2.2
    have hdi : ∀ j : Fin P.nNodes, j.val < k.val →
        fb64ListToKrawIv (dWs.set i w) j = fb64ListToKrawIv dWs j := fun j hj => by
      unfold fb64ListToKrawIv; rw [fb64List_getD_set_ne (Nat.ne_of_lt (Nat.lt_trans hj hkPre))]
    unfold SlvsNode.ValidWireAt at hnd
    generalize hndK : P.nodes k = nd at hm hnd ⊢
    cases hop : nd.op <;> rw [hop] at hm hnd
    · exact hm
    · exact hm
    · intro ha hb su sv hsu hsv
      rw [hdi ⟨nd.a, ha⟩ hnd.1] at hsu; rw [hdi ⟨nd.b, hb⟩ hnd.2] at hsv
      exact hm ha hb su sv hsu hsv
    · intro ha hb su sv hsu hsv
      rw [hdi ⟨nd.a, ha⟩ hnd.1] at hsu; rw [hdi ⟨nd.b, hb⟩ hnd.2] at hsv
      exact hm ha hb su sv hsu hsv
    · intro ha hb u v' su sv hu hv' hsu hsv
      rw [hdi ⟨nd.a, ha⟩ hnd.1] at hsu; rw [hdi ⟨nd.b, hb⟩ hnd.2] at hsv
      exact hm ha hb u v' su sv hu hv' hsu hsv
    · intro ha hb u v v' su sv hu hv hv' hsu hsv
      rw [hdi ⟨nd.a, ha⟩ hnd.1] at hsu; rw [hdi ⟨nd.b, hb⟩ hnd.2] at hsv
      exact hm ha hb u v v' su sv hu hv hv' hsu hsv
    · intro ha su hsu; rw [hdi ⟨nd.a, ha⟩ hnd.1] at hsu; exact hm ha su hsu
    · intro ha; refine ⟨(hm ha).1, fun u u' su hu hu' hsu => ?_⟩
      rw [hdi ⟨nd.a, ha⟩ hnd.1] at hsu; exact (hm ha).2 u u' su hu hu' hsu
    · intro ha u u' su hu hu' hsu
      rw [hdi ⟨nd.a, ha⟩ hnd.1] at hsu; exact hm ha u u' su hu hu' hsu

private theorem scr_read_d {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs1Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {j : Nat} (hroF : P.resOnly = false)
    (hm : (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hj : j < dWs.length) (hwf : (dWs.getD j fb64IndetWord).Wf) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (slvs1OffD P.nVars P.mEqs P.nNodes) +
      BitVec.ofNat 64 (16 * j)) (dWs.getD j fb64IndetWord) := by
  unfold Slvs1ScrMem at hm; rw [hroF] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
  have hm' : (Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
      (array64 inPtr ws ⋆ Fb64ArrayAt scrPtr tmps ⋆ array (t := i32) (scrPtr + 160#64) v2fWs ⋆
       Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffVal P.nVars)) valWs ⋆
       Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffRes P.nVars P.nNodes)) resWs ⋆
       Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffJ P.nVars P.mEqs P.nNodes)) jWs ⋆
       R)) m := by fperm hm
  exact fb64ArrayAt_reads hj hm' hwf

private theorem scr_focus_d {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs1Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Nat} (hroF : P.resOnly = false) (hk : k < dWs.length)
    (hm : (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m) :
    ∃ F : Mem 64 → Prop,
      (Fb64Slot (scrPtr + BitVec.ofNat 64 (slvs1OffD P.nVars P.mEqs P.nNodes) +
        BitVec.ofNat 64 (16 * k)) ⋆ F) m ∧
      ∀ (w' : Fb64Word) (m' : Mem 64),
        (Fb64WordAt (scrPtr + BitVec.ofNat 64 (slvs1OffD P.nVars P.mEqs P.nNodes) +
          BitVec.ofNat 64 (16 * k)) w' ⋆ F) m' →
        (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs
          (dWs.set k w') jWs ⋆ R) m' := by
  unfold Slvs1ScrMem at hm ⊢; rw [hroF] at hm ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
  let dp := scrPtr + BitVec.ofNat 64 (slvs1OffD P.nVars P.mEqs P.nNodes)
  let rest : Mem 64 → Prop :=
    array64 inPtr ws ⋆ Fb64ArrayAt scrPtr tmps ⋆ array (t := i32) (scrPtr + 160#64) v2fWs ⋆
    Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffVal P.nVars)) valWs ⋆
    Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffRes P.nVars P.nNodes)) resWs ⋆
    Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffJ P.nVars P.mEqs P.nNodes)) jWs ⋆ R
  have hm1 : (Fb64ArrayAt dp dWs ⋆ rest) m := by dsimp only [dp, rest]; fperm hm
  have hm2 := fb64ArrayAt_focus_slot hk hm1
  refine ⟨(Fb64ArrayAt dp (dWs.take k) ⋆
      Fb64ArrayAt (dp + BitVec.ofNat 64 (16 * (k + 1))) (dWs.drop (k + 1))) ⋆ rest,
    hm2, fun w' m' hm' => ?_⟩
  have hm3 : (Fb64ArrayAt dp (dWs.set k w') ⋆ rest) m' := fb64ArrayAt_set hk w' (by fperm hm')
  dsimp only [dp, rest] at hm3; fperm hm3

private theorem scr_copy_d_to_j {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {P : Slvs1Problem} {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {rt dst : Nat} (hroF : P.resOnly = false)
    (hrt : rt < dWs.length) (hdst : dst < jWs.length)
    (hm : (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m) :
    let w := dWs.getD rt fb64IndetWord
    let sp := scrPtr + BitVec.ofNat 64 (slvs1OffD P.nVars P.mEqs P.nNodes) +
      BitVec.ofNat 64 (16 * rt)
    let dp := scrPtr + BitVec.ofNat 64 (slvs1OffJ P.nVars P.mEqs P.nNodes) +
      BitVec.ofNat 64 (16 * dst)
    let m1 := storeMem m i64 dp w.mid_m
    let m2 := storeMem m1 i32 (dp + 8#64) w.rad_m
    let m3 := storeMem m2 i32 (dp + 12#64) w.exp
    loadVal m i64 sp = some w.mid_m ∧
    storeOk m i64 dp ∧
    loadVal m1 i32 (sp + 8#64) = some w.rad_m ∧
    storeOk m1 i32 (dp + 8#64) ∧
    loadVal m2 i32 (sp + 12#64) = some w.exp ∧
    storeOk m2 i32 (dp + 12#64) ∧
    (array64 inPtr ws ⋆
      Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs (jWs.set dst w) ⋆ R) m3 := by
  have hget : dWs.getD rt fb64IndetWord = dWs[rt]'hrt := by simp [List.getD, hrt]
  unfold Slvs1ScrMem at hm ⊢; rw [hroF] at hm ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
  let dp0 := scrPtr + BitVec.ofNat 64 (slvs1OffD P.nVars P.mEqs P.nNodes)
  let jp0 := scrPtr + BitVec.ofNat 64 (slvs1OffJ P.nVars P.mEqs P.nNodes)
  rw [fb64ArrayAt_split dWs rt hrt, fb64ArrayAt_split jWs dst hdst] at hm
  let rest : Mem 64 → Prop :=
    Fb64ArrayAt dp0 (dWs.take rt) ⋆
    Fb64ArrayAt (dp0 + BitVec.ofNat 64 (16 * (rt + 1))) (dWs.drop (rt + 1)) ⋆
    Fb64ArrayAt jp0 (jWs.take dst) ⋆
    Fb64ArrayAt (jp0 + BitVec.ofNat 64 (16 * (dst + 1))) (jWs.drop (dst + 1)) ⋆
    array64 inPtr ws ⋆ Fb64ArrayAt scrPtr tmps ⋆ array (t := i32) (scrPtr + 160#64) v2fWs ⋆
    Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffVal P.nVars)) valWs ⋆
    Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffRes P.nVars P.nNodes)) resWs ⋆ R
  have hm1 : (Fb64WordAt (dp0 + BitVec.ofNat 64 (16 * rt)) (dWs[rt]'hrt) ⋆
      Fb64WordAt (jp0 + BitVec.ofNat 64 (16 * dst)) (jWs[dst]'hdst) ⋆ rest) m := by
    dsimp only [dp0, jp0, rest]; fperm hm
  have hm2 : (Fb64WordAt (dp0 + BitVec.ofNat 64 (16 * rt)) (dWs[rt]'hrt) ⋆
      Fb64Slot (jp0 + BitVec.ofNat 64 (16 * dst)) ⋆ rest) m := by
    have h0 : (Fb64WordAt (jp0 + BitVec.ofNat 64 (16 * dst)) (jWs[dst]'hdst) ⋆
        (Fb64WordAt (dp0 + BitVec.ofNat 64 (16 * rt)) (dWs[rt]'hrt) ⋆ rest)) m := by fperm hm1
    have h1 := fb64WordAt_to_slot h0
    fperm h1
  obtain ⟨h0, h1, h2, h3, h4, h5, hm3⟩ := fb64_copy_sep hm2
  rw [hget]
  refine ⟨h0, h1, h2, h3, h4, h5, ?_⟩
  have hjSet := fb64ArrayAt_set hdst (dWs[rt]'hrt) (by dsimp only [rest] at hm3; fperm hm3)
  rw [fb64ArrayAt_split dWs rt hrt]; dsimp only [dp0, jp0] at hjSet ⊢; fperm hjSet

private theorem fb64Word_zero_inIv :
    CReal.inIv (0 : CReal) (fb64ToKrawIv ⟨0#64, 0#32, 0#32⟩) := by
  unfold CReal.inIv fb64ToKrawIv
  have hd0 : dyadicVal (0 - Int.ofNat 0) 0 = 0 := dyadicVal_zero 0
  have hd1 : dyadicVal (0 + Int.ofNat 0) 0 = 0 := dyadicVal_zero 0
  change CReal.ofRat (dyadicVal (0 - Int.ofNat 0) 0) ≤ 0 ∧
    0 ≤ CReal.ofRat (dyadicVal (0 + Int.ofNat 0) 0)
  rw [hd0, hd1]; exact ⟨CReal.le_refl 0, CReal.le_refl 0⟩

private theorem scr_read_tmp_set2_after34 {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {P : Slvs1Problem} {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {w2 w3 w4 : Fb64Word} (hL : tmps.length = slvs1TmpBalls)
    (hwf2 : w2.Wf)
    (hm : (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P (((tmps.set 2 w2).set 3 w3).set 4 w4) v2fWs
      valWs resWs dWs jWs ⋆ R) m) :
    Fb64Reads m (scrPtr + 32#64) w2 := by
  have h := scr_read_tmp hm (j := 2)
    (by rw [List.length_set, List.length_set, List.length_set, hL]; decide)
    (by rw [fb64List_getD_set_ne (by decide), fb64List_getD_set_ne (by decide),
        fb64List_getD_set_self (by rw [hL]; decide)]; exact hwf2)
  rw [fb64List_getD_set_ne (by decide), fb64List_getD_set_ne (by decide),
    fb64List_getD_set_self (by rw [hL]; decide)] at h
  exact h

private theorem ad_store_zero_eq {m : Mem 64} {p q : BitVec 64} (hpq : p = q) :
    storeMem (storeMem (storeMem m i64 p 0#64) i32 (p + 8) (0 : BitVec 32))
      i32 (p + 12) (0 : BitVec 32) =
    storeMem (storeMem (storeMem m i64 q 0#64) i32 (q + 8#64) 0#32) i32 (q + 12#64) 0#32 := by
  rw [hpq]; rfl

private theorem ad_node_d_ptr_eq (scrPtr : BitVec 64) (nv me nn : Nat)
    (_hnv : nv ≤ 2048) (hme : me ≤ 2048) (hnn : nn ≤ 65536) :
    scrPtr + BitVec.ofNat 64 (slvs1OffVal nv) +
        (BitVec.ofNat 32 nn).setWidth 64 * 16 +
        (BitVec.ofNat 32 me).setWidth 64 * 16 =
      scrPtr + BitVec.ofNat 64 (slvs1OffD nv me nn) := by
  rw [slvsKraw_zext32_64_of_le hnn,
    slvsKraw_zext32_64_of_le (Nat.le_trans hme (by decide))]
  unfold slvs1OffD slvs1OffRes slvs1OffVal slvs1TmpBytes
  rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem ad_col_d_ptr_param (scrPtr : BitVec 64) (tmpBytes nv me nn rt : Nat)
    (htmp : tmpBytes ≤ 512) (hnv : nv ≤ 2048) (hme : me ≤ 2048) (hnn : nn ≤ 65536)
    (hrt : rt < nn) :
    scrPtr + BitVec.ofNat 64 tmpBytes + (4 * (BitVec.ofNat 32 nv).setWidth 64 + 7 &&& ~~~7) +
      (BitVec.ofNat 32 nn).setWidth 64 * 16 +
      (BitVec.ofNat 32 me).setWidth 64 * 16 +
      (BitVec.ofNat 32 rt).setWidth 64 * 16 =
      scrPtr + BitVec.ofNat 64 (tmpBytes + slvs1Align8 (4 * nv) + 16 * nn + 16 * me) +
        BitVec.ofNat 64 (16 * rt) := by
  rw [bv64_align8_4x nv (Nat.le_trans hnv (by decide)),
    slvsKraw_zext32_64_of_le hnn,
    slvsKraw_zext32_64_of_le (Nat.le_trans hme (by decide)),
    slvsKraw_zext32_64_of_le (Nat.le_of_lt (Nat.lt_of_lt_of_le hrt hnn))]
  have _ := htmp
  rw [bv_add_ofNat_eq, BitVec.add_assoc scrPtr, BitVec.add_assoc scrPtr, BitVec.add_assoc scrPtr,
    BitVec.add_assoc scrPtr]
  congr 1
  simp only [show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
    ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1; c0_grind

private theorem ad_col_j_ptr_param (scrPtr : BitVec 64) (tmpBytes nv me nn : Nat)
    (htmp : tmpBytes ≤ 512) (hnv : nv ≤ 2048) (hme : me ≤ 2048) (hnn : nn ≤ 65536)
    (row colBV : BitVec 64) :
    scrPtr + BitVec.ofNat 64 tmpBytes + (4 * (BitVec.ofNat 32 nv).setWidth 64 + 7 &&& ~~~7) +
      (BitVec.ofNat 32 nn).setWidth 64 * 16 +
      (BitVec.ofNat 32 me).setWidth 64 * 16 +
      (BitVec.ofNat 32 nn).setWidth 64 * 16 +
      (row * (BitVec.ofNat 32 me).setWidth 64 + colBV) * 16 =
      scrPtr + BitVec.ofNat 64 (tmpBytes + slvs1Align8 (4 * nv) + 16 * nn + 16 * me + 16 * nn) +
        BitVec.ofNat 64 (16 * (row.toNat * me + colBV.toNat)) := by
  rw [bv64_align8_4x nv (Nat.le_trans hnv (by decide)),
    slvsKraw_zext32_64_of_le hnn,
    slvsKraw_zext32_64_of_le (Nat.le_trans hme (by decide))]
  have _ := htmp
  have hr : row = BitVec.ofNat 64 row.toNat :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt row.isLt])
  have hc0 : colBV = BitVec.ofNat 64 colBV.toNat :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt colBV.isLt])
  conv => lhs; rw [hr, hc0]
  rw [bv_add_ofNat_eq, BitVec.add_assoc scrPtr, BitVec.add_assoc scrPtr, BitVec.add_assoc scrPtr,
    BitVec.add_assoc scrPtr, BitVec.add_assoc scrPtr]
  congr 1
  simp only [show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
    ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1; c0_grind

private theorem ad_col_rt_off_param {nn nc me : Nat}
    (hnn : nn ≤ 65536) (hnc : nc ≤ 65536) (hme : me ≤ 2048)
    (row : BitVec 64) (hrow : row.toNat < me) :
    (64#64 + 16#64 * (BitVec.ofNat 32 nn).setWidth 64 +
      8#64 * (BitVec.ofNat 32 nc).setWidth 64 + 4#64 * row).toNat =
      8 * (8 + 2 * nn + nc) + 4 * row.toNat := by
  rw [slvsKraw_zext32_64_of_le hnn, slvsKraw_zext32_64_of_le hnc]
  exact bv64_eqRoot_off_eq hnn hnc (Nat.lt_of_lt_of_le hrow hme)

private theorem ad_post_const {P : Slvs1Problem} {valWs dWs : List Fb64Word} {tv : Fin P.nVars}
    {i : Nat} (hi : i < P.nNodes) (hdL : dWs.length = P.nNodes)
    (hop : (P.nodes ⟨i, hi⟩).op = .const) :
    let w0 : Fb64Word := ⟨0#64, 0#32, 0#32⟩
    w0.rad_m ≠ fb64IndetRad → SlopeNodeOkAt P valWs (dWs.set i w0) tv ⟨i, hi⟩ := by
  intro w0 hne
  have hwf0 : w0.Wf := Or.inr ⟨by decide, by decide, by decide⟩
  unfold SlopeNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  refine ⟨hwf0, hne, ?_⟩; rw [hop]
  unfold fb64ListToKrawIv; rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  exact fb64Word_zero_inIv

private theorem ad_post_param_eq {P : Slvs1Problem} {valWs dWs : List Fb64Word} {tv : Fin P.nVars}
    {i aNat : Nat} {w : Fb64Word} (hi : i < P.nNodes) (hdL : dWs.length = P.nNodes)
    (hop : (P.nodes ⟨i, hi⟩).op = .param) (haEq : (P.nodes ⟨i, hi⟩).a = aNat)
    (heqV : tv.val = aNat) (hwf : w.Wf)
    (h1 : w.Encloses (CReal.ofRat (1 : Rat))) (hne : w.rad_m ≠ fb64IndetRad) :
    SlopeNodeOkAt P valWs (dWs.set i w) tv ⟨i, hi⟩ := by
  unfold SlopeNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  refine ⟨hwf, hne, ?_⟩; rw [hop]
  intro ha
  have htvEq : tv = ⟨(P.nodes ⟨i, hi⟩).a, ha⟩ :=
    Fin.ext (by change tv.val = (P.nodes ⟨i, hi⟩).a; rw [haEq]; exact heqV)
  rw [ite_eq_left htvEq]
  unfold fb64ListToKrawIv; rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  have h1c : CReal.ofRat (1 : Rat) = (1 : CReal) := rfl
  rw [h1c] at h1
  exact (fb64_encloses_iff_inIv hne 1).mp h1

private theorem ad_post_param_ne {P : Slvs1Problem} {valWs dWs : List Fb64Word} {tv : Fin P.nVars}
    {i aNat : Nat} (hi : i < P.nNodes) (hdL : dWs.length = P.nNodes)
    (hop : (P.nodes ⟨i, hi⟩).op = .param) (haEq : (P.nodes ⟨i, hi⟩).a = aNat)
    (hneV : tv.val ≠ aNat) :
    let w0 : Fb64Word := ⟨0#64, 0#32, 0#32⟩
    w0.rad_m ≠ fb64IndetRad → SlopeNodeOkAt P valWs (dWs.set i w0) tv ⟨i, hi⟩ := by
  intro w0 hne
  have hwf0 : w0.Wf := Or.inr ⟨by decide, by decide, by decide⟩
  unfold SlopeNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  refine ⟨hwf0, hne, ?_⟩; rw [hop]
  intro ha
  have htvNe : tv ≠ ⟨(P.nodes ⟨i, hi⟩).a, ha⟩ := fun h =>
    hneV (by
      have hv := congrArg Fin.val h
      change tv.val = (P.nodes ⟨i, hi⟩).a at hv; rwa [haEq] at hv)
  rw [ite_eq_right htvNe]
  unfold fb64ListToKrawIv; rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  exact fb64Word_zero_inIv

private theorem ad_post_addsub {P : Slvs1Problem} {valWs dWs : List Fb64Word} {tv : Fin P.nVars}
    {i aNat bNat : Nat} {w : Fb64Word} {op : SlvsOp}
    (hi : i < P.nNodes) (hdL : dWs.length = P.nNodes)
    (hop : (P.nodes ⟨i, hi⟩).op = op) (haEq : (P.nodes ⟨i, hi⟩).a = aNat)
    (hbEq : (P.nodes ⟨i, hi⟩).b = bNat) (haLt : aNat < i) (hbLt : bNat < i) (hwf : w.Wf)
    (hne : w.rad_m ≠ fb64IndetRad)
    (hspec : ∀ (f : CReal → CReal → CReal), (op = .add → f = (· + ·)) → (op = .sub → f = (· - ·)) →
      ∀ x y : CReal, (dWs.getD aNat fb64IndetWord).Encloses x →
        (dWs.getD bNat fb64IndetWord).Encloses y → w.Encloses (f x y))
    (hcase : op = .add ∨ op = .sub) :
    SlopeNodeOkAt P valWs (dWs.set i w) tv ⟨i, hi⟩ := by
  unfold SlopeNodeOkAt; dsimp only; rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  refine ⟨hwf, hne, ?_⟩; rw [hop]
  rcases hcase with rfl | rfl
  · intro ha hb su sv hsu hsv; unfold fb64ListToKrawIv at hsu hsv ⊢
    rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
    have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
    have hbF : (⟨(P.nodes ⟨i, hi⟩).b, hb⟩ : Fin P.nNodes).val = bNat := hbEq
    rw [haF, fb64List_getD_set_ne (Nat.ne_of_lt haLt)] at hsu
    rw [hbF, fb64List_getD_set_ne (Nat.ne_of_lt hbLt)] at hsv
    exact (fb64_encloses_iff_inIv hne _).mp
      (hspec _ (fun _ => rfl) (fun h => by cases h)
        su sv (fb64_encloses_of_inIv hsu) (fb64_encloses_of_inIv hsv))
  · intro ha hb su sv hsu hsv; unfold fb64ListToKrawIv at hsu hsv ⊢
    rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
    have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
    have hbF : (⟨(P.nodes ⟨i, hi⟩).b, hb⟩ : Fin P.nNodes).val = bNat := hbEq
    rw [haF, fb64List_getD_set_ne (Nat.ne_of_lt haLt)] at hsu
    rw [hbF, fb64List_getD_set_ne (Nat.ne_of_lt hbLt)] at hsv
    exact (fb64_encloses_iff_inIv hne _).mp
      (hspec _ (fun h => by cases h) (fun _ => rfl)
        su sv (fb64_encloses_of_inIv hsu) (fb64_encloses_of_inIv hsv))

private theorem ad_post_mul {P : Slvs1Problem} {valWs dWs : List Fb64Word} {tv : Fin P.nVars}
    {i aNat bNat : Nat} {w0 w1 w : Fb64Word} (hi : i < P.nNodes) (hdL : dWs.length = P.nNodes)
    (hop : (P.nodes ⟨i, hi⟩).op = .mul)
    (haEq : (P.nodes ⟨i, hi⟩).a = aNat) (hbEq : (P.nodes ⟨i, hi⟩).b = bNat)
    (haLt : aNat < i) (hbLt : bNat < i) (hwf : w.Wf)
    (hmul0 : ∀ x y : CReal, (dWs.getD aNat fb64IndetWord).Encloses x →
      (valWs.getD bNat fb64IndetWord).Encloses y → w0.Encloses (x * y))
    (hmul1 : ∀ x y : CReal, (valWs.getD aNat fb64IndetWord).Encloses x →
      (dWs.getD bNat fb64IndetWord).Encloses y → w1.Encloses (x * y))
    (hadd : ∀ x y : CReal, w0.Encloses x → w1.Encloses y → w.Encloses (x + y))
    (hne : w.rad_m ≠ fb64IndetRad) :
    SlopeNodeOkAt P valWs (dWs.set i w) tv ⟨i, hi⟩ := by
  unfold SlopeNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  refine ⟨hwf, hne, ?_⟩; rw [hop]
  intro ha hb u v' su sv hu hv' hsu hsv
  unfold fb64ListToKrawIv at hu hv' hsu hsv ⊢
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
  have hbF : (⟨(P.nodes ⟨i, hi⟩).b, hb⟩ : Fin P.nNodes).val = bNat := hbEq
  rw [haF] at hu; rw [hbF] at hv'
  rw [haF, fb64List_getD_set_ne (Nat.ne_of_lt haLt)] at hsu
  rw [hbF, fb64List_getD_set_ne (Nat.ne_of_lt hbLt)] at hsv
  have h1 := hmul0 su v' (fb64_encloses_of_inIv hsu) (fb64_encloses_of_inIv hv')
  have h2 := hmul1 u sv (fb64_encloses_of_inIv hu) (fb64_encloses_of_inIv hsv)
  have h3 := hadd (su * v') (u * sv) h1 h2
  rw [show su * v' + u * sv = v' * su + u * sv by grind] at h3
  exact (fb64_encloses_iff_inIv hne _).mp h3

private theorem ad_post_div {P : Slvs1Problem} {valWs dWs : List Fb64Word} {tv : Fin P.nVars}
    {i aNat bNat : Nat} {w0 w1 w2 w3 w4 w : Fb64Word}
    (hi : i < P.nNodes) (hdL : dWs.length = P.nNodes)
    (hop : (P.nodes ⟨i, hi⟩).op = .div)
    (haEq : (P.nodes ⟨i, hi⟩).a = aNat) (hbEq : (P.nodes ⟨i, hi⟩).b = bNat)
    (haLt : aNat < i) (hbLt : bNat < i) (hwf : w.Wf)
    (hvbFin : (valWs.getD bNat fb64IndetWord).rad_m ≠ fb64IndetRad)
    (hDivNz : Int.ofNat (valWs.getD bNat fb64IndetWord).rad_m.toNat <
        (valWs.getD bNat fb64IndetWord).mid_m.toInt ∨
      (valWs.getD bNat fb64IndetWord).mid_m.toInt <
        -(Int.ofNat (valWs.getD bNat fb64IndetWord).rad_m.toNat))
    (hmul0 : ∀ x y : CReal, (dWs.getD aNat fb64IndetWord).Encloses x →
      (valWs.getD bNat fb64IndetWord).Encloses y → w0.Encloses (x * y))
    (hmul1 : ∀ x y : CReal, (valWs.getD aNat fb64IndetWord).Encloses x →
      (dWs.getD bNat fb64IndetWord).Encloses y → w1.Encloses (x * y))
    (hsub2 : ∀ x y : CReal, w0.Encloses x → w1.Encloses y → w2.Encloses (x - y))
    (hsqr3 : ∀ x : CReal, (valWs.getD bNat fb64IndetWord).Encloses x → w3.Encloses (x * x))
    (hw3Pos : ∀ z : CReal, w3.Encloses z → (0 : CReal) < z)
    (hinv4 : ∀ x : CReal, w3.Encloses x → x ≠ 0 → w4.Encloses x⁻¹)
    (hmul6 : ∀ x y : CReal, w2.Encloses x → w4.Encloses y → w.Encloses (x * y))
    (hne : w.rad_m ≠ fb64IndetRad) :
    SlopeNodeOkAt P valWs (dWs.set i w) tv ⟨i, hi⟩ := by
  unfold SlopeNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  refine ⟨hwf, hne, ?_⟩; rw [hop]
  intro ha hb u v v' su sv hu hv hv' hsu hsv
  unfold fb64ListToKrawIv at hu hv hv' hsu hsv ⊢
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
  have hbF : (⟨(P.nodes ⟨i, hi⟩).b, hb⟩ : Fin P.nNodes).val = bNat := hbEq
  rw [haF] at hu; rw [hbF] at hv hv'
  rw [haF, fb64List_getD_set_ne (Nat.ne_of_lt haLt)] at hsu
  rw [hbF, fb64List_getD_set_ne (Nat.ne_of_lt hbLt)] at hsv
  have hvE := fb64_encloses_of_inIv hv
  have hv'E := fb64_encloses_of_inIv hv'
  have hnum := hsub2 (su * v) (u * sv)
    (hmul0 su v (fb64_encloses_of_inIv hsu) hvE)
    (hmul1 u sv (fb64_encloses_of_inIv hu) (fb64_encloses_of_inIv hsv))
  have hden := fb64_sqr_encloses_mul_nonzero hvbFin hDivNz hsqr3 hvE hv'E
  have hdenNe : v * v' ≠ 0 := fun h0 => by
    have hlt := hw3Pos (v * v') hden; rw [h0] at hlt
    exact absurd ((CReal.ofRat_lt_iff 0 0).mp hlt) (by decide)
  have hq := hmul6 (su * v - u * sv) (v * v')⁻¹ hnum (hinv4 (v * v') hden hdenNe)
  rw [show (su * v - u * sv) * (v * v')⁻¹ = (v * su - u * sv) / (v * v') by
    rw [CReal.div_eq_mul_inv]; grind] at hq
  exact (fb64_encloses_iff_inIv hne _).mp hq

private theorem ad_post_neg {P : Slvs1Problem} {valWs dWs : List Fb64Word} {tv : Fin P.nVars}
    {i aNat : Nat} {w : Fb64Word} (hi : i < P.nNodes) (hdL : dWs.length = P.nNodes)
    (hop : (P.nodes ⟨i, hi⟩).op = .neg) (haEq : (P.nodes ⟨i, hi⟩).a = aNat)
    (haLt : aNat < i) (hwf : w.Wf)
    (hneg : ∀ x : CReal, (dWs.getD aNat fb64IndetWord).Encloses x → w.Encloses (-x))
    (hne : w.rad_m ≠ fb64IndetRad) :
    SlopeNodeOkAt P valWs (dWs.set i w) tv ⟨i, hi⟩ := by
  unfold SlopeNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  refine ⟨hwf, hne, ?_⟩; rw [hop]
  intro ha su hsu
  unfold fb64ListToKrawIv at hsu ⊢
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
  rw [haF, fb64List_getD_set_ne (Nat.ne_of_lt haLt)] at hsu
  exact (fb64_encloses_iff_inIv hne _).mp (hneg su (fb64_encloses_of_inIv hsu))

private theorem ad_post_sqrt {P : Slvs1Problem} {valWs dWs : List Fb64Word} {tv : Fin P.nVars}
    {i aNat : Nat} {w0 w1 w : Fb64Word} (hi : i < P.nNodes) (hdL : dWs.length = P.nNodes)
    (hop : (P.nodes ⟨i, hi⟩).op = .sqrt) (haEq : (P.nodes ⟨i, hi⟩).a = aNat)
    (haLt : aNat < i) (hwf : w.Wf)
    (hviOk : ValNodeOkAt P true valWs ⟨i, hi⟩)
    (hLoPos : (0 : Rat) < (fb64ToKrawIv (valWs.getD aNat fb64IndetWord)).lo)
    (hadd0 : ∀ x y : CReal, (valWs.getD i fb64IndetWord).Encloses x →
      (valWs.getD i fb64IndetWord).Encloses y → w0.Encloses (x + y))
    (hw0Pos : ∀ z : CReal, w0.Encloses z → (0 : CReal) < z)
    (hinv1 : ∀ x : CReal, w0.Encloses x → x ≠ 0 → w1.Encloses x⁻¹)
    (hmul3 : ∀ x y : CReal, (dWs.getD aNat fb64IndetWord).Encloses x →
      w1.Encloses y → w.Encloses (x * y))
    (hne : w.rad_m ≠ fb64IndetRad) :
    SlopeNodeOkAt P valWs (dWs.set i w) tv ⟨i, hi⟩ := by
  unfold SlopeNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  refine ⟨hwf, hne, ?_⟩; rw [hop]
  intro ha
  have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
  have hia : fb64ListToKrawIv valWs ⟨(P.nodes ⟨i, hi⟩).a, ha⟩ =
      fb64ToKrawIv (valWs.getD aNat fb64IndetWord) := by
    unfold fb64ListToKrawIv; rw [haF]
  refine ⟨by rw [hia]; exact hLoPos, fun u u' su hu hu' hsu => ?_⟩
  have hValSq := hviOk.2.2; rw [hop] at hValSq
  have hcu := (hValSq ha).2 u hu
  have hcu' := (hValSq ha).2 u' hu'
  unfold fb64ListToKrawIv at hcu hcu' hsu ⊢
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  rw [haF, fb64List_getD_set_ne (Nat.ne_of_lt haLt)] at hsu
  have hsum := hadd0 (cSqrt u') (cSqrt u) (fb64_encloses_of_inIv hcu') (fb64_encloses_of_inIv hcu)
  have hsumNe : cSqrt u' + cSqrt u ≠ 0 := fun h0 => by
    have hlt := hw0Pos _ hsum; rw [h0] at hlt
    exact absurd ((CReal.ofRat_lt_iff 0 0).mp hlt) (by decide)
  have hq := hmul3 su (cSqrt u' + cSqrt u)⁻¹
    (fb64_encloses_of_inIv hsu) (hinv1 _ hsum hsumNe)
  rw [← CReal.div_eq_mul_inv] at hq
  exact (fb64_encloses_iff_inIv hne _).mp hq

private theorem ad_post_square {P : Slvs1Problem} {valWs dWs : List Fb64Word} {tv : Fin P.nVars}
    {i aNat : Nat} {w0 w : Fb64Word} (hi : i < P.nNodes) (hdL : dWs.length = P.nNodes)
    (hop : (P.nodes ⟨i, hi⟩).op = .square) (haEq : (P.nodes ⟨i, hi⟩).a = aNat)
    (haLt : aNat < i) (hwf : w.Wf)
    (hadd0 : ∀ x y : CReal, (valWs.getD aNat fb64IndetWord).Encloses x →
      (valWs.getD aNat fb64IndetWord).Encloses y → w0.Encloses (x + y))
    (hmul2 : ∀ x y : CReal, w0.Encloses x →
      (dWs.getD aNat fb64IndetWord).Encloses y → w.Encloses (x * y))
    (hne : w.rad_m ≠ fb64IndetRad) :
    SlopeNodeOkAt P valWs (dWs.set i w) tv ⟨i, hi⟩ := by
  unfold SlopeNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  refine ⟨hwf, hne, ?_⟩; rw [hop]
  intro ha u u' su hu hu' hsu
  unfold fb64ListToKrawIv at hu hu' hsu ⊢
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
  rw [haF] at hu hu'
  rw [haF, fb64List_getD_set_ne (Nat.ne_of_lt haLt)] at hsu
  exact (fb64_encloses_iff_inIv hne _).mp
    (hmul2 (u' + u) su
      (hadd0 u' u (fb64_encloses_of_inIv hu') (fb64_encloses_of_inIv hu))
      (fb64_encloses_of_inIv hsu))

private theorem zext32_lt_nodes {a i n : Nat} (hn : n ≤ 65536) (ha : a < i) (hi : i < n) :
    (BitVec.ofNat 32 a).setWidth 64 = BitVec.ofNat 64 a :=
  slvsKraw_zext32_64_of_le (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_trans ha hi) hn))

private theorem scr_read_d_lt {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs1Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {j idx : Nat} {tv : Fin P.nVars}
    (hroF : P.resOnly = false)
    (hm : (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hdL : dWs.length = P.nNodes) (hpre : AdPrefixOk P valWs dWs tv idx)
    (hidx : idx < P.nNodes) (hj : j < idx) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (slvs1OffD P.nVars P.mEqs P.nNodes) +
      BitVec.ofNat 64 (16 * j)) (dWs.getD j fb64IndetWord) :=
  scr_read_d hroF hm (j := j) (hdL ▸ Nat.lt_trans hj hidx) (hpre ⟨j, Nat.lt_trans hj hidx⟩ hj).1

private theorem scr_read_val_full {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {P : Slvs1Problem} {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {j idx : Nat}
    (hm : (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hvL : valWs.length = P.nNodes) (hValOk : ValPrefixOk P true valWs P.nNodes)
    (hidx : idx < P.nNodes) (hj : j < idx) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (slvs1OffVal P.nVars) + BitVec.ofNat 64 (16 * j))
      (valWs.getD j fb64IndetWord) :=
  scr_read_val hm (j := j) (hvL ▸ Nat.lt_trans hj hidx)
    (hValOk ⟨j, Nat.lt_trans hj hidx⟩ (Nat.lt_trans hj hidx)).1

private def AdNodeJoinInv (inPtr scrPtr : BitVec 64) (ws : List (BitVec 64)) (P : Slvs1Problem)
    (v2fWs : List (BitVec 32)) (valWs resWs dWs jWs : List Fb64Word) (R : Mem 64 → Prop)
    (idx : Nat) (hidx : idx < P.nNodes) (tvFin : Fin P.nVars)
    (st : List Fb64Word × Fb64Word) (m' : Mem 64) : Prop :=
  st.1.length = slvs1TmpBalls ∧ st.2.Wf ∧
  (array64 inPtr ws ⋆
    Slvs1ScrMem scrPtr P st.1 v2fWs valWs resWs (dWs.set idx st.2) jWs ⋆ R) m' ∧
  (st.2.rad_m ≠ fb64IndetRad →
    SlopeNodeOkAt P valWs (dWs.set idx st.2) tvFin ⟨idx, hidx⟩)

/-! ## 2. `slvs1_ad_node_wp` (fn 26) -/

public theorem slvs1_ad_node_wp (Γ : Env)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hNeg : Γ.Has "brep_fb64_neg" brepFb64NegSpec)
    (hSqr : Γ.Has "brep_fb64_sqr" brepFb64SqrSpec)
    (hSgn : Γ.Has "brep_fb64_sgn" brepFb64SgnSpec)
    (hInv : Γ.Has "slvs_ball_inv" slvsBallInvSpec) :
    ∀ xs m Q X, slvs1AdNodeSpec xs m Q X → Func.wp Γ slvs1_ad_node.body xs m Q X := by
  dsimp [slvs1_ad_node]
  rintro ⟨inPtr, scrPtr, idx, targetVarBV, ⟨⟩⟩ m Q X
    ⟨ws, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hroF, hLens, hidx, htv, hValOk,
      hAdPre, hQ⟩
  dsimp only [Func.wp, slvs1_ad_node_body]
  have hE := validInput_extract hV
  have hWB := slvs1_valid_word_bounds hV
  have hnv := P.hnVars; have hme := P.hmEqs; have hnn := P.hnNodes
  unfold slvs1MaxVars slvs1MaxEqs slvs1MaxNodes at *
  have hdL : dWs.length = P.nNodes := (hLens.2.2.2.2 hroF).1
  have hNvEq : slvs1GetU32 ws 0 3 = P.nVars := hE.2.2.2.1.symm
  have hMeEq : slvs1GetU32 ws 0 4 = P.mEqs := hE.2.2.2.2.1.symm
  have hNnEq : slvs1GetU32 ws 0 5 = P.nNodes := hE.2.2.2.2.2.1.symm
  have hNd := P.hnodes ⟨idx.toNat, hidx⟩
  have hNdEq := hE.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨idx.toNat, hidx⟩
  have hOpLt := ad_node_op_le_8 hV hidx
  have hWsLenGe : 8 + 2 * P.nNodes ≤ ws.length := by dsimp only at hWB; c0_grind
  have hIdxMax : idx.toNat < slvs1MaxNodes := Nat.lt_of_lt_of_le hidx hnn.2
  clear hE hWB
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i ldNv ldMe ldNn ldOp ldA ldB
      have hldNv : ldNv = BitVec.ofNat 32 P.nVars :=
        (u32_hi_eq_at (w0 := 0) (j := 3) rfl rfl (by c0_grind)).trans (by rw [hNvEq])
      have hldMe : ldMe = BitVec.ofNat 32 P.mEqs :=
        (u32_lo_eq_at (w0 := 0) (j := 4) rfl rfl (by c0_grind)).trans (by rw [hMeEq])
      have hldNn : ldNn = BitVec.ofNat 32 P.nNodes :=
        (u32_hi_eq_at (w0 := 0) (j := 5) rfl rfl (by c0_grind)).trans (by rw [hNnEq])
      have hldOp : ldOp = BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * idx.toNat)) :=
        u32_lo_eq_at (w0 := 8) (j := 4 * idx.toNat)
          (ad_node_op_word hIdxMax) (by c0_grind)
          (by rw [ad_node_op_word hIdxMax]; c0_grind)
      have hldA : ldA = BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * idx.toNat + 1)) :=
        u32_load_at_eq (w0 := 8) (j := 4 * idx.toNat + 1)
          (ad_node_a_off hIdxMax)
          (by rw [ad_node_a_off hIdxMax]; c0_grind)
      have hldB : ldB = BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * idx.toNat + 2)) :=
        u32_lo_eq_at (w0 := 8) (j := 4 * idx.toNat + 2)
          (ad_node_b_word hIdxMax) (by c0_grind)
          (by rw [ad_node_b_word hIdxMax]; c0_grind)
      rw [hldNv, hldMe, hldNn, hldOp, hldA, hldB]
      clear ldNv ldMe ldNn ldOp ldA ldB hldNv hldMe hldNn hldOp hldA hldB hNvEq hMeEq hNnEq hIdxMax
      let valPtr := scrPtr + BitVec.ofNat 64 (slvs1OffVal P.nVars)
      let dPtr := scrPtr + BitVec.ofNat 64 (slvs1OffD P.nVars P.mEqs P.nNodes)
      rw [ad_node_val_ptr_eq scrPtr P.nVars hnv.2,
        ad_node_d_ptr_eq scrPtr P.nVars P.mEqs P.nNodes hnv.2 hme.2.1 hnn.2]
      have hPdi := bv64_add_idx_mul16 dPtr idx
      let aNat := slvs1GetU32 ws 8 (4 * idx.toNat + 1)
      let bNat := slvs1GetU32 ws 8 (4 * idx.toNat + 2)
      have haEq : (P.nodes ⟨idx.toNat, hidx⟩).a = aNat := by rw [hNdEq]; rfl
      have hbEq : (P.nodes ⟨idx.toNat, hidx⟩).b = bNat := by rw [hNdEq]; rfl
      let tvFin : Fin P.nVars := ⟨targetVarBV.toNat, htv⟩
      -- Join point right before `if (d[i].rad_m == BREP_FB64_INDET)`
      refine wp_join_state0 (α := List Fb64Word × Fb64Word)
        (Inv := AdNodeJoinInv inPtr scrPtr ws P v2fWs valWs resWs dWs jWs R idx.toNat hidx tvFin)
        ?_ (fun Jend hJend => ?_)
      · rintro _ ⟨tmps', w⟩ m' ⟨htL', hwWf, hm', hOkW⟩
        have hRdI := scr_read_d hroF hm' (by rw [List.length_set, hdL]; exact hidx)
          (by rw [fb64List_getD_set_self (by rw [hdL]; exact hidx)]; exact hwWf)
        rw [fb64List_getD_set_self (by rw [hdL]; exact hidx)] at hRdI
        have hLdRad : loadVal m' i32 (dPtr + idx * 16 + 8) = some w.rad_m := by
          rw [hPdi]; exact hRdI.2.1
        sym => fsteps_nogrp; ftactic =>
        refine ⟨_, hLdRad, ?_⟩
        clear hm hRdI hLdRad hPdi hNd hNdEq hOpLt hWsLenGe
        sym =>
          fsteps
          · tactic =>
              exact hQ _ tmps' (dWs.set idx.toNat w) m' (by decide) (by decide) htL'
                (by rw [List.length_set, hdL]) hm' (fun h0 => absurd h0 (by decide))
          · tactic =>
              exact hQ 0#64 tmps' (dWs.set idx.toNat w) m' (by decide) (by decide) htL'
                (by rw [List.length_set, hdL]) hm'
                (fun _ => adPrefixOk_set_at hidx hAdPre (hOkW hc))
      · sym =>
          fsteps_nogrp
          · ftactic => -- op == 0 (CONST)
              have hop : (P.nodes ⟨idx.toNat, hidx⟩).op = .const :=
                ad_node_op_of_eq 0 hidx hNdEq hOpLt (by decide) (by assumption)
              let w0 : Fb64Word := ⟨0#64, 0#32, 0#32⟩
              have hWf0 : w0.Wf := Or.inr ⟨by decide, by decide, by decide⟩
              obtain ⟨Fd, hSd, hUd⟩ := scr_focus_d hroF (k := idx.toNat)
                (by rw [hdL]; exact hidx) hm
              obtain ⟨hs0, hs1, hs2, hm'⟩ := fb64Slot_store w0 hSd
              clear hm hSd
              sym => fsteps_nogrp; ftactic =>
              refine ⟨by rw [hPdi]; exact hs0, ?_⟩; sym => fsteps_nogrp; ftactic =>
              refine ⟨by rw [hPdi]; exact hs1, ?_⟩; sym => fsteps_nogrp; ftactic =>
              refine ⟨by rw [hPdi]; exact hs2, ?_⟩; sym => fsteps_nogrp; ftactic =>
              exact hJend (tmps, w0) _ ⟨hLens.1, hWf0,
                hUd w0 _ (by rw [ad_store_zero_eq hPdi]; exact hm'), ad_post_const hidx hdL hop⟩
          ftactic => -- op != 0
        refine wp_join0_jump hJend fun Jend hJend => ?_
        sym =>
          fsteps_nogrp
          · ftactic => -- op == 1 (PARAM)
              have hop : (P.nodes ⟨idx.toNat, hidx⟩).op = .param :=
                ad_node_op_of_eq 1 hidx hNdEq hOpLt (by decide) (by assumption)
              unfold SlvsNode.ValidWireAt at hNd; rw [hop, haEq] at hNd
              have haLtV : aNat < P.nVars := hNd.1
              have haV64 : aNat < 2 ^ 64 :=
                Nat.lt_of_lt_of_le haLtV (Nat.le_trans hnv.2 (by decide))
              have ha64 := slvsKraw_zext32_64_of_le
                (Nat.le_of_lt (Nat.lt_of_lt_of_le haLtV (Nat.le_trans hnv.2 (by decide))))
              refine wp_join0_jump hJend fun Jend hJend => ?_
              sym =>
                fsteps_nogrp
                · ftactic => -- a == target_var -> 1.0
                    have heqV : tvFin.val = aNat := by
                      have h1 : (BitVec.ofNat 32 aNat).setWidth 64 = targetVarBV := by assumption
                      rw [ha64] at h1; have h2 := congrArg BitVec.toNat h1
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haV64] at h2; exact h2.symm
                    obtain ⟨Fd, hSd, hUd⟩ := scr_focus_d hroF (k := idx.toNat)
                      (by rw [hdL]; exact hidx) hm
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hPdi]
                    refine hFromF64 _ m _ X ⟨Fd, hSd, fun w m1 hwf hfinW _ hm1 => ?_⟩
                    have h1 := hfinW f64_one_bits_rat.1; rw [f64_one_bits_rat.2] at h1
                    exact hJend (tmps, w) m1 ⟨hLens.1, hwf, hUd w m1 hm1,
                      ad_post_param_eq hidx hdL hop haEq heqV hwf h1⟩
                · ftactic => -- a != target_var -> 0.0
                    have hneV : tvFin.val ≠ aNat := fun heq => by
                      have hne : (BitVec.ofNat 32 aNat).setWidth 64 ≠ targetVarBV := by assumption
                      apply hne; rw [ha64]; apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haV64]; exact heq.symm
                    let w0 : Fb64Word := ⟨0#64, 0#32, 0#32⟩
                    have hWf0 : w0.Wf := Or.inr ⟨by decide, by decide, by decide⟩
                    obtain ⟨Fd, hSd, hUd⟩ := scr_focus_d hroF (k := idx.toNat)
                      (by rw [hdL]; exact hidx) hm
                    obtain ⟨hs0, hs1, hs2, hm'⟩ := fb64Slot_store w0 hSd
                    clear hm hSd
                    sym => fsteps_nogrp; ftactic =>
                    refine ⟨by rw [hPdi]; exact hs0, ?_⟩; sym => fsteps_nogrp; ftactic =>
                    refine ⟨by rw [hPdi]; exact hs1, ?_⟩; sym => fsteps_nogrp; ftactic =>
                    refine ⟨by rw [hPdi]; exact hs2, ?_⟩; sym => fsteps_nogrp; ftactic =>
                    exact hJend (tmps, w0) _ ⟨hLens.1, hWf0,
                      hUd w0 _ (by rw [ad_store_zero_eq hPdi]; exact hm'),
                      ad_post_param_ne hidx hdL hop haEq hneV⟩
          ftactic => -- op != 1
        refine wp_join0_jump hJend fun Jend hJend => ?_
        sym =>
          fsteps_nogrp
          · ftactic => -- op == 2 (ADD)
              have hop : (P.nodes ⟨idx.toNat, hidx⟩).op = .add :=
                ad_node_op_of_eq 2 hidx hNdEq hOpLt (by decide) (by assumption)
              unfold SlvsNode.ValidWireAt at hNd; rw [hop, haEq, hbEq] at hNd
              have hRa := scr_read_d_lt hroF hm hdL hAdPre hidx hNd.1
              have hRb := scr_read_d_lt hroF hm hdL hAdPre hidx hNd.2
              obtain ⟨Fd, hSd, hUd⟩ := scr_focus_d hroF (k := idx.toNat)
                (by rw [hdL]; exact hidx) hm
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [hPdi, zext32_lt_nodes hnn.2 hNd.1 hidx,
                zext32_lt_nodes hnn.2 hNd.2 hidx, bv64_add_ofNat_mul16 dPtr aNat,
                bv64_add_ofNat_mul16 dPtr bNat]
              refine hAdd _ m _ X ⟨_, _, Fd, hRa, hRb, hSd, fun w m1 hwf hadd hm1 => ?_⟩
              exact hJend (tmps, w) m1 ⟨hLens.1, hwf, hUd w m1 hm1, fun hne =>
                ad_post_addsub hidx hdL hop haEq hbEq hNd.1 hNd.2 hwf hne
                  (fun _ hf _ x y hx hy => by rw [hf rfl]; exact hadd x y hx hy) (Or.inl rfl)⟩
          ftactic => -- op != 2
        refine wp_join0_jump hJend fun Jend hJend => ?_
        sym =>
          fsteps_nogrp
          · ftactic => -- op == 3 (SUB)
              have hop : (P.nodes ⟨idx.toNat, hidx⟩).op = .sub :=
                ad_node_op_of_eq 3 hidx hNdEq hOpLt (by decide) (by assumption)
              unfold SlvsNode.ValidWireAt at hNd; rw [hop, haEq, hbEq] at hNd
              have hRa := scr_read_d_lt hroF hm hdL hAdPre hidx hNd.1
              have hRb := scr_read_d_lt hroF hm hdL hAdPre hidx hNd.2
              obtain ⟨Fd, hSd, hUd⟩ := scr_focus_d hroF (k := idx.toNat)
                (by rw [hdL]; exact hidx) hm
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [hPdi, zext32_lt_nodes hnn.2 hNd.1 hidx,
                zext32_lt_nodes hnn.2 hNd.2 hidx, bv64_add_ofNat_mul16 dPtr aNat,
                bv64_add_ofNat_mul16 dPtr bNat]
              refine hSub _ m _ X ⟨_, _, Fd, hRa, hRb, hSd, fun w m1 hwf hsub hm1 => ?_⟩
              exact hJend (tmps, w) m1 ⟨hLens.1, hwf, hUd w m1 hm1, fun hne =>
                ad_post_addsub hidx hdL hop haEq hbEq hNd.1 hNd.2 hwf hne
                  (fun _ _ hf x y hx hy => by rw [hf rfl]; exact hsub x y hx hy) (Or.inr rfl)⟩
          ftactic => -- op != 3
        refine wp_join0_jump hJend fun Jend hJend => ?_
        sym =>
          fsteps_nogrp
          · ftactic => -- op == 4 (MUL)
              have hop : (P.nodes ⟨idx.toNat, hidx⟩).op = .mul :=
                ad_node_op_of_eq 4 hidx hNdEq hOpLt (by decide) (by assumption)
              unfold SlvsNode.ValidWireAt at hNd; rw [hop, haEq, hbEq] at hNd
              have hRda := scr_read_d_lt hroF hm hdL hAdPre hidx hNd.1
              have hRvb := scr_read_val_full hm hLens.2.2.1 hValOk hidx hNd.2
              obtain ⟨F0, hS0, hU0⟩ := scr_focus_tmp (k := 0) (by rw [hLens.1]; decide) hm
              rw [show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hS0 hU0
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [zext32_lt_nodes hnn.2 hNd.1 hidx, zext32_lt_nodes hnn.2 hNd.2 hidx,
                bv64_add_ofNat_mul16 dPtr aNat, bv64_add_ofNat_mul16 valPtr bNat]
              refine hMul _ m _ X ⟨_, _, F0, hRda, hRvb, hS0, fun w0 m1 hwf0 hmul0 hm1 => ?_⟩
              have hm1' := hU0 w0 m1 hm1
              have hRva := scr_read_val_full hm1' hLens.2.2.1 hValOk hidx hNd.1
              have hRdb := scr_read_d_lt hroF hm1' hdL hAdPre hidx hNd.2
              obtain ⟨F1, hS1, hU1⟩ := scr_focus_tmp (k := 1)
                (by rw [List.length_set, hLens.1]; decide) hm1'
              clear hm hm1 hS0 hU0; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [bv64_add_ofNat_mul16 valPtr aNat, bv64_add_ofNat_mul16 dPtr bNat]
              refine hMul _ m1 _ X ⟨_, _, F1, hRva, hRdb, hS1, fun w1 m2 hwf1 hmul1 hm2 => ?_⟩
              have hm2' := hU1 w1 m2 hm2
              have hR0 := scr_read_tmp_set0_after1 hLens.1 hwf0 hm2'
              have hR1 := scr_read_tmp_set_self (by rw [List.length_set, hLens.1]; decide) hwf1 hm2'
              obtain ⟨Fd, hSd, hUd⟩ := scr_focus_d hroF (k := idx.toNat)
                (by rw [hdL]; exact hidx) hm2'
              clear hm1' hm2 hS1 hU1; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hPdi]
              refine hAdd _ m2 _ X ⟨w0, w1, Fd, hR0, hR1, hSd, fun w m3 hwf hadd hm3 => ?_⟩
              exact hJend ((tmps.set 0 w0).set 1 w1, w) m3
                ⟨by rw [List.length_set, List.length_set, hLens.1], hwf, hUd w m3 hm3,
                 ad_post_mul hidx hdL hop haEq hbEq hNd.1 hNd.2 hwf hmul0 hmul1 hadd⟩
          ftactic => -- op != 4
        refine wp_join0_jump hJend fun Jend hJend => ?_
        sym =>
          fsteps_nogrp
          · ftactic => -- op == 5 (DIV)
              have hop : (P.nodes ⟨idx.toNat, hidx⟩).op = .div :=
                ad_node_op_of_eq 5 hidx hNdEq hOpLt (by decide) (by assumption)
              unfold SlvsNode.ValidWireAt at hNd; rw [hop, haEq, hbEq] at hNd
              have haN := Nat.lt_trans hNd.1 hidx
              have hbN := Nat.lt_trans hNd.2 hidx
              have hvbOk := hValOk ⟨bNat, hbN⟩ hbN
              have hDivNz := div_hnz_of_krawIv (by
                have h := (hValOk ⟨idx.toNat, hidx⟩ hidx).2.2; rw [hop] at h
                have h1 := (h (haEq ▸ haN) (hbEq ▸ hbN)).1
                unfold fb64ListToKrawIv at h1
                have hbF : (⟨(P.nodes ⟨idx.toNat, hidx⟩).b, hbEq ▸ hbN⟩ : Fin P.nNodes).val =
                    bNat := hbEq
                rwa [hbF] at h1)
              have hRda := scr_read_d_lt hroF hm hdL hAdPre hidx hNd.1
              have hRvb := scr_read_val_full hm hLens.2.2.1 hValOk hidx hNd.2
              obtain ⟨F0, hS0, hU0⟩ := scr_focus_tmp (k := 0) (by rw [hLens.1]; decide) hm
              rw [show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hS0 hU0
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [zext32_lt_nodes hnn.2 hNd.1 hidx, zext32_lt_nodes hnn.2 hNd.2 hidx,
                bv64_add_ofNat_mul16 dPtr aNat, bv64_add_ofNat_mul16 valPtr bNat]
              refine hMul _ m _ X ⟨_, _, F0, hRda, hRvb, hS0, fun w0 m1 hwf0 hmul0 hm1 => ?_⟩
              have hm1' := hU0 w0 m1 hm1
              have hRva := scr_read_val_full hm1' hLens.2.2.1 hValOk hidx hNd.1
              have hRdb := scr_read_d_lt hroF hm1' hdL hAdPre hidx hNd.2
              obtain ⟨F1, hS1, hU1⟩ := scr_focus_tmp (k := 1)
                (by rw [List.length_set, hLens.1]; decide) hm1'
              clear hm hm1 hS0 hU0; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [bv64_add_ofNat_mul16 valPtr aNat, bv64_add_ofNat_mul16 dPtr bNat]
              refine hMul _ m1 _ X ⟨_, _, F1, hRva, hRdb, hS1, fun w1 m2 hwf1 hmul1 hm2 => ?_⟩
              have hm2' := hU1 w1 m2 hm2
              let tmps2 := (tmps.set 0 w0).set 1 w1
              have htL2 : tmps2.length = slvs1TmpBalls := by
                rw [List.length_set, List.length_set, hLens.1]
              have hR0 := scr_read_tmp_set0_after1 hLens.1 hwf0 hm2'
              have hR1 := scr_read_tmp_set_self (by rw [List.length_set, hLens.1]; decide) hwf1 hm2'
              obtain ⟨F2, hS2, hU2⟩ := scr_focus_tmp (k := 2) (by rw [htL2]; decide) hm2'
              clear hm1' hm2 hS1 hU1; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine hSub _ m2 _ X ⟨w0, w1, F2, hR0, hR1, hS2, fun w2 m3 hwf2 hsub2 hm3 => ?_⟩
              have hm3' := hU2 w2 m3 hm3
              let tmps3 := tmps2.set 2 w2
              have htL3 : tmps3.length = slvs1TmpBalls := by rw [List.length_set, htL2]
              have hRvb3 := scr_read_val_full hm3' hLens.2.2.1 hValOk hidx hNd.2
              obtain ⟨F3, hS3, hU3⟩ := scr_focus_tmp (k := 3) (by rw [htL3]; decide) hm3'
              clear hm2' hm3 hS2 hU2; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [bv64_add_ofNat_mul16 valPtr bNat]
              refine hSqr _ m3 _ X ⟨_, F3, hRvb3, hS3, fun w3 m4 hwf3 hsqr3 hm4 => ?_⟩
              have hm4' := hU3 w3 m4 hm4
              let tmps4 := tmps3.set 3 w3
              have htL4 : tmps4.length = slvs1TmpBalls := by rw [List.length_set, htL3]
              have hR3 := scr_read_tmp_set_self (by rw [htL3]; decide) hwf3 hm4'
              clear hm3' hm4 hS3 hU3; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine hSgn _ m4 _ X ⟨w3, _, hR3, hm4', fun sgnRc _ hsgnP _ => ?_⟩
              sym =>
                fsteps_nogrp
                · tactic =>
                    exact hQ _ tmps4 dWs m4 (by decide) (by decide) htL4 hdL hm4'
                      (fun h0 => absurd h0 (by decide))
                · ftactic =>
                    obtain ⟨F4, hS4, hU4⟩ := scr_focus_tmp (k := 4) (by rw [htL4]; decide) hm4'
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine hInv _ m4 _ X ⟨w3, F4, hR3, hS4, fun w4 m5 hwf4 _ hinv4 hm5 => ?_⟩
                    have hm5' := hU4 w4 m5 hm5
                    let tmps5 := tmps4.set 4 w4
                    have htL5 : tmps5.length = slvs1TmpBalls := by rw [List.length_set, htL4]
                    have hR2 := scr_read_tmp_set2_after34 htL2 hwf2 hm5'
                    have hR4 := scr_read_tmp_set_self (by rw [htL4]; decide) hwf4 hm5'
                    obtain ⟨Fd, hSd, hUd⟩ := scr_focus_d hroF (k := idx.toNat)
                      (by rw [hdL]; exact hidx) hm5'
                    clear hm4' hm5 hS4 hU4; sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hPdi]
                    refine hMul _ m5 _ X ⟨w2, w4, Fd, hR2, hR4, hSd, fun w m6 hwf hmul6 hm6 => ?_⟩
                    exact hJend (tmps5, w) m6 ⟨htL5, hwf, hUd w m6 hm6,
                      ad_post_div hidx hdL hop haEq hbEq hNd.1 hNd.2 hwf hvbOk.2.1 hDivNz
                        hmul0 hmul1 hsub2 hsqr3 (hsgnP hc) hinv4 hmul6⟩
          ftactic => -- op != 5
        refine wp_join0_jump hJend fun Jend hJend => ?_
        sym =>
          fsteps_nogrp
          · ftactic => -- op == 6 (NEG)
              have hop : (P.nodes ⟨idx.toNat, hidx⟩).op = .neg :=
                ad_node_op_of_eq 6 hidx hNdEq hOpLt (by decide) (by assumption)
              unfold SlvsNode.ValidWireAt at hNd; rw [hop, haEq] at hNd
              have hRa := scr_read_d_lt hroF hm hdL hAdPre hidx hNd.1
              obtain ⟨Fd, hSd, hUd⟩ := scr_focus_d hroF (k := idx.toNat)
                (by rw [hdL]; exact hidx) hm
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [hPdi, zext32_lt_nodes hnn.2 hNd.1 hidx, bv64_add_ofNat_mul16 dPtr aNat]
              refine hNeg _ m _ X ⟨_, Fd, hRa, hSd, fun w m1 hwf hneg hm1 => ?_⟩
              exact hJend (tmps, w) m1 ⟨hLens.1, hwf, hUd w m1 hm1,
                ad_post_neg hidx hdL hop haEq hNd.1 hwf hneg⟩
          ftactic => -- op != 6
        refine wp_join0_jump hJend fun Jend hJend => ?_
        sym =>
          fsteps_nogrp
          · ftactic => -- op == 7 (SQRT)
              have hop : (P.nodes ⟨idx.toNat, hidx⟩).op = .sqrt :=
                ad_node_op_of_eq 7 hidx hNdEq hOpLt (by decide) (by assumption)
              unfold SlvsNode.ValidWireAt at hNd; rw [hop, haEq] at hNd
              have hviOk := hValOk ⟨idx.toNat, hidx⟩ hidx
              have hRva := scr_read_val_full hm hLens.2.2.1 hValOk hidx hNd.1
              have hRvi := scr_read_val hm (j := idx.toNat) (by rw [hLens.2.2.1]; exact hidx)
                hviOk.1
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [zext32_lt_nodes hnn.2 hNd.1 hidx, bv64_add_ofNat_mul16 valPtr aNat]
              refine hSgn _ m _ X ⟨_, _, hRva, hm, fun rc1 _ hsgn1 _ => ?_⟩
              sym =>
                fsteps_nogrp
                · tactic =>
                    exact hQ _ tmps dWs m (by decide) (by decide) hLens.1 hdL hm
                      (fun h0 => absurd h0 (by decide))
                · ftactic =>
                    have hLoPos := (brep_fb64_sgn_pos_lo (hsgn1 hc)).2
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    rw [bv64_add_idx_mul16 valPtr]
                    refine hSgn _ m _ X ⟨_, _, hRvi, hm, fun rc2 _ _ _ => ?_⟩
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          exact hQ _ tmps dWs m (by decide) (by decide) hLens.1 hdL hm
                            (fun h0 => absurd h0 (by decide))
                      · ftactic =>
                          obtain ⟨F0, hS0, hU0⟩ := scr_focus_tmp (k := 0)
                            (by rw [hLens.1]; decide) hm
                          rw [show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hS0 hU0
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          rw [bv64_add_idx_mul16 valPtr]
                          refine hAdd _ m _ X ⟨_, _, F0, hRvi, hRvi, hS0,
                            fun w0 m1 hwf0 hadd0 hm1 => ?_⟩
                          have hm1' := hU0 w0 m1 hm1
                          let tmps1 := tmps.set 0 w0
                          have htL1 : tmps1.length = slvs1TmpBalls := by
                            rw [List.length_set, hLens.1]
                          have hR0 := scr_read_tmp_set_self (by rw [hLens.1]; decide) hwf0 hm1'
                          rw [show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hR0
                          clear hm hm1 hS0 hU0; sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          refine hSgn _ m1 _ X ⟨w0, _, hR0, hm1', fun rc3 _ hsgn3 _ => ?_⟩
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                exact hQ _ tmps1 dWs m1 (by decide) (by decide) htL1 hdL hm1'
                                  (fun h0 => absurd h0 (by decide))
                            · ftactic =>
                                obtain ⟨F1, hS1, hU1⟩ := scr_focus_tmp (k := 1)
                                  (by rw [htL1]; decide) hm1'
                                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                refine hInv _ m1 _ X ⟨w0, F1, hR0, hS1,
                                  fun w1 m2 hwf1 _ hinv1 hm2 => ?_⟩
                                have hm2' := hU1 w1 m2 hm2
                                let tmps2 := tmps1.set 1 w1
                                have htL2 : tmps2.length = slvs1TmpBalls := by
                                  rw [List.length_set, htL1]
                                have hRda2 := scr_read_d_lt hroF hm2' hdL hAdPre hidx hNd.1
                                have hR1 := scr_read_tmp_set_self (by rw [htL1]; decide) hwf1 hm2'
                                obtain ⟨Fd, hSd, hUd⟩ := scr_focus_d hroF (k := idx.toNat)
                                  (by rw [hdL]; exact hidx) hm2'
                                clear hm1' hm2 hS1 hU1; sym => fsteps_nogrp; ftactic =>
                                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                rw [hPdi, bv64_add_ofNat_mul16 dPtr aNat]
                                refine hMul _ m2 _ X ⟨_, w1, Fd, hRda2, hR1, hSd,
                                  fun w m3 hwf hmul3 hm3 => ?_⟩
                                exact hJend (tmps2, w) m3 ⟨htL2, hwf, hUd w m3 hm3,
                                  ad_post_sqrt hidx hdL hop haEq hNd.1 hwf hviOk hLoPos
                                    hadd0 (hsgn3 hc) hinv1 hmul3⟩
          · ftactic => -- else: op == 8 (SQUARE)
              have hop : (P.nodes ⟨idx.toNat, hidx⟩).op = .square :=
                ad_node_op_of_eq 8 hidx hNdEq hOpLt (by decide)
                  (slvs_node_op_eq_8 hOpLt (by assumption) (by assumption) (by assumption)
                    (by assumption) (by assumption) (by assumption) (by assumption) (by assumption))
              unfold SlvsNode.ValidWireAt at hNd; rw [hop, haEq] at hNd
              have hRva := scr_read_val_full hm hLens.2.2.1 hValOk hidx hNd.1
              obtain ⟨F0, hS0, hU0⟩ := scr_focus_tmp (k := 0) (by rw [hLens.1]; decide) hm
              rw [show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hS0 hU0
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [zext32_lt_nodes hnn.2 hNd.1 hidx, bv64_add_ofNat_mul16 valPtr aNat]
              refine hAdd _ m _ X ⟨_, _, F0, hRva, hRva, hS0, fun w0 m1 hwf0 hadd0 hm1 => ?_⟩
              have hm1' := hU0 w0 m1 hm1
              let tmps1 := tmps.set 0 w0
              have htL1 : tmps1.length = slvs1TmpBalls := by rw [List.length_set, hLens.1]
              have hR0 := scr_read_tmp_set_self (by rw [hLens.1]; decide) hwf0 hm1'
              rw [show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hR0
              have hRda1 := scr_read_d_lt hroF hm1' hdL hAdPre hidx hNd.1
              obtain ⟨Fd, hSd, hUd⟩ := scr_focus_d hroF (k := idx.toNat)
                (by rw [hdL]; exact hidx) hm1'
              clear hm hm1 hS0 hU0; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [hPdi, bv64_add_ofNat_mul16 dPtr aNat]
              refine hMul _ m1 _ X ⟨w0, _, Fd, hR0, hRda1, hSd, fun w m2 hwf hmul2 hm2 => ?_⟩
              exact hJend (tmps1, w) m2 ⟨htL1, hwf, hUd w m2 hm2,
                ad_post_square hidx hdL hop haEq hNd.1 hwf hadd0 hmul2⟩

/-! ## 3. `slvs1_ad_column_wp` & `slvsKraw_ad_column_v2_wp` (fn 27 / 48) -/

private theorem scr_copy_d_to_j_v2 {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {P : Slvs2Problem} {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {rt dst : Nat} (hroF : P.resOnly = false)
    (hrt : rt < dWs.length) (hdst : dst < jWs.length)
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m) :
    let w := dWs.getD rt slvs2Fb64IndetWord
    let sp := scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes) +
      BitVec.ofNat 64 (16 * rt)
    let dp := scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes) +
      BitVec.ofNat 64 (16 * dst)
    let m1 := storeMem m i64 dp w.mid_m
    let m2 := storeMem m1 i32 (dp + 8#64) w.rad_m
    let m3 := storeMem m2 i32 (dp + 12#64) w.exp
    loadVal m i64 sp = some w.mid_m ∧ storeOk m i64 dp ∧
    loadVal m1 i32 (sp + 8#64) = some w.rad_m ∧ storeOk m1 i32 (dp + 8#64) ∧
    loadVal m2 i32 (sp + 12#64) = some w.exp ∧ storeOk m2 i32 (dp + 12#64) ∧
    (array64 inPtr ws ⋆
      Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs (jWs.set dst w) ⋆ R) m3 := by
  have hget : dWs.getD rt slvs2Fb64IndetWord = dWs[rt]'hrt := by simp [List.getD, hrt]
  unfold Slvs2ScrMem at hm ⊢; rw [hroF] at hm ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
  let dp0 := scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)
  let jp0 := scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)
  rw [slvs2Fb64ArrayAt_split dWs rt hrt, slvs2Fb64ArrayAt_split jWs dst hdst] at hm
  let rest : Mem 64 → Prop :=
    Slvs2Fb64ArrayAt dp0 (dWs.take rt) ⋆
    Slvs2Fb64ArrayAt (dp0 + BitVec.ofNat 64 (16 * (rt + 1))) (dWs.drop (rt + 1)) ⋆
    Slvs2Fb64ArrayAt jp0 (jWs.take dst) ⋆
    Slvs2Fb64ArrayAt (jp0 + BitVec.ofNat 64 (16 * (dst + 1))) (jWs.drop (dst + 1)) ⋆
    array64 inPtr ws ⋆ Slvs2Fb64ArrayAt scrPtr tmps ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
    Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)) valWs ⋆
    Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆ R
  have hm1 : (Fb64WordAt (dp0 + BitVec.ofNat 64 (16 * rt)) (dWs[rt]'hrt) ⋆
      Fb64WordAt (jp0 + BitVec.ofNat 64 (16 * dst)) (jWs[dst]'hdst) ⋆ rest) m := by
    dsimp only [dp0, jp0, rest]; fperm hm
  have hm2 : (Fb64WordAt (dp0 + BitVec.ofNat 64 (16 * rt)) (dWs[rt]'hrt) ⋆
      Fb64Slot (jp0 + BitVec.ofNat 64 (16 * dst)) ⋆ rest) m := by
    have h0 : (Fb64WordAt (jp0 + BitVec.ofNat 64 (16 * dst)) (jWs[dst]'hdst) ⋆
        (Fb64WordAt (dp0 + BitVec.ofNat 64 (16 * rt)) (dWs[rt]'hrt) ⋆ rest)) m := by fperm hm1
    have h1 := fb64WordAt_to_slot h0
    fperm h1
  obtain ⟨h0, h1, h2, h3, h4, h5, hm3⟩ := fb64_copy_sep hm2
  rw [hget]
  refine ⟨h0, h1, h2, h3, h4, h5, ?_⟩
  have hjSet := slvs2Fb64ArrayAt_set hdst (dWs[rt]'hrt) (by dsimp only [rest] at hm3; fperm hm3)
  rw [slvs2Fb64ArrayAt_split dWs rt hrt]; dsimp only [dp0, jp0] at hjSet ⊢; fperm hjSet

private theorem ad_col_jWs_set_inv {me nn : Nat} {jWs jWs' dWs' : List Fb64Word}
    {eqRoots : Fin me → Fin nn} {indetW : Fb64Word} {row col : Nat}
    (hme1 : 1 ≤ me) (hrowLt : row < me) (hcol : col < me) (hjL' : jWs'.length = me * me)
    (hOldCols : ∀ (r c : Fin me), c.val < col →
      jWs'.getD (r.val * me + c.val) indetW = jWs.getD (r.val * me + c.val) indetW)
    (hCurCol : ∀ r : Fin me, r.val < row →
      jWs'.getD (r.val * me + col) indetW = dWs'.getD (eqRoots r).val indetW) :
    let dst := row * me + col
    let jWs'' := jWs'.set dst (dWs'.getD (eqRoots ⟨row, hrowLt⟩).val indetW)
    (∀ (r c : Fin me), c.val < col →
      jWs''.getD (r.val * me + c.val) indetW = jWs.getD (r.val * me + c.val) indetW) ∧
    (∀ r : Fin me, r.val < row + 1 →
      jWs''.getD (r.val * me + col) indetW = dWs'.getD (eqRoots r).val indetW) := by
  refine ⟨fun r c hcLt => ?_, fun r hrLt => ?_⟩
  · have hne : r.val * me + c.val ≠ row * me + col := fun heq => by
      have hm1 := congrArg (· % me) heq
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt c.isLt, Nat.mod_eq_of_lt hcol] at hm1
      exact Nat.ne_of_lt hcLt hm1
    rw [getD_set_ne hne]; exact hOldCols r c hcLt
  · by_cases hre : r.val = row
    · have hrf : r = ⟨row, hrowLt⟩ := Fin.ext hre
      rw [hrf]; exact getD_set_self (hjL' ▸ mat_idx_lt hrowLt hcol)
    · have hne : r.val * me + col ≠ row * me + col := fun heq => by
        have hdiv := congrArg (· / me) heq
        rw [Nat.mul_comm r.val, Nat.mul_comm row,
          Nat.mul_add_div hme1, Nat.mul_add_div hme1, Nat.div_eq_of_lt hcol] at hdiv
        c0_grind
      rw [getD_set_ne hne]
      exact hCurCol r (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hrLt) hre)

private theorem ad_col_tv_off_param {nn nc me : Nat} {colBV : BitVec 64}
    (hnn : nn ≤ 65536) (hnc : nc ≤ 65536) (hme : me ≤ 2048) (hcol : colBV.toNat < me) :
    (64#64 + 16#64 * (BitVec.ofNat 32 nn).setWidth 64 +
      8#64 * (BitVec.ofNat 32 nc).setWidth 64 +
      (4 * (BitVec.ofNat 32 me).setWidth 64 + 7 &&& ~~~7) + 4#64 * colBV).toNat =
      8 * (8 + 2 * nn + nc + slvs1Align8 (4 * me) / 8) + 4 * colBV.toNat := by
  have h4m : slvs1Align8 (4 * me) ≤ 8200 := by unfold slvs1Align8; c0_grind
  have ha8 := slvs1Align8_div8_mul8 (4 * me)
  conv =>
    lhs
    rw [slvsKraw_zext32_64_of_le hnn, slvsKraw_zext32_64_of_le hnc,
      bv64_align8_4x me (Nat.le_trans hme (by decide)), ← ha8, bv64_free_off,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold slvs1Align8 at *; c0_grind)]

private theorem ad_col_u32_in_bounds {nn nc me wsLen j : Nat}
    (hWsFree : 8 + 2 * nn + nc + 2 * (slvs1Align8 (4 * me) / 8) ≤ wsLen)
    (hj : j < me) :
    16 ≤ 2 * wsLen ∧
    8 * ((8 * (8 + 2 * nn + nc + slvs1Align8 (4 * me) / 8) + 4 * j) / 8) / 8 < wsLen ∧
    2 * (8 + 2 * nn + nc) + j < 2 * wsLen := by
  unfold slvs1Align8 at *; refine ⟨by c0_grind, by c0_grind, by c0_grind⟩

private theorem ad_col_rt_ptr_eq (inPtr : BitVec 64) {nn nc me : Nat}
    (hnn : nn ≤ 65536) (hnc : nc ≤ 65536) (hme : me ≤ 2048)
    (row : BitVec 64) (hrow : row.toNat < me) :
    inPtr + (64 + 16 * (BitVec.ofNat 32 nn).setWidth 64 +
      8 * (BitVec.ofNat 32 nc).setWidth 64 + 4 * row) + 0 * 4 =
      inPtr + BitVec.ofNat 64 (8 * (8 + 2 * nn + nc) + 4 * row.toNat) := by
  rw [show (0 : BitVec 64) * 4 = 0#64 from rfl, BitVec.add_zero]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hoff := ad_col_rt_off_param hnn hnc hme row hrow
  have hlt : 8 * (8 + 2 * nn + nc) + 4 * row.toNat < 2 ^ 64 := by c0_grind
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact hoff

private theorem ad_col_lt_of_ult_true {row : BitVec 64} {me : Nat} (hMe65 : me ≤ 65536)
    (hcmp : row.ult ((BitVec.ofNat 32 me).setWidth 64) = true) :
    row.toNat < me := by
  rw [slvsKraw_zext32_64_of_le hMe65, BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hMe65 (by decide))] at hcmp
  exact hcmp

private theorem ad_col_eq_of_ult_false {row : BitVec 64} {me : Nat} (hMe65 : me ≤ 65536)
    (hrowLe : row.toNat ≤ me)
    (hcmp : row.ult ((BitVec.ofNat 32 me).setWidth 64) = false) :
    row.toNat = me := by
  rw [slvsKraw_zext32_64_of_le hMe65] at hcmp
  have hge : me ≤ row.toNat := Nat.not_lt.mp fun hlt =>
    Bool.false_ne_true (hcmp.symm.trans (BitVec.ult_iff_lt.mpr (BitVec.lt_def.mpr (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hMe65 (by decide))]
      exact hlt))))
  exact Nat.le_antisymm hrowLe hge

private theorem ad_column_core_wp (Γ : Env) (tmpBV : BitVec 64) (nTmpBalls : Nat) (isV2Sym : Bool)
    (hTmpBV : tmpBV = BitVec.ofNat 64 (16 * nTmpBalls))
    (hTmpLe : nTmpBalls ≤ 32)
    (nv me nn nc : Nat)
    (hnv : nv ≤ 2048) (hme1 : 1 ≤ me) (hme : me ≤ 2048) (hnn : nn ≤ 65536) (hnc : nc ≤ 65536)
    (freeIdx : Fin me → Fin nv) (eqRoots : Fin me → Fin nn)
    (indetW : Fb64Word)
    (inPtr scrPtr colBV : BitVec 64)
    (ws : List (BitVec 64)) (tmps dWs jWs : List Fb64Word)
    (ScrMem : List Fb64Word → List Fb64Word → List Fb64Word → Mem 64 → Prop)
    (R : Mem 64 → Prop)
    (AdPre : List Fb64Word → Fin nv → Nat → Prop)
    (AdNodeSpec : Tup Val [i64, i64, i64, i64] → Mem 64 → Post [i64] → XPost → Prop)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hAdNode : Γ.Has (cond isV2Sym "slvs2_ad_node" "slvs1_ad_node") AdNodeSpec)
    (hcol : colBV.toNat < me)
    (hNvEq : slvs1GetU32 ws 0 3 = nv) (hMeEq : slvs1GetU32 ws 0 4 = me)
    (hNnEq : slvs1GetU32 ws 0 5 = nn) (hNcEq : slvs1GetU32 ws 0 6 = nc)
    (hFreeEq : ∀ c : Fin me, slvs1GetU32 ws (8 + 2 * nn + nc + slvs1Align8 (4 * me) / 8) c.val =
      (freeIdx c).val)
    (hEqRtEq : ∀ r : Fin me, slvs1GetU32 ws (8 + 2 * nn + nc) r.val = (eqRoots r).val)
    (hWsFree : 8 + 2 * nn + nc + 2 * (slvs1Align8 (4 * me) / 8) ≤ ws.length)
    (htL0 : tmps.length = nTmpBalls) (hdL0 : dWs.length = nn) (hjL0 : jWs.length = me * me)
    (hm0 : (array64 inPtr ws ⋆ ScrMem tmps dWs jWs ⋆ R) m)
    (hAdPre0 : AdPre dWs (freeIdx ⟨colBV.toNat, hcol⟩) 0)
    (hStepNode : ∀ (i tvBV : BitVec 64) (tmps' dWs' : List Fb64Word) (ml : Mem 64)
        (Qn : Post [i64]),
      i.toNat < nn → tvBV.toNat = (freeIdx ⟨colBV.toNat, hcol⟩).val →
      tmps'.length = nTmpBalls → dWs'.length = nn →
      (array64 inPtr ws ⋆ ScrMem tmps' dWs' jWs ⋆ R) ml →
      AdPre dWs' (freeIdx ⟨colBV.toNat, hcol⟩) i.toNat →
      (∀ (rc : BitVec 64) (tmps'' dWs'' : List Fb64Word) (m'' : Mem 64),
        rc ≠ 1#64 → rc ≠ 2#64 → tmps''.length = nTmpBalls → dWs''.length = nn →
        (array64 inPtr ws ⋆ ScrMem tmps'' dWs'' jWs ⋆ R) m'' →
        (rc = 0#64 → AdPre dWs'' (freeIdx ⟨colBV.toNat, hcol⟩) (i.toNat + 1)) →
        Qn (rc, ()) m'') →
      AdNodeSpec (inPtr, scrPtr, i, tvBV, ()) ml Qn X)
    (hCopyDJ : ∀ (tmps' dWs' jWs' : List Fb64Word) (rt dst : Nat) (ml : Mem 64),
      rt < dWs'.length → dst < jWs'.length →
      (array64 inPtr ws ⋆ ScrMem tmps' dWs' jWs' ⋆ R) ml →
      let w := dWs'.getD rt indetW
      let sp := scrPtr + BitVec.ofNat 64 (16 * nTmpBalls + slvs1Align8 (4 * nv) + 16 * nn +
        16 * me) + BitVec.ofNat 64 (16 * rt)
      let dp := scrPtr + BitVec.ofNat 64 (16 * nTmpBalls + slvs1Align8 (4 * nv) + 16 * nn +
        16 * me + 16 * nn) + BitVec.ofNat 64 (16 * dst)
      let m1 := storeMem ml i64 dp w.mid_m
      let m2 := storeMem m1 i32 (dp + 8#64) w.rad_m
      let m3 := storeMem m2 i32 (dp + 12#64) w.exp
      loadVal ml i64 sp = some w.mid_m ∧ storeOk ml i64 dp ∧
      loadVal m1 i32 (sp + 8#64) = some w.rad_m ∧ storeOk m1 i32 (dp + 8#64) ∧
      loadVal m2 i32 (sp + 12#64) = some w.exp ∧ storeOk m2 i32 (dp + 12#64) ∧
      (array64 inPtr ws ⋆ ScrMem tmps' dWs' (jWs'.set dst w) ⋆ R) m3)
    (hErr : ∀ (rc : BitVec 64) (tmps'' dWs'' : List Fb64Word) (m'' : Mem 64),
      rc ≠ 1#64 → rc ≠ 2#64 → rc ≠ 0#64 → tmps''.length = nTmpBalls → dWs''.length = nn →
      (array64 inPtr ws ⋆ ScrMem tmps'' dWs'' jWs ⋆ R) m'' → Q (rc, ()) m'')
    (hFinish : ∀ (tmps' dWs' jWs' : List Fb64Word) (ml : Mem 64),
      tmps'.length = nTmpBalls → dWs'.length = nn → jWs'.length = me * me →
      (array64 inPtr ws ⋆ ScrMem tmps' dWs' jWs' ⋆ R) ml →
      AdPre dWs' (freeIdx ⟨colBV.toNat, hcol⟩) nn →
      (∀ (r c : Fin me), c.val < colBV.toNat →
        jWs'.getD (r.val * me + c.val) indetW = jWs.getD (r.val * me + c.val) indetW) →
      (∀ r : Fin me,
        jWs'.getD (r.val * me + colBV.toNat) indetW = dWs'.getD (eqRoots r).val indetW) →
      Q (0#64, ()) ml) :
    Func.wp Γ (ad_column_pbody tmpBV isV2Sym)
      (inPtr, scrPtr, colBV, ()) m Q X := by
  dsimp only [Func.wp, ad_column_pbody]
  have hmIn : (array64 inPtr ws ⋆ (ScrMem tmps dWs jWs ⋆ R)) m := by fperm hm0
  have hBdsCol := ad_col_u32_in_bounds hWsFree hcol
  have hLdNv := inBuf_load_u32 (j := 3) (Nat.lt_of_lt_of_le (by decide) hBdsCol.1) hmIn
  have hLdMe := inBuf_load_u32 (j := 4) (Nat.lt_of_lt_of_le (by decide) hBdsCol.1) hmIn
  have hLdNn := inBuf_load_u32 (j := 5) (Nat.lt_of_lt_of_le (by decide) hBdsCol.1) hmIn
  have hLdNc := inBuf_load_u32 (j := 6) (Nat.lt_of_lt_of_le (by decide) hBdsCol.1) hmIn
  rw [hNvEq] at hLdNv; rw [hMeEq] at hLdMe; rw [hNnEq] at hLdNn; rw [hNcEq] at hLdNc
  have hNn64 := slvsKraw_zext32_64_of_le hnn
  have hNc64 := slvsKraw_zext32_64_of_le hnc
  have hAlMe := bv64_align8_4x me (Nat.le_trans hme (by decide))
  have ha8 := slvs1Align8_div8_mul8 (4 * me)
  let wEq := 8 + 2 * nn + nc
  let mU32 := slvs1Align8 (4 * me) / 8
  let wFree := wEq + mU32
  let colFin : Fin me := ⟨colBV.toNat, hcol⟩
  have hTvEq : slvs1GetU32 ws wFree colBV.toNat = (freeIdx colFin).val := hFreeEq colFin
  have hTvLt : (freeIdx colFin).val < nv := (freeIdx colFin).isLt
  have hTv64 : (BitVec.ofNat 32 (slvs1GetU32 ws wFree colBV.toNat)).setWidth 64 =
      BitVec.ofNat 64 (freeIdx colFin).val := by
    rw [hTvEq]
    exact slvsKraw_zext32_64_of_le
      (Nat.le_of_lt (Nat.lt_of_lt_of_le hTvLt (Nat.le_trans hnv (by decide))))
  have htvToN : ((BitVec.ofNat 32 (slvs1GetU32 ws wFree colBV.toNat)).setWidth 64).toNat =
      (freeIdx colFin).val := by
    rw [hTv64, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hTvLt (Nat.le_trans hnv (by decide)))]
  have hTmp512 : 16 * nTmpBalls ≤ 512 := Nat.mul_le_mul_left 16 hTmpLe
  have hMe65 : me ≤ 65536 := Nat.le_trans hme (by decide)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ⟨_, by simpa using hLdNv, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨_, by simpa using hLdMe, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨_, by simpa using hLdNn, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨_, by simpa using hLdNc, ?_⟩; sym => fsteps_nogrp; ftactic =>
      rename_i ldTv
      have hTvOff := ad_col_tv_off_param hnn hnc hme hcol
      have hldTv : ldTv = BitVec.ofNat 32 (slvs1GetU32 ws wFree colBV.toNat) :=
        u32_load_at_eq (w0 := wFree) (j := colBV.toNat) hTvOff
          (by rw [hTvOff]; exact hBdsCol.2.1)
      rw [hldTv]; clear ldTv hldTv hTvOff hBdsCol hmIn hLdNv hLdMe hLdNn hLdNc hAlMe ha8
      floop_inv
        (inv := fun (i, ()) ml =>
          ∃ (tmps' dWs' : List Fb64Word),
            i.toNat ≤ nn ∧
            tmps'.length = nTmpBalls ∧
            dWs'.length = nn ∧
            (array64 inPtr ws ⋆ ScrMem tmps' dWs' jWs ⋆ R) ml ∧
            AdPre dWs' (freeIdx colFin) i.toNat)
        (μ := fun (i, ()) => nn - i.toNat)
      · fjump
        exact ⟨tmps, dWs, Nat.zero_le _, htL0, hdL0, hm0, hAdPre0⟩
      · rename_i ih tmps' dWs' hiLe htL' hdL' hm' hAdPre'
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < nn := slvsKraw_lt_of_mod32_64 hnn (by assumption)
              obtain ⟨hi1, hiDec, hiLe'⟩ := slvsKraw_bv64_step hiLt hnn
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine hAdNode _ _ _ X (hStepNode i _ tmps' dWs' _ _ hiLt htvToN htL' hdL' hm'
                hAdPre' fun rc tmps'' dWs'' m'' hNe1 hNe2 htL'' hdL'' hm'' hOk => ?_)
              sym =>
                fsteps_nogrp
                · tactic => exact hErr rc tmps'' dWs'' m'' hNe1 hNe2 hc htL'' hdL'' hm''
                · tactic => exact hiDec
                · tactic =>
                    exact ⟨tmps'', dWs'', hiLe', htL'', hdL'', hm'', by rw [hi1]; exact hOk hc⟩
          · ftactic =>
              have hiEq : i.toNat = nn :=
                slvsKraw_eq_of_le_not_mod32_64 hnn hiLe (by assumption)
              rw [hiEq] at hAdPre'
              clear hc hAdNode hStepNode hErr hFreeEq hAdPre0 ih hiLe hiEq i
                hTvEq hTvLt hTv64 htvToN hm0 hNvEq hMeEq hNnEq hNcEq
              let dPtr := scrPtr + BitVec.ofNat 64 (16 * nTmpBalls + slvs1Align8 (4 * nv) +
                16 * nn + 16 * me)
              let jPtr := scrPtr + BitVec.ofNat 64 (16 * nTmpBalls + slvs1Align8 (4 * nv) +
                16 * nn + 16 * me + 16 * nn)
              floop_inv
                (inv := fun (row, ()) ml2 =>
                  ∃ jWs' : List Fb64Word,
                    row.toNat ≤ me ∧
                    jWs'.length = me * me ∧
                    (array64 inPtr ws ⋆ ScrMem tmps' dWs' jWs' ⋆ R) ml2 ∧
                    (∀ (r c : Fin me), c.val < colBV.toNat →
                      jWs'.getD (r.val * me + c.val) indetW =
                        jWs.getD (r.val * me + c.val) indetW) ∧
                    (∀ r : Fin me, r.val < row.toNat →
                      jWs'.getD (r.val * me + colBV.toNat) indetW =
                        dWs'.getD (eqRoots r).val indetW))
                (μ := fun (row, ()) => me - row.toNat)
              · fjump
                exact ⟨jWs, Nat.zero_le _, hjL0, hm', fun _ _ _ => rfl,
                  fun _ hr => False.elim (Nat.not_lt_zero _ hr)⟩
              · rename_i ih2 jWs' hrowLe hjL' hm2' hOldCols hCurCol
                dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, liftCmp, CmpOp.evalBits,
                  vals, Arg.val]
                refine ⟨fun hcmp => ?_, fun hcmp => ?_⟩
                · have hrowLt : row.toNat < me := ad_col_lt_of_ult_true hMe65 hcmp
                  obtain ⟨hrow1, hrowDec, hrowLe'⟩ := slvsKraw_bv64_step hrowLt hMe65
                  have hBdsRow := ad_col_u32_in_bounds hWsFree hrowLt
                  have hLdRt0 := inBuf_load_u32_at (w0 := wEq) (j := row.toNat) hBdsRow.2.2
                    (by fperm hm2')
                  rw [← ad_col_rt_ptr_eq inPtr hnn hnc hme row hrowLt] at hLdRt0
                  clear hBdsRow
                  refine ⟨_, hLdRt0, ?_⟩
                  let rootFin : Fin nn := eqRoots ⟨row.toNat, hrowLt⟩
                  have hRtEq : slvs1GetU32 ws wEq row.toNat = rootFin.val :=
                    hEqRtEq ⟨row.toNat, hrowLt⟩
                  have hRtLt : rootFin.val < nn := rootFin.isLt
                  let dstNat := row.toNat * me + colBV.toNat
                  have hdstLt : dstNat < me * me := mat_idx_lt hrowLt hcol
                  have hPDrt : scrPtr + tmpBV +
                      (4 * (BitVec.ofNat 32 nv).setWidth 64 + 7 &&& ~~~7) +
                      (BitVec.ofNat 32 nn).setWidth 64 * 16 +
                      (BitVec.ofNat 32 me).setWidth 64 * 16 +
                      (BitVec.ofNat 32 (slvs1GetU32 ws wEq row.toNat)).setWidth 64 * 16 =
                      dPtr + BitVec.ofNat 64 (16 * rootFin.val) := by
                    rw [hTmpBV, hRtEq]
                    exact ad_col_d_ptr_param scrPtr (16 * nTmpBalls) nv me nn rootFin.val
                      hTmp512 hnv hme hnn hRtLt
                  have hPJdst : scrPtr + tmpBV +
                      (4 * (BitVec.ofNat 32 nv).setWidth 64 + 7 &&& ~~~7) +
                      (BitVec.ofNat 32 nn).setWidth 64 * 16 +
                      (BitVec.ofNat 32 me).setWidth 64 * 16 +
                      (BitVec.ofNat 32 nn).setWidth 64 * 16 +
                      (row * (BitVec.ofNat 32 me).setWidth 64 + colBV) * 16 =
                      jPtr + BitVec.ofNat 64 (16 * dstNat) := by
                    rw [hTmpBV]
                    exact ad_col_j_ptr_param scrPtr (16 * nTmpBalls) nv me nn
                      hTmp512 hnv hme hnn row colBV
                  obtain ⟨hL0, hS0c, hL1, hS1c, hL2, hS2c, hmCpy⟩ :=
                    hCopyDJ tmps' dWs' jWs' rootFin.val dstNat _
                      (by rw [hdL']; exact hRtLt) (by rw [hjL']; exact hdstLt) hm2'
                  have hInvNext := ad_col_jWs_set_inv hme1 hrowLt hcol hjL' hOldCols hCurCol
                  clear hCopyDJ hFinish hAdPre' hEqRtEq hWsFree hOldCols hCurCol hm2' hm' hLdRt0
                  rw [← hPDrt] at hL0 hL1 hL2; rw [← hPJdst] at hS0c hS1c hS2c hL1 hL2
                  exact ⟨_, hL0, hS0c, _, hL1, hS1c, _, hL2, hS2c,
                    ih2 (row + 1, ()) _ hrowDec
                      ⟨jWs'.set dstNat (dWs'.getD rootFin.val indetW),
                        hrowLe', by rw [List.length_set, hjL'],
                        by rw [hPJdst]; exact hmCpy, hInvNext.1,
                        fun r hrLt => hInvNext.2 r (by rwa [hrow1] at hrLt)⟩⟩
                · have hrowEq : row.toNat = me := ad_col_eq_of_ult_false hMe65 hrowLe hcmp
                  exact hFinish tmps' dWs' jWs' _ htL' hdL' hjL' hm2' hAdPre' hOldCols
                    (fun r => hCurCol r (by rw [hrowEq]; exact r.isLt))

public theorem slvs1_ad_column_wp (Γ : Env)
    (hAdNode : Γ.Has "slvs1_ad_node" slvs1AdNodeSpec) :
    ∀ xs m Q X, slvs1AdColumnSpec xs m Q X → Func.wp Γ slvs1_ad_column.body xs m Q X := by
  have hbody : slvs1_ad_column.body = ad_column_pbody 160#64 false := by c0_kernel_rfl
  rw [hbody]
  rintro ⟨inPtr, scrPtr, colBV, ⟨⟩⟩ m Q X
    ⟨ws, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hroF, hLens, hcol, hValOk, hJacPre, hQ⟩
  have hE := validInput_extract hV
  have hWB := slvs1_valid_word_bounds hV
  obtain ⟨hdL, hjL⟩ := hLens.2.2.2.2 hroF
  let colFin : Fin P.mEqs := ⟨colBV.toNat, hcol⟩
  refine ad_column_core_wp Γ 160#64 10 false rfl (by decide) P.nVars P.mEqs P.nNodes P.nConsts
    P.hnVars.2 P.hmEqs.1 P.hmEqs.2.1 P.hnNodes.2 P.hnConsts P.freeIdx P.eqRoots fb64IndetWord
    inPtr scrPtr colBV ws tmps dWs jWs
    (fun t d j => Slvs1ScrMem scrPtr P t v2fWs valWs resWs d j) R
    (AdPrefixOk P valWs) slvs1AdNodeSpec m Q X hAdNode hcol
    hE.2.2.2.1.symm hE.2.2.2.2.1.symm hE.2.2.2.2.2.1.symm hE.2.2.2.2.2.2.1.symm
    (fun c => (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c).symm)
    (fun r => (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r).symm)
    (by dsimp only at hWB; c0_grind)
    hLens.1 hdL hjL hm (fun _ hk => False.elim (Nat.not_lt_zero _ hk))
    (fun i tvBV tmps' dWs' ml Qn hiLt htvToN htL' hdL' hm' hAdPre' hK => by
      have htvLt : tvBV.toNat < P.nVars := htvToN.symm ▸ (P.freeIdx colFin).isLt
      have htvFin : (⟨tvBV.toNat, htvLt⟩ : Fin P.nVars) = P.freeIdx colFin := Fin.ext htvToN
      exact ⟨ws, P, tmps', valWs, resWs, dWs', jWs, v2fWs, R, hm', hV, hroF,
        ⟨htL', hLens.2.1, hLens.2.2.1, hLens.2.2.2.1, fun _ => ⟨hdL', hjL⟩⟩,
        hiLt, htvLt, hValOk, htvFin.symm ▸ hAdPre',
        fun rc tmps'' dWs'' m'' hNe1 hNe2 htL'' hdL'' hm'' hOk =>
          hK rc tmps'' dWs'' m'' hNe1 hNe2 htL'' hdL'' hm'' fun h0 => htvFin ▸ hOk h0⟩)
    (fun tmps' dWs' jWs' rt dst ml hrt hdst hm2' => by
      simpa only [slvs1OffJ, slvs1OffD, slvs1OffRes, slvs1OffVal, slvs1TmpBytes] using
        scr_copy_d_to_j (rt := rt) (dst := dst) hroF hrt hdst hm2')
    (fun rc tmps'' dWs'' m'' hNe1 hNe2 hNe0 htL'' hdL'' hm'' =>
      hQ rc tmps'' dWs'' jWs m'' hNe1 hNe2 htL'' hdL'' hjL hm'' (fun h0 => absurd h0 hNe0))
    (fun tmps' dWs' jWs' ml htL' hdL' hjL' hm2' hAdPre' hOldCols hCurCol =>
      hQ 0#64 tmps' dWs' jWs' ml (by decide) (by decide) htL' hdL' hjL' hm2' fun _ =>
        ⟨fun r c hc => by
          by_cases hce : c.val = colBV.toNat
          · rw [hce, hCurCol r]
            have hok := hAdPre' (P.eqRoots r) (P.eqRoots r).isLt
            exact ⟨hok.1, hok.2.1⟩
          · have hcLt := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hc) hce
            rw [hOldCols r c hcLt]; exact hJacPre.1 r c hcLt,
         fun c hc => by
          by_cases hce : c.val = colBV.toNat
          · have hcf : c = colFin := Fin.ext hce
            rw [hcf]; exact ⟨dWs', hAdPre', hCurCol⟩
          · have hcLt := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hc) hce
            obtain ⟨dCol, hdColOk, hdColEq⟩ := hJacPre.2 c hcLt
            exact ⟨dCol, hdColOk, fun r => by rw [hOldCols r c hcLt]; exact hdColEq r⟩⟩)

public theorem slvsKraw_ad_column_v2_wp (Γ : Env)
    (hAdNode : Γ.Has "slvs2_ad_node" slvs2AdNodeSpec) :
    ∀ xs m Q X, slvs2AdColumnSpec xs m Q X →
      Func.wp Γ Src.Slvs2KrawczykCheck.slvs2_ad_column.body xs m Q X := by
  have hbody : Src.Slvs2KrawczykCheck.slvs2_ad_column.body = ad_column_pbody 512#64 true := by
    c0_kernel_rfl
  rw [hbody]
  rintro ⟨inPtr, scrPtr, colBV, ⟨⟩⟩ m Q X
    ⟨ws, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hroF, hLens, hcol, hValOk, hJacPre, hQ⟩
  have hPV := Slvs2Helpers.Kit.validInput_valid hV
  have hE := Slvs2Helpers.Kit.slvs2_validInput_extract hV
  have hWB := Slvs2Helpers.Kit.slvs1_valid_word_bounds hV
  obtain ⟨hdL, hjL⟩ := hLens.2.2.2.2 hroF
  let colFin : Fin P.mEqs := ⟨colBV.toNat, hcol⟩
  refine ad_column_core_wp Γ 512#64 32 true rfl (by decide) P.nVars P.mEqs P.nNodes P.nConsts
    hPV.hnVars.2 hPV.hmEqs.1 hPV.hmEqs.2.1 hPV.hnNodes.2 hPV.hnConsts
    P.freeIdx P.eqRoots slvs2Fb64IndetWord
    inPtr scrPtr colBV ws tmps dWs jWs
    (fun t d j => Slvs2ScrMem scrPtr P t v2fWs valWs resWs d j) R
    (Slvs2AdPrefixOk P valWs) slvs2AdNodeSpec m Q X hAdNode hcol
    hE.2.2.2.1.symm hE.2.2.2.2.1.symm hE.2.2.2.2.2.1.symm hE.2.2.2.2.2.2.1.symm
    (fun c => (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c).symm)
    (fun r => (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r).symm)
    (by dsimp only at hWB; c0_grind)
    hLens.1 hdL hjL hm (fun _ hk => False.elim (Nat.not_lt_zero _ hk))
    (fun i tvBV tmps' dWs' ml Qn hiLt htvToN htL' hdL' hm' hAdPre' hK => by
      have htvLt : tvBV.toNat < P.nVars := htvToN.symm ▸ (P.freeIdx colFin).isLt
      have htvFin : (⟨tvBV.toNat, htvLt⟩ : Fin P.nVars) = P.freeIdx colFin := Fin.ext htvToN
      exact ⟨ws, P, tmps', valWs, resWs, dWs', jWs, v2fWs, R, hm', hV, hroF,
        ⟨htL', hLens.2.1, hLens.2.2.1, hLens.2.2.2.1, fun _ => ⟨hdL', hjL⟩⟩,
        hiLt, htvLt, hValOk, htvFin.symm ▸ hAdPre',
        fun rc tmps'' dWs'' m'' hNe1 hNe2 htL'' hdL'' hm'' hOk =>
          hK rc tmps'' dWs'' m'' hNe1 hNe2 htL'' hdL'' hm'' fun h0 => htvFin ▸ hOk h0⟩)
    (fun tmps' dWs' jWs' rt dst ml hrt hdst hm2' => by
      simpa only [slvs2OffJ, slvs2OffD, slvs2OffRes, slvs2OffVal, slvs2TmpBytes,
        slvs2Align8, slvs1Align8] using
        scr_copy_d_to_j_v2 (rt := rt) (dst := dst) hroF hrt hdst hm2')
    (fun rc tmps'' dWs'' m'' hNe1 hNe2 hNe0 htL'' hdL'' hm'' =>
      hQ rc tmps'' dWs'' jWs m'' hNe1 hNe2 htL'' hdL'' hjL hm'' (fun h0 => absurd h0 hNe0))
    (fun tmps' dWs' jWs' ml htL' hdL' hjL' hm2' hAdPre' hOldCols hCurCol =>
      hQ 0#64 tmps' dWs' jWs' ml (by decide) (by decide) htL' hdL' hjL' hm2' fun _ =>
        ⟨fun r c hc => by
          by_cases hce : c.val = colBV.toNat
          · rw [hce, hCurCol r]
            have hok := hAdPre' (P.eqRoots r) (P.eqRoots r).isLt
            exact ⟨hok.1, hok.2.1⟩
          · have hcLt := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hc) hce
            rw [hOldCols r c hcLt]; exact hJacPre.1 r c hcLt,
         fun c hc => by
          by_cases hce : c.val = colBV.toNat
          · have hcf : c = colFin := Fin.ext hce
            rw [hcf]; exact ⟨dWs', hAdPre', hCurCol⟩
          · have hcLt := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hc) hce
            obtain ⟨dCol, hdColOk, hdColEq⟩ := hJacPre.2 c hcLt
            exact ⟨dCol, hdColOk, fun r => by rw [hOldCols r c hcLt]; exact hdColEq r⟩⟩)

/-! ## 4. `slvs1_ad_jacobian_wp` & `slvsKraw_ad_jacobian_v2_wp` (fn 28 / 49) -/

private theorem jacColsOk_to_strict_and_slope {P : Slvs1Problem} {valWs jWs : List Fb64Word}
    (hValOk : ValPrefixOk P true valWs P.nNodes) (hJac : JacColsOk P valWs jWs P.mEqs) :
    DagStrictValIvOk P.toSlvsDag (P.boxXIv true) (fb64ListToKrawIv valWs) ∧
    ∃ slopeIv : Fin P.nNodes → Fin P.mEqs → KrawIv,
      DagSlopeIvOk P.toSlvsDag P.freeIdx (fb64ListToKrawIv valWs) slopeIv ∧
      ∀ row col : Fin P.mEqs,
        slopeIv (P.eqRoots row) col =
          fb64ToKrawIv (jWs.getD (row.val * P.mEqs + col.val) fb64IndetWord) := by
  have hcolEx : ∀ col : Fin P.mEqs,
      ∃ dCol : List Fb64Word,
        AdPrefixOk P valWs dCol (P.freeIdx col) P.nNodes ∧
        ∀ row : Fin P.mEqs,
          jWs.getD (row.val * P.mEqs + col.val) fb64IndetWord =
            dCol.getD (P.eqRoots row).val fb64IndetWord :=
    fun col => hJac.2 col col.isLt
  let dColFn : Fin P.mEqs → List Fb64Word := fun col => Classical.choose (hcolEx col)
  have hdColSpec : ∀ col : Fin P.mEqs,
      AdPrefixOk P valWs (dColFn col) (P.freeIdx col) P.nNodes ∧
      ∀ row : Fin P.mEqs,
        jWs.getD (row.val * P.mEqs + col.val) fb64IndetWord =
          (dColFn col).getD (P.eqRoots row).val fb64IndetWord :=
    fun col => Classical.choose_spec (hcolEx col)
  have h0Col : Fin P.mEqs := ⟨0, P.hmEqs.1⟩
  refine ⟨⟨valPrefixOk_full_to_dagValIvOk hValOk, fun i hop ha => ?_⟩,
    fun k col => fb64ListToKrawIv (dColFn col) k, fun i col => ?_, fun row col => ?_⟩
  · have hslope0 := ((hdColSpec h0Col).1 i i.isLt).2.2
    dsimp only [Slvs1Problem.toSlvsDag] at hop ha ⊢
    rw [hop] at hslope0
    exact (hslope0 ha).1
  · have hslope := ((hdColSpec col).1 i i.isLt).2.2
    dsimp only [Slvs1Problem.toSlvsDag]
    cases hop : (P.nodes i).op <;> rw [hop] at hslope
    · exact hslope
    · exact hslope
    · exact hslope
    · exact hslope
    · exact hslope
    · exact hslope
    · exact hslope
    · exact fun ha => (hslope ha).2
    · exact hslope
  · unfold fb64ListToKrawIv
    rw [(hdColSpec col).2 row]

private theorem jacColsOk_v2_to_strict_and_slope {P : Slvs2Problem} (hPV : P.Valid)
    {valWs jWs : List Fb64Word}
    (hValOk : Slvs2ValPrefixOk P true valWs P.nNodes)
    (hJac : Slvs2JacColsOk P valWs jWs P.mEqs) :
    Slvs2DagStrictValIvOk P.toSlvs2Dag (slvs2BoxXIv P true) (slvs2Fb64ListToKrawIv valWs) ∧
    ∃ slopeIv : Fin P.nNodes → Fin P.mEqs → KrawIv,
      Slvs2DagSlopeIvOk P.toSlvs2Dag P.freeIdx (slvs2Fb64ListToKrawIv valWs) slopeIv ∧
      ∀ row col : Fin P.mEqs,
        slopeIv (P.eqRoots row) col =
          fb64ToKrawIv (jWs.getD (row.val * P.mEqs + col.val) slvs2Fb64IndetWord) := by
  have hcolEx : ∀ col : Fin P.mEqs,
      ∃ dCol : List Fb64Word,
        Slvs2AdPrefixOk P valWs dCol (P.freeIdx col) P.nNodes ∧
        ∀ row : Fin P.mEqs,
          jWs.getD (row.val * P.mEqs + col.val) slvs2Fb64IndetWord =
            dCol.getD (P.eqRoots row).val slvs2Fb64IndetWord :=
    fun col => hJac.2 col col.isLt
  let dColFn : Fin P.mEqs → List Fb64Word := fun col => Classical.choose (hcolEx col)
  have hdColSpec : ∀ col : Fin P.mEqs,
      Slvs2AdPrefixOk P valWs (dColFn col) (P.freeIdx col) P.nNodes ∧
      ∀ row : Fin P.mEqs,
        jWs.getD (row.val * P.mEqs + col.val) slvs2Fb64IndetWord =
          (dColFn col).getD (P.eqRoots row).val slvs2Fb64IndetWord :=
    fun col => Classical.choose_spec (hcolEx col)
  have h0Col : Fin P.mEqs := ⟨0, hPV.hmEqs.1⟩
  have hDagVal := slvs2ValPrefixOk_full_to_dagValIvOk hValOk
  refine ⟨fun i => ?_, fun k col => slvs2Fb64ListToKrawIv (dColFn col) k,
    fun i col => ?_, fun row col => ?_⟩
  · have hv := hDagVal i
    dsimp only [Slvs2Problem.toSlvs2Dag] at hv ⊢
    cases hop : (P.nodes i).op <;> rw [hop] at hv
    · exact hv
    · exact hv
    · exact hv
    · exact hv
    · exact hv
    · exact hv
    · exact hv
    · intro ha
      have hslope0 := ((hdColSpec h0Col).1 i i.isLt).2.2
      rw [hop] at hslope0
      exact ⟨(hslope0 ha).1, (hv ha).2⟩
    · exact hv
    · exact hv
    · exact hv
    · exact hv
    · exact hv
  · have hslope := ((hdColSpec col).1 i i.isLt).2.2
    dsimp only [Slvs2Problem.toSlvs2Dag]
    cases hop : (P.nodes i).op <;> rw [hop] at hslope
    · exact hslope
    · exact hslope
    · exact hslope
    · exact hslope
    · exact hslope
    · exact hslope
    · exact hslope
    · exact fun ha => (hslope ha).2
    · exact hslope
    · exact hslope
    · exact hslope
    · exact hslope
    · exact hslope
  · unfold slvs2Fb64ListToKrawIv
    rw [(hdColSpec col).2 row]

private theorem ad_jacobian_core_wp (Γ : Env) (tmpBV : BitVec 64) (isV2Sym : Bool)
    (nTmpBalls me nn : Nat) (hme : me ≤ 2048)
    (inPtr scrPtr : BitVec 64)
    (ws : List (BitVec 64)) (tmps dWs jWs : List Fb64Word)
    (ScrMem : List Fb64Word → List Fb64Word → List Fb64Word → Mem 64 → Prop)
    (R : Mem 64 → Prop)
    (JacPre : List Fb64Word → Nat → Prop)
    (AdColSpec : Tup Val [i64, i64, i64] → Mem 64 → Post [i64] → XPost → Prop)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hAdCol : Γ.Has (cond isV2Sym "slvs2_ad_column" "slvs1_ad_column") AdColSpec)
    (hMeEq : slvs1GetU32 ws 0 4 = me) (hWsLen8 : 8 ≤ ws.length)
    (htL0 : tmps.length = nTmpBalls) (hdL0 : dWs.length = nn) (hjL0 : jWs.length = me * me)
    (hm0 : (array64 inPtr ws ⋆ ScrMem tmps dWs jWs ⋆ R) m)
    (hJac0 : JacPre jWs 0)
    (hStepCol : ∀ (col : BitVec 64) (tmps' dWs' jWs' : List Fb64Word) (ml : Mem 64)
        (Qc : Post [i64]),
      col.toNat < me → tmps'.length = nTmpBalls → dWs'.length = nn → jWs'.length = me * me →
      (array64 inPtr ws ⋆ ScrMem tmps' dWs' jWs' ⋆ R) ml → JacPre jWs' col.toNat →
      (∀ (rc : BitVec 64) (tmps'' dWs'' jWs'' : List Fb64Word) (m'' : Mem 64),
        rc ≠ 1#64 → rc ≠ 2#64 → tmps''.length = nTmpBalls → dWs''.length = nn →
        jWs''.length = me * me →
        (array64 inPtr ws ⋆ ScrMem tmps'' dWs'' jWs'' ⋆ R) m'' →
        (rc = 0#64 → JacPre jWs'' (col.toNat + 1)) → Qc (rc, ()) m'') →
      AdColSpec (inPtr, scrPtr, col, ()) ml Qc X)
    (hErr : ∀ (rc : BitVec 64) (tmps'' dWs'' jWs'' : List Fb64Word) (m'' : Mem 64),
      rc ≠ 1#64 → rc ≠ 2#64 → rc ≠ 0#64 → tmps''.length = nTmpBalls → dWs''.length = nn →
      jWs''.length = me * me →
      (array64 inPtr ws ⋆ ScrMem tmps'' dWs'' jWs'' ⋆ R) m'' → Q (rc, ()) m'')
    (hFinish : ∀ (tmps' dWs' jWs' : List Fb64Word) (ml : Mem 64),
      tmps'.length = nTmpBalls → dWs'.length = nn → jWs'.length = me * me →
      (array64 inPtr ws ⋆ ScrMem tmps' dWs' jWs' ⋆ R) ml → JacPre jWs' me →
      Q (0#64, ()) ml) :
    Func.wp Γ (ad_jacobian_pbody tmpBV isV2Sym) (inPtr, scrPtr, ()) m Q X := by
  dsimp only [Func.wp, ad_jacobian_pbody]
  have hMe65 : me ≤ 65536 := Nat.le_trans hme (by decide)
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i ldMe
      have hldMe : ldMe = BitVec.ofNat 32 me :=
        (u32_lo_eq_at (w0 := 0) (j := 4) rfl rfl (by c0_grind)).trans (by rw [hMeEq])
      rw [hldMe]; clear ldMe hldMe hMeEq
      floop_inv
        (inv := fun (col, ()) ml =>
          ∃ (tmps' dWs' jWs' : List Fb64Word),
            col.toNat ≤ me ∧
            tmps'.length = nTmpBalls ∧
            dWs'.length = nn ∧
            jWs'.length = me * me ∧
            (array64 inPtr ws ⋆ ScrMem tmps' dWs' jWs' ⋆ R) ml ∧
            JacPre jWs' col.toNat)
        (μ := fun (col, ()) => me - col.toNat)
      · fjump
        exact ⟨tmps, dWs, jWs, Nat.zero_le _, htL0, hdL0, hjL0, hm0, hJac0⟩
      · rename_i ih tmps' dWs' jWs' hcolLe htL' hdL' hjL' hm' hJac'
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hcolLt : col.toNat < me := slvsKraw_lt_of_mod32_64 hMe65 (by assumption)
              obtain ⟨hc1, hcDec, hcLe'⟩ := slvsKraw_bv64_step hcolLt hMe65
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine hAdCol _ _ _ X (hStepCol col tmps' dWs' jWs' _ _ hcolLt htL' hdL' hjL' hm'
                hJac' fun rc tmps'' dWs'' jWs'' m'' hNe1 hNe2 htL'' hdL'' hjL'' hm'' hOk => ?_)
              sym =>
                fsteps_nogrp
                · tactic => exact hErr rc tmps'' dWs'' jWs'' m'' hNe1 hNe2 hc htL'' hdL'' hjL'' hm''
                · tactic => exact hcDec
                · tactic =>
                    exact ⟨tmps'', dWs'', jWs'', hcLe', htL'', hdL'', hjL'', hm'',
                      by rw [hc1]; exact hOk hc⟩
          · tactic =>
              have hcolEq : col.toNat = me :=
                slvsKraw_eq_of_le_not_mod32_64 hMe65 hcolLe (by assumption)
              rw [hcolEq] at hJac'
              exact hFinish tmps' dWs' jWs' _ htL' hdL' hjL' hm' hJac'

public theorem slvs1_ad_jacobian_wp (Γ : Env)
    (hAdCol : Γ.Has "slvs1_ad_column" slvs1AdColumnSpec) :
    ∀ xs m Q X, slvs1AdJacobianSpec xs m Q X → Func.wp Γ slvs1_ad_jacobian.body xs m Q X := by
  have hbody : slvs1_ad_jacobian.body = ad_jacobian_pbody 160#64 false := by c0_kernel_rfl
  rw [hbody]
  rintro ⟨inPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨ws, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hroF, hLens, hValOk, hQ⟩
  have hE := validInput_extract hV
  have hWB := slvs1_valid_word_bounds hV
  obtain ⟨hdL, hjL⟩ := hLens.2.2.2.2 hroF
  exact ad_jacobian_core_wp Γ 160#64 false slvs1TmpBalls P.mEqs P.nNodes P.hmEqs.2.1
    inPtr scrPtr ws tmps dWs jWs
    (fun t d j => Slvs1ScrMem scrPtr P t v2fWs valWs resWs d j) R
    (JacColsOk P valWs) slvs1AdColumnSpec m Q X hAdCol
    hE.2.2.2.2.1.symm (by dsimp only at hWB; c0_grind)
    hLens.1 hdL hjL hm
    ⟨fun _ _ hc => False.elim (Nat.not_lt_zero _ hc), fun _ hc => False.elim (Nat.not_lt_zero _ hc)⟩
    (fun col tmps' dWs' jWs' ml Qc hcolLt htL' hdL' hjL' hm' hJac' hK =>
      ⟨ws, P, tmps', valWs, resWs, dWs', jWs', v2fWs, R, hm', hV, hroF,
        ⟨htL', hLens.2.1, hLens.2.2.1, hLens.2.2.2.1, fun _ => ⟨hdL', hjL'⟩⟩,
        hcolLt, hValOk, hJac', hK⟩)
    (fun rc tmps'' dWs'' jWs'' m'' hNe1 hNe2 hNe0 htL'' hdL'' hjL'' hm'' =>
      hQ rc tmps'' dWs'' jWs'' m'' hNe1 hNe2 htL'' hdL'' hjL'' hm'' (fun h0 => absurd h0 hNe0))
    (fun tmps' dWs' jWs' ml htL' hdL' hjL' hm' hJac' =>
      let ⟨hStrict, hSlope⟩ := jacColsOk_to_strict_and_slope hValOk hJac'
      hQ 0#64 tmps' dWs' jWs' ml (by decide) (by decide) htL' hdL' hjL' hm'
        fun _ => ⟨hJac', hStrict, hSlope⟩)

public theorem slvsKraw_ad_jacobian_v2_wp (Γ : Env)
    (hAdCol : Γ.Has "slvs2_ad_column" slvs2AdColumnSpec) :
    ∀ xs m Q X, slvs2AdJacobianSpec xs m Q X →
      Func.wp Γ Src.Slvs2KrawczykCheck.slvs2_ad_jacobian.body xs m Q X := by
  have hbody : Src.Slvs2KrawczykCheck.slvs2_ad_jacobian.body = ad_jacobian_pbody 512#64 true := by
    c0_kernel_rfl
  rw [hbody]
  rintro ⟨inPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨ws, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hroF, hLens, hValOk, hQ⟩
  have hPV := Slvs2Helpers.Kit.validInput_valid hV
  have hE := Slvs2Helpers.Kit.slvs2_validInput_extract hV
  have hWB := Slvs2Helpers.Kit.slvs1_valid_word_bounds hV
  obtain ⟨hdL, hjL⟩ := hLens.2.2.2.2 hroF
  exact ad_jacobian_core_wp Γ 512#64 true slvs2TmpBalls P.mEqs P.nNodes hPV.hmEqs.2.1
    inPtr scrPtr ws tmps dWs jWs
    (fun t d j => Slvs2ScrMem scrPtr P t v2fWs valWs resWs d j) R
    (Slvs2JacColsOk P valWs) slvs2AdColumnSpec m Q X hAdCol
    hE.2.2.2.2.1.symm (by dsimp only at hWB; c0_grind)
    hLens.1 hdL hjL hm
    ⟨fun _ _ hc => False.elim (Nat.not_lt_zero _ hc), fun _ hc => False.elim (Nat.not_lt_zero _ hc)⟩
    (fun col tmps' dWs' jWs' ml Qc hcolLt htL' hdL' hjL' hm' hJac' hK =>
      ⟨ws, P, tmps', valWs, resWs, dWs', jWs', v2fWs, R, hm', hV, hroF,
        ⟨htL', hLens.2.1, hLens.2.2.1, hLens.2.2.2.1, fun _ => ⟨hdL', hjL'⟩⟩,
        hcolLt, hValOk, hJac', hK⟩)
    (fun rc tmps'' dWs'' jWs'' m'' hNe1 hNe2 hNe0 htL'' hdL'' hjL'' hm'' =>
      hQ rc tmps'' dWs'' jWs'' m'' hNe1 hNe2 htL'' hdL'' hjL'' hm'' (fun h0 => absurd h0 hNe0))
    (fun tmps' dWs' jWs' ml htL' hdL' hjL' hm' hJac' =>
      let ⟨hStrict, hSlope⟩ := jacColsOk_v2_to_strict_and_slope hPV hValOk hJac'
      hQ 0#64 tmps' dWs' jWs' ml (by decide) (by decide) htL' hdL' hjL' hm'
        fun _ => ⟨hJac', hStrict, hSlope⟩)

#assert_std3 slvs1_ad_node_wp
#assert_std3 slvs1_ad_column_wp
#assert_std3 slvsKraw_ad_column_v2_wp
#assert_std3 slvs1_ad_jacobian_wp
#assert_std3 slvsKraw_ad_jacobian_v2_wp

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.AdWp
