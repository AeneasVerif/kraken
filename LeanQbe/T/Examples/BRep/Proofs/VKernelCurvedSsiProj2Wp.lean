/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiDecompWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiPoly2Wp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiProjWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Grind
import Init.Omega

/-!
# Exact Analytic SSI Implicit UV Curve Projection Producer WP Proofs (`VKernelCurvedSsiProj2Wp`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`)
Tier-1 full functional WP proofs for the 5 SSI projection producer functions (fns 10a–12):
- `brep_vkssi_build_local_chart_wp` (exact `vkSsiLocalChartHom sa` in `polys[4..7]`)
- `brep_vkssi_build_chart_polys_wp` (exact `vkSsiChartHomReal sa` in `polys[0..3]`)
- `brep_vkssi_eval_local_lin_wp` (exact `vkSsiEvalLocalLinReal sb` in `polys[7..9]`)
- `brep_vkssi_eval_implicit_poly_wp` (exact trimmed `vkSsiEvalImplicitOfHomReal sb` in `out_poly`)
- `brep_vkssi_project_pair_to_chart_wp` ([EXPORT] exact `vkSsiProjectEvalReal sa sb` +
  `vkSsi_implicit_curve_exact` iff + exact `VkSsiProjResultAt` metadata `vkSsiProjResultOfDims`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Polymorphic `Arg`-Accepting Scratch Combinators & Pure `CReal` Algebra Helpers -/

private theorem vkSsi_sext_mul32 (k : Nat) (hk : k < 12) :
    BitVec.signExtend 64 (BitVec.ofNat 32 k) * (32 : BitVec 64) = BitVec.ofNat 64 (32 * k) := by
  apply BitVec.eq_of_toNat_eq
  have hse : (BitVec.signExtend 64 (BitVec.ofNat 32 k)).toNat = k := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false
      (by rw [BitVec.msb_eq_toNat]; simp [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    simp [Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  rw [BitVec.toNat_mul, hse, show (32 : BitVec 64).toNat = 32 from rfl,
    Nat.mod_eq_of_lt (by omega), vkSsi_bv64_ofNat_toNat (by omega), Nat.mul_comm]

private theorem vkSsi_kind_eq_iff {k n : Nat} (hk : k ≤ 4) (hn : n ≤ 4) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 n) ↔ k = n := by
  constructor
  · intro h
    have h' := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h'
    omega
  · intro h; subst h; apply BitVec.eq_of_toNat_eq; simp; omega

private theorem vkSsi_kind_cmp_true {k n : Nat} (hk : k ≤ 4) (hn : n ≤ 4)
    (h : CmpOp.evalBits CmpOp.eq (BitVec.setWidth 64 (BitVec.ofNat 32 k))
         (BitVec.ofNat 64 n) = true) : k = n := by
  simp only [CmpOp.evalBits] at h
  exact (vkSsi_kind_eq_iff hk hn).mp (of_decide_eq_true h)

private theorem vkSsi_kind_cmp_false {k n : Nat} (hk : k ≤ 4) (hn : n ≤ 4)
    (h : CmpOp.evalBits CmpOp.eq (BitVec.setWidth 64 (BitVec.ofNat 32 k))
         (BitVec.ofNat 64 n) = false) : k ≠ n := fun heq => by
  simp only [CmpOp.evalBits] at h
  exact of_decide_eq_false h ((vkSsi_kind_eq_iff hk hn).mpr heq)

private theorem vkSsi_surfValid_bounds {s : VkSsiSurfModel} (h : VkSsiSurfValid s) :
    s.kind ≤ 4 ∧ 1 ≤ s.frameScale ∧ s.frameScale ≤ 65536 ∧
    vkSsiCoordOk s.r1 ∧ vkSsiCoordOk s.r2 := by
  obtain ⟨_, hk, hsc1, hsc2, _, _, _, _, _, _, _, _, _, _, _, _, hr1, hr2, _⟩ := h
  exact ⟨hk, hsc1, hsc2, hr1, hr2⟩

private theorem vkSsi_ofRat_zero : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
private theorem vkSsi_ofRat_one : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
private theorem vkSsi_ofRat_two : CReal.ofRat ((2 : Int) : Rat) = (2 : CReal) := rfl
private theorem vkSsi_ofRat_four : CReal.ofRat ((4 : Int) : Rat) = (4 : CReal) := rfl

private noncomputable def vkSsiP2Pow (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkSsiP2Pow x n

private noncomputable local instance : Pow CReal Nat := ⟨vkSsiP2Pow⟩

private noncomputable local instance : Lean.Grind.CommRing CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc
  add_comm := CReal.add_comm
  add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel
  sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc
  mul_comm := CReal.mul_comm
  mul_one := CReal.mul_one
  one_mul := CReal.one_mul
  left_distrib := CReal.mul_add
  right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul
  mul_zero := CReal.mul_zero
  pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkSsiP2Pow a n)
  ofNat_succ n := by
    change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
    rw [Rat.natCast_add, CReal.ofRat_add]; rfl
  intCast_neg i := by
    change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat)
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  neg_zsmul i a := by
    change CReal.ofRat ((-i : Int) : Rat) * a = -(CReal.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_mul]

private theorem vkSsi_ule_true {a b : BitVec 64}
    (h : CmpOp.evalBits CmpOp.ule a b = true) : a.toNat ≤ b.toNat := by
  simp only [CmpOp.evalBits] at h; exact BitVec.le_def.mp (of_decide_eq_true h)

private theorem vkSsi_ule_false {a b : BitVec 64}
    (h : CmpOp.evalBits CmpOp.ule a b = false) : b.toNat < a.toNat := by
  simp only [CmpOp.evalBits] at h
  have h1 : ¬ (a.toNat ≤ b.toNat) := fun hle => of_decide_eq_false h (BitVec.le_def.mpr hle)
  omega

private theorem vkSsi_uge_true {a b : BitVec 64}
    (h : CmpOp.evalBits CmpOp.uge a b = true) : b.toNat ≤ a.toNat := by
  simp only [CmpOp.evalBits] at h; exact BitVec.le_def.mp (of_decide_eq_true h)

private theorem vkSsi_uge_false {a b : BitVec 64}
    (h : CmpOp.evalBits CmpOp.uge a b = false) : a.toNat < b.toNat := by
  simp only [CmpOp.evalBits] at h
  have h1 : ¬ (b.toNat ≤ a.toNat) := fun hle => of_decide_eq_false h (BitVec.le_def.mpr hle)
  omega

private theorem vkSsi_sq_bounds {z : Int} (hz : vkSsiCoordOk z) :
    0 ≤ z * z ∧ z * z ≤ 65536 * 65536 := by
  unfold vkSsiCoordOk vkSsiMaxCoord at hz
  have ha : z.natAbs ≤ 65536 := by omega
  have hmul : z.natAbs * z.natAbs ≤ 65536 * 65536 := Nat.mul_le_mul ha ha
  have heq : z * z = ((z.natAbs * z.natAbs : Nat) : Int) := by
    rw [Int.natAbs_mul_self]
  omega

private theorem vkSsiScr_wp_add_scale_arg {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr : BitVec 64}
    {scaleArg flipArg : Arg Val i64}
    {nCap pCap kd ks luD lvD luS lvS : Nat} {polyD polyS : VkAlgPoly2}
    {st : VkAlgArenaState} {slots : Nat → Option (Nat × Nat × VkAlgPoly2)}
    {F : Mem 64 → Prop} {m : Mem 64} {kCont : Tup Val [i64] → Expr Val Cont [i64]}
    (hAddScale : Γ.Has "brep_vkssi_poly2_add_scale" brepVkSsiPoly2AddScaleSpec)
    (hkd : kd < 12) (hks : ks < 12) (hne : ks ≠ kd)
    (hskd : slots kd = some (luD, lvD, polyD)) (hsks : slots ks = some (luS, lvS, polyS))
    (hwf : st.Wf)
    (hm : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
      array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      (List.range 12).foldr (fun i acc => vkSsiScrSlotPred numsPtr polysPtr st slots i ⋆ acc) emp ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m)
    (hCap : ∀ st' m', st'.Wf → st.Extends st' →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc =>
         vkSsiScrSlotPred numsPtr polysPtr st' (vkSsiScrSet slots kd none) i ⋆ acc) emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m' →
      Q (5#64, ()) m')
    (hNext : ∀ st' luD' lvD' polyD' m', st'.Wf → st.Extends st' →
      (∀ u v : CReal, vkAlgEvalPoly2Real polyD' u v =
        vkAlgEvalPoly2Real polyD u v +
          CReal.ofRat (((if flipArg.val = 0#64 then scaleArg.val.toInt
                        else -scaleArg.val.toInt) : Int) : Rat) *
            vkAlgEvalPoly2Real polyS u v) →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc =>
         vkSsiScrSlotPred numsPtr polysPtr st' (vkSsiScrSet slots kd (some (luD', lvD', polyD'))) i
           ⋆ acc) emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m' →
      wp Γ Q X (kCont (1#64, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_poly2_add_scale"
        (Arg.var arenaPtr, Arg.var (polysPtr + BitVec.ofNat 64 (32 * kd)),
         Arg.var (polysPtr + BitVec.ofNat 64 (32 * ks)), scaleArg, flipArg, ())
        fun p => Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                             args := (Arg.var p.fst, Arg.imm 1, ()) } fun b =>
          Expr.jnz (Arg.var b.fst) (Expr.ret (Arg.var p.fst, ())) (kCont p)) m := by
  have h0 := vkSsiScr_wp_add_scale (scaleBv := scaleArg.val) (flipBv := flipArg.val)
    hAddScale hkd hks hne hskd hsks hwf hm hCap hNext
  cases scaleArg <;> cases flipArg <;> exact h0

private theorem vkSsiScr_wp_out_add_scale {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr outPtr outCPtr : BitVec 64}
    {scaleArg flipArg : Arg Val i64} {nCap pCap ks outLu outLv luS lvS : Nat}
    {polyOut polyS : VkAlgPoly2}
    {st : VkAlgArenaState} {slots : Nat → Option (Nat × Nat × VkAlgPoly2)}
    {F : Mem 64 → Prop} {m : Mem 64} {kCont : Tup Val [i64] → Expr Val Cont [i64]}
    (hAddScale : Γ.Has "brep_vkssi_poly2_add_scale" brepVkSsiPoly2AddScaleSpec)
    (hks : ks < 12) (hsks : slots ks = some (luS, lvS, polyS)) (hwf : st.Wf)
    (hm : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
      VkSsiPoly2BufAt outPtr outCPtr 13 st outLu outLv polyOut ⋆
      array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      (List.range 12).foldr (fun i acc => vkSsiScrSlotPred numsPtr polysPtr st slots i ⋆ acc) emp ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m)
    (hCap : ∀ st' m', st'.Wf → st.Extends st' →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
       VkSsiPoly2BufSlot outPtr outCPtr 13 ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc => vkSsiScrSlotPred numsPtr polysPtr st' slots i ⋆ acc)
         emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m' →
      Q (5#64, ()) m')
    (hNext : ∀ st' outLu' outLv' polyOut' m', st'.Wf → st.Extends st' →
      (∀ u v : CReal, vkAlgEvalPoly2Real polyOut' u v =
        vkAlgEvalPoly2Real polyOut u v +
          CReal.ofRat (((if flipArg.val = 0#64 then scaleArg.val.toInt
                        else -scaleArg.val.toInt) : Int) : Rat) *
            vkAlgEvalPoly2Real polyS u v) →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
       VkSsiPoly2BufAt outPtr outCPtr 13 st' outLu' outLv' polyOut' ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc => vkSsiScrSlotPred numsPtr polysPtr st' slots i ⋆ acc)
         emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m' →
      wp Γ Q X (kCont (1#64, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_poly2_add_scale"
        (Arg.var arenaPtr, Arg.var outPtr, Arg.var (polysPtr + BitVec.ofNat 64 (32 * ks)),
         scaleArg, flipArg, ())
        fun p => Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                             args := (Arg.var p.fst, Arg.imm 1, ()) } fun b =>
          Expr.jnz (Arg.var b.fst) (Expr.ret (Arg.var p.fst, ())) (kCont p)) m := by
  have hExtScr : ∀ {st' : VkAlgArenaState} {P : Mem 64 → Prop} {m' : Mem 64},
      st'.Wf → st.Extends st' →
      (P ⋆ array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc => vkSsiScrSlotPred numsPtr polysPtr st slots i ⋆ acc) emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m' →
      (P ⋆ array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc => vkSsiScrSlotPred numsPtr polysPtr st' slots i ⋆ acc)
         emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m' := by
    intro st' P m' hwf' hext' hm'
    have hCarve := vkSsiProjScr_carve_slot (k := 0) (by decide) (fperm% hm')
    have hUnc := vkSsiProjScr_uncarve_slot (k := 0) (slots := slots) (slots' := slots)
      (F := P ⋆ F) (by decide) hwf hwf' hext' (fun _ _ _ => rfl) (by
        dsimp only [vkSsiScrSlotPred] at hCarve ⊢
        cases h0 : slots 0 with
        | none => simp only [h0] at hCarve ⊢; exact fperm% hCarve
        | some v =>
          rcases v with ⟨lu, lv, poly⟩; simp only [h0] at hCarve ⊢
          exact fperm% (vkSsiPoly2BufAt_extends hwf hwf' hext' (fperm% hCarve)))
    exact fperm% hUnc
  apply wp_call_of_spec; apply hAddScale
  dsimp only [vals, Arg.val, brepVkSsiPoly2AddScaleSpec]
  refine ⟨limbsPtr, tmpPtr, outCPtr, 13, outLu, outLv, luS, lvS, polyOut, polyS, st, _, fperm% hm,
    fun mR hmR => vkSsiProjScr_ro_at hks hsks hwf (fperm% hmR),
    fun rc st' m' hrc hwf' hext' hOk hCapE => ?_⟩
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hne1
    rcases hrc with rfl | rfl
    · simp [CmpOp.evalBits] at hne1
    · apply vkSsi_wp_ret1
      exact hCap st' m' hwf' hext'
        (fperm% (hExtScr (P := VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
          VkSsiPoly2BufSlot outPtr outCPtr 13) hwf' hext' (fperm% (hCapE rfl))))
  intro heq1
  simp only [CmpOp.evalBits, Arg.val] at heq1
  have hrc1 : rc = 1#64 := Classical.byContradiction (of_decide_eq_false heq1)
  subst hrc1
  obtain ⟨outLu', outLv', polyOut', _, hEval', hm'⟩ := hOk rfl
  exact hNext st' outLu' outLv' polyOut' m' hwf' hext' hEval'
    (fperm% (hExtScr (P := VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
      VkSsiPoly2BufAt outPtr outCPtr 13 st' outLu' outLv' polyOut') hwf' hext' (fperm% hm')))

private theorem vkSsiScr_wp_out_trim_ret {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {outPtr outCPtr : BitVec 64} {outLu outLv : Nat} {polyOut : VkAlgPoly2}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64} (hwf : st.Wf)
    (hTrim : Γ.Has "brep_vkssi_poly2_trim" brepVkSsiPoly2TrimSpec)
    (hm : (VkSsiPoly2BufAt outPtr outCPtr 13 st outLu outLv polyOut ⋆ F) m)
    (hDone : ∀ oLu oLv polyOut' m', VkSsiPoly2Trimmed oLu oLv polyOut' →
      (∀ u v : CReal, vkAlgEvalPoly2Real polyOut' u v = vkAlgEvalPoly2Real polyOut u v) →
      (VkSsiPoly2BufAt outPtr outCPtr 13 st oLu oLv polyOut' ⋆ F) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64]) (bs := [i64]) "brep_vkssi_poly2_trim" (Arg.var outPtr, ())
        fun p => Expr.ret (Arg.var p.fst, ())) m := by
  apply wp_call_of_spec; apply hTrim
  dsimp only [vals, Arg.val, brepVkSsiPoly2TrimSpec]
  exact ⟨outCPtr, 13, outLu, outLv, polyOut, st, F, hwf, hm,
    fun oLu oLv polyOut' m' hTr _ hEv hm' => hDone oLu oLv polyOut' m' hTr hEv hm'⟩

private theorem vkSsi_wp_load_poly_idx {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {scrPtr polysPtr : BitVec 64} {idx : Nat}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hidx : idx < 12)
    (hld : loadVal m i64 (scrPtr + (16 : BitVec 64)) = some polysPtr)
    (hk : wp Γ Q X (k (polysPtr + BitVec.ofNat 64 (32 * idx), ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var scrPtr, Arg.imm 16, ()) } fun p1 =>
       Expr.load i64 (Arg.var p1.fst) fun p2 =>
       Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                   args := (Arg.imm (BitVec.ofNat 32 idx), ()) } fun p3 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var p3.fst, Arg.imm 32, ()) } fun p4 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2, Arg.var p4.fst, ()) } k) m := by
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 hld
  apply vkSsi_wp_sext32; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
  dsimp only [Arg.val]; rw [vkSsi_sext_mul32 idx (by omega)]; exact hk

private theorem vkSsiSurfRoAt_lift_eq {p : BitVec 64} {s : VkSsiSurfModel}
    {mR m : Mem 64} {F : Mem 64 → Prop}
    (hm : (Eq mR ⋆ F) m) (hRo : VkSsiSurfRoAt p s mR) :
    VkSsiSurfRoAt p s m := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17,
    l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16⟩ := hRo
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17,
    loadVal_frame hm l0, loadVal_frame hm l1, loadVal_frame hm l2, loadVal_frame hm l3,
    loadVal_frame hm l4, loadVal_frame hm l5, loadVal_frame hm l6, loadVal_frame hm l7,
    loadVal_frame hm l8, loadVal_frame hm l9, loadVal_frame hm l10, loadVal_frame hm l11,
    loadVal_frame hm l12, loadVal_frame hm l13, loadVal_frame hm l14,
    loadVal_frame hm l15, loadVal_frame hm l16⟩

private theorem vkSsiScr_wp_trim_ret {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {scrPtr numsPtr polysPtr : BitVec 64} {nCap pCap k lu lv : Nat} {poly : VkAlgPoly2}
    {st : VkAlgArenaState} {slots : Nat → Option (Nat × Nat × VkAlgPoly2)}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hTrim : Γ.Has "brep_vkssi_poly2_trim" brepVkSsiPoly2TrimSpec)
    (hk : k < 12) (hsk : slots k = some (lu, lv, poly)) (hwf : st.Wf)
    (hm : (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      (List.range 12).foldr (fun i acc => vkSsiScrSlotPred numsPtr polysPtr st slots i ⋆ acc) emp ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m)
    (hDone : ∀ lu' lv' poly' m', VkSsiPoly2Trimmed lu' lv' poly' →
      (∀ u v : CReal, vkAlgEvalPoly2Real poly' u v = vkAlgEvalPoly2Real poly u v) →
      (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc =>
         vkSsiScrSlotPred numsPtr polysPtr st (vkSsiScrSet slots k (some (lu', lv', poly'))) i
           ⋆ acc) emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m' →
      Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64]) (bs := [i64]) "brep_vkssi_poly2_trim"
        (Arg.var (polysPtr + BitVec.ofNat 64 (32 * k)), ())
        fun p => Expr.ret (Arg.var p.fst, ())) m := by
  have hCarve := vkSsiProjScr_carve_slot hk hm
  have hEqP : vkSsiScrSlotPred numsPtr polysPtr st slots k =
      VkSsiPoly2BufAt (polysPtr + BitVec.ofNat 64 (32 * k))
        (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) 13 st lu lv poly := by
    dsimp only [vkSsiScrSlotPred]; rw [hsk]
  rw [hEqP] at hCarve
  apply wp_call_of_spec; apply hTrim
  dsimp only [vals, Arg.val, brepVkSsiPoly2TrimSpec]
  refine ⟨numsPtr + BitVec.ofNat 64 (32 * (169 * k)), 13, lu, lv, poly, st, _, hwf,
    fperm% hCarve, fun lu' lv' poly' m' hTr _ hEv hm' => ?_⟩
  have hUnc := vkSsiProjScr_uncarve_slot (k := k) (slots := slots)
    (slots' := vkSsiScrSet slots k (some (lu', lv', poly')))
    hk hwf hwf (vkSsiArenaExtends_refl st) (fun i _ hne => by simp [vkSsiScrSet, hne])
    (by simp only [vkSsiScrSlotPred, vkSsiScrSet, ↓reduceIte]; exact fperm% hm')
  apply vkSsi_wp_ret1; exact hDone lu' lv' poly' m' hTr hEv hUnc

private theorem vkSsiScr_open_raw {scrPtr numsPtr polysPtr : BitVec 64} {nCap pCap k : Nat}
    {st : VkAlgArenaState} {slots : Nat → Option (Nat × Nat × VkAlgPoly2)}
    {F : Mem 64 → Prop} {m : Mem 64} (hk : k < 12) (hsk : slots k = some (0, 0, []))
    (hm : (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      (List.range 12).foldr (fun i acc => vkSsiScrSlotPred numsPtr polysPtr st slots i ⋆ acc) emp ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m) :
    (VkSsiPoly2RawAt (polysPtr + BitVec.ofNat 64 (32 * k))
      (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) st (fun _ => 0) ⋆
     ((List.range 12).erase k).foldr
       (fun i acc => vkSsiScrSlotPred numsPtr polysPtr st slots i ⋆ acc) emp ⋆
     array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
     VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
     VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m := by
  have hC := vkSsiProjScr_carve_slot hk hm
  have hEqP : vkSsiScrSlotPred numsPtr polysPtr st slots k =
      VkSsiPoly2BufAt (polysPtr + BitVec.ofNat 64 (32 * k))
        (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) 13 st 0 0 [] := by
    dsimp only [vkSsiScrSlotPred]; rw [hsk]
  rw [hEqP] at hC
  exact fperm% (vkSsiPoly2BufAt_zero_to_raw (fperm% hC))

private theorem vkSsiScr_close_raw {scrPtr numsPtr polysPtr : BitVec 64} {nCap pCap k lu lv : Nat}
    {poly : VkAlgPoly2} {s1 s2 : VkAlgArenaState}
    {slots : Nat → Option (Nat × Nat × VkAlgPoly2)} {F : Mem 64 → Prop} {m : Mem 64}
    (hk : k < 12) (h1 : s1.Wf) (h2 : s2.Wf) (hext : s1.Extends s2)
    (hm : (VkSsiPoly2BufAt (polysPtr + BitVec.ofNat 64 (32 * k))
      (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) 13 s2 lu lv poly ⋆
     ((List.range 12).erase k).foldr
       (fun i acc => vkSsiScrSlotPred numsPtr polysPtr s1 slots i ⋆ acc) emp ⋆
     array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
     VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
     VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m) :
    (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
     (List.range 12).foldr
       (fun i acc => vkSsiScrSlotPred numsPtr polysPtr s2
         (vkSsiScrSet slots k (some (lu, lv, poly))) i ⋆ acc) emp ⋆
     VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
     VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m :=
  vkSsiProjScr_uncarve_slot (k := k) (slots := slots)
    (slots' := vkSsiScrSet slots k (some (lu, lv, poly)))
    hk h1 h2 hext (fun i _ hne => by simp [vkSsiScrSet, hne])
    (by simp only [vkSsiScrSlotPred, vkSsiScrSet, ↓reduceIte]; exact hm)

private theorem vkSsiProjScr_extends_open {scrPtr numsPtr polysPtr : BitVec 64} {nCap pCap : Nat}
    {s1 s2 : VkAlgArenaState} {slots : Nat → Option (Nat × Nat × VkAlgPoly2)}
    {F : Mem 64 → Prop} {m : Mem 64}
    (h1 : s1.Wf) (h2 : s2.Wf) (hext : s1.Extends s2)
    (hm : (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      (List.range 12).foldr (fun i acc => vkSsiScrSlotPred numsPtr polysPtr s1 slots i ⋆ acc) emp ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m) :
    (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
     (List.range 12).foldr (fun i acc => vkSsiScrSlotPred numsPtr polysPtr s2 slots i ⋆ acc) emp ⋆
     VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
     VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m := by
  have hCarve := vkSsiProjScr_carve_slot (k := 0) (by decide) hm
  have hUnc := vkSsiProjScr_uncarve_slot (k := 0) (slots := slots) (slots' := slots)
    (by decide) h1 h2 hext (fun _ _ _ => rfl) (by
      cases h0 : slots 0 with
      | none =>
        have hEq1 : vkSsiScrSlotPred numsPtr polysPtr s1 slots 0 =
            VkSsiPoly2BufSlot (polysPtr + BitVec.ofNat 64 (32 * 0))
              (numsPtr + BitVec.ofNat 64 (32 * (169 * 0))) 13 := by
          dsimp only [vkSsiScrSlotPred]; rw [h0]
        have hEq2 : vkSsiScrSlotPred numsPtr polysPtr s2 slots 0 =
            VkSsiPoly2BufSlot (polysPtr + BitVec.ofNat 64 (32 * 0))
              (numsPtr + BitVec.ofNat 64 (32 * (169 * 0))) 13 := by
          dsimp only [vkSsiScrSlotPred]; rw [h0]
        rw [hEq1] at hCarve; rw [hEq2]; exact hCarve
      | some v =>
        rcases v with ⟨lu, lv, poly⟩
        have hEq1 : vkSsiScrSlotPred numsPtr polysPtr s1 slots 0 =
            VkSsiPoly2BufAt (polysPtr + BitVec.ofNat 64 (32 * 0))
              (numsPtr + BitVec.ofNat 64 (32 * (169 * 0))) 13 s1 lu lv poly := by
          dsimp only [vkSsiScrSlotPred]; rw [h0]
        have hEq2 : vkSsiScrSlotPred numsPtr polysPtr s2 slots 0 =
            VkSsiPoly2BufAt (polysPtr + BitVec.ofNat 64 (32 * 0))
              (numsPtr + BitVec.ofNat 64 (32 * (169 * 0))) 13 s2 lu lv poly := by
          dsimp only [vkSsiScrSlotPred]; rw [h0]
        rw [hEq1] at hCarve; rw [hEq2]
        exact fperm% (vkSsiPoly2BufAt_extends h1 h2 hext (fperm% hCarve)))
  exact hUnc

/-! ### Exact `vkSsiLocalChartHom` Evaluation Lemmas for All 5 Analytic Surface Kinds -/

private theorem vkSsi_ofRat_zero_r : CReal.ofRat (0 : Rat) = (0 : CReal) := rfl
private theorem vkSsi_ofRat_one_r : CReal.ofRat (1 : Rat) = (1 : CReal) := rfl
private theorem vkSsi_ofRat_two_r : CReal.ofRat (2 : Rat) = (2 : CReal) := rfl

private theorem vkSsi_localChart_plane_eval {sa : VkSsiSurfModel} (hk : sa.kind = vkSsiSurfPlane)
    (u v : CReal) :
    (vkAlgEvalPoly2Real (vkSsiValsToPoly2 2 1 (fun k => if k = 1 then 1 else 0)) u v,
     vkAlgEvalPoly2Real (vkSsiValsToPoly2 1 2 (fun k => if k = 13 then 1 else 0)) u v,
     vkAlgEvalPoly2Real [] u v,
     vkAlgEvalPoly2Real (vkSsiValsToPoly2 1 1 (fun k => if k = 0 then 1 else 0)) u v) =
    vkSsiLocalChartHom sa u v := by
  simp [vkSsiValsToPoly2, List.range, List.range.loop, vkAlgEvalPoly2Real, vkAlgEvalPoly1Real,
    vkSsiLocalChartHom, hk, vkSsi_ofRat_zero_r, vkSsi_ofRat_one_r]
  refine ⟨by grind, by grind, by grind⟩

private theorem vkSsi_localChart_cyl_eval {sa : VkSsiSurfModel} (hk : sa.kind = vkSsiSurfCylinder)
    (u v : CReal) :
    let r1 := sa.r1
    (vkAlgEvalPoly2Real
       (vkSsiValsToPoly2 3 1 (fun k => if k = 2 then -r1 else if k = 0 then r1 else 0)) u v,
     vkAlgEvalPoly2Real (vkSsiValsToPoly2 2 1 (fun k => if k = 1 then 2 * r1 else 0)) u v,
     vkAlgEvalPoly2Real
       (vkSsiValsToPoly2 3 2 (fun k => if k = 15 then 1 else if k = 13 then 1 else 0)) u v,
     vkAlgEvalPoly2Real
       (vkSsiValsToPoly2 3 1 (fun k => if k = 2 then 1 else if k = 0 then 1 else 0)) u v) =
    vkSsiLocalChartHom sa u v := by
  simp [vkSsiValsToPoly2, List.range, List.range.loop, vkAlgEvalPoly2Real, vkAlgEvalPoly1Real,
    vkSsiLocalChartHom, vkSsiIntReal, hk, vkSsiSurfCylinder, vkSsiSurfPlane,
    vkSsi_ofRat_zero_r, vkSsi_ofRat_one_r, vkSsi_ofRat_two_r, CReal.ofRat_neg, CReal.ofRat_mul]
  refine ⟨by grind, by grind, by grind, by grind⟩

private theorem vkSsi_localChart_cone_eval {sa : VkSsiSurfModel} (hk : sa.kind = vkSsiSurfCone)
    (u v : CReal) :
    let r1 := sa.r1; let r2 := sa.r2
    (vkAlgEvalPoly2Real
       (vkSsiValsToPoly2 3 2 (fun k => if k = 15 then -r1 else if k = 13 then r1 else 0)) u v,
     vkAlgEvalPoly2Real (vkSsiValsToPoly2 2 2 (fun k => if k = 14 then 2 * r1 else 0)) u v,
     vkAlgEvalPoly2Real
       (vkSsiValsToPoly2 3 2 (fun k => if k = 15 then r2 else if k = 13 then r2 else 0)) u v,
     vkAlgEvalPoly2Real
       (vkSsiValsToPoly2 3 1 (fun k => if k = 2 then 1 else if k = 0 then 1 else 0)) u v) =
    vkSsiLocalChartHom sa u v := by
  simp [vkSsiValsToPoly2, List.range, List.range.loop, vkAlgEvalPoly2Real, vkAlgEvalPoly1Real,
    vkSsiLocalChartHom, vkSsiIntReal, hk, vkSsiSurfCone, vkSsiSurfCylinder, vkSsiSurfPlane,
    vkSsi_ofRat_zero_r, vkSsi_ofRat_one_r, vkSsi_ofRat_two_r, CReal.ofRat_neg, CReal.ofRat_mul]
  refine ⟨by grind, by grind, by grind, by grind⟩

private theorem vkSsi_localChart_sphere_eval {sa : VkSsiSurfModel} (hk : sa.kind = vkSsiSurfSphere)
    (u v : CReal) :
    let r1 := sa.r1
    (vkAlgEvalPoly2Real (vkSsiValsToPoly2 2 1 (fun k => if k = 1 then 2 * r1 else 0)) u v,
     vkAlgEvalPoly2Real (vkSsiValsToPoly2 1 2 (fun k => if k = 13 then 2 * r1 else 0)) u v,
     vkAlgEvalPoly2Real (vkSsiValsToPoly2 3 3 (fun k =>
       if k = 26 then -r1 else if k = 2 then -r1 else if k = 0 then r1 else 0)) u v,
     vkAlgEvalPoly2Real (vkSsiValsToPoly2 3 3 (fun k =>
       if k = 26 then 1 else if k = 2 then 1 else if k = 0 then 1 else 0)) u v) =
    vkSsiLocalChartHom sa u v := by
  simp [vkSsiValsToPoly2, List.range, List.range.loop, vkAlgEvalPoly2Real, vkAlgEvalPoly1Real,
    vkSsiLocalChartHom, vkSsiIntReal, hk, vkSsiSurfSphere, vkSsiSurfCone, vkSsiSurfCylinder,
    vkSsiSurfPlane, vkSsi_ofRat_zero_r, vkSsi_ofRat_one_r, vkSsi_ofRat_two_r,
    CReal.ofRat_neg, CReal.ofRat_mul]
  refine ⟨by grind, by grind, by grind, by grind⟩

private theorem vkSsi_localChart_torus_eval {sa : VkSsiSurfModel} (hk : sa.kind = vkSsiSurfTorus)
    (u v : CReal) :
    let r1 := sa.r1; let r2 := sa.r2; let rp := r1 + r2; let rm := r1 - r2
    (vkAlgEvalPoly2Real (vkSsiValsToPoly2 3 3 (fun k =>
       if k = 28 then -rm else if k = 26 then rm else if k = 2 then -rp
       else if k = 0 then rp else 0)) u v,
     vkAlgEvalPoly2Real (vkSsiValsToPoly2 2 3 (fun k =>
       if k = 27 then 2 * rm else if k = 1 then 2 * rp else 0)) u v,
     vkAlgEvalPoly2Real (vkSsiValsToPoly2 3 2 (fun k =>
       if k = 15 then 2 * r2 else if k = 13 then 2 * r2 else 0)) u v,
     vkAlgEvalPoly2Real (vkSsiValsToPoly2 3 3 (fun k =>
       if k = 28 then 1 else if k = 26 then 1 else if k = 2 then 1
       else if k = 0 then 1 else 0)) u v) =
    vkSsiLocalChartHom sa u v := by
  simp [vkSsiValsToPoly2, List.range, List.range.loop, vkAlgEvalPoly2Real, vkAlgEvalPoly1Real,
    vkSsiLocalChartHom, vkSsiIntReal, hk, vkSsiSurfTorus, vkSsiSurfSphere, vkSsiSurfCone,
    vkSsiSurfCylinder, vkSsiSurfPlane, vkSsi_ofRat_zero_r, vkSsi_ofRat_one_r, vkSsi_ofRat_two_r,
    CReal.ofRat_neg, CReal.ofRat_mul, CReal.ofRat_add, CReal.ofRat_sub]
  refine ⟨by grind, by grind, by grind, by grind⟩

/-! ## 2. `brep_vkssi_build_local_chart` WP Proof (fn 10a) -/

/-- 10a. [Tier 1] `brep_vkssi_build_local_chart` exact rational local chart builder WP. -/
public theorem brep_vkssi_build_local_chart_wp (Γ : Env)
    (hZero : Γ.Has "brep_vkssi_poly2_zero" brepVkSsiPoly2ZeroSpec)
    (hFromI64 : Γ.Has "brep_vkssi_bi_from_i64" brepVkSsiBiFromI64Spec) :
    ∀ xs m Q X, brepVkSsiBuildLocalChartSpec xs m Q X →
      Func.wp Γ brep_vkssi_build_local_chart.body xs m Q X := by
  dsimp [brep_vkssi_build_local_chart]
  rintro ⟨arenaPtr, saPtr, scrPtr, ⟨⟩⟩ m Q X ⟨limbsPtr, tmpPtr, st, sa, R, hVal, hm0, hRoR, hQ⟩
  obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
  have hmEq : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
      VkSsiProjScrSlotsAt scrPtr st (fun _ => none) ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR) m)
  obtain ⟨hwf0, _⟩ := vkSsiArenaLimbsAt_open
    (fperm% [VkSsiArenaAt] hmEq : (VkSsiArenaLimbsAt _ _ _ _ ⋆ _) m)
  obtain ⟨numsPtr, polysPtr, nCap, pCap, hnLo, hnHi, hpLo, hpHi, hldPolys, hScr0⟩ :=
    vkSsiProjScrSlotsAt_load_polys (fperm% hmEq : (VkSsiProjScrSlotsAt scrPtr st _ ⋆ _) m)
  have hRoSa := hRoR mR hRm
  obtain ⟨hkLe4, _, _, hr1Ok, hr2Ok⟩ := vkSsi_surfValid_bounds hVal
  have hr1B : vkSsiInI64 sa.r1 := ⟨by unfold vkSsiCoordOk vkSsiMaxCoord at hr1Ok; omega,
    by unfold vkSsiCoordOk vkSsiMaxCoord at hr1Ok; omega⟩
  have hr2B : vkSsiInI64 sa.r2 := ⟨by unfold vkSsiCoordOk vkSsiMaxCoord at hr2Ok; omega,
    by unfold vkSsiCoordOk vkSsiMaxCoord at hr2Ok; omega⟩
  have hCapRaw : ∀ (k : Nat) (stS stX : VkAlgArenaState) (mX : Mem 64)
      (slotsS : Nat → Option (Nat × Nat × VkAlgPoly2)) (valsX : Nat → Int),
      k < 12 → stS.Wf → stX.Wf → st.Extends stX → stS.Extends stX →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stX ⋆
       VkSsiPoly2RawAt (polysPtr + BitVec.ofNat 64 (32 * k))
         (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) stX valsX ⋆
       ((List.range 12).erase k).foldr
         (fun i acc => vkSsiScrSlotPred numsPtr polysPtr stS slotsS i ⋆ acc) emp ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ Eq mR) mX →
      Q (5#64, ()) mX := by
    intro k stS stX mX slotsS valsX hk hwfS hwfX hext0X hextSX hmX
    have hSl := vkSsiPoly2RawAt_to_slot (fperm% hmX)
    have hUnc := vkSsiProjScr_uncarve_slot (k := k) (slots := slotsS)
      (slots' := vkSsiScrSet slotsS k none)
      hk hwfS hwfX hextSX (fun i _ hne => by simp [vkSsiScrSet, hne])
      (by simp only [vkSsiScrSlotPred, vkSsiScrSet, ↓reduceIte]; exact fperm% hSl)
    have hCl := vkSsiProjScr_close_open hnLo hnHi hpLo hpHi hUnc
    exact hQ 5#64 stX mX (Or.inr rfl) hwfX hext0X (fun hc => by cases hc)
      (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% (vkSsiProjScrSlotsAt_to_at hCl)))
  have hOk47 : ∀ (stX : VkAlgArenaState) (mX : Mem 64)
      (lu4 lv4 lu5 lv5 lu6 lv6 lu7 lv7 : Nat) (p4 p5 p6 p7 : VkAlgPoly2)
      (slotsX : Nat → Option (Nat × Nat × VkAlgPoly2)),
      stX.Wf → st.Extends stX →
      slotsX 4 = some (lu4, lv4, p4) → slotsX 5 = some (lu5, lv5, p5) →
      slotsX 6 = some (lu6, lv6, p6) → slotsX 7 = some (lu7, lv7, p7) →
      (∀ u v : CReal, (vkAlgEvalPoly2Real p4 u v, vkAlgEvalPoly2Real p5 u v,
        vkAlgEvalPoly2Real p6 u v, vkAlgEvalPoly2Real p7 u v) = vkSsiLocalChartHom sa u v) →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stX ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc => vkSsiScrSlotPred numsPtr polysPtr stX slotsX i ⋆ acc)
         emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ Eq mR) mX →
      Q (1#64, ()) mX := by
    intro stX mX lu4 lv4 lu5 lv5 lu6 lv6 lu7 lv7 p4 p5 p6 p7 slotsX hwfX hextX
      hs4 hs5 hs6 hs7 hEval hmX
    have hCl := vkSsiProjScr_close_open hnLo hnHi hpLo hpHi (fperm% hmX)
    have hW := vkSsiProjScrSlotsAt_weaken (s2 := fun k =>
        if k = 4 then some (lu4, lv4, p4) else if k = 5 then some (lu5, lv5, p5)
        else if k = 6 then some (lu6, lv6, p6) else if k = 7 then some (lu7, lv7, p7) else none)
      (fun k _ v hv => by
        by_cases h4 : k = 4; · subst h4; simp at hv; rw [hs4, hv]
        by_cases h5 : k = 5; · subst h5; simp at hv; rw [hs5, hv]
        by_cases h6 : k = 6; · subst h6; simp at hv; rw [hs6, hv]
        by_cases h7 : k = 7; · subst h7; simp at hv; rw [hs7, hv]
        simp [h4, h5, h6, h7] at hv) hCl
    exact hQ 1#64 stX mX (Or.inl rfl) hwfX hextX
      (fun _ => ⟨lu4, lv4, lu5, lv5, lu6, lv6, lu7, lv7, p4, p5, p6, p7, hEval,
        vkSsi_sep_eq_to_pred hRm (fperm% hW)⟩) (fun hc => by cases hc)
  let hTr := @vkSsiArenaExtends_trans
  let hRefl := @vkSsiArenaExtends_refl
  have h1ToInt : ((1 : BitVec 64)).toInt = 1 := by decide
  unfold Func.wp brep_vkssi_build_local_chart_body
  apply vkSsi_wp_load_poly_idx (idx := 4) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 5) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 6) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 7) (by decide) hldPolys
  apply vkSsiScr_wp_zero (k := 4) hZero (by decide) hwf0 (fperm% hScr0); intro m1 hm1
  apply vkSsiScr_wp_zero (k := 5) hZero (by decide) hwf0 hm1; intro m2 hm2
  apply vkSsiScr_wp_zero (k := 6) hZero (by decide) hwf0 hm2; intro m3 hm3
  apply vkSsiScr_wp_zero (k := 7) hZero (by decide) hwf0 hm3; intro m4 hm4
  have hEq4 : (Eq mR ⋆ _) m4 := fperm% hm4
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hlK0, _, _, _, _, _, _, _, _, _, _, _, _, _, hlR10, hlR20⟩ := hRoSa
  apply vkSsi_wp_add64; apply vkSsi_wp_load32 (loadVal_frame hEq4 hlK0); apply vkSsi_wp_zext32
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq4 hlR10)
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq4 hlR20)
  -- PLANE (kind == 0)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hK0
    have hkEq : sa.kind = vkSsiSurfPlane := vkSsi_kind_cmp_true hkLe4 (by decide) hK0
    have hR4 := vkSsiScr_open_raw (k := 4) (by decide) rfl (fperm% hm4)
    apply vkSsiRaw_wp_set_arg (idx := 1) hFromI64 (by decide) hwf0 (fperm% hR4)
      (hCapRaw 4 st st m4 _ _ (by decide) hwf0 hwf0 (hRefl _) (hRefl _) (fperm% hR4))
    intro s1 m5 hw1 he1 h5
    apply vkSsiRaw_wp_set_dims (lu := 2) (lv := 1) (by decide) (by decide)
      (fun j _ i _ hor => by simp only [show j * 13 + i ≠ 1 by omega, ↓reduceIte]) (fperm% h5)
    intro m6 h6
    have h6c := vkSsiScr_close_raw (k := 4) (by decide) hwf0 hw1 he1 (fperm% h6)
    have hR5 := vkSsiScr_open_raw (k := 5) (by decide) rfl h6c
    apply vkSsiRaw_wp_set_arg (idx := 13) hFromI64 (by decide) hw1 (fperm% hR5)
      (hCapRaw 5 s1 s1 m6 _ _ (by decide) hw1 hw1 he1 (hRefl _) (fperm% hR5))
    intro s2 m7 hw2 he2 h7; have he02 := hTr he1 he2
    apply vkSsiRaw_wp_set_dims (lu := 1) (lv := 2) (by decide) (by decide)
      (fun j _ i _ hor => by simp only [show j * 13 + i ≠ 13 by omega, ↓reduceIte]) (fperm% h7)
    intro m8 h8
    have h8c := vkSsiScr_close_raw (k := 5) (by decide) hw1 hw2 he2 (fperm% h8)
    have hR7 := vkSsiScr_open_raw (k := 7) (by decide) rfl h8c
    apply vkSsiRaw_wp_set_arg (idx := 0) hFromI64 (by decide) hw2 (fperm% hR7)
      (hCapRaw 7 s2 s2 m8 _ _ (by decide) hw2 hw2 he02 (hRefl _) (fperm% hR7))
    intro s3 m9 hw3 he3 h9; have he03 := hTr he02 he3
    apply vkSsiRaw_wp_set_dims (lu := 1) (lv := 1) (by decide) (by decide)
      (fun j _ i _ hor => by simp only [show j * 13 + i ≠ 0 by omega, ↓reduceIte]) (fperm% h9)
    intro m10 h10
    have h10c := vkSsiScr_close_raw (k := 7) (by decide) hw2 hw3 he3 (fperm% h10)
    apply vkSsi_wp_ret1
    exact hOk47 s3 m10 _ _ _ _ _ _ _ _ _ _ _ _ _ hw3 he03 rfl rfl rfl rfl
      (fun u v => by
        dsimp only [Arg.val]; simp only [h1ToInt]
        exact vkSsi_localChart_plane_eval hkEq u v) (fperm% h10c)
  intro hNot0
  have hNe0 : sa.kind ≠ 0 := vkSsi_kind_cmp_false hkLe4 (by decide) hNot0
  -- CYLINDER (kind == 1)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hK1
    have hkEq : sa.kind = vkSsiSurfCylinder := vkSsi_kind_cmp_true hkLe4 (by decide) hK1
    have hR4 := vkSsiScr_open_raw (k := 4) (by decide) rfl (fperm% hm4)
    apply vkSsiRaw_wp_set_arg (idx := 0) hFromI64 (by decide) hwf0 (fperm% hR4)
      (hCapRaw 4 st st m4 _ _ (by decide) hwf0 hwf0 (hRefl _) (hRefl _) (fperm% hR4))
    intro s1 m5 hw1 he1 h5
    apply vkSsi_wp_neg64
    apply vkSsiRaw_wp_set_arg (idx := 2) hFromI64 (by decide) hw1 h5
      (hCapRaw 4 st s1 m5 _ _ (by decide) hwf0 hw1 he1 he1 (fperm% h5))
    intro s2 m6 hw2 he2 h6; have he02 := hTr he1 he2
    apply vkSsiRaw_wp_set_dims (lu := 3) (lv := 1) (by decide) (by decide)
      (fun j _ i _ hor => by simp only [show j * 13 + i ≠ 2 by omega,
        show j * 13 + i ≠ 0 by omega, ↓reduceIte]) (fperm% h6)
    intro m7 h7
    have h7c := vkSsiScr_close_raw (k := 4) (by decide) hwf0 hw2 he02 (fperm% h7)
    have hR5 := vkSsiScr_open_raw (k := 5) (by decide) rfl h7c
    apply vkSsi_wp_mul64
    apply vkSsiRaw_wp_set_arg (idx := 1) hFromI64 (by decide) hw2 (fperm% hR5)
      (hCapRaw 5 s2 s2 m7 _ _ (by decide) hw2 hw2 he02 (hRefl _) (fperm% hR5))
    intro s3 m8 hw3 he3 h8; have he03 := hTr he02 he3
    apply vkSsiRaw_wp_set_dims (lu := 2) (lv := 1) (by decide) (by decide)
      (fun j _ i _ hor => by simp only [show j * 13 + i ≠ 1 by omega, ↓reduceIte]) (fperm% h8)
    intro m9 h9
    have h9c := vkSsiScr_close_raw (k := 5) (by decide) hw2 hw3 he3 (fperm% h9)
    have hR6 := vkSsiScr_open_raw (k := 6) (by decide) rfl h9c
    apply vkSsiRaw_wp_set_arg (idx := 13) hFromI64 (by decide) hw3 (fperm% hR6)
      (hCapRaw 6 s3 s3 m9 _ _ (by decide) hw3 hw3 he03 (hRefl _) (fperm% hR6))
    intro s4 m10 hw4 he4 h10; have he04 := hTr he03 he4
    apply vkSsiRaw_wp_set_arg (idx := 15) hFromI64 (by decide) hw4 h10
      (hCapRaw 6 s3 s4 m10 _ _ (by decide) hw3 hw4 he04 he4 (fperm% h10))
    intro s5 m11 hw5 he5 h11; have he05 := hTr he04 he5
    apply vkSsiRaw_wp_set_dims (lu := 3) (lv := 2) (by decide) (by decide)
      (fun j _ i _ hor => by simp only [show j * 13 + i ≠ 15 by omega,
        show j * 13 + i ≠ 13 by omega, ↓reduceIte]) (fperm% h11)
    intro m12 h12
    have h12c := vkSsiScr_close_raw (k := 6) (by decide) hw3 hw5 (hTr he4 he5) (fperm% h12)
    have hR7 := vkSsiScr_open_raw (k := 7) (by decide) rfl h12c
    apply vkSsiRaw_wp_set_arg (idx := 0) hFromI64 (by decide) hw5 (fperm% hR7)
      (hCapRaw 7 s5 s5 m12 _ _ (by decide) hw5 hw5 he05 (hRefl _) (fperm% hR7))
    intro s6 m13 hw6 he6 h13; have he06 := hTr he05 he6
    apply vkSsiRaw_wp_set_arg (idx := 2) hFromI64 (by decide) hw6 h13
      (hCapRaw 7 s5 s6 m13 _ _ (by decide) hw5 hw6 he06 he6 (fperm% h13))
    intro s7 m14 hw7 he7 h14; have he07 := hTr he06 he7
    apply vkSsiRaw_wp_set_dims (lu := 3) (lv := 1) (by decide) (by decide)
      (fun j _ i _ hor => by simp only [show j * 13 + i ≠ 2 by omega,
        show j * 13 + i ≠ 0 by omega, ↓reduceIte]) (fperm% h14)
    intro m15 h15
    have h15c := vkSsiScr_close_raw (k := 7) (by decide) hw5 hw7 (hTr he6 he7) (fperm% h15)
    apply vkSsi_wp_ret1
    exact hOk47 s7 m15 _ _ _ _ _ _ _ _ _ _ _ _ _ hw7 he07 rfl rfl rfl rfl
      (fun u v => by
        dsimp only [Arg.val]; unfold vkSsiCoordOk vkSsiMaxCoord at hr1Ok
        have h1' := vkSsi_ofInt_toInt hr1B
        have h2' := vkSsi_ofInt_neg_toInt (z := sa.r1) (by unfold vkSsiInI64; omega)
        have h3' : ((2 : BitVec 64) * BitVec.ofInt 64 sa.r1).toInt = 2 * sa.r1 :=
          vkSsi_ofInt_mul_toInt (a := 2) (b := sa.r1) (by unfold vkSsiInI64; omega)
        simp only [h1', h2', h3', h1ToInt]
        exact vkSsi_localChart_cyl_eval hkEq u v) (fperm% h15c)
  intro hNot1
  have hNe1 : sa.kind ≠ 1 := vkSsi_kind_cmp_false hkLe4 (by decide) hNot1
  -- CONE (kind == 2)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hK2
    have hkEq : sa.kind = vkSsiSurfCone := vkSsi_kind_cmp_true hkLe4 (by decide) hK2
    have hR4 := vkSsiScr_open_raw (k := 4) (by decide) rfl (fperm% hm4)
    apply vkSsiRaw_wp_set_arg (idx := 13) hFromI64 (by decide) hwf0 (fperm% hR4)
      (hCapRaw 4 st st m4 _ _ (by decide) hwf0 hwf0 (hRefl _) (hRefl _) (fperm% hR4))
    intro s1 m5 hw1 he1 h5
    apply vkSsi_wp_neg64
    apply vkSsiRaw_wp_set_arg (idx := 15) hFromI64 (by decide) hw1 h5
      (hCapRaw 4 st s1 m5 _ _ (by decide) hwf0 hw1 he1 he1 (fperm% h5))
    intro s2 m6 hw2 he2 h6; have he02 := hTr he1 he2
    apply vkSsiRaw_wp_set_dims (lu := 3) (lv := 2) (by decide) (by decide)
      (fun j _ i _ hor => by simp only [show j * 13 + i ≠ 15 by omega,
        show j * 13 + i ≠ 13 by omega, ↓reduceIte]) (fperm% h6)
    intro m7 h7
    have h7c := vkSsiScr_close_raw (k := 4) (by decide) hwf0 hw2 he02 (fperm% h7)
    have hR5 := vkSsiScr_open_raw (k := 5) (by decide) rfl h7c
    apply vkSsi_wp_mul64
    apply vkSsiRaw_wp_set_arg (idx := 14) hFromI64 (by decide) hw2 (fperm% hR5)
      (hCapRaw 5 s2 s2 m7 _ _ (by decide) hw2 hw2 he02 (hRefl _) (fperm% hR5))
    intro s3 m8 hw3 he3 h8; have he03 := hTr he02 he3
    apply vkSsiRaw_wp_set_dims (lu := 2) (lv := 2) (by decide) (by decide)
      (fun j _ i _ hor => by simp only [show j * 13 + i ≠ 14 by omega, ↓reduceIte]) (fperm% h8)
    intro m9 h9
    have h9c := vkSsiScr_close_raw (k := 5) (by decide) hw2 hw3 he3 (fperm% h9)
    have hR6 := vkSsiScr_open_raw (k := 6) (by decide) rfl h9c
    apply vkSsiRaw_wp_set_arg (idx := 13) hFromI64 (by decide) hw3 (fperm% hR6)
      (hCapRaw 6 s3 s3 m9 _ _ (by decide) hw3 hw3 he03 (hRefl _) (fperm% hR6))
    intro s4 m10 hw4 he4 h10; have he04 := hTr he03 he4
    apply vkSsiRaw_wp_set_arg (idx := 15) hFromI64 (by decide) hw4 h10
      (hCapRaw 6 s3 s4 m10 _ _ (by decide) hw3 hw4 he04 he4 (fperm% h10))
    intro s5 m11 hw5 he5 h11; have he05 := hTr he04 he5
    apply vkSsiRaw_wp_set_dims (lu := 3) (lv := 2) (by decide) (by decide)
      (fun j _ i _ hor => by simp only [show j * 13 + i ≠ 15 by omega,
        show j * 13 + i ≠ 13 by omega, ↓reduceIte]) (fperm% h11)
    intro m12 h12
    have h12c := vkSsiScr_close_raw (k := 6) (by decide) hw3 hw5 (hTr he4 he5) (fperm% h12)
    have hR7 := vkSsiScr_open_raw (k := 7) (by decide) rfl h12c
    apply vkSsiRaw_wp_set_arg (idx := 0) hFromI64 (by decide) hw5 (fperm% hR7)
      (hCapRaw 7 s5 s5 m12 _ _ (by decide) hw5 hw5 he05 (hRefl _) (fperm% hR7))
    intro s6 m13 hw6 he6 h13; have he06 := hTr he05 he6
    apply vkSsiRaw_wp_set_arg (idx := 2) hFromI64 (by decide) hw6 h13
      (hCapRaw 7 s5 s6 m13 _ _ (by decide) hw5 hw6 he06 he6 (fperm% h13))
    intro s7 m14 hw7 he7 h14; have he07 := hTr he06 he7
    apply vkSsiRaw_wp_set_dims (lu := 3) (lv := 1) (by decide) (by decide)
      (fun j _ i _ hor => by simp only [show j * 13 + i ≠ 2 by omega,
        show j * 13 + i ≠ 0 by omega, ↓reduceIte]) (fperm% h14)
    intro m15 h15
    have h15c := vkSsiScr_close_raw (k := 7) (by decide) hw5 hw7 (hTr he6 he7) (fperm% h15)
    apply vkSsi_wp_ret1
    exact hOk47 s7 m15 _ _ _ _ _ _ _ _ _ _ _ _ _ hw7 he07 rfl rfl rfl rfl
      (fun u v => by
        dsimp only [Arg.val]; unfold vkSsiCoordOk vkSsiMaxCoord at hr1Ok
        have h1' := vkSsi_ofInt_toInt hr1B
        have h2' := vkSsi_ofInt_neg_toInt (z := sa.r1) (by unfold vkSsiInI64; omega)
        have h3' : ((2 : BitVec 64) * BitVec.ofInt 64 sa.r1).toInt = 2 * sa.r1 :=
          vkSsi_ofInt_mul_toInt (a := 2) (b := sa.r1) (by unfold vkSsiInI64; omega)
        have h4' := vkSsi_ofInt_toInt hr2B
        simp only [h1', h2', h3', h4', h1ToInt]
        exact vkSsi_localChart_cone_eval hkEq u v) (fperm% h15c)
  intro hNot2
  have hNe2 : sa.kind ≠ 2 := vkSsi_kind_cmp_false hkLe4 (by decide) hNot2
  -- SPHERE (kind == 3)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hK3
    have hkEq : sa.kind = vkSsiSurfSphere := vkSsi_kind_cmp_true hkLe4 (by decide) hK3
    have hR4 := vkSsiScr_open_raw (k := 4) (by decide) rfl (fperm% hm4)
    apply vkSsi_wp_mul64
    apply vkSsiRaw_wp_set_arg (idx := 1) hFromI64 (by decide) hwf0 (fperm% hR4)
      (hCapRaw 4 st st m4 _ _ (by decide) hwf0 hwf0 (hRefl _) (hRefl _) (fperm% hR4))
    intro s1 m5 hw1 he1 h5
    apply vkSsiRaw_wp_set_dims (lu := 2) (lv := 1) (by decide) (by decide)
      (fun j _ i _ hor => by simp only [show j * 13 + i ≠ 1 by omega, ↓reduceIte]) (fperm% h5)
    intro m6 h6
    have h6c := vkSsiScr_close_raw (k := 4) (by decide) hwf0 hw1 he1 (fperm% h6)
    have hR5 := vkSsiScr_open_raw (k := 5) (by decide) rfl h6c
    apply vkSsi_wp_mul64
    apply vkSsiRaw_wp_set_arg (idx := 13) hFromI64 (by decide) hw1 (fperm% hR5)
      (hCapRaw 5 s1 s1 m6 _ _ (by decide) hw1 hw1 he1 (hRefl _) (fperm% hR5))
    intro s2 m7 hw2 he2 h7; have he02 := hTr he1 he2
    apply vkSsiRaw_wp_set_dims (lu := 1) (lv := 2) (by decide) (by decide)
      (fun j _ i _ hor => by simp only [show j * 13 + i ≠ 13 by omega, ↓reduceIte]) (fperm% h7)
    intro m8 h8
    have h8c := vkSsiScr_close_raw (k := 5) (by decide) hw1 hw2 he2 (fperm% h8)
    have hR6 := vkSsiScr_open_raw (k := 6) (by decide) rfl h8c
    apply vkSsiRaw_wp_set_arg (idx := 0) hFromI64 (by decide) hw2 (fperm% hR6)
      (hCapRaw 6 s2 s2 m8 _ _ (by decide) hw2 hw2 he02 (hRefl _) (fperm% hR6))
    intro s3 m9 hw3 he3 h9; have he03 := hTr he02 he3
    apply vkSsi_wp_neg64
    apply vkSsiRaw_wp_set_arg (idx := 2) hFromI64 (by decide) hw3 h9
      (hCapRaw 6 s2 s3 m9 _ _ (by decide) hw2 hw3 he03 he3 (fperm% h9))
    intro s4 m10 hw4 he4 h10; have he04 := hTr he03 he4
    apply vkSsi_wp_neg64
    apply vkSsiRaw_wp_set_arg (idx := 26) hFromI64 (by decide) hw4 h10
      (hCapRaw 6 s2 s4 m10 _ _ (by decide) hw2 hw4 he04 (hTr he3 he4) (fperm% h10))
    intro s5 m11 hw5 he5 h11; have he05 := hTr he04 he5
    apply vkSsiRaw_wp_set_dims (lu := 3) (lv := 3) (by decide) (by decide)
      (fun j _ i _ hor => by simp only [show j * 13 + i ≠ 26 by omega,
        show j * 13 + i ≠ 2 by omega, show j * 13 + i ≠ 0 by omega, ↓reduceIte]) (fperm% h11)
    intro m12 h12
    have h12c := vkSsiScr_close_raw (k := 6) (by decide) hw2 hw5 (hTr he3 (hTr he4 he5))
      (fperm% h12)
    have hR7 := vkSsiScr_open_raw (k := 7) (by decide) rfl h12c
    apply vkSsiRaw_wp_set_arg (idx := 0) hFromI64 (by decide) hw5 (fperm% hR7)
      (hCapRaw 7 s5 s5 m12 _ _ (by decide) hw5 hw5 he05 (hRefl _) (fperm% hR7))
    intro s6 m13 hw6 he6 h13; have he06 := hTr he05 he6
    apply vkSsiRaw_wp_set_arg (idx := 2) hFromI64 (by decide) hw6 h13
      (hCapRaw 7 s5 s6 m13 _ _ (by decide) hw5 hw6 he06 he6 (fperm% h13))
    intro s7 m14 hw7 he7 h14; have he07 := hTr he06 he7
    apply vkSsiRaw_wp_set_arg (idx := 26) hFromI64 (by decide) hw7 h14
      (hCapRaw 7 s5 s7 m14 _ _ (by decide) hw5 hw7 he07 (hTr he6 he7) (fperm% h14))
    intro s8 m15 hw8 he8 h15; have he08 := hTr he07 he8
    apply vkSsiRaw_wp_set_dims (lu := 3) (lv := 3) (by decide) (by decide)
      (fun j _ i _ hor => by simp only [show j * 13 + i ≠ 26 by omega,
        show j * 13 + i ≠ 2 by omega, show j * 13 + i ≠ 0 by omega, ↓reduceIte]) (fperm% h15)
    intro m16 h16
    have h16c := vkSsiScr_close_raw (k := 7) (by decide) hw5 hw8 (hTr he6 (hTr he7 he8))
      (fperm% h16)
    apply vkSsi_wp_ret1
    exact hOk47 s8 m16 _ _ _ _ _ _ _ _ _ _ _ _ _ hw8 he08 rfl rfl rfl rfl
      (fun u v => by
        dsimp only [Arg.val]; unfold vkSsiCoordOk vkSsiMaxCoord at hr1Ok
        have h1' := vkSsi_ofInt_toInt hr1B
        have h2' := vkSsi_ofInt_neg_toInt (z := sa.r1) (by unfold vkSsiInI64; omega)
        have h3' : ((2 : BitVec 64) * BitVec.ofInt 64 sa.r1).toInt = 2 * sa.r1 :=
          vkSsi_ofInt_mul_toInt (a := 2) (b := sa.r1) (by unfold vkSsiInI64; omega)
        simp only [h1', h2', h3', h1ToInt]
        exact vkSsi_localChart_sphere_eval hkEq u v) (fperm% h16c)
  intro hNot3
  have hNe3 : sa.kind ≠ 3 := vkSsi_kind_cmp_false hkLe4 (by decide) hNot3
  have hkEq : sa.kind = vkSsiSurfTorus := by unfold vkSsiSurfTorus; omega
  -- TORUS (kind == 4)
  apply vkSsi_wp_add64; apply vkSsi_wp_sub64
  have hR4 := vkSsiScr_open_raw (k := 4) (by decide) rfl (fperm% hm4)
  apply vkSsiRaw_wp_set_arg (idx := 0) hFromI64 (by decide) hwf0 (fperm% hR4)
    (hCapRaw 4 st st m4 _ _ (by decide) hwf0 hwf0 (hRefl _) (hRefl _) (fperm% hR4))
  intro s1 m5 hw1 he1 h5
  apply vkSsi_wp_neg64
  apply vkSsiRaw_wp_set_arg (idx := 2) hFromI64 (by decide) hw1 h5
    (hCapRaw 4 st s1 m5 _ _ (by decide) hwf0 hw1 he1 he1 (fperm% h5))
  intro s2 m6 hw2 he2 h6; have he02 := hTr he1 he2
  apply vkSsiRaw_wp_set_arg (idx := 26) hFromI64 (by decide) hw2 h6
    (hCapRaw 4 st s2 m6 _ _ (by decide) hwf0 hw2 he02 he02 (fperm% h6))
  intro s3 m7 hw3 he3 h7; have he03 := hTr he02 he3
  apply vkSsi_wp_neg64
  apply vkSsiRaw_wp_set_arg (idx := 28) hFromI64 (by decide) hw3 h7
    (hCapRaw 4 st s3 m7 _ _ (by decide) hwf0 hw3 he03 he03 (fperm% h7))
  intro s4 m8 hw4 he4 h8; have he04 := hTr he03 he4
  apply vkSsiRaw_wp_set_dims (lu := 3) (lv := 3) (by decide) (by decide)
    (fun j _ i _ hor => by simp only [show j * 13 + i ≠ 28 by omega, show j * 13 + i ≠ 26 by omega,
      show j * 13 + i ≠ 2 by omega, show j * 13 + i ≠ 0 by omega, ↓reduceIte]) (fperm% h8)
  intro m9 h9
  have h9c := vkSsiScr_close_raw (k := 4) (by decide) hwf0 hw4 he04 (fperm% h9)
  have hR5 := vkSsiScr_open_raw (k := 5) (by decide) rfl h9c
  apply vkSsi_wp_mul64
  apply vkSsiRaw_wp_set_arg (idx := 1) hFromI64 (by decide) hw4 (fperm% hR5)
    (hCapRaw 5 s4 s4 m9 _ _ (by decide) hw4 hw4 he04 (hRefl _) (fperm% hR5))
  intro s5 m10 hw5 he5 h10; have he05 := hTr he04 he5
  apply vkSsi_wp_mul64
  apply vkSsiRaw_wp_set_arg (idx := 27) hFromI64 (by decide) hw5 h10
    (hCapRaw 5 s4 s5 m10 _ _ (by decide) hw4 hw5 he05 he5 (fperm% h10))
  intro s6 m11 hw6 he6 h11; have he06 := hTr he05 he6
  apply vkSsiRaw_wp_set_dims (lu := 2) (lv := 3) (by decide) (by decide)
    (fun j _ i _ hor => by simp only [show j * 13 + i ≠ 27 by omega,
      show j * 13 + i ≠ 1 by omega, ↓reduceIte]) (fperm% h11)
  intro m12 h12
  have h12c := vkSsiScr_close_raw (k := 5) (by decide) hw4 hw6 (hTr he5 he6) (fperm% h12)
  have hR6 := vkSsiScr_open_raw (k := 6) (by decide) rfl h12c
  apply vkSsi_wp_mul64
  apply vkSsiRaw_wp_set_arg (idx := 13) hFromI64 (by decide) hw6 (fperm% hR6)
    (hCapRaw 6 s6 s6 m12 _ _ (by decide) hw6 hw6 he06 (hRefl _) (fperm% hR6))
  intro s7 m13 hw7 he7 h13; have he07 := hTr he06 he7
  apply vkSsi_wp_mul64
  apply vkSsiRaw_wp_set_arg (idx := 15) hFromI64 (by decide) hw7 h13
    (hCapRaw 6 s6 s7 m13 _ _ (by decide) hw6 hw7 he07 he7 (fperm% h13))
  intro s8 m14 hw8 he8 h14; have he08 := hTr he07 he8
  apply vkSsiRaw_wp_set_dims (lu := 3) (lv := 2) (by decide) (by decide)
    (fun j _ i _ hor => by simp only [show j * 13 + i ≠ 15 by omega,
      show j * 13 + i ≠ 13 by omega, ↓reduceIte]) (fperm% h14)
  intro m15 h15
  have h15c := vkSsiScr_close_raw (k := 6) (by decide) hw6 hw8 (hTr he7 he8) (fperm% h15)
  have hR7 := vkSsiScr_open_raw (k := 7) (by decide) rfl h15c
  apply vkSsiRaw_wp_set_arg (idx := 0) hFromI64 (by decide) hw8 (fperm% hR7)
    (hCapRaw 7 s8 s8 m15 _ _ (by decide) hw8 hw8 he08 (hRefl _) (fperm% hR7))
  intro s9 m16 hw9 he9 h16; have he09 := hTr he08 he9
  apply vkSsiRaw_wp_set_arg (idx := 2) hFromI64 (by decide) hw9 h16
    (hCapRaw 7 s8 s9 m16 _ _ (by decide) hw8 hw9 he09 he9 (fperm% h16))
  intro s10 m17 hw10 he10 h17; have he010 := hTr he09 he10
  apply vkSsiRaw_wp_set_arg (idx := 26) hFromI64 (by decide) hw10 h17
    (hCapRaw 7 s8 s10 m17 _ _ (by decide) hw8 hw10 he010 (hTr he9 he10) (fperm% h17))
  intro s11 m18 hw11 he11 h18; have he011 := hTr he010 he11
  apply vkSsiRaw_wp_set_arg (idx := 28) hFromI64 (by decide) hw11 h18
    (hCapRaw 7 s8 s11 m18 _ _ (by decide) hw8 hw11 he011 (hTr he9 (hTr he10 he11)) (fperm% h18))
  intro s12 m19 hw12 he12 h19; have he012 := hTr he011 he12
  apply vkSsiRaw_wp_set_dims (lu := 3) (lv := 3) (by decide) (by decide)
    (fun j _ i _ hor => by simp only [show j * 13 + i ≠ 28 by omega, show j * 13 + i ≠ 26 by omega,
      show j * 13 + i ≠ 2 by omega, show j * 13 + i ≠ 0 by omega, ↓reduceIte]) (fperm% h19)
  intro m20 h20
  have h20c := vkSsiScr_close_raw (k := 7) (by decide) hw8 hw12
    (hTr he9 (hTr he10 (hTr he11 he12))) (fperm% h20)
  apply vkSsi_wp_ret1
  exact hOk47 s12 m20 _ _ _ _ _ _ _ _ _ _ _ _ _ hw12 he012 rfl rfl rfl rfl
    (fun u v => by
      dsimp only [Arg.val]
      unfold vkSsiCoordOk vkSsiMaxCoord at hr1Ok hr2Ok
      have hrp : (BitVec.ofInt 64 sa.r1 + BitVec.ofInt 64 sa.r2).toInt = sa.r1 + sa.r2 :=
        vkSsi_ofInt_add_toInt (by unfold vkSsiInI64; omega)
      have hrm : (BitVec.ofInt 64 sa.r1 - BitVec.ofInt 64 sa.r2).toInt = sa.r1 - sa.r2 :=
        vkSsi_ofInt_sub_toInt (by unfold vkSsiInI64; omega)
      have hnrp : (-(BitVec.ofInt 64 sa.r1 + BitVec.ofInt 64 sa.r2)).toInt = -(sa.r1 + sa.r2) := by
        rw [← BitVec.ofInt_add]; exact vkSsi_ofInt_neg_toInt (by unfold vkSsiInI64; omega)
      have hnrm : (-(BitVec.ofInt 64 sa.r1 - BitVec.ofInt 64 sa.r2)).toInt = -(sa.r1 - sa.r2) := by
        rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add,
          show sa.r1 + -sa.r2 = sa.r1 - sa.r2 by omega]
        exact vkSsi_ofInt_neg_toInt (by unfold vkSsiInI64; omega)
      have h2rp : ((2 : BitVec 64) * (BitVec.ofInt 64 sa.r1 + BitVec.ofInt 64 sa.r2)).toInt =
          2 * (sa.r1 + sa.r2) := by
        rw [← BitVec.ofInt_add]
        exact vkSsi_ofInt_mul_toInt (a := 2) (by unfold vkSsiInI64; omega)
      have h2rm : ((2 : BitVec 64) * (BitVec.ofInt 64 sa.r1 - BitVec.ofInt 64 sa.r2)).toInt =
          2 * (sa.r1 - sa.r2) := by
        rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add,
          show sa.r1 + -sa.r2 = sa.r1 - sa.r2 by omega]
        exact vkSsi_ofInt_mul_toInt (a := 2) (by unfold vkSsiInI64; omega)
      have h2r2 : ((2 : BitVec 64) * BitVec.ofInt 64 sa.r2).toInt = 2 * sa.r2 :=
        vkSsi_ofInt_mul_toInt (a := 2) (by unfold vkSsiInI64; omega)
      simp only [hrp, hrm, hnrp, hnrm, h2rp, h2rm, h2r2, h1ToInt]
      exact vkSsi_localChart_torus_eval hkEq u v) (fperm% h20c)

/-! ## 3. `brep_vkssi_build_chart_polys` & `brep_vkssi_eval_local_lin` WP Proofs (fns 10b–11a) -/

/-- 10b. [Tier 1] `brep_vkssi_build_chart_polys` exact global homogeneous chart builder WP. -/
public theorem brep_vkssi_build_chart_polys_wp (Γ : Env)
    (hLocal : Γ.Has "brep_vkssi_build_local_chart" brepVkSsiBuildLocalChartSpec)
    (hZero : Γ.Has "brep_vkssi_poly2_zero" brepVkSsiPoly2ZeroSpec)
    (hAddScale : Γ.Has "brep_vkssi_poly2_add_scale" brepVkSsiPoly2AddScaleSpec)
    (hTrim : Γ.Has "brep_vkssi_poly2_trim" brepVkSsiPoly2TrimSpec) :
    ∀ xs m Q X, brepVkSsiBuildChartPolysSpec xs m Q X →
      Func.wp Γ brep_vkssi_build_chart_polys.body xs m Q X := by
  dsimp [brep_vkssi_build_chart_polys]
  rintro ⟨arenaPtr, saPtr, scrPtr, ⟨⟩⟩ m Q X ⟨limbsPtr, tmpPtr, st, sa, R, hVal, hm0, hRoR, hQ⟩
  obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
  have hmEq : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
      VkSsiProjScrSlotsAt scrPtr st (fun _ => none) ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR) m)
  have hRoSa := hRoR mR hRm
  obtain ⟨_, _, hscLe, _, _⟩ := vkSsi_surfValid_bounds hVal
  unfold Func.wp brep_vkssi_build_chart_polys_body
  apply wp_call_of_spec; apply hLocal
  dsimp only [vals, Arg.val, brepVkSsiBuildLocalChartSpec]
  refine ⟨limbsPtr, tmpPtr, st, sa, Eq mR, hVal, hmEq, fun _ h => by subst h; exact hRoSa,
    fun rc0 st0 m0 hrc0 hwf0 hext0 hOk0 hCap0 => ?_⟩
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hne
    rcases hrc0 with rfl | rfl
    · simp [CmpOp.evalBits] at hne
    · apply vkSsi_wp_ret1
      exact hQ 5#64 st0 m0 (Or.inr rfl) hwf0 hext0 (fun hc => by cases hc)
        (fun _ => vkSsi_sep_eq_to_pred hRm (hCap0 rfl))
  intro heq0; simp only [CmpOp.evalBits, Arg.val] at heq0
  have hrc1 : rc0 = 1#64 := Classical.byContradiction (of_decide_eq_false heq0); subst hrc1
  obtain ⟨lu4, lv4, lu5, lv5, lu6, lv6, lu7, lv7, p4, p5, p6, p7, hLocEval, hm1⟩ := hOk0 rfl
  obtain ⟨numsPtr, polysPtr, nCap, pCap, hnLo, hnHi, hpLo, hpHi, hldPolys, hScr0⟩ :=
    vkSsiProjScrSlotsAt_load_polys (fperm% hm1 : (VkSsiProjScrSlotsAt scrPtr st0 _ ⋆ _) m0)
  have hCapAny : ∀ (stX : VkAlgArenaState) (mX : Mem 64)
      (slotsX : Nat → Option (Nat × Nat × VkAlgPoly2)),
      stX.Wf → st0.Extends stX →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stX ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc => vkSsiScrSlotPred numsPtr polysPtr stX slotsX i ⋆ acc)
         emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ Eq mR) mX →
      Q (5#64, ()) mX := by
    intro stX mX slotsX hwfX hextX hmX
    have hCl := vkSsiProjScr_close_open hnLo hnHi hpLo hpHi (fperm% hmX)
    exact hQ 5#64 stX mX (Or.inr rfl) hwfX (vkSsiArenaExtends_trans hext0 hextX)
      (fun hc => by cases hc)
      (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% (vkSsiProjScrSlotsAt_to_at hCl)))
  apply vkSsi_wp_load_poly_idx (idx := 0) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 1) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 2) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 3) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 4) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 5) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 6) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 7) (by decide) hldPolys
  apply vkSsiScr_wp_zero (k := 0) hZero (by decide) hwf0 (fperm% hScr0); intro m1 h1
  apply vkSsiScr_wp_zero (k := 1) hZero (by decide) hwf0 h1; intro m2 h2
  apply vkSsiScr_wp_zero (k := 2) hZero (by decide) hwf0 h2; intro m3 h3
  apply vkSsiScr_wp_zero (k := 3) hZero (by decide) hwf0 h3; intro m4 h4
  obtain ⟨_, _, _, hcxI, hcyI, hczI, huxI, huyI, huzI, hvxI, hvyI, hvzI, hwxI, hwyI, hwzI, _, _,
    _, _, hlSc, hlCx, hlCy, hlCz, hlUx, hlUy, hlUz, hlVx, hlVy, hlVz,
    hlWx, hlWy, hlWz, _, _⟩ := hRoSa
  let hTr := @vkSsiArenaExtends_trans
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h4) hlSc)
  apply vkSsiScr_wp_add_scale_arg (kd := 3) (ks := 7) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hwf0 h4 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' he' h')
  intro s1 _ _ pW1 m5 hw1 he1 hEvW1 h5
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h5) hlCx)
  apply vkSsiScr_wp_add_scale_arg (kd := 0) (ks := 3) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw1 h5 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he1 he') h')
  intro s2 _ _ pX1 m6 hw2 he2 hEvX1 h6; have he02 := hTr he1 he2
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h6) hlUx)
  apply vkSsiScr_wp_add_scale_arg (kd := 0) (ks := 4) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw2 h6 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he02 he') h')
  intro s3 _ _ pX2 m7 hw3 he3 hEvX2 h7; have he03 := hTr he02 he3
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h7) hlVx)
  apply vkSsiScr_wp_add_scale_arg (kd := 0) (ks := 5) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw3 h7 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he03 he') h')
  intro s4 _ _ pX3 m8 hw4 he4 hEvX3 h8; have he04 := hTr he03 he4
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h8) hlWx)
  apply vkSsiScr_wp_add_scale_arg (kd := 0) (ks := 6) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw4 h8 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he04 he') h')
  intro s5 _ _ pX4 m9 hw5 he5 hEvX4 h9; have he05 := hTr he04 he5
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h9) hlCy)
  apply vkSsiScr_wp_add_scale_arg (kd := 1) (ks := 3) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw5 h9 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he05 he') h')
  intro s6 _ _ pY1 m10 hw6 he6 hEvY1 h10; have he06 := hTr he05 he6
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h10) hlUy)
  apply vkSsiScr_wp_add_scale_arg (kd := 1) (ks := 4) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw6 h10 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he06 he') h')
  intro s7 _ _ pY2 m11 hw7 he7 hEvY2 h11; have he07 := hTr he06 he7
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h11) hlVy)
  apply vkSsiScr_wp_add_scale_arg (kd := 1) (ks := 5) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw7 h11 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he07 he') h')
  intro s8 _ _ pY3 m12 hw8 he8 hEvY3 h12; have he08 := hTr he07 he8
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h12) hlWy)
  apply vkSsiScr_wp_add_scale_arg (kd := 1) (ks := 6) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw8 h12 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he08 he') h')
  intro s9 _ _ pY4 m13 hw9 he9 hEvY4 h13; have he09 := hTr he08 he9
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h13) hlCz)
  apply vkSsiScr_wp_add_scale_arg (kd := 2) (ks := 3) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw9 h13 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he09 he') h')
  intro s10 _ _ pZ1 m14 hw10 he10 hEvZ1 h14; have he010 := hTr he09 he10
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h14) hlUz)
  apply vkSsiScr_wp_add_scale_arg (kd := 2) (ks := 4) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw10 h14 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he010 he') h')
  intro s11 _ _ pZ2 m15 hw11 he11 hEvZ2 h15; have he011 := hTr he010 he11
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h15) hlVz)
  apply vkSsiScr_wp_add_scale_arg (kd := 2) (ks := 5) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw11 h15 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he011 he') h')
  intro s12 _ _ pZ3 m16 hw12 he12 hEvZ3 h16; have he012 := hTr he011 he12
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h16) hlWz)
  apply vkSsiScr_wp_add_scale_arg (kd := 2) (ks := 6) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw12 h16 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he012 he') h')
  intro s13 _ _ pZ4 m17 hw13 he13 hEvZ4 h17; have he013 := hTr he012 he13
  apply vkSsiScr_wp_trim (k := 0) hTrim (by decide) rfl hw13 (fperm% h17)
  intro lu0 lv0 p0 m18 _ hEv0 h18
  apply vkSsiScr_wp_trim (k := 1) hTrim (by decide) rfl hw13 h18
  intro lu1 lv1 p1 m19 _ hEv1 h19
  apply vkSsiScr_wp_trim (k := 2) hTrim (by decide) rfl hw13 h19
  intro lu2 lv2 p2 m20 _ hEv2 h20
  apply vkSsiScr_wp_trim_ret (k := 3) hTrim (by decide) rfl hw13 h20
  intro lu3 lv3 p3 m21 _ hEv3 h21
  have hCl := vkSsiProjScr_close_open hnLo hnHi hpLo hpHi h21
  have hW := vkSsiProjScrSlotsAt_weaken (s2 := fun k =>
      if k = 0 then some (lu0, lv0, p0) else if k = 1 then some (lu1, lv1, p1)
      else if k = 2 then some (lu2, lv2, p2) else if k = 3 then some (lu3, lv3, p3) else none)
    (fun k _ v hv => by
      by_cases h0 : k = 0; · subst h0; simp at hv; simp [vkSsiScrSet, hv]
      by_cases h1 : k = 1; · subst h1; simp at hv; simp [vkSsiScrSet, hv]
      by_cases h2 : k = 2; · subst h2; simp at hv; simp [vkSsiScrSet, hv]
      by_cases h3 : k = 3; · subst h3; simp at hv; simp [vkSsiScrSet, hv]
      simp [h0, h1, h2, h3] at hv) hCl
  have hChartEq : ∀ u v : CReal,
      (vkAlgEvalPoly2Real p0 u v, vkAlgEvalPoly2Real p1 u v,
       vkAlgEvalPoly2Real p2 u v, vkAlgEvalPoly2Real p3 u v) = vkSsiChartHomReal sa u v := by
    intro u v
    have hLoc := hLocEval u v
    have h4' : vkAlgEvalPoly2Real p4 u v = (vkSsiLocalChartHom sa u v).1 := congrArg Prod.fst hLoc
    have h5' : vkAlgEvalPoly2Real p5 u v = (vkSsiLocalChartHom sa u v).2.1 :=
      congrArg (fun t => t.2.1) hLoc
    have h6' : vkAlgEvalPoly2Real p6 u v = (vkSsiLocalChartHom sa u v).2.2.1 :=
      congrArg (fun t => t.2.2.1) hLoc
    have h7' : vkAlgEvalPoly2Real p7 u v = (vkSsiLocalChartHom sa u v).2.2.2 :=
      congrArg (fun t => t.2.2.2) hLoc
    have hZ0 : vkAlgEvalPoly2Real [] u v = (0 : CReal) := rfl
    have hScI : (BitVec.ofNat 64 sa.frameScale).toInt = (sa.frameScale : Int) :=
      vkSsi_ofNat_toInt (by omega)
    have h0Eq : (0 : BitVec 64) = 0#64 := rfl
    dsimp only [Arg.val] at hEvW1 hEvX1 hEvX2 hEvX3 hEvX4 hEvY1 hEvY2 hEvY3 hEvY4
    dsimp only [Arg.val] at hEvZ1 hEvZ2 hEvZ3 hEvZ4
    simp only [h0Eq, ↓reduceIte, hScI, vkSsi_ofInt_toInt hcxI, vkSsi_ofInt_toInt hcyI,
      vkSsi_ofInt_toInt huxI, vkSsi_ofInt_toInt huyI, vkSsi_ofInt_toInt hvxI,
      vkSsi_ofInt_toInt hvyI, vkSsi_ofInt_toInt hwxI, vkSsi_ofInt_toInt hwyI]
      at hEvW1 hEvX1 hEvX2 hEvX3 hEvX4 hEvY1 hEvY2 hEvY3 hEvY4
    simp only [h0Eq, ↓reduceIte, vkSsi_ofInt_toInt hczI, vkSsi_ofInt_toInt huzI,
      vkSsi_ofInt_toInt hvzI, vkSsi_ofInt_toInt hwzI] at hEvZ1 hEvZ2 hEvZ3 hEvZ4
    unfold vkSsiChartHomReal vkSsiIntReal
    rw [hEv0, hEv1, hEv2, hEv3, hEvX4, hEvX3, hEvX2, hEvX1, hEvY4, hEvY3, hEvY2, hEvY1,
      hEvZ4, hEvZ3, hEvZ2, hEvZ1, hEvW1, h4', h5', h6', h7', hZ0]
    refine Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind)))
  exact hQ 1#64 s13 m21 (Or.inl rfl) hw13 (vkSsiArenaExtends_trans hext0 he013)
    (fun _ => ⟨lu0, lv0, lu1, lv1, lu2, lv2, lu3, lv3, p0, p1, p2, p3, hChartEq,
      vkSsi_sep_eq_to_pred hRm (fperm% hW)⟩) (fun hc => by cases hc)

/-- 11a. [Tier 1] `brep_vkssi_eval_local_lin` exact shifted local-frame evaluator WP. -/
public theorem brep_vkssi_eval_local_lin_wp (Γ : Env)
    (hZero : Γ.Has "brep_vkssi_poly2_zero" brepVkSsiPoly2ZeroSpec)
    (hAddScale : Γ.Has "brep_vkssi_poly2_add_scale" brepVkSsiPoly2AddScaleSpec)
    (hTrim : Γ.Has "brep_vkssi_poly2_trim" brepVkSsiPoly2TrimSpec) :
    ∀ xs m Q X, brepVkSsiEvalLocalLinSpec xs m Q X →
      Func.wp Γ brep_vkssi_eval_local_lin.body xs m Q X := by
  dsimp [brep_vkssi_eval_local_lin]
  rintro ⟨arenaPtr, sbPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, st, sb, lu0, lv0, lu1, lv1, lu2, lv2, lu3, lv3, p0, p1, p2, p3,
     R, _, hm0, hRoR, hQ⟩
  obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
  have hmEq : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
      VkSsiProjScrSlotsAt scrPtr st (fun k =>
        if k = 0 then some (lu0, lv0, p0) else if k = 1 then some (lu1, lv1, p1)
        else if k = 2 then some (lu2, lv2, p2) else if k = 3 then some (lu3, lv3, p3) else none) ⋆
      Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR) m)
  obtain ⟨hwf0, _⟩ := vkSsiArenaLimbsAt_open
    (fperm% [VkSsiArenaAt] hmEq : (VkSsiArenaLimbsAt _ _ _ _ ⋆ _) m)
  obtain ⟨numsPtr, polysPtr, nCap, pCap, hnLo, hnHi, hpLo, hpHi, hldPolys, hScr0⟩ :=
    vkSsiProjScrSlotsAt_load_polys (fperm% hmEq : (VkSsiProjScrSlotsAt scrPtr st _ ⋆ _) m)
  obtain ⟨_, _, _, hcxI, hcyI, hczI, huxI, huyI, huzI, hvxI, hvyI, hvzI, hwxI, hwyI, hwzI, _, _,
    _, _, _, hlCx, hlCy, hlCz, hlUx, hlUy, hlUz, hlVx, hlVy, hlVz, hlWx, hlWy, hlWz, _, _⟩ :=
    hRoR mR hRm
  have hCapAny : ∀ (stX : VkAlgArenaState) (mX : Mem 64)
      (slotsX : Nat → Option (Nat × Nat × VkAlgPoly2)),
      stX.Wf → st.Extends stX →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stX ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc => vkSsiScrSlotPred numsPtr polysPtr stX slotsX i ⋆ acc)
         emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ Eq mR) mX →
      Q (5#64, ()) mX := by
    intro stX mX slotsX hwfX hextX hmX
    have hCl := vkSsiProjScr_close_open hnLo hnHi hpLo hpHi (fperm% hmX)
    exact hQ 5#64 stX mX (Or.inr rfl) hwfX hextX (fun hc => by cases hc)
      (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% (vkSsiProjScrSlotsAt_to_at hCl)))
  unfold Func.wp brep_vkssi_eval_local_lin_body
  apply vkSsi_wp_load_poly_idx (idx := 0) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 1) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 2) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 3) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 4) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 5) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 6) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 7) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 8) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 9) (by decide) hldPolys
  apply vkSsiScr_wp_zero (k := 4) hZero (by decide) hwf0 (fperm% hScr0); intro m1 h1
  apply vkSsiScr_wp_zero (k := 5) hZero (by decide) hwf0 h1; intro m2 h2
  apply vkSsiScr_wp_zero (k := 6) hZero (by decide) hwf0 h2; intro m3 h3
  apply vkSsiScr_wp_zero (k := 7) hZero (by decide) hwf0 h3; intro m4 h4
  apply vkSsiScr_wp_zero (k := 8) hZero (by decide) hwf0 h4; intro m5 h5
  apply vkSsiScr_wp_zero (k := 9) hZero (by decide) hwf0 h5; intro m6 h6
  let hTr := @vkSsiArenaExtends_trans
  apply vkSsiScr_wp_add_scale_arg (kd := 4) (ks := 0) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hwf0 h6 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' he' h')
  intro s1 _ _ pdx1 m7 hw1 he1 hEvDx1 h7
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h7) hlCx)
  apply vkSsiScr_wp_add_scale_arg (kd := 4) (ks := 3) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw1 h7 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he1 he') h')
  intro s2 _ _ pdx2 m8 hw2 he2 hEvDx2 h8; have he02 := hTr he1 he2
  apply vkSsiScr_wp_add_scale_arg (kd := 5) (ks := 1) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw2 h8 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he02 he') h')
  intro s3 _ _ pdy1 m9 hw3 he3 hEvDy1 h9; have he03 := hTr he02 he3
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h9) hlCy)
  apply vkSsiScr_wp_add_scale_arg (kd := 5) (ks := 3) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw3 h9 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he03 he') h')
  intro s4 _ _ pdy2 m10 hw4 he4 hEvDy2 h10; have he04 := hTr he03 he4
  apply vkSsiScr_wp_add_scale_arg (kd := 6) (ks := 2) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw4 h10 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he04 he') h')
  intro s5 _ _ pdz1 m11 hw5 he5 hEvDz1 h11; have he05 := hTr he04 he5
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h11) hlCz)
  apply vkSsiScr_wp_add_scale_arg (kd := 6) (ks := 3) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw5 h11 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he05 he') h')
  intro s6 _ _ pdz2 m12 hw6 he6 hEvDz2 h12; have he06 := hTr he05 he6
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h12) hlUx)
  apply vkSsiScr_wp_add_scale_arg (kd := 7) (ks := 4) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw6 h12 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he06 he') h')
  intro s7 _ _ pL1a m13 hw7 he7 hEvL1a h13; have he07 := hTr he06 he7
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h13) hlUy)
  apply vkSsiScr_wp_add_scale_arg (kd := 7) (ks := 5) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw7 h13 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he07 he') h')
  intro s8 _ _ pL1b m14 hw8 he8 hEvL1b h14; have he08 := hTr he07 he8
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h14) hlUz)
  apply vkSsiScr_wp_add_scale_arg (kd := 7) (ks := 6) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw8 h14 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he08 he') h')
  intro s9 _ _ pL1c m15 hw9 he9 hEvL1c h15; have he09 := hTr he08 he9
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h15) hlVx)
  apply vkSsiScr_wp_add_scale_arg (kd := 8) (ks := 4) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw9 h15 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he09 he') h')
  intro s10 _ _ pL2a m16 hw10 he10 hEvL2a h16; have he010 := hTr he09 he10
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h16) hlVy)
  apply vkSsiScr_wp_add_scale_arg (kd := 8) (ks := 5) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw10 h16 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he010 he') h')
  intro s11 _ _ pL2b m17 hw11 he11 hEvL2b h17; have he011 := hTr he010 he11
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h17) hlVz)
  apply vkSsiScr_wp_add_scale_arg (kd := 8) (ks := 6) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw11 h17 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he011 he') h')
  intro s12 _ _ pL2c m18 hw12 he12 hEvL2c h18; have he012 := hTr he011 he12
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h18) hlWx)
  apply vkSsiScr_wp_add_scale_arg (kd := 9) (ks := 4) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw12 h18 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he012 he') h')
  intro s13 _ _ pL3a m19 hw13 he13 hEvL3a h19; have he013 := hTr he012 he13
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h19) hlWy)
  apply vkSsiScr_wp_add_scale_arg (kd := 9) (ks := 5) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw13 h19 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he013 he') h')
  intro s14 _ _ pL3b m20 hw14 he14 hEvL3b h20; have he014 := hTr he013 he14
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h20) hlWz)
  apply vkSsiScr_wp_add_scale_arg (kd := 9) (ks := 6) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw14 h20 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he014 he') h')
  intro s15 _ _ pL3c m21 hw15 he15 hEvL3c h21; have he015 := hTr he014 he15
  apply vkSsiScr_wp_trim (k := 7) hTrim (by decide) rfl hw15 (fperm% h21)
  intro lu7 lv7 p7 m22 _ hEv7 h22
  apply vkSsiScr_wp_trim (k := 8) hTrim (by decide) rfl hw15 h22
  intro lu8 lv8 p8 m23 _ hEv8 h23
  apply vkSsiScr_wp_trim_ret (k := 9) hTrim (by decide) rfl hw15 h23
  intro lu9 lv9 p9 m24 _ hEv9 h24
  have hCl := vkSsiProjScr_close_open hnLo hnHi hpLo hpHi h24
  have hW := vkSsiProjScrSlotsAt_weaken (s2 := fun k =>
      if k = 0 then some (lu0, lv0, p0) else if k = 1 then some (lu1, lv1, p1)
      else if k = 2 then some (lu2, lv2, p2) else if k = 3 then some (lu3, lv3, p3)
      else if k = 7 then some (lu7, lv7, p7) else if k = 8 then some (lu8, lv8, p8)
      else if k = 9 then some (lu9, lv9, p9) else none)
    (fun k _ v hv => by
      by_cases h0 : k = 0; · subst h0; simp at hv; simp [vkSsiScrSet, hv]
      by_cases h1 : k = 1; · subst h1; simp at hv; simp [vkSsiScrSet, hv]
      by_cases h2 : k = 2; · subst h2; simp at hv; simp [vkSsiScrSet, hv]
      by_cases h3 : k = 3; · subst h3; simp at hv; simp [vkSsiScrSet, hv]
      by_cases h7 : k = 7; · subst h7; simp at hv; simp [vkSsiScrSet, hv]
      by_cases h8 : k = 8; · subst h8; simp at hv; simp [vkSsiScrSet, hv]
      by_cases h9 : k = 9; · subst h9; simp at hv; simp [vkSsiScrSet, hv]
      simp [h0, h1, h2, h3, h7, h8, h9] at hv) hCl
  have hLinEq : ∀ u v : CReal,
      (vkAlgEvalPoly2Real p7 u v, vkAlgEvalPoly2Real p8 u v, vkAlgEvalPoly2Real p9 u v) =
      vkSsiEvalLocalLinReal sb (vkAlgEvalPoly2Real p0 u v) (vkAlgEvalPoly2Real p1 u v)
        (vkAlgEvalPoly2Real p2 u v) (vkAlgEvalPoly2Real p3 u v) := by
    intro u v
    have hZ0 : vkAlgEvalPoly2Real [] u v = (0 : CReal) := rfl
    have h0Eq : (0 : BitVec 64) = 0#64 := rfl
    have h1I : ((1 : BitVec 64)).toInt = 1 := by decide
    have h1Ne0 : (1 : BitVec 64) ≠ 0#64 := by decide
    dsimp only [Arg.val] at hEvDx1 hEvDx2 hEvDy1 hEvDy2 hEvDz1 hEvDz2
    dsimp only [Arg.val] at hEvL1a hEvL1b hEvL1c hEvL2a hEvL2b hEvL2c hEvL3a hEvL3b hEvL3c
    simp only [h0Eq, ↓reduceIte, h1Ne0, h1I, vkSsi_ofRat_one, vkSsi_ofInt_toInt hcxI,
      vkSsi_ofInt_toInt hcyI, vkSsi_ofInt_toInt hczI, vkAlg_ofInt_neg]
      at hEvDx1 hEvDx2 hEvDy1 hEvDy2 hEvDz1 hEvDz2
    simp only [h0Eq, ↓reduceIte, vkSsi_ofInt_toInt huxI, vkSsi_ofInt_toInt huyI,
      vkSsi_ofInt_toInt huzI, vkSsi_ofInt_toInt hvxI, vkSsi_ofInt_toInt hvyI,
      vkSsi_ofInt_toInt hvzI, vkSsi_ofInt_toInt hwxI, vkSsi_ofInt_toInt hwyI,
      vkSsi_ofInt_toInt hwzI] at hEvL1a hEvL1b hEvL1c hEvL2a hEvL2b hEvL2c hEvL3a hEvL3b hEvL3c
    unfold vkSsiEvalLocalLinReal vkSsiIntReal
    rw [hEv7, hEv8, hEv9, hEvL1c, hEvL1b, hEvL1a, hEvL2c, hEvL2b, hEvL2a,
      hEvL3c, hEvL3b, hEvL3a, hEvDx2, hEvDx1, hEvDy2, hEvDy1, hEvDz2, hEvDz1, hZ0]
    refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))
  exact hQ 1#64 s15 m24 (Or.inl rfl) hw15 he015
    (fun _ => ⟨lu7, lv7, lu8, lv8, lu9, lv9, p7, p8, p9, hLinEq,
      vkSsi_sep_eq_to_pred hRm (fperm% hW)⟩) (fun hc => by cases hc)

/-! ## 4. `brep_vkssi_eval_implicit_poly` & `project_pair_to_chart` WP Proofs (fns 11b–12) -/

/-- 11b. [Tier 1] `brep_vkssi_eval_implicit_poly` exact cleared implicit curve evaluator WP. -/
public theorem brep_vkssi_eval_implicit_poly_wp (Γ : Env)
    (hLin : Γ.Has "brep_vkssi_eval_local_lin" brepVkSsiEvalLocalLinSpec)
    (hZero : Γ.Has "brep_vkssi_poly2_zero" brepVkSsiPoly2ZeroSpec)
    (hAddScale : Γ.Has "brep_vkssi_poly2_add_scale" brepVkSsiPoly2AddScaleSpec)
    (hMul : Γ.Has "brep_vkssi_poly2_mul" brepVkSsiPoly2MulSpec)
    (hTrim : Γ.Has "brep_vkssi_poly2_trim" brepVkSsiPoly2TrimSpec) :
    ∀ xs m Q X, brepVkSsiEvalImplicitPolySpec xs m Q X →
      Func.wp Γ brep_vkssi_eval_implicit_poly.body xs m Q X := by
  dsimp [brep_vkssi_eval_implicit_poly]
  rintro ⟨arenaPtr, sbPtr, scrPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, outCPtr, st, sb, lu0, lv0, lu1, lv1, lu2, lv2, lu3, lv3, p0, p1, p2, p3,
     R, hVal, hm0, hRoR, hQ⟩
  obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
  have hmEq : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
      VkSsiProjScrSlotsAt scrPtr st (fun k =>
        if k = 0 then some (lu0, lv0, p0) else if k = 1 then some (lu1, lv1, p1)
        else if k = 2 then some (lu2, lv2, p2) else if k = 3 then some (lu3, lv3, p3) else none) ⋆
      VkSsiPoly2BufSlot outPtr outCPtr 13 ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR) m)
  have hRoSb := hRoR mR hRm
  obtain ⟨hkLe4, _, hscLe, hr1Ok, hr2Ok⟩ := vkSsi_surfValid_bounds hVal
  unfold Func.wp brep_vkssi_eval_implicit_poly_body
  apply wp_call_of_spec; apply hLin
  dsimp only [vals, Arg.val, brepVkSsiEvalLocalLinSpec]
  refine ⟨limbsPtr, tmpPtr, st, sb, lu0, lv0, lu1, lv1, lu2, lv2, lu3, lv3, p0, p1, p2, p3,
    VkSsiPoly2BufSlot outPtr outCPtr 13 ⋆ Eq mR,
    hVal, fperm% hmEq, fun _ h => vkSsiSurfRoAt_lift_eq (fperm% h) hRoSb,
    fun rc0 st0 m0 hrc0 hwf0 hext0 hOk0 hCap0 => ?_⟩
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hne
    rcases hrc0 with rfl | rfl
    · simp [CmpOp.evalBits] at hne
    · apply vkSsi_wp_ret1
      exact hQ 5#64 st0 m0 (Or.inr rfl) hwf0 hext0 (fun hc => by cases hc)
        (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% (hCap0 rfl)))
  intro heq0; simp only [CmpOp.evalBits, Arg.val] at heq0
  have hrc1 : rc0 = 1#64 := Classical.byContradiction (of_decide_eq_false heq0); subst hrc1
  obtain ⟨lu7, lv7, lu8, lv8, lu9, lv9, p7, p8, p9, hLinEv, hm1⟩ := hOk0 rfl
  obtain ⟨numsPtr, polysPtr, nCap, pCap, hnLo, hnHi, hpLo, hpHi, hldPolys, hScr0⟩ :=
    vkSsiProjScrSlotsAt_load_polys (fperm% hm1 : (VkSsiProjScrSlotsAt scrPtr st0 _ ⋆ _) m0)
  have hCapSlot : ∀ (stX : VkAlgArenaState) (mX : Mem 64)
      (slotsX : Nat → Option (Nat × Nat × VkAlgPoly2)),
      stX.Wf → st0.Extends stX →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stX ⋆ VkSsiPoly2BufSlot outPtr outCPtr 13 ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc => vkSsiScrSlotPred numsPtr polysPtr stX slotsX i ⋆ acc)
         emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ Eq mR) mX →
      Q (5#64, ()) mX := fun stX mX slotsX hwfX hextX hmX =>
    hQ 5#64 stX mX (Or.inr rfl) hwfX (vkSsiArenaExtends_trans hext0 hextX) (fun hc => by cases hc)
      (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% (vkSsiProjScrSlotsAt_to_at
        (vkSsiProjScr_close_open hnLo hnHi hpLo hpHi (fperm% hmX)))))
  have hCapBuf : ∀ (stX : VkAlgArenaState) (mX : Mem 64) {oLu oLv : Nat} {pOut : VkAlgPoly2}
      (slotsX : Nat → Option (Nat × Nat × VkAlgPoly2)),
      stX.Wf → st0.Extends stX →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stX ⋆
       VkSsiPoly2BufAt outPtr outCPtr 13 stX oLu oLv pOut ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc => vkSsiScrSlotPred numsPtr polysPtr stX slotsX i ⋆ acc)
         emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ Eq mR) mX →
      Q (5#64, ()) mX := fun stX mX _ _ _ slotsX hwfX hextX hmX =>
    hCapSlot stX mX slotsX hwfX hextX (fperm% (vkSsiPoly2BufAt_to_slot (fperm% hmX)))
  have hDoneBuf : ∀ (stX : VkAlgArenaState) (mX : Mem 64) (oLu oLv : Nat) (pOut : VkAlgPoly2)
      (slotsX : Nat → Option (Nat × Nat × VkAlgPoly2)),
      stX.Wf → st0.Extends stX → VkSsiPoly2Trimmed oLu oLv pOut →
      (∀ u v : CReal, vkAlgEvalPoly2Real pOut u v =
        vkSsiEvalImplicitOfHomReal sb (vkAlgEvalPoly2Real p0 u v) (vkAlgEvalPoly2Real p1 u v)
          (vkAlgEvalPoly2Real p2 u v) (vkAlgEvalPoly2Real p3 u v)) →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stX ⋆
       VkSsiPoly2BufAt outPtr outCPtr 13 stX oLu oLv pOut ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc => vkSsiScrSlotPred numsPtr polysPtr stX slotsX i ⋆ acc)
         emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ Eq mR) mX →
      Q (1#64, ()) mX := fun stX mX oLu oLv pOut slotsX hwfX hextX hTrO hEvO hmX =>
    hQ 1#64 stX mX (Or.inl rfl) hwfX (vkSsiArenaExtends_trans hext0 hextX)
      (fun _ => ⟨oLu, oLv, pOut, hTrO, hEvO, vkSsi_sep_eq_to_pred hRm (fperm%
        (vkSsiProjScrSlotsAt_to_at (vkSsiProjScr_close_open hnLo hnHi hpLo hpHi (fperm% hmX))))⟩)
      (fun hc => by cases hc)
  have hL1 : ∀ u v, vkAlgEvalPoly2Real p7 u v = (vkSsiEvalLocalLinReal sb
      (vkAlgEvalPoly2Real p0 u v) (vkAlgEvalPoly2Real p1 u v)
      (vkAlgEvalPoly2Real p2 u v) (vkAlgEvalPoly2Real p3 u v)).1 :=
    fun u v => congrArg Prod.fst (hLinEv u v)
  have hL2 : ∀ u v, vkAlgEvalPoly2Real p8 u v = (vkSsiEvalLocalLinReal sb
      (vkAlgEvalPoly2Real p0 u v) (vkAlgEvalPoly2Real p1 u v)
      (vkAlgEvalPoly2Real p2 u v) (vkAlgEvalPoly2Real p3 u v)).2.1 :=
    fun u v => congrArg (fun t => t.2.1) (hLinEv u v)
  have hL3 : ∀ u v, vkAlgEvalPoly2Real p9 u v = (vkSsiEvalLocalLinReal sb
      (vkAlgEvalPoly2Real p0 u v) (vkAlgEvalPoly2Real p1 u v)
      (vkAlgEvalPoly2Real p2 u v) (vkAlgEvalPoly2Real p3 u v)).2.2 :=
    fun u v => congrArg (fun t => t.2.2) (hLinEv u v)
  have h0Eq : (0 : BitVec 64) = 0#64 := rfl
  have h1I : ((1 : BitVec 64)).toInt = 1 := by decide
  have h1Ne0 : (1 : BitVec 64) ≠ 0#64 := by decide
  have hZ0 : ∀ u v, vkAlgEvalPoly2Real [] u v = (0 : CReal) := fun _ _ => rfl
  apply vkSsi_wp_load_poly_idx (idx := 3) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 4) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 5) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 6) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 7) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 8) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 9) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 10) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 11) (by decide) hldPolys
  have hLdOutSu : loadVal m0 i64 (outPtr + (24 : BitVec 64)) = some (BitVec.ofNat 64 13) := by
    obtain ⟨m1', m2', hu1', hdj1', ⟨_, _, _, ha1⟩, hF1⟩ :=
      sep_iff.mp (fperm% hScr0 : (VkSsiPoly2BufSlot outPtr outCPtr 13 ⋆ _) m0)
    have h1 : (array64 outPtr _ ⋆ _) m0 :=
      fperm% (sep_iff.mpr ⟨m1', m2', hu1', hdj1', ha1, hF1⟩ : ((_ ⋆ _) ⋆ _) m0)
    exact loadVal_array64 (i := 3) (by simp) h1
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOutSu
  apply wp_call_of_spec; apply hZero
  dsimp only [vals, Arg.val, brepVkSsiPoly2ZeroSpec]
  refine ⟨outCPtr, st0, _, by decide, hwf0,
    by rw [show (13#64 : BitVec 64).toNat = 13 from rfl]; exact fperm% hScr0, fun m1 h1 _ => ?_⟩
  rw [show (13#64 : BitVec 64).toNat = 13 from rfl] at h1
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro h; simp [CmpOp.evalBits] at h
  intro _
  have h1' := (fperm% h1 : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st0 ⋆
      VkSsiPoly2BufAt outPtr outCPtr 13 st0 0 0 [] ⋆
      array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      (List.range 12).foldr (fun i acc => vkSsiScrSlotPred numsPtr polysPtr st0 _ i ⋆ acc) emp ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ Eq mR) m1)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hlK, hlSc, _, _, _, _, _, _, _, _, _, _, _, _, hlR1, hlR2⟩ := hRoSb
  apply vkSsi_wp_add64; apply vkSsi_wp_load32 (loadVal_frame (fperm% h1') hlK)
  apply vkSsi_wp_zext32
  -- PLANE (kind == 0)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hK0
    have hkEq : sb.kind = vkSsiSurfPlane := vkSsi_kind_cmp_true hkLe4 (by decide) hK0
    apply vkSsiScr_wp_out_add_scale (ks := 9) hAddScale (by decide) rfl hwf0 h1'
      (fun s' m' hw' he' h' => hCapSlot s' m' _ hw' he' h')
    intro s1 _ _ pO1 m2 hw1 he1 hEvO1 h2
    apply vkSsiScr_wp_out_trim_ret hw1 hTrim (fperm% h2)
    intro oLu oLv pOut m3 hTrO hEvO h3
    exact hDoneBuf s1 m3 oLu oLv pOut _ hw1 he1 hTrO (fun u v => by
      dsimp only [Arg.val] at hEvO1
      simp only [h0Eq, ↓reduceIte, hZ0, h1I, vkSsi_ofRat_one] at hEvO1
      unfold vkSsiEvalImplicitOfHomReal
      rcases hLL : vkSsiEvalLocalLinReal sb (vkAlgEvalPoly2Real p0 u v) (vkAlgEvalPoly2Real p1 u v)
        (vkAlgEvalPoly2Real p2 u v) (vkAlgEvalPoly2Real p3 u v) with ⟨l1, l2, l3⟩
      have h3 : vkAlgEvalPoly2Real p9 u v = l3 := by rw [hL3, hLL]
      simp only [hkEq, ↓reduceIte]; rw [hEvO, hEvO1, h3]; grind) (fperm% h3)
  intro hNot0
  have hNe0 : sb.kind ≠ 0 := vkSsi_kind_cmp_false hkLe4 (by decide) hNot0
  -- dx = L1*L1 (4), dy = L2*L2 (5)
  apply vkSsiScr_wp_mul (ka := 7) (kb := 7) (ko := 4) hMul
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl hwf0 (fperm% h1')
    (fun s' m' hw' he' h' =>
      hCapBuf s' m' _ hw' he' (fperm% (vkSsiPoly2BufAt_extends hwf0 hw' he' (fperm% h'))))
  intro s1 _ _ pdx m2 hw1 he1 _ hEvDx h2
  have h2' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s1 ⋆
      VkSsiPoly2BufAt outPtr outCPtr 13 s1 0 0 [] ⋆ _) m2 :=
    fperm% (vkSsiPoly2BufAt_extends hwf0 hw1 he1 (fperm% h2))
  apply vkSsiScr_wp_mul (ka := 8) (kb := 8) (ko := 5) hMul
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl hw1 (fperm% h2')
    (fun s' m' hw' he' h' =>
      hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he1 he')
        (fperm% (vkSsiPoly2BufAt_extends hw1 hw' he' (fperm% h'))))
  intro s2 _ _ pdy m3 hw2 he2 _ hEvDy h3; have he02 := vkSsiArenaExtends_trans he1 he2
  have h3' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s2 ⋆
      VkSsiPoly2BufAt outPtr outCPtr 13 s2 0 0 [] ⋆ _) m3 :=
    fperm% (vkSsiPoly2BufAt_extends hw1 hw2 he2 (fperm% h3))
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h3') hlSc)
  apply vkSsi_wp_mul64
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h3') hlR1)
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h3') hlR1)
  apply vkSsi_wp_mul64
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h3') hlR2)
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h3') hlR2)
  apply vkSsi_wp_mul64
  have hs2I : (BitVec.ofNat 64 sb.frameScale * BitVec.ofNat 64 sb.frameScale).toInt =
      (sb.frameScale : Int) * (sb.frameScale : Int) := by
    have hE : BitVec.ofNat 64 sb.frameScale = BitVec.ofInt 64 (sb.frameScale : Int) := by
      apply BitVec.eq_of_toNat_eq; simp
    have hB := vkSsi_sq_bounds (z := (sb.frameScale : Int))
      ⟨by unfold vkSsiMaxCoord; omega, by unfold vkSsiMaxCoord; omega⟩
    rw [hE]; exact vkSsi_ofInt_mul_toInt ⟨by omega, by omega⟩
  have hr12B := vkSsi_sq_bounds hr1Ok
  have hr22B := vkSsi_sq_bounds hr2Ok
  have hr12I : (BitVec.ofInt 64 sb.r1 * BitVec.ofInt 64 sb.r1).toInt = sb.r1 * sb.r1 :=
    vkSsi_ofInt_mul_toInt ⟨by omega, by omega⟩
  have hr22I : (BitVec.ofInt 64 sb.r2 * BitVec.ofInt 64 sb.r2).toInt = sb.r2 * sb.r2 :=
    vkSsi_ofInt_mul_toInt ⟨by omega, by omega⟩
  -- CYLINDER (kind == 1)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hK1
    have hkEq : sb.kind = vkSsiSurfCylinder := vkSsi_kind_cmp_true hkLe4 (by decide) hK1
    apply vkSsiScr_wp_mul (ka := 3) (kb := 3) (ko := 6) hMul
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl hw2 (fperm% h3')
      (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he02 he')
        (fperm% (vkSsiPoly2BufAt_extends hw2 hw' he' (fperm% h'))))
    intro s3 _ _ pW2 m4 hw3 he3 _ hEvW2 h4; have he03 := vkSsiArenaExtends_trans he02 he3
    have h4' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s3 ⋆
        VkSsiPoly2BufAt outPtr outCPtr 13 s3 0 0 [] ⋆ _) m4 :=
      fperm% (vkSsiPoly2BufAt_extends hw2 hw3 he3 (fperm% h4))
    apply vkSsiScr_wp_zero (k := 10) hZero (by decide) hw3 (fperm% h4'); intro m5 h5
    apply vkSsiScr_wp_add_scale_arg (kd := 10) (ks := 6) hAddScale
      (by decide) (by decide) (by decide) rfl rfl hw3 h5
      (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he03 he')
        (fperm% (vkSsiPoly2BufAt_extends hw3 hw' he' (fperm% h'))))
    intro s4 _ _ ptA m6 hw4 he4 hEvTA h6; have he04 := vkSsiArenaExtends_trans he03 he4
    have h6' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s4 ⋆
        VkSsiPoly2BufAt outPtr outCPtr 13 s4 0 0 [] ⋆ _) m6 :=
      fperm% (vkSsiPoly2BufAt_extends hw3 hw4 he4 (fperm% h6))
    apply vkSsiScr_wp_out_add_scale (ks := 4) hAddScale (by decide) rfl hw4 (fperm% h6')
      (fun s' m' hw' he' h' => hCapSlot s' m' _ hw' (vkSsiArenaExtends_trans he04 he') h')
    intro s5 _ _ pO1 m7 hw5 he5 hEvO1 h7; have he05 := vkSsiArenaExtends_trans he04 he5
    apply vkSsiScr_wp_out_add_scale (ks := 5) hAddScale (by decide) rfl hw5 h7
      (fun s' m' hw' he' h' => hCapSlot s' m' _ hw' (vkSsiArenaExtends_trans he05 he') h')
    intro s6 _ _ pO2 m8 hw6 he6 hEvO2 h8; have he06 := vkSsiArenaExtends_trans he05 he6
    apply vkSsiScr_wp_out_add_scale (ks := 10) hAddScale (by decide) rfl hw6 h8
      (fun s' m' hw' he' h' => hCapSlot s' m' _ hw' (vkSsiArenaExtends_trans he06 he') h')
    intro s7 _ _ pO3 m9 hw7 he7 hEvO3 h9
    apply vkSsiScr_wp_out_trim_ret hw7 hTrim (fperm% h9)
    intro oLu oLv pOut m10 hTrO hEvO h10
    exact hDoneBuf s7 m10 oLu oLv pOut _ hw7 (vkSsiArenaExtends_trans he06 he7) hTrO (fun u v => by
      dsimp only [Arg.val] at hEvTA hEvO1 hEvO2 hEvO3
      simp only [h0Eq, ↓reduceIte, h1Ne0, hZ0, h1I, vkSsi_ofRat_one, hs2I, hr12I, vkAlg_ofInt_neg,
        vkAlg_ofInt_mul] at hEvTA hEvO1 hEvO2 hEvO3
      unfold vkSsiEvalImplicitOfHomReal vkSsiIntReal
      rcases hLL : vkSsiEvalLocalLinReal sb (vkAlgEvalPoly2Real p0 u v) (vkAlgEvalPoly2Real p1 u v)
        (vkAlgEvalPoly2Real p2 u v) (vkAlgEvalPoly2Real p3 u v) with ⟨l1, l2, l3⟩
      have h1' : vkAlgEvalPoly2Real p7 u v = l1 := by rw [hL1, hLL]
      have h2' : vkAlgEvalPoly2Real p8 u v = l2 := by rw [hL2, hLL]
      simp only [hkEq, vkSsiSurfCylinder, vkSsiSurfPlane, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      rw [hEvO, hEvO3, hEvO2, hEvO1, hEvTA, hEvW2, hEvDx, hEvDy, h1', h2']; grind) (fperm% h10)
  intro hNot1
  have hNe1 : sb.kind ≠ 1 := vkSsi_kind_cmp_false hkLe4 (by decide) hNot1
  -- CONE (kind == 2)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hK2
    have hkEq : sb.kind = vkSsiSurfCone := vkSsi_kind_cmp_true hkLe4 (by decide) hK2
    apply vkSsiScr_wp_mul (ka := 9) (kb := 9) (ko := 6) hMul
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl hw2 (fperm% h3')
      (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he02 he')
        (fperm% (vkSsiPoly2BufAt_extends hw2 hw' he' (fperm% h'))))
    intro s3 _ _ pL32 m4 hw3 he3 _ hEvL32 h4; have he03 := vkSsiArenaExtends_trans he02 he3
    have h4' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s3 ⋆
        VkSsiPoly2BufAt outPtr outCPtr 13 s3 0 0 [] ⋆ _) m4 :=
      fperm% (vkSsiPoly2BufAt_extends hw2 hw3 he3 (fperm% h4))
    apply vkSsiScr_wp_out_add_scale (ks := 4) hAddScale (by decide) rfl hw3 (fperm% h4')
      (fun s' m' hw' he' h' => hCapSlot s' m' _ hw' (vkSsiArenaExtends_trans he03 he') h')
    intro s4 _ _ pO1 m5 hw4 he4 hEvO1 h5; have he04 := vkSsiArenaExtends_trans he03 he4
    apply vkSsiScr_wp_out_add_scale (ks := 5) hAddScale (by decide) rfl hw4 h5
      (fun s' m' hw' he' h' => hCapSlot s' m' _ hw' (vkSsiArenaExtends_trans he04 he') h')
    intro s5 _ _ pO2 m6 hw5 he5 hEvO2 h6; have he05 := vkSsiArenaExtends_trans he04 he5
    apply vkSsiScr_wp_out_add_scale (ks := 6) hAddScale (by decide) rfl hw5 h6
      (fun s' m' hw' he' h' => hCapSlot s' m' _ hw' (vkSsiArenaExtends_trans he05 he') h')
    intro s6 _ _ pO3 m7 hw6 he6 hEvO3 h7
    apply vkSsiScr_wp_out_trim_ret hw6 hTrim (fperm% h7)
    intro oLu oLv pOut m8 hTrO hEvO h8
    exact hDoneBuf s6 m8 oLu oLv pOut _ hw6 (vkSsiArenaExtends_trans he05 he6) hTrO (fun u v => by
      dsimp only [Arg.val] at hEvO1 hEvO2 hEvO3
      simp only [h0Eq, ↓reduceIte, h1Ne0, hZ0, hr12I, hr22I, vkAlg_ofInt_neg, vkAlg_ofInt_mul]
        at hEvO1 hEvO2 hEvO3
      unfold vkSsiEvalImplicitOfHomReal vkSsiIntReal
      rcases hLL : vkSsiEvalLocalLinReal sb (vkAlgEvalPoly2Real p0 u v) (vkAlgEvalPoly2Real p1 u v)
        (vkAlgEvalPoly2Real p2 u v) (vkAlgEvalPoly2Real p3 u v) with ⟨l1, l2, l3⟩
      have h1' : vkAlgEvalPoly2Real p7 u v = l1 := by rw [hL1, hLL]
      have h2' : vkAlgEvalPoly2Real p8 u v = l2 := by rw [hL2, hLL]
      have h3' : vkAlgEvalPoly2Real p9 u v = l3 := by rw [hL3, hLL]
      simp only [hkEq, vkSsiSurfCone, vkSsiSurfCylinder, vkSsiSurfPlane,
        show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
      rw [hEvO, hEvO3, hEvO2, hEvO1, hEvL32, hEvDx, hEvDy, h1', h2', h3']; grind) (fperm% h8)
  intro hNot2
  have hNe2 : sb.kind ≠ 2 := vkSsi_kind_cmp_false hkLe4 (by decide) hNot2
  -- SPHERE (kind == 3)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hK3
    have hkEq : sb.kind = vkSsiSurfSphere := vkSsi_kind_cmp_true hkLe4 (by decide) hK3
    apply vkSsiScr_wp_mul (ka := 9) (kb := 9) (ko := 6) hMul
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl hw2 (fperm% h3')
      (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he02 he')
        (fperm% (vkSsiPoly2BufAt_extends hw2 hw' he' (fperm% h'))))
    intro s3 _ _ pL32 m4 hw3 he3 _ hEvL32 h4; have he03 := vkSsiArenaExtends_trans he02 he3
    have h4' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s3 ⋆
        VkSsiPoly2BufAt outPtr outCPtr 13 s3 0 0 [] ⋆ _) m4 :=
      fperm% (vkSsiPoly2BufAt_extends hw2 hw3 he3 (fperm% h4))
    apply vkSsiScr_wp_mul (ka := 3) (kb := 3) (ko := 11) hMul
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl hw3 (fperm% h4')
      (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he03 he')
        (fperm% (vkSsiPoly2BufAt_extends hw3 hw' he' (fperm% h'))))
    intro s4 _ _ pW2 m5 hw4 he4 _ hEvW2 h5; have he04 := vkSsiArenaExtends_trans he03 he4
    have h5' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s4 ⋆
        VkSsiPoly2BufAt outPtr outCPtr 13 s4 0 0 [] ⋆ _) m5 :=
      fperm% (vkSsiPoly2BufAt_extends hw3 hw4 he4 (fperm% h5))
    apply vkSsiScr_wp_zero (k := 10) hZero (by decide) hw4 (fperm% h5'); intro m6 h6
    apply vkSsiScr_wp_add_scale_arg (kd := 10) (ks := 11) hAddScale
      (by decide) (by decide) (by decide) rfl rfl hw4 h6
      (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he04 he')
        (fperm% (vkSsiPoly2BufAt_extends hw4 hw' he' (fperm% h'))))
    intro s5 _ _ ptA m7 hw5 he5 hEvTA h7; have he05 := vkSsiArenaExtends_trans he04 he5
    have h7' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s5 ⋆
        VkSsiPoly2BufAt outPtr outCPtr 13 s5 0 0 [] ⋆ _) m7 :=
      fperm% (vkSsiPoly2BufAt_extends hw4 hw5 he5 (fperm% h7))
    apply vkSsiScr_wp_out_add_scale (ks := 4) hAddScale (by decide) rfl hw5 (fperm% h7')
      (fun s' m' hw' he' h' => hCapSlot s' m' _ hw' (vkSsiArenaExtends_trans he05 he') h')
    intro s6 _ _ pO1 m8 hw6 he6 hEvO1 h8; have he06 := vkSsiArenaExtends_trans he05 he6
    apply vkSsiScr_wp_out_add_scale (ks := 5) hAddScale (by decide) rfl hw6 h8
      (fun s' m' hw' he' h' => hCapSlot s' m' _ hw' (vkSsiArenaExtends_trans he06 he') h')
    intro s7 _ _ pO2 m9 hw7 he7 hEvO2 h9; have he07 := vkSsiArenaExtends_trans he06 he7
    apply vkSsiScr_wp_out_add_scale (ks := 6) hAddScale (by decide) rfl hw7 h9
      (fun s' m' hw' he' h' => hCapSlot s' m' _ hw' (vkSsiArenaExtends_trans he07 he') h')
    intro s8 _ _ pO3 m10 hw8 he8 hEvO3 h10; have he08 := vkSsiArenaExtends_trans he07 he8
    apply vkSsiScr_wp_out_add_scale (ks := 10) hAddScale (by decide) rfl hw8 h10
      (fun s' m' hw' he' h' => hCapSlot s' m' _ hw' (vkSsiArenaExtends_trans he08 he') h')
    intro s9 _ _ pO4 m11 hw9 he9 hEvO4 h11
    apply vkSsiScr_wp_out_trim_ret hw9 hTrim (fperm% h11)
    intro oLu oLv pOut m12 hTrO hEvO h12
    exact hDoneBuf s9 m12 oLu oLv pOut _ hw9 (vkSsiArenaExtends_trans he08 he9) hTrO (fun u v => by
      dsimp only [Arg.val] at hEvTA hEvO1 hEvO2 hEvO3 hEvO4
      simp only [h0Eq, ↓reduceIte, h1Ne0, hZ0, h1I, vkSsi_ofRat_one, hs2I, hr12I, vkAlg_ofInt_neg,
        vkAlg_ofInt_mul] at hEvTA hEvO1 hEvO2 hEvO3 hEvO4
      unfold vkSsiEvalImplicitOfHomReal vkSsiIntReal
      rcases hLL : vkSsiEvalLocalLinReal sb (vkAlgEvalPoly2Real p0 u v) (vkAlgEvalPoly2Real p1 u v)
        (vkAlgEvalPoly2Real p2 u v) (vkAlgEvalPoly2Real p3 u v) with ⟨l1, l2, l3⟩
      have h1' : vkAlgEvalPoly2Real p7 u v = l1 := by rw [hL1, hLL]
      have h2' : vkAlgEvalPoly2Real p8 u v = l2 := by rw [hL2, hLL]
      have h3' : vkAlgEvalPoly2Real p9 u v = l3 := by rw [hL3, hLL]
      simp only [hkEq, vkSsiSurfSphere, vkSsiSurfCone, vkSsiSurfCylinder, vkSsiSurfPlane,
        show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
        show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
      rw [hEvO, hEvO4, hEvO3, hEvO2, hEvO1, hEvTA, hEvW2, hEvL32, hEvDx, hEvDy, h1', h2', h3']
      grind) (fperm% h12)
  intro hNot3
  have hNe3 : sb.kind ≠ 3 := vkSsi_kind_cmp_false hkLe4 (by decide) hNot3
  have hkEq : sb.kind = vkSsiSurfTorus := by unfold vkSsiSurfTorus; omega
  -- TORUS (kind == 4)
  apply vkSsiScr_wp_add_scale_arg (kd := 4) (ks := 5) hAddScale
    (by decide) (by decide) (by decide) rfl rfl hw2 (fperm% h3')
    (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he02 he')
      (fperm% (vkSsiPoly2BufAt_extends hw2 hw' he' (fperm% h'))))
  intro s3 _ _ pDx2 m4 hw3 he3 hEvDx2 h4; have he03 := vkSsiArenaExtends_trans he02 he3
  have h4' := vkSsiPoly2BufAt_extends hw2 hw3 he3 (fperm% h4)
  apply vkSsiScr_wp_trim (k := 4) hTrim (by decide) rfl hw3 (fperm% h4')
  intro _ _ pDxT m5 _ hEvDxT h5
  apply vkSsiScr_wp_mul (ka := 9) (kb := 9) (ko := 5) hMul
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl hw3 (fperm% h5)
    (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he03 he')
      (fperm% (vkSsiPoly2BufAt_extends hw3 hw' he' (fperm% h'))))
  intro s4 _ _ pL32 m6 hw4 he4 _ hEvL32 h6; have he04 := vkSsiArenaExtends_trans he03 he4
  have h6' := vkSsiPoly2BufAt_extends hw3 hw4 he4 (fperm% h6)
  apply vkSsiScr_wp_mul (ka := 3) (kb := 3) (ko := 6) hMul
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl hw4 (fperm% h6')
    (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he04 he')
      (fperm% (vkSsiPoly2BufAt_extends hw4 hw' he' (fperm% h'))))
  intro s5 _ _ pW2 m7 hw5 he5 _ hEvW2 h7; have he05 := vkSsiArenaExtends_trans he04 he5
  have h7' := vkSsiPoly2BufAt_extends hw4 hw5 he5 (fperm% h7)
  apply vkSsiScr_wp_zero (k := 10) hZero (by decide) hw5 (fperm% h7'); intro m8 h8
  apply vkSsiScr_wp_add_scale_arg (kd := 10) (ks := 6) hAddScale
    (by decide) (by decide) (by decide) rfl rfl hw5 h8
    (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he05 he')
      (fperm% (vkSsiPoly2BufAt_extends hw5 hw' he' (fperm% h'))))
  intro s6 _ _ ptA m9 hw6 he6 hEvTA h9; have he06 := vkSsiArenaExtends_trans he05 he6
  have h9' := vkSsiPoly2BufAt_extends hw5 hw6 he6 (fperm% h9)
  apply vkSsiScr_wp_zero (k := 11) hZero (by decide) hw6 (fperm% h9'); intro m10 h10
  apply vkSsiScr_wp_add_scale_arg (kd := 11) (ks := 4) hAddScale
    (by decide) (by decide) (by decide) rfl rfl hw6 h10
    (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he06 he')
      (fperm% (vkSsiPoly2BufAt_extends hw6 hw' he' (fperm% h'))))
  intro s7 _ _ ptB1 m11 hw7 he7 hEvTB1 h11; have he07 := vkSsiArenaExtends_trans he06 he7
  have h11' := vkSsiPoly2BufAt_extends hw6 hw7 he7 (fperm% h11)
  apply vkSsiScr_wp_add_scale_arg (kd := 11) (ks := 5) hAddScale
    (by decide) (by decide) (by decide) rfl rfl hw7 (fperm% h11')
    (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he07 he')
      (fperm% (vkSsiPoly2BufAt_extends hw7 hw' he' (fperm% h'))))
  intro s8 _ _ ptB2 m12 hw8 he8 hEvTB2 h12; have he08 := vkSsiArenaExtends_trans he07 he8
  have h12' := vkSsiPoly2BufAt_extends hw7 hw8 he8 (fperm% h12)
  apply vkSsi_wp_sub64
  apply vkSsiScr_wp_add_scale_arg (kd := 11) (ks := 10) hAddScale
    (by decide) (by decide) (by decide) rfl rfl hw8 (fperm% h12')
    (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he08 he')
      (fperm% (vkSsiPoly2BufAt_extends hw8 hw' he' (fperm% h'))))
  intro s9 _ _ ptB3 m13 hw9 he9 hEvTB3 h13; have he09 := vkSsiArenaExtends_trans he08 he9
  have h13' := vkSsiPoly2BufAt_extends hw8 hw9 he9 (fperm% h13)
  apply vkSsiScr_wp_trim (k := 11) hTrim (by decide) rfl hw9 (fperm% h13')
  intro luB lvB ptBT m14 _ hEvTBT h14
  have h14Sl := vkSsiPoly2BufAt_to_slot
    (fperm% h14 : (VkSsiPoly2BufAt outPtr outCPtr 13 s9 0 0 [] ⋆ _) m14)
  apply wp_call_of_spec; apply hMul
  dsimp only [vals, Arg.val, brepVkSsiPoly2MulSpec]
  refine ⟨limbsPtr, tmpPtr, outCPtr, 13, luB, lvB, luB, lvB, ptBT, ptBT, s9, _, fperm% h14Sl,
    fun mR' hmR' =>
      ⟨vkSsiProjScr_ro_at (k := 11) (by decide) rfl hw9 (fperm% hmR'),
       vkSsiProjScr_ro_at (k := 11) (by decide) rfl hw9 (fperm% hmR')⟩,
    fun rcM s10 m15 hrcM hw10 he10 hOkM hCapM => ?_⟩
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hne
    rcases hrcM with rfl | rfl
    · simp [CmpOp.evalBits] at hne
    · have hCl := vkSsiProjScr_close_open hnLo hnHi hpLo hpHi (fperm% (hCapM rfl))
      have hExt := vkSsiProjScrSlotsAt_extends hw9 hw10 he10 hCl
      apply vkSsi_wp_ret1
      exact hQ 5#64 s10 m15 (Or.inr rfl) hw10
        (vkSsiArenaExtends_trans hext0 (vkSsiArenaExtends_trans he09 he10))
        (fun hc => by cases hc)
        (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% (vkSsiProjScrSlotsAt_to_at hExt)))
  intro heqM; simp only [CmpOp.evalBits, Arg.val] at heqM
  have hrcM1 : rcM = 1#64 := Classical.byContradiction (of_decide_eq_false heqM); subst hrcM1
  obtain ⟨luO0, lvO0, pO0, _, hEvO0, h15⟩ := hOkM rfl
  have he010 := vkSsiArenaExtends_trans he09 he10
  have h15' := vkSsiProjScr_extends_open hw9 hw10 he10 (fperm% h15)
  apply vkSsiScr_wp_mul (ka := 10) (kb := 4) (ko := 5) hMul
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl hw10 (fperm% h15')
    (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he010 he')
      (fperm% (vkSsiPoly2BufAt_extends hw10 hw' he' (fperm% h'))))
  intro s11 _ _ pDyM m16 hw11 he11 _ hEvDyM h16; have he011 := vkSsiArenaExtends_trans he010 he11
  have h16' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s11 ⋆
      VkSsiPoly2BufAt outPtr outCPtr 13 s11 luO0 lvO0 pO0 ⋆ _) m16 :=
    fperm% (vkSsiPoly2BufAt_extends hw10 hw11 he11 (fperm% h16))
  apply vkSsi_wp_mul64
  apply vkSsiScr_wp_out_add_scale (ks := 5) hAddScale (by decide) rfl hw11 (fperm% h16')
    (fun s' m' hw' he' h' => hCapSlot s' m' _ hw' (vkSsiArenaExtends_trans he011 he') h')
  intro s12 _ _ pO1 m17 hw12 he12 hEvO1 h17
  apply vkSsiScr_wp_out_trim_ret hw12 hTrim (fperm% h17)
  intro oLu oLv pOut m18 hTrO hEvO h18
  refine hDoneBuf s12 m18 oLu oLv pOut _ hw12 (vkSsiArenaExtends_trans he011 he12) hTrO ?_
    (fperm% h18)
  intro u v
  have hr12Sub : (BitVec.ofInt 64 sb.r1 * BitVec.ofInt 64 sb.r1 -
      BitVec.ofInt 64 sb.r2 * BitVec.ofInt 64 sb.r2).toInt = sb.r1 * sb.r1 - sb.r2 * sb.r2 := by
    rw [← BitVec.ofInt_mul, ← BitVec.ofInt_mul]; exact vkSsi_ofInt_sub_toInt ⟨by omega, by omega⟩
  have h4r12 : ((4 : BitVec 64) * (BitVec.ofInt 64 sb.r1 * BitVec.ofInt 64 sb.r1)).toInt =
      4 * (sb.r1 * sb.r1) := by
    rw [← BitVec.ofInt_mul]; exact vkSsi_ofInt_mul_toInt (a := 4) ⟨by omega, by omega⟩
  dsimp only [Arg.val] at hEvDx2 hEvTA hEvTB1 hEvTB2 hEvTB3 hEvO1
  simp only [h0Eq, ↓reduceIte, h1Ne0, hZ0, h1I, vkSsi_ofRat_one, hs2I, hr12Sub, h4r12,
    vkAlg_ofInt_neg, vkAlg_ofInt_mul, vkAlg_ofInt_sub, vkSsi_ofRat_four]
    at hEvDx2 hEvTA hEvTB1 hEvTB2 hEvTB3 hEvO1
  unfold vkSsiEvalImplicitOfHomReal vkSsiIntReal
  rcases hLL : vkSsiEvalLocalLinReal sb (vkAlgEvalPoly2Real p0 u v) (vkAlgEvalPoly2Real p1 u v)
    (vkAlgEvalPoly2Real p2 u v) (vkAlgEvalPoly2Real p3 u v) with ⟨l1, l2, l3⟩
  have h1' : vkAlgEvalPoly2Real p7 u v = l1 := by rw [hL1, hLL]
  have h2' : vkAlgEvalPoly2Real p8 u v = l2 := by rw [hL2, hLL]
  have h3' : vkAlgEvalPoly2Real p9 u v = l3 := by rw [hL3, hLL]
  simp only [hkEq, vkSsiSurfTorus, vkSsiSurfSphere, vkSsiSurfCone, vkSsiSurfCylinder,
    vkSsiSurfPlane, show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide,
    show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide, ↓reduceIte]
  rw [hEvO, hEvO1, hEvO0, hEvTBT, hEvTB3, hEvTB2, hEvTB1, hEvDyM, hEvTA, hEvW2,
    hEvL32, hEvDxT, hEvDx2, hEvDx, hEvDy, h1', h2', h3']; grind

private theorem vkSsi_foldr_append_slot {f : Nat → Mem 64 → Prop} {k : Nat} :
    ∀ (L : List Nat) (F : Mem 64 → Prop) (m : Mem 64),
      (f k ⋆ (L.foldr (fun i acc => f i ⋆ acc) emp ⋆ F)) m →
      ((L ++ [k]).foldr (fun i acc => f i ⋆ acc) emp ⋆ F) m
  | [], _, _, h => by
    simp only [List.nil_append, List.foldr_cons, List.foldr_nil] at h ⊢; exact fperm% h
  | a :: t, F, m, h => by
    simp only [List.cons_append, List.foldr_cons] at h ⊢
    exact fperm% (vkSsi_foldr_append_slot t (f a ⋆ F) m (fperm% h))

private theorem vkSsi_proj_wire_step {numsPtr polysPtr : BitVec 64} {k : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hslotP : (array64 (polysPtr + BitVec.ofNat 64 (32 * k))
      [numsPtr + BitVec.ofNat 64 (32 * (169 * k)), (0 : BitVec 64), (0 : BitVec 64),
       (13 : BitVec 64)] ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) 676 ⋆
      ((List.range k).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        VkSsiPoly2BufSlot pI cI 13 ⋆ acc) emp ⋆ F)) m) :
    ((List.range (k + 1)).foldr (fun i acc =>
      let pI := polysPtr + BitVec.ofNat 64 (32 * i)
      let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
      VkSsiPoly2BufSlot pI cI 13 ⋆ acc) emp ⋆ F) m := by
  have hOne : (VkSsiPoly2BufSlot (polysPtr + BitVec.ofNat 64 (32 * k))
      (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) 13 ⋆
      ((List.range k).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        VkSsiPoly2BufSlot pI cI 13 ⋆ acc) emp ⋆ F)) m := by
    have hP : ((array64 (polysPtr + BitVec.ofNat 64 (32 * k))
        [numsPtr + BitVec.ofNat 64 (32 * (169 * k)), (0 : BitVec 64), (0 : BitVec 64),
         BitVec.ofNat 64 13] ⋆
        VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) (4 * (vkAlgMaxBivLen * 13))) ⋆
        ((List.range k).foldr (fun i acc =>
          let pI := polysPtr + BitVec.ofNat 64 (32 * i)
          let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
          VkSsiPoly2BufSlot pI cI 13 ⋆ acc) emp ⋆ F)) m := fperm% hslotP
    obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp hP
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨0, 0, by decide, h1⟩, h2⟩
  rw [List.range_succ]
  exact vkSsi_foldr_append_slot (f := fun i =>
    VkSsiPoly2BufSlot (polysPtr + BitVec.ofNat 64 (32 * i))
      (numsPtr + BitVec.ofNat 64 (32 * (169 * i))) 13) (List.range k) F m hOne

private theorem vkSsi_wp_store_arr64_0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {p : BitVec 64} {vArg : Arg Val i64} {ws : List (BitVec 64)}
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (h0 : 0 < ws.length) (hm : (array64 p ws ⋆ F) m)
    (hk : ∀ m', (array64 p (ws.set 0 vArg.val) ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store vArg (Arg.var p) k) m := by
  obtain ⟨ok, hm'⟩ := store_array64 vArg.val (i := 0) h0 hm
  simp only [Nat.mul_zero, BitVec.add_zero] at ok hm'
  exact ⟨ok, hk _ hm'⟩

private theorem vkSsi_wp_store_arr64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {p off : BitVec 64} {vArg : Arg Val i64} {ws : List (BitVec 64)} {i : Nat}
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hi : i < ws.length) (hoff : off = BitVec.ofNat 64 (8 * i))
    (hm : (array64 p ws ⋆ F) m)
    (hk : ∀ m', (array64 p (ws.set i vArg.val) ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store vArg (Arg.var (p + off)) k) m := by
  subst hoff
  obtain ⟨ok, hm'⟩ := store_array64 vArg.val hi hm
  exact ⟨ok, hk _ hm'⟩

private theorem vkSsi_wp_store_info_pair_arr {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {infoPtr w0 w1 w2 w3 : BitVec 64} {v0 v3 : Arg Val i64} {J : Cont []}
    {F : Mem 64 → Prop} (hm : (array64 infoPtr [w0, w1, w2, w3] ⋆ F) m)
    (hJ : ∀ m', (array64 infoPtr [v0.val, w1, w2, v3.val] ⋆ F) m' → J () m') :
    wp Γ Q X
      (Expr.store v0 (Arg.var infoPtr)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var infoPtr, Arg.imm 24, ()) } fun p =>
          Expr.store v3 (Arg.var p.fst) (Expr.jump J ()))) m := by
  obtain ⟨ok0, m1⟩ := store_array64 v0.val (i := 0) (by simp) hm
  simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at ok0 m1
  refine ⟨ok0, ?_⟩
  apply vkSsi_wp_add64
  obtain ⟨ok3, m2⟩ := store_array64 v3.val (i := 3) (by simp) m1
  simp only [List.set_cons_succ, List.set_cons_zero] at ok3 m2
  exact ⟨ok3, hJ _ m2⟩

private theorem vkSsi_proj_info_eq {lu lv : Nat} (hlu : 0 < lu) (hlv : 0 < lv)
    (hlu13 : lu ≤ 13) (hlv13 : lv ≤ 13) {cls fl : Nat}
    (hCls : cls = vkSsiClassifyCurve lu lv) (hFl : fl = vkSsiProjFlags lu lv) :
    [BitVec.ofNat 64 cls, BitVec.ofNat 64 lu - (1 : BitVec 64),
     BitVec.ofNat 64 lv - (1 : BitVec 64), BitVec.ofNat 64 fl] =
    vkSsiProjResultWords (vkSsiProjResultOfDims lu lv) := by
  have h1 : BitVec.ofNat 64 lu - (1 : BitVec 64) = BitVec.ofNat 64 (lu - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [show (1 : BitVec 64) = 1#64 from rfl,
      vkSsi_bv64_sub1_toNat (by rw [vkSsi_bv64_ofNat_toNat (by omega)]; omega),
      vkSsi_bv64_ofNat_toNat (by omega), vkSsi_bv64_ofNat_toNat (by omega)]
  have h2 : BitVec.ofNat 64 lv - (1 : BitVec 64) = BitVec.ofNat 64 (lv - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [show (1 : BitVec 64) = 1#64 from rfl,
      vkSsi_bv64_sub1_toNat (by rw [vkSsi_bv64_ofNat_toNat (by omega)]; omega),
      vkSsi_bv64_ofNat_toNat (by omega), vkSsi_bv64_ofNat_toNat (by omega)]
  have hne : ¬ (lu = 0 ∨ lv = 0) := by omega
  simp only [vkSsiProjResultWords, vkSsiProjResultOfDims, vkSsiProjDegU, vkSsiProjDegV,
    hne, ↓reduceIte, hCls, hFl, h1, h2]

private theorem vkSsi_proj_classify_of_bideg {lu lv : Nat} (hlu : 0 < lu) (hlv : 0 < lv) :
    let b := if lu - 1 ≤ lv - 1 then lv - 1 else lu - 1
    (b = 0 → vkSsiClassifyCurve lu lv = 0 ∧ vkSsiProjFlags lu lv = 0) ∧
    (0 < b → b ≤ 2 → vkSsiClassifyCurve lu lv = 2 ∧
      (2 ≤ b → vkSsiProjFlags lu lv = 3) ∧ (b = 1 → vkSsiProjFlags lu lv = 2)) ∧
    (2 < b → b ≤ 4 → vkSsiClassifyCurve lu lv = 3 ∧ vkSsiProjFlags lu lv = 3) ∧
    (4 < b → vkSsiClassifyCurve lu lv = 4 ∧ vkSsiProjFlags lu lv = 3) := by
  have hne : ¬ (lu = 0 ∨ lv = 0) := by omega
  dsimp only
  refine ⟨fun h0 => ⟨?_, ?_⟩, fun hp hle => ⟨?_, fun h2 => ?_, fun h1 => ?_⟩,
    fun h2 h4 => ⟨?_, ?_⟩, fun h4 => ⟨?_, ?_⟩⟩
  all_goals
    dsimp only [vkSsiClassifyCurve, vkSsiProjFlags, vkSsiClassEmpty, vkSsiClassConic,
      vkSsiClassQuartic, vkSsiClassHigherAlg]
    simp only [hne, ↓reduceIte]
    by_cases hle : lu - 1 ≤ lv - 1 <;> simp only [hle, ↓reduceIte] at * <;>
      split <;> (try split) <;> (try split) <;> omega

private theorem vkSsi_proj_split_scr {numsPtr polysPtr : BitVec 64} {nCap pCap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hnLo : 2048 ≤ nCap) (hpLo : 12 ≤ pCap)
    (hm : (VkSsiWordSlots numsPtr (4 * nCap) ⋆ VkSsiWordSlots polysPtr (4 * pCap) ⋆ F) m) :
    (VkSsiWordSlots numsPtr (676 * 12) ⋆
     VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
     VkSsiWordSlots polysPtr (4 * 12) ⋆
     VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m := by
  have hN : (VkSsiWordSlots numsPtr (676 * 12 + 4 * (nCap - 2028)) ⋆
      (VkSsiWordSlots polysPtr (4 * pCap) ⋆ F)) m := by
    rw [show 676 * 12 + 4 * (nCap - 2028) = 4 * nCap by omega]; exact fperm% hm
  have hN2 := vkSsiWordSlots_split_sep hN
  rw [show 8 * (676 * 12) = 32 * 2028 by decide] at hN2
  have hP : (VkSsiWordSlots polysPtr (4 * 12 + 4 * (pCap - 12)) ⋆
      (VkSsiWordSlots numsPtr (676 * 12) ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆ F)) m := by
    rw [show 4 * 12 + 4 * (pCap - 12) = 4 * pCap by omega]; exact fperm% hN2
  have hP2 := vkSsiWordSlots_split_sep hP
  rw [show 8 * (4 * 12) = 32 * 12 by decide] at hP2
  exact fperm% hP2

private theorem vkSsi_proj_split_k {numsPtr polysPtr : BitVec 64} {k : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hk : k < 12)
    (hm : (VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * k)) (4 * (12 - k)) ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) (676 * (12 - k)) ⋆ F) m) :
    (VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * k)) 4 ⋆
     VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * (k + 1))) (4 * (12 - (k + 1))) ⋆
     VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) 676 ⋆
     VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * (169 * (k + 1))))
       (676 * (12 - (k + 1))) ⋆ F) m := by
  have hP : (VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * k)) (4 + 4 * (12 - (k + 1))) ⋆
      (VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) (676 * (12 - k)) ⋆ F)) m := by
    rw [show 4 + 4 * (12 - (k + 1)) = 4 * (12 - k) by omega]; exact fperm% hm
  have hP2 := vkSsiWordSlots_split_sep hP
  rw [vkSsi_bv64_add_ofNat, show 32 * k + 8 * 4 = 32 * (k + 1) by omega] at hP2
  have hN : (VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * (169 * k)))
      (676 + 676 * (12 - (k + 1))) ⋆
      (VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * k)) 4 ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * (k + 1))) (4 * (12 - (k + 1))) ⋆ F)) m := by
    rw [show 676 + 676 * (12 - (k + 1)) = 676 * (12 - k) by omega]; exact fperm% hP2
  have hN2 := vkSsiWordSlots_split_sep hN
  rw [vkSsi_bv64_add_ofNat, show 32 * (169 * k) + 8 * 676 = 32 * (169 * (k + 1)) by omega] at hN2
  exact fperm% hN2

private theorem vkSsi_proj_wire_addrs (numsPtr polysPtr kBv : BitVec 64) (hk : kBv.toNat < 12) :
    polysPtr + kBv * (32 : BitVec 64) = polysPtr + BitVec.ofNat 64 (32 * kBv.toNat) ∧
    numsPtr + (kBv * (169 : BitVec 64)) * (32 : BitVec 64) =
      numsPtr + BitVec.ofNat 64 (32 * (169 * kBv.toNat)) := by
  constructor
  · congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (32 : BitVec 64).toNat = 32 from rfl,
      Nat.mul_comm]
  · congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_ofNat,
      show (169 : BitVec 64).toNat = 169 from rfl, show (32 : BitVec 64).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (by omega : kBv.toNat * 169 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem vkSsi_wp_proj_store_zero_info {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {m : Mem 64} {infoPtr w0 w1 w2 w3 : BitVec 64} {oLu oLv : Nat} {F : Mem 64 → Prop}
    (hZeroDim : oLu = 0 ∨ oLv = 0) (hm : (array64 infoPtr [w0, w1, w2, w3] ⋆ F) m)
    (hDone : ∀ m', (VkSsiProjResultAt infoPtr (vkSsiProjResultOfDims oLu oLv) ⋆ F) m' →
      Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.store (t := i64) (Arg.imm 1) (Arg.var infoPtr)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var infoPtr, Arg.imm 8, ()) } fun p1 =>
         Expr.store (t := i64) (Arg.imm 0) (Arg.var p1.fst)
           (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var infoPtr, Arg.imm 16, ()) } fun p2 =>
            Expr.store (t := i64) (Arg.imm 0) (Arg.var p2.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var infoPtr, Arg.imm 24, ()) } fun p3 =>
               Expr.store (t := i64) (Arg.imm 0) (Arg.var p3.fst)
                 (Expr.ret (Arg.imm 1, ())))))) m := by
  obtain ⟨ok0, mS1⟩ := store_array64 (1 : BitVec 64) (i := 0) (by simp) hm
  simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at ok0 mS1; refine ⟨ok0, ?_⟩
  apply vkSsi_wp_add64
  obtain ⟨ok1, mS2⟩ := store_array64 (0 : BitVec 64) (i := 1) (by simp) mS1
  simp only [List.set_cons_succ, List.set_cons_zero] at ok1 mS2; refine ⟨ok1, ?_⟩
  apply vkSsi_wp_add64
  obtain ⟨ok2, mS3⟩ := store_array64 (0 : BitVec 64) (i := 2) (by simp) mS2
  simp only [List.set_cons_succ, List.set_cons_zero] at ok2 mS3; refine ⟨ok2, ?_⟩
  apply vkSsi_wp_add64
  obtain ⟨ok3, mS4⟩ := store_array64 (0 : BitVec 64) (i := 3) (by simp) mS3
  simp only [List.set_cons_succ, List.set_cons_zero] at ok3 mS4; refine ⟨ok3, ?_⟩
  have hResEq : [(1 : BitVec 64), 0, 0, 0] =
      vkSsiProjResultWords (vkSsiProjResultOfDims oLu oLv) := by
    simp only [vkSsiProjResultWords, vkSsiProjResultOfDims, vkSsiClassifyCurve,
      vkSsiProjDegU, vkSsiProjDegV, vkSsiProjFlags, hZeroDim, ↓reduceIte]; rfl
  rw [hResEq] at mS4; exact hDone _ mS4

/-- 12. [Tier 1, EXPORT] `brep_vkssi_project_pair_to_chart` exact 25-pair SSI projection WP. -/
public theorem brep_vkssi_project_pair_to_chart_wp (Γ : Env)
    (hCheck : Γ.Has "brep_vkssi_check_surf" brepVkSsiCheckSurfSpec)
    (hChart : Γ.Has "brep_vkssi_build_chart_polys" brepVkSsiBuildChartPolysSpec)
    (hImpl : Γ.Has "brep_vkssi_eval_implicit_poly" brepVkSsiEvalImplicitPolySpec) :
    ∀ xs m Q X, brepVkSsiProjectPairToChartSpec xs m Q X →
      Func.wp Γ brep_vkssi_project_pair_to_chart.body xs m Q X := by
  dsimp [brep_vkssi_project_pair_to_chart]
  rintro ⟨arenaPtr, saPtr, sbPtr, outPtr, infoPtr, scrPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ3⟩ | ⟨hArNe, hSaNe, hSbNe, hOutNe, hInfNe, hScrNe,
      limbsPtr, tmpPtr, outCPtr, outSu, st, sa, sb, R,
      hLimNe, hTmpNe, hOCNe, hm0, hRoR, hQ⟩)
  · unfold Func.wp brep_vkssi_project_pair_to_chart_body
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hQ3
    intro h1; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hQ3
    intro h2; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hQ3
    intro h3; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hQ3
    intro h4; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hQ3
    intro h5; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hQ3
    intro h6; exfalso; simp only [CmpOp.evalBits, Arg.val] at h1 h2 h3 h4 h5 h6
    rcases hNull with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact of_decide_eq_false h1 rfl | exact of_decide_eq_false h2 rfl
            | exact of_decide_eq_false h3 rfl | exact of_decide_eq_false h4 rfl
            | exact of_decide_eq_false h5 rfl | exact of_decide_eq_false h6 rfl
  · obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
    have hmEq : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
        VkSsiPoly2BufSlot outPtr outCPtr outSu ⋆
        VkSsiWordSlots infoPtr 4 ⋆ VkSsiProjScrAt scrPtr ⋆ Eq mR) m :=
      fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR) m)
    obtain ⟨hwf0, hArOpen⟩ := vkSsiArenaLimbsAt_open
      (fperm% [VkSsiArenaAt] hmEq : (VkSsiArenaLimbsAt _ _ _ _ ⋆ _) m)
    obtain ⟨hLdLim, _, _, hLdTmp⟩ :=
      vkSsiArenaHdr_loads (fperm% hArOpen : (array64 arenaPtr _ ⋆ _) m)
    obtain ⟨mO, mFO, huO, hdjO, ⟨oldLu, oldLv, houtSuLe, hOArr⟩, hFO⟩ :=
      sep_iff.mp (fperm% hmEq : (VkSsiPoly2BufSlot outPtr outCPtr outSu ⋆ _) m)
    have hO1 : (array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆ _) m :=
      fperm% (sep_iff.mpr ⟨mO, mFO, huO, hdjO, hOArr, hFO⟩ : ((_ ⋆ _) ⋆ _) m)
    have hLdOutC : loadVal m i64 outPtr = some outCPtr := by
      simpa using loadVal_array64 (i := 0) (by simp) hO1
    have hLdOutSu : loadVal m i64 (outPtr + (24 : BitVec 64)) = some (BitVec.ofNat 64 outSu) :=
      loadVal_array64 (i := 3) (by simp) hO1
    obtain ⟨mS, mFS, huS, hdjS, ⟨numsPtr, polysPtr, nCap, pCap, hnLo, hnHi, hpLo, hpHi, hSArr⟩,
      hFS⟩ := sep_iff.mp (fperm% hmEq : (VkSsiProjScrAt scrPtr ⋆ _) m)
    have hSOpen : (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
        VkSsiWordSlots numsPtr (4 * nCap) ⋆ VkSsiWordSlots polysPtr (4 * pCap) ⋆
        VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiPoly2BufSlot outPtr outCPtr outSu ⋆
        VkSsiWordSlots infoPtr 4 ⋆ Eq mR) m :=
      fperm% (sep_iff.mpr ⟨mS, mFS, huS, hdjS, hSArr, hFS⟩ : ((_ ⋆ _) ⋆ _) m)
    have hScrH : (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr,
        BitVec.ofNat 64 pCap] ⋆ _) m := fperm% hSOpen
    have hLdNums : loadVal m i64 scrPtr = some numsPtr := by
      simpa using loadVal_array64 (i := 0) (by simp) hScrH
    have hLdNCap : loadVal m i64 (scrPtr + (8 : BitVec 64)) = some (BitVec.ofNat 64 nCap) :=
      loadVal_array64 (i := 1) (by simp) hScrH
    have hLdPolys : loadVal m i64 (scrPtr + (16 : BitVec 64)) = some polysPtr :=
      loadVal_array64 (i := 2) (by simp) hScrH
    have hLdPCap : loadVal m i64 (scrPtr + (24 : BitVec 64)) = some (BitVec.ofNat 64 pCap) :=
      loadVal_array64 (i := 3) (by simp) hScrH
    have hFail3 : Q (3#64, ()) m :=
      hQ 3#64 st m (Or.inr (Or.inl rfl)) hwf0 (vkSsiArenaExtends_refl st)
        (fun hc => by cases hc) (fun _ => hm0)
    have hFail5 : Q (5#64, ()) m :=
      hQ 5#64 st m (Or.inr (Or.inr (Or.inl rfl))) hwf0 (vkSsiArenaExtends_refl st)
        (fun hc => by cases hc) (fun _ => hm0)
    unfold Func.wp brep_vkssi_project_pair_to_chart_body
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hFail3
    intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hFail3
    intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hFail3
    intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hFail3
    intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hFail3
    intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hFail3
    intro _; apply vkSsi_wp_load64 hLdLim; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; exact hFail3
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdTmp; apply vkSsi_wp_cmp64
    apply vkSsi_wp_jnz; · intro _; exact hFail3
    intro _; apply vkSsi_wp_load64 hLdOutC; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; exact hFail3
    intro _; apply vkSsi_wp_load64 hLdNums; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; exact hFail3
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdPolys; apply vkSsi_wp_cmp64
    apply vkSsi_wp_jnz; · intro _; exact hFail3
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOutSu; apply vkSsi_wp_cmp64
    apply vkSsi_wp_jnz; · intro _; exact hFail5
    intro hOutSuEq13
    have houtSu13 : outSu = 13 := by
      simp only [CmpOp.evalBits, Arg.val] at hOutSuEq13
      have h := congrArg BitVec.toNat (Classical.byContradiction (of_decide_eq_false hOutSuEq13))
      rw [vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)] at h; exact h
    subst houtSu13
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdNCap; apply vkSsi_wp_cmp64
    apply vkSsi_wp_jnz; · intro _; exact hFail5
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdPCap; apply vkSsi_wp_cmp64
    apply vkSsi_wp_jnz; · intro _; exact hFail5
    intro _
    obtain ⟨hRoSa, hRoSb⟩ := hRoR mR hRm
    apply wp_call_of_spec; apply hCheck
    dsimp only [vals, Arg.val, brepVkSsiCheckSurfSpec]
    refine Or.inr ⟨hSaNe, sa, vkSsiSurfRoAt_lift_eq (fperm% hmEq) hRoSa, fun rcA hrcA => ?_⟩
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hFail3
    intro hAOk
    have hValSa : VkSsiSurfValid sa := by
      simp only [CmpOp.evalBits, Arg.val] at hAOk
      have h1 : rcA = 1#64 := Classical.byContradiction (of_decide_eq_false hAOk)
      exact hrcA.elim (fun h => h.2) (fun h => absurd (h.1.symm.trans h1) (by decide))
    apply wp_call_of_spec; apply hCheck
    dsimp only [vals, Arg.val, brepVkSsiCheckSurfSpec]
    refine Or.inr ⟨hSbNe, sb, vkSsiSurfRoAt_lift_eq (fperm% hmEq) hRoSb, fun rcB hrcB => ?_⟩
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hFail3
    intro hBOk
    have hValSb : VkSsiSurfValid sb := by
      simp only [CmpOp.evalBits, Arg.val] at hBOk
      have h1 : rcB = 1#64 := Classical.byContradiction (of_decide_eq_false hBOk)
      exact hrcB.elim (fun h => h.2) (fun h => absurd (h.1.symm.trans h1) (by decide))
    have hSplitScr := vkSsi_proj_split_scr hnLo hpLo (fperm% hSOpen)
    floop_inv
      (inv := fun (kBv, ()) ml =>
        kBv.toNat ≤ 12 ∧
        (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
         (List.range kBv.toNat).foldr (fun i acc =>
           let pI := polysPtr + BitVec.ofNat 64 (32 * i)
           let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
           VkSsiPoly2BufSlot pI cI 13 ⋆ acc) emp ⋆
         VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * (169 * kBv.toNat)))
           (676 * (12 - kBv.toNat)) ⋆
         VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * kBv.toNat))
           (4 * (12 - kBv.toNat)) ⋆
         VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
         VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆
         VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiPoly2BufSlot outPtr outCPtr 13 ⋆
         VkSsiWordSlots infoPtr 4 ⋆ Eq mR) ml)
      (μ := fun (kBv, ()) => 12 - kBv.toNat)
    · fjump
      refine ⟨Nat.zero_le _, ?_⟩
      simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.range_zero, List.foldr_nil,
        Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
      exact fperm% hSplitScr
    rename_i kBv ml ihK hkLe hmK
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hKLt
      have hkLt : kBv.toNat < 12 := by
        simp only [CmpOp.evalBits, Arg.val] at hKLt
        have h := vkSsi_ult_true hKLt; rwa [show (12 : BitVec 64).toNat = 12 from rfl] at h
      have hLdN' : loadVal ml i64 scrPtr = some numsPtr := by
        simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmK : (array64 scrPtr _ ⋆ _) ml)
      have hLdP' : loadVal ml i64 (scrPtr + (16 : BitVec 64)) = some polysPtr :=
        loadVal_array64 (i := 2) (by simp) (fperm% hmK : (array64 scrPtr _ ⋆ _) ml)
      have hSpN2 := vkSsi_proj_split_k hkLt (fperm% hmK)
      obtain ⟨mP4, mR4, hu4, hdj4, ⟨ws4, hlen4, ha4⟩, hR4⟩ := sep_iff.mp
        (fperm% hSpN2 : (VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * kBv.toNat)) 4 ⋆ _) ml)
      have hA4 := sep_iff.mpr ⟨mP4, mR4, hu4, hdj4, ha4, hR4⟩
      obtain ⟨hAddrP, hAddrN⟩ := vkSsi_proj_wire_addrs numsPtr polysPtr kBv hkLt
      apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdP'; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
      apply vkSsi_wp_load64 hLdN'; apply vkSsi_wp_mul64; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
      dsimp only [Arg.val]; rw [hAddrP, hAddrN]
      apply vkSsi_wp_store_arr64_0 (by omega) hA4; intro m1 hm1
      have hLdP1 : loadVal m1 i64 (scrPtr + (16 : BitVec 64)) = some polysPtr :=
        loadVal_array64 (i := 2) (by simp) (fperm% hm1 : (array64 scrPtr _ ⋆ _) m1)
      apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdP1; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
      apply vkSsi_wp_add64; dsimp only [Arg.val]; rw [hAddrP]
      apply vkSsi_wp_store_arr64 (i := 1) (off := 8#64) (by simp [hlen4]) (by decide) hm1
      intro m2 hm2
      have hLdP2 : loadVal m2 i64 (scrPtr + (16 : BitVec 64)) = some polysPtr :=
        loadVal_array64 (i := 2) (by simp) (fperm% hm2 : (array64 scrPtr _ ⋆ _) m2)
      apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdP2; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
      apply vkSsi_wp_add64; dsimp only [Arg.val]; rw [hAddrP]
      apply vkSsi_wp_store_arr64 (i := 2) (off := 16#64) (by simp [hlen4]) (by decide) hm2
      intro m3 hm3
      have hLdP3 : loadVal m3 i64 (scrPtr + (16 : BitVec 64)) = some polysPtr :=
        loadVal_array64 (i := 2) (by simp) (fperm% hm3 : (array64 scrPtr _ ⋆ _) m3)
      apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdP3; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
      apply vkSsi_wp_add64; dsimp only [Arg.val]; rw [hAddrP]
      apply vkSsi_wp_store_arr64 (i := 3) (off := 24#64) (by simp [hlen4]) (by decide) hm3
      intro m4 hm4; dsimp only [Arg.val] at hm4
      let cK := numsPtr + BitVec.ofNat 64 (32 * (169 * kBv.toNat))
      have hWsEq : (((ws4.set 0 cK).set 1 0).set 2 0).set 3 13 =
          [cK, (0 : BitVec 64), (0 : BitVec 64), (13 : BitVec 64)] := by
        match ws4, hlen4 with | [_, _, _, _], _ => rfl
      rw [hWsEq] at hm4
      have hWired := vkSsi_proj_wire_step (fperm% hm4)
      have hk1 := vkSsi_bv64_add1_toNat (x := kBv) (by omega)
      apply vkSsi_wp_add64; apply vkSsi_wp_jump
      exact ihK (kBv + 1#64, ()) m4 (by dsimp only; omega)
        ⟨by dsimp only; omega, by dsimp only; rw [hk1]; exact fperm% hWired⟩
    intro hKGe
    have hkEq : kBv.toNat = 12 := by
      simp only [CmpOp.evalBits, Arg.val] at hKGe
      have := vkSsi_ult_false hKGe; rw [show (12 : BitVec 64).toNat = 12 from rfl] at this; omega
    simp only [hkEq, Nat.sub_self, Nat.mul_zero, vkSsiWordSlots_zero] at hmK
    have hWired0 : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
        VkSsiProjScrSlotsAt scrPtr st (fun _ => none) ⋆
        VkSsiPoly2BufSlot outPtr outCPtr 13 ⋆ VkSsiWordSlots infoPtr 4 ⋆ Eq mR) ml := by
      have hEqM0 : (List.range 12).foldr (fun i acc =>
            vkSsiScrSlotPred numsPtr polysPtr st (fun _ => none) i ⋆ acc) emp =
          (List.range 12).foldr (fun i acc =>
            let pI := polysPtr + BitVec.ofNat 64 (32 * i)
            let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
            VkSsiPoly2BufSlot pI cI 13 ⋆ acc) emp := rfl
      have hCl := vkSsiProjScr_close_open (slots := fun _ => none) hnLo hnHi hpLo hpHi
        (by rw [hEqM0]; exact fperm% hmK)
      exact fperm% hCl
    apply wp_call_of_spec; apply hChart
    dsimp only [vals, Arg.val, brepVkSsiBuildChartPolysSpec]
    refine ⟨limbsPtr, tmpPtr, st, sa,
      VkSsiPoly2BufSlot outPtr outCPtr 13 ⋆ VkSsiWordSlots infoPtr 4 ⋆ Eq mR,
      hValSa, fperm% hWired0, fun _ hmR => vkSsiSurfRoAt_lift_eq (fperm% hmR) hRoSa,
      fun rc1 st1 m1 hrc1 hwf1 hext1 hOk1 hCap1 => ?_⟩
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hne
      rcases hrc1 with rfl | rfl
      · simp [CmpOp.evalBits] at hne
      · apply vkSsi_wp_ret1
        exact hQ 5#64 st1 m1 (Or.inr (Or.inr (Or.inl rfl))) hwf1 hext1
          (fun hc => by cases hc) (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% (hCap1 rfl)))
    intro heq1
    simp only [CmpOp.evalBits, Arg.val] at heq1
    have hrc1Ok : rc1 = 1#64 := Classical.byContradiction (of_decide_eq_false heq1)
    subst hrc1Ok
    obtain ⟨lu0, lv0, lu1, lv1, lu2, lv2, lu3, lv3, p0, p1, p2, p3, hChartEv, hm1⟩ := hOk1 rfl
    apply wp_call_of_spec; apply hImpl
    dsimp only [vals, Arg.val, brepVkSsiEvalImplicitPolySpec]
    refine ⟨limbsPtr, tmpPtr, outCPtr, st1, sb,
      lu0, lv0, lu1, lv1, lu2, lv2, lu3, lv3, p0, p1, p2, p3,
      VkSsiWordSlots infoPtr 4 ⋆ Eq mR,
      hValSb, fperm% hm1, fun _ hmR => vkSsiSurfRoAt_lift_eq (fperm% hmR) hRoSb,
      fun rc2 st2 m2 hrc2 hwf2 hext2 hOk2 hCap2 => ?_⟩
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hne
      rcases hrc2 with rfl | rfl
      · simp [CmpOp.evalBits] at hne
      · apply vkSsi_wp_ret1
        exact hQ 5#64 st2 m2 (Or.inr (Or.inr (Or.inl rfl))) hwf2
          (vkSsiArenaExtends_trans hext1 hext2) (fun hc => by cases hc)
          (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% (hCap2 rfl)))
    intro heq2
    simp only [CmpOp.evalBits, Arg.val] at heq2
    have hrc2Ok : rc2 = 1#64 := Classical.byContradiction (of_decide_eq_false heq2)
    subst hrc2Ok
    obtain ⟨oLu, oLv, polyOut, hTrimOut, hImplEv, hm2⟩ := hOk2 rfl
    have hProjEv : ∀ u v : CReal,
        vkAlgEvalPoly2Real polyOut u v = vkSsiProjectEvalReal sa sb u v := fun u v => by
      have hCh := hChartEv u v
      have h0 : vkAlgEvalPoly2Real p0 u v = (vkSsiChartHomReal sa u v).1 := congrArg Prod.fst hCh
      have h1 : vkAlgEvalPoly2Real p1 u v = (vkSsiChartHomReal sa u v).2.1 :=
        congrArg (fun t => t.2.1) hCh
      have h2 : vkAlgEvalPoly2Real p2 u v = (vkSsiChartHomReal sa u v).2.2.1 :=
        congrArg (fun t => t.2.2.1) hCh
      have h3 : vkAlgEvalPoly2Real p3 u v = (vkSsiChartHomReal sa u v).2.2.2 :=
        congrArg (fun t => t.2.2.2) hCh
      rw [hImplEv u v, h0, h1, h2, h3]; exact vkSsi_evalImplicitOfHomReal_chart sa sb u v
    have hProjIff : ∀ u v : CReal,
        vkAlgEvalPoly2Real polyOut u v = (0 : CReal) ↔
          vkSsiImplicitReal sb (vkSsiChartPtReal sa u v) = (0 : CReal) := fun u v => by
      rw [hProjEv u v]; exact vkSsi_implicit_curve_exact sa sb hValSa hValSb u v
    obtain ⟨mO2, mF2, huO2, hdjO2, ⟨_, hLuLe13, _, hLvLe13, _, _, _, _, haO2⟩, hFO2⟩ :=
      sep_iff.mp (fperm% hm2 : (VkSsiPoly2BufAt outPtr outCPtr 13 st2 oLu oLv polyOut ⋆ _) m2)
    have hOHdr : (array64 outPtr [outCPtr, BitVec.ofNat 64 oLu, BitVec.ofNat 64 oLv,
        BitVec.ofNat 64 13] ⋆ _) m2 :=
      fperm% (sep_iff.mpr ⟨mO2, mF2, huO2, hdjO2, haO2, hFO2⟩ : ((_ ⋆ _) ⋆ _) m2)
    obtain ⟨_, hldLu, hldLv, _⟩ := vkSsi_poly2_hdr_loads hOHdr
    have hoLuBv : (BitVec.ofNat 64 oLu).toNat = oLu :=
      vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)
    have hoLvBv : (BitVec.ofNat 64 oLv).toNat = oLv :=
      vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)
    have hDone : ∀ mF, (VkSsiProjResultAt infoPtr (vkSsiProjResultOfDims oLu oLv) ⋆
        (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st2 ⋆
         VkSsiProjScrAt scrPtr ⋆
         VkSsiPoly2BufAt outPtr outCPtr 13 st2 oLu oLv polyOut ⋆ Eq mR)) mF →
        Q (1#64, ()) mF := fun mF hmF =>
      hQ 1#64 st2 mF (Or.inl rfl) hwf2 (vkSsiArenaExtends_trans hext1 hext2)
        (fun _ => ⟨hValSa, hValSb, rfl, oLu, oLv, polyOut, hTrimOut, hProjEv, hProjIff,
          vkSsi_sep_eq_to_pred hRm (fperm% hmF)⟩) (fun hc => absurd rfl hc)
    obtain ⟨mI, mFI, huI, hdjI, ⟨wsI, hlenI, haI⟩, hFI⟩ :=
      sep_iff.mp (fperm% hm2 : (VkSsiWordSlots infoPtr 4 ⋆ _) m2)
    match wsI, hlenI, haI with
    | [w0, w1, w2, w3], _, haI =>
      have hm2Arr : (array64 infoPtr [w0, w1, w2, w3] ⋆
          (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st2 ⋆
           VkSsiProjScrAt scrPtr ⋆
           VkSsiPoly2BufAt outPtr outCPtr 13 st2 oLu oLv polyOut ⋆ Eq mR)) m2 :=
        fperm% (sep_iff.mpr ⟨mI, mFI, huI, hdjI, haI, hFI⟩ : (array64 infoPtr _ ⋆ _) m2)
      apply vkSsi_wp_add64; apply vkSsi_wp_load64 hldLu
      apply vkSsi_wp_add64; apply vkSsi_wp_load64 hldLv
      apply wp_join_group (ts := []) (P := fun () mlC => mlC = m2 ∧ (oLu = 0 ∨ oLv = 0))
      · rintro _Jc ⟨⟩ mlC ⟨rfl, hZeroDim⟩
        apply vkSsi_wp_blk; exact vkSsi_wp_proj_store_zero_info hZeroDim hm2Arr hDone
      · intro Jc hJc
        apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro hLu0
          simp only [CmpOp.evalBits, Arg.val] at hLu0
          have h0 : oLu = 0 := by
            have h := congrArg BitVec.toNat (of_decide_eq_true hLu0); rwa [hoLuBv] at h
          apply vkSsi_wp_jump; exact hJc () m2 ⟨rfl, Or.inl h0⟩
        intro hLuNe
        have hoLuPos : 0 < oLu := by
          simp only [CmpOp.evalBits, Arg.val] at hLuNe
          have h : BitVec.ofNat 64 oLu ≠ 0#64 := of_decide_eq_false hLuNe
          cases oLu with | zero => exact absurd rfl h | succ _ => omega
        apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro hLv0
          simp only [CmpOp.evalBits, Arg.val] at hLv0
          have h0 : oLv = 0 := by
            have h := congrArg BitVec.toNat (of_decide_eq_true hLv0); rwa [hoLvBv] at h
          apply vkSsi_wp_jump; exact hJc () m2 ⟨rfl, Or.inr h0⟩
        intro hLvNe
        have hoLvPos : 0 < oLv := by
          simp only [CmpOp.evalBits, Arg.val] at hLvNe
          have h : BitVec.ofNat 64 oLv ≠ 0#64 := of_decide_eq_false hLvNe
          cases oLv with | zero => exact absurd rfl h | succ _ => omega
        have hduTo : (BitVec.ofNat 64 oLu - 1#64).toNat = oLu - 1 := by
          rw [vkSsi_bv64_sub1_toNat (by omega), hoLuBv]
        have hdvTo : (BitVec.ofNat 64 oLv - 1#64).toNat = oLv - 1 := by
          rw [vkSsi_bv64_sub1_toNat (by omega), hoLvBv]
        let bidegN := if oLu - 1 ≤ oLv - 1 then oLv - 1 else oLu - 1
        have hClsInfo := vkSsi_proj_classify_of_bideg hoLuPos hoLvPos
        apply vkSsi_wp_sub64; apply vkSsi_wp_sub64
        apply wp_join_group (ts := [i64]) (P := fun (bidegBv, ()) mlB =>
          mlB = m2 ∧ bidegBv.toNat = bidegN)
        · rintro _Jb ⟨bidegBv, ⟨⟩⟩ mlB ⟨rfl, hBdEq⟩
          apply vkSsi_wp_blk; apply vkSsi_wp_add64
          apply vkSsi_wp_store_arr64 (i := 1) (off := 8#64) (by simp) (by decide) hm2Arr
          intro mS1 hmS1
          simp only [List.set_cons_succ, List.set_cons_zero] at hmS1
          apply vkSsi_wp_add64
          apply vkSsi_wp_store_arr64 (i := 2) (off := 16#64) (by simp) (by decide) hmS1
          intro mS2 hmS2
          simp only [List.set_cons_succ, List.set_cons_zero] at hmS2
          dsimp only [Arg.val] at hmS2
          let PostE := fun () mlE =>
            (VkSsiProjResultAt infoPtr (vkSsiProjResultOfDims oLu oLv) ⋆
             (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st2 ⋆
              VkSsiProjScrAt scrPtr ⋆
              VkSsiPoly2BufAt outPtr outCPtr 13 st2 oLu oLv polyOut ⋆ Eq mR)) mlE
          apply wp_join_group (ts := []) (P := PostE)
          · rintro _Je ⟨⟩ mlE hmE; apply vkSsi_wp_blk; apply vkSsi_wp_ret1; exact hDone mlE hmE
          · intro Je hJe
            apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
            · intro hBd0
              have hb0 : bidegN = 0 := by
                simp only [CmpOp.evalBits, Arg.val] at hBd0
                have h := congrArg BitVec.toNat (of_decide_eq_true hBd0)
                rw [show (0 : BitVec 64).toNat = 0 from rfl] at h; omega
              refine vkSsi_wp_store_info_pair_arr hmS2 (fun m' hm' => ?_)
              dsimp only [Arg.val] at hm'
              have ⟨hC, hF⟩ := hClsInfo.1 hb0
              have hEq := vkSsi_proj_info_eq hoLuPos hoLvPos hLuLe13 hLvLe13 hC.symm hF.symm
              change (array64 infoPtr [BitVec.ofNat 64 0, BitVec.ofNat 64 oLu - 1,
                BitVec.ofNat 64 oLv - 1, BitVec.ofNat 64 0] ⋆ _) m' at hm'
              rw [hEq] at hm'; exact hJe () m' hm'
            intro hBdNe0
            have hbPos : 0 < bidegN := by
              simp only [CmpOp.evalBits, Arg.val] at hBdNe0
              have h : bidegBv ≠ 0#64 := of_decide_eq_false hBdNe0
              exact Nat.pos_of_ne_zero (fun hz => h (BitVec.eq_of_toNat_eq
                (by rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega)))
            apply wp_join_group (ts := []) (P := PostE)
            · rintro _ ⟨⟩ mlE hmE; apply vkSsi_wp_blk; apply vkSsi_wp_jump; exact hJe () mlE hmE
            · intro Je2 hJe2
              apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
              · intro hBdLe2
                have hbLe2 : bidegN ≤ 2 := by
                  simp only [CmpOp.evalBits, Arg.val] at hBdLe2
                  have h := vkSsi_ule_true hBdLe2
                  rw [show (2 : BitVec 64).toNat = 2 from rfl] at h; omega
                apply vkSsi_wp_store_arr64_0 (by simp) hmS2; intro mE1 hmE1
                simp only [List.set_cons_zero] at hmE1
                apply wp_join_group (ts := [i64]) (P := fun (flBv, ()) mlF =>
                  mlF = mE1 ∧ flBv = BitVec.ofNat 64 (vkSsiProjFlags oLu oLv))
                · rintro _Jf ⟨flBv, ⟨⟩⟩ mlF ⟨rfl, hFlEq⟩
                  apply vkSsi_wp_blk; apply vkSsi_wp_add64
                  apply vkSsi_wp_store_arr64 (i := 3) (off := 24#64) (by simp) (by decide) hmE1
                  intro mE2 hmE2
                  simp only [List.set_cons_succ, List.set_cons_zero] at hmE2
                  dsimp only [Arg.val] at hmE2; rw [hFlEq] at hmE2
                  have hEq := vkSsi_proj_info_eq hoLuPos hoLvPos hLuLe13 hLvLe13
                    (hClsInfo.2.1 hbPos hbLe2).1.symm rfl
                  change (array64 infoPtr [BitVec.ofNat 64 2, BitVec.ofNat 64 oLu - 1,
                    BitVec.ofNat 64 oLv - 1, BitVec.ofNat 64 (vkSsiProjFlags oLu oLv)] ⋆ _) mE2
                    at hmE2
                  rw [hEq] at hmE2; apply vkSsi_wp_jump; exact hJe2 () mE2 hmE2
                · intro Jf hJf
                  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                  · intro hGe2
                    have hbGe2 : 2 ≤ bidegN := by
                      have h := vkSsi_uge_true (by simpa [CmpOp.evalBits] using hGe2)
                      rw [show (2#64 : BitVec 64).toNat = 2 from rfl] at h; omega
                    apply vkSsi_wp_jump; refine hJf _ mE1 ⟨rfl, ?_⟩
                    rw [(hClsInfo.2.1 hbPos hbLe2).2.1 hbGe2]; rfl
                  · intro hLt2
                    have hbEq1 : bidegN = 1 := by
                      have h := vkSsi_uge_false (by simpa [CmpOp.evalBits] using hLt2)
                      rw [show (2#64 : BitVec 64).toNat = 2 from rfl] at h; omega
                    apply vkSsi_wp_jump; refine hJf _ mE1 ⟨rfl, ?_⟩
                    rw [(hClsInfo.2.1 hbPos hbLe2).2.2 hbEq1]; rfl
              intro hBdGt2
              have hbGt2 : 2 < bidegN := by
                simp only [CmpOp.evalBits, Arg.val] at hBdGt2
                have h := vkSsi_ule_false hBdGt2
                rw [show (2 : BitVec 64).toNat = 2 from rfl] at h; omega
              apply wp_join_group (ts := []) (P := PostE)
              · rintro _ ⟨⟩ mlE hmE; apply vkSsi_wp_blk; apply vkSsi_wp_jump; exact hJe2 () mlE hmE
              · intro Je3 hJe3
                apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                · intro hBdLe4
                  have hbLe4 : bidegN ≤ 4 := by
                    simp only [CmpOp.evalBits, Arg.val] at hBdLe4
                    have h := vkSsi_ule_true hBdLe4
                    rw [show (4 : BitVec 64).toNat = 4 from rfl] at h; omega
                  refine vkSsi_wp_store_info_pair_arr hmS2 (fun m' hm' => ?_)
                  dsimp only [Arg.val] at hm'
                  have ⟨hC, hF⟩ := hClsInfo.2.2.1 hbGt2 hbLe4
                  have hEq := vkSsi_proj_info_eq hoLuPos hoLvPos hLuLe13 hLvLe13 hC.symm hF.symm
                  change (array64 infoPtr [BitVec.ofNat 64 3, BitVec.ofNat 64 oLu - 1,
                    BitVec.ofNat 64 oLv - 1, BitVec.ofNat 64 3] ⋆ _) m' at hm'
                  rw [hEq] at hm'; exact hJe3 () m' hm'
                · intro hBdGt4
                  have hbGt4 : 4 < bidegN := by
                    simp only [CmpOp.evalBits, Arg.val] at hBdGt4
                    have h := vkSsi_ule_false hBdGt4
                    rw [show (4 : BitVec 64).toNat = 4 from rfl] at h; omega
                  refine vkSsi_wp_store_info_pair_arr hmS2 (fun m' hm' => ?_)
                  dsimp only [Arg.val] at hm'
                  have ⟨hC, hF⟩ := hClsInfo.2.2.2 hbGt4
                  have hEq := vkSsi_proj_info_eq hoLuPos hoLvPos hLuLe13 hLvLe13 hC.symm hF.symm
                  change (array64 infoPtr [BitVec.ofNat 64 4, BitVec.ofNat 64 oLu - 1,
                    BitVec.ofNat 64 oLv - 1, BitVec.ofNat 64 3] ⋆ _) m' at hm'
                  rw [hEq] at hm'; exact hJe3 () m' hm'
        · intro Jb hJb
          apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro hGe
            have hduGe : oLv - 1 ≤ oLu - 1 := by
              have h := vkSsi_uge_true (by simpa [CmpOp.evalBits] using hGe)
              rwa [hduTo, hdvTo] at h
            apply vkSsi_wp_jump
            exact hJb _ m2 ⟨rfl, by
              dsimp only [Arg.val, bidegN]
              rw [show (1 : BitVec 64) = 1#64 from rfl, hduTo]; split <;> omega⟩
          · intro hLt
            have hduLt : oLu - 1 < oLv - 1 := by
              have h := vkSsi_uge_false (by simpa [CmpOp.evalBits] using hLt)
              rwa [hduTo, hdvTo] at h
            apply vkSsi_wp_jump
            exact hJb _ m2 ⟨rfl, by
              dsimp only [Arg.val, bidegN]
              rw [show (1 : BitVec 64) = 1#64 from rfl, hdvTo]; split <;> omega⟩

#assert_std3 brep_vkssi_build_local_chart_wp
#assert_std3 brep_vkssi_build_chart_polys_wp
#assert_std3 brep_vkssi_eval_local_lin_wp
#assert_std3 brep_vkssi_eval_implicit_poly_wp
#assert_std3 brep_vkssi_project_pair_to_chart_wp

end LeanQbe.T.Examples.BRep.Proofs
