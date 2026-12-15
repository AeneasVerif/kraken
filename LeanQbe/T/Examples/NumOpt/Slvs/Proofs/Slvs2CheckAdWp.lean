/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.Slvs2CheckSpecs
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2CheckHelpers
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2Wire
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2TrigMath
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckHelpers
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
import Init.Omega
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Slvs.Proofs.Slvs2CheckAdWp`: FrameCalc V2.10 WPs for 13-Op Forward-Mode Slope AD

Verifies all `4` forward-mode 2-point interval-slope AD functions of `slvs2KrawczykMod`
(`slvs2_ad_trig_node`, `slvs2_ad_node`, `slvs2_ad_column`, `slvs2_ad_jacobian`) covering all
`13` opcodes (`CONST..SQUARE` + `SIN`, `COS`, `ASIN`, `ACOS`), producing `Slvs2DagStrictValIvOk`
and `Slvs2DagSlopeIvOk` (`<= std3`, `0 sorry`, zero `bv_omega`, zero `sep_ac`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2AdWp

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Ref
open LeanQbe.T.Examples.NumOpt.Slvs.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Src.Slvs2KrawczykCheck
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Helpers
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2Helpers
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Join, Pointer, Scratch-Memory & 13-Op 2-Point Slope Helpers -/

private theorem wp_join0_jump {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {α : Type _} {Inv : α → Mem 64 → Prop} {Jend : Cont []}
    {entry : Tup Cont [[]] → Expr Val Cont rs}
    (hJend : ∀ st m', Inv st m' → Jend () m')
    (hentry : ∀ J : Cont [], (∀ st m', Inv st m' → J () m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => Expr.jump Jend ()) Blocks.nil) entry) m :=
  wp_join_state0 (α := α) (Inv := Inv) (fun _ st m' hI => hJend st m' hI) hentry

private theorem bv32_setWidth64_ofNat (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem bv64_align8_4x (n : Nat) (hn : n ≤ 65536) :
    ((4 * (BitVec.ofNat 32 n).setWidth 64 + 7) &&& ~~~7) =
      BitVec.ofNat 64 (slvs1Align8 (4 * n)) := by
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have h4n : ((4 : BitVec 64) * (BitVec.ofNat 32 n).setWidth 64).toNat = 4 * n := by
    rw [bv32_setWidth64_ofNat n (by omega), BitVec.toNat_mul,
      show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h := slvs1Align8_bv_eq ((4 : BitVec 64) * (BitVec.ofNat 32 n).setWidth 64) (by omega)
  rw [h4n] at h; exact h

private theorem bv64_free_off (nn nc al8 : Nat) (col : BitVec 64) :
    64#64 + 16#64 * BitVec.ofNat 64 nn + 8#64 * BitVec.ofNat 64 nc +
      BitVec.ofNat 64 (al8 * 8) + 4#64 * col =
      BitVec.ofNat 64 (8 * (8 + 2 * nn + nc + al8) + 4 * col.toNat) := by
  apply BitVec.eq_of_toNat_eq; c0_grind

private theorem ofInt32_ofBytes_toBytes4 (x : Int) :
    BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x)) = BitVec.ofInt 32 x := by
  have hmod : Int.toBytes 4 x = Int.toBytes 4 (BitVec.ofInt 32 x).toInt := by
    have hbyte : ∀ (a b : Int), a % 256 = b % 256 → UInt8.ofInt a = UInt8.ofInt b := by
      intro a b h; unfold UInt8.ofInt; congr 1; omega
    have hdiv : (BitVec.ofInt 32 x).toInt % (2 ^ 32 : Int) = x % (2 ^ 32 : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt]
      have hlt : (x % ((2 ^ 32 : Nat) : Int)).toNat < 2 ^ 32 := by omega
      split <;> omega
    simp only [Int.toBytes, List.cons.injEq, and_true]
    exact ⟨hbyte _ _ (by omega), hbyte _ _ (by omega), hbyte _ _ (by omega), hbyte _ _ (by omega)⟩
  rw [hmod]
  simpa using BitVec.ofInt_ofBytes_toBytes 32 4 rfl (BitVec.ofInt 32 x)

private theorem u32_lo_eq_at {ws : List (BitVec 64)} {k w0 j : Nat}
    (hk : k = w0 + j / 2) (hjev : j % 2 = 0) (hw : k < ws.length) :
    BitVec.ofInt 32 (Int.ofBytes (List.take 4 (Int.toBytes 8 (ws[k]'hw).toInt))) =
      BitVec.ofNat 32 (slvs1GetU32 ws w0 j) := by
  have htk : List.take 4 (Int.toBytes 8 (ws[k]'hw).toInt) = Int.toBytes 4 (ws[k]'hw).toInt := rfl
  rw [htk, ofInt32_ofBytes_toBytes4]
  have hgetD : ws.getD (w0 + j / 2) 0#64 = ws[k]'hw := by subst hk; simp [List.getD, hw]
  unfold slvs1GetU32; simp only [hjev, beq_self_eq_true, ↓reduceIte, hgetD]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toInt_eq_toNat_cond]
  have hlt := (ws[k]'hw).isLt; split <;> omega

private theorem u32_hi_eq_at {ws : List (BitVec 64)} {k w0 j : Nat}
    (hk : k = w0 + j / 2) (hjod : j % 2 = 1) (hw : k < ws.length) :
    BitVec.ofInt 32 (Int.ofBytes (List.take 4 (List.drop 4 (Int.toBytes 8 (ws[k]'hw).toInt)))) =
      BitVec.ofNat 32 (slvs1GetU32 ws w0 j) := by
  have hdr : List.take 4 (List.drop 4 (Int.toBytes 8 (ws[k]'hw).toInt)) =
      Int.toBytes 4 ((ws[k]'hw).toInt / 256 / 256 / 256 / 256) := rfl
  rw [hdr, ofInt32_ofBytes_toBytes4]
  have hgetD : ws.getD (w0 + j / 2) 0#64 = ws[k]'hw := by subst hk; simp [List.getD, hw]
  unfold slvs1GetU32
  simp only [hjod, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, hgetD]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toInt_eq_toNat_cond]
  have hlt := (ws[k]'hw).isLt; split <;> omega

private theorem u32_load_at_eq {ws : List (BitVec 64)} {w0 j off : Nat}
    (hoff : off = 8 * w0 + 4 * j) (hw : 8 * (off / 8) / 8 < ws.length) :
    BitVec.ofInt 32 (Int.ofBytes (List.take 4 (List.drop (off - 8 * (off / 8))
      (Int.toBytes 8 (ws[8 * (off / 8) / 8]'hw).toInt)))) =
      BitVec.ofNat 32 (slvs1GetU32 ws w0 j) := by
  subst hoff
  have hw' : w0 + j / 2 < ws.length := by omega
  have hget : ws[8 * ((8 * w0 + 4 * j) / 8) / 8]'hw = ws[w0 + j / 2]'hw' := by congr 1; omega
  rw [hget]
  rcases Nat.mod_two_eq_zero_or_one j with hev | hodd
  · rw [show 8 * w0 + 4 * j - 8 * ((8 * w0 + 4 * j) / 8) = 0 by omega, List.drop_zero]
    exact u32_lo_eq_at rfl hev hw'
  · rw [show 8 * w0 + 4 * j - 8 * ((8 * w0 + 4 * j) / 8) = 4 by omega]
    exact u32_hi_eq_at rfl hodd hw'

private theorem validInput_extract {ws : List (BitVec 64)} {P : Slvs2Problem}
    (hV : Slvs2ValidInput ws P) :
    slvs2CheckHeader ws = true ∧
    slvs2CheckPayload ws (if P.isV2 then 12 else 8) P.flags P.nVars P.mEqs P.nNodes P.nConsts
      P.nGuards = true ∧
    P.flags = slvs1GetU32 ws 0 2 ∧
    P.nVars = slvs1GetU32 ws 0 3 ∧
    P.mEqs = slvs1GetU32 ws 0 4 ∧
    P.nNodes = slvs1GetU32 ws 0 5 ∧
    P.nConsts = slvs1GetU32 ws 0 6 ∧
    P.nGuards = slvs1GetU32 ws 0 7 ∧
    ws.length * 8 = slvs1ExpectedBytes P.flags P.nVars P.mEqs P.nNodes P.nConsts P.nGuards ∧
    ws.length < 2 ^ 56 ∧
    P.epsRes = f64BitsToRat (ws.getD 4 0#64) ∧
    P.kappaMax = f64BitsToRat (ws.getD 5 0#64) ∧
    (∀ i : Fin P.nNodes, P.nodes i = slvs2ExtractNode ws i.val) ∧
    (∀ k : Fin P.nConsts, P.consts k = f64BitsToRat (ws.getD (8 + 2 * P.nNodes + k.val) 0#64)) ∧
    (let wEq := 8 + 2 * P.nNodes + P.nConsts
     let mU32 := slvs1Align8 (4 * P.mEqs) / 8
     let wFree := wEq + mU32
     let wXStar := wFree + mU32
     let wBRad := wXStar + P.nVars
     let wRMat := wBRad + P.mEqs
     let wXRad := wRMat + (if P.resOnly then 0 else P.mEqs * P.mEqs)
     let wGuard := wXRad + (if P.boxGdt then P.nVars else 0)
     (∀ r : Fin P.mEqs, (P.eqRoots r).val = slvs1GetU32 ws wEq r.val) ∧
     (∀ c : Fin P.mEqs, (P.freeIdx c).val = slvs1GetU32 ws wFree c.val) ∧
     (∀ v : Fin P.nVars, P.xStar v = f64BitsToRat (ws.getD (wXStar + v.val) 0#64) ∧
       f64BitsIsFinite (ws.getD (wXStar + v.val) 0#64) = true) ∧
     (∀ c : Fin P.mEqs, P.boxRad c = f64BitsToRat (ws.getD (wBRad + c.val) 0#64) ∧
       slvs1F64IsNonneg (ws.getD (wBRad + c.val) 0#64) = true) ∧
     (P.resOnly = false → ∀ r c : Fin P.mEqs,
       P.rMat r c = f64BitsToRat (ws.getD (wRMat + (r.val * P.mEqs + c.val)) 0#64) ∧
       f64BitsIsFinite (ws.getD (wRMat + (r.val * P.mEqs + c.val)) 0#64) = true) ∧
     (P.boxGdt = true → ∀ k : Fin P.nVars,
       P.xRad k = f64BitsToRat (ws.getD (wXRad + k.val) 0#64) ∧
       slvs1F64IsNonneg (ws.getD (wXRad + k.val) 0#64) = true) ∧
     (P.boxGdt = true → ∀ g : Fin P.nGuards,
       (P.guardRoots g).val = slvs1GetU32 ws wGuard g.val)) := by
  have h := decodeSlvs2Words_valid_and_extract hV
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem validInput_valid {ws : List (BitVec 64)} {P : Slvs2Problem}
    (hV : Slvs2ValidInput ws P) : P.Valid :=
  (decodeSlvs2Words_valid_and_extract hV).1

private theorem slvs1_valid_word_bounds {ws : List (BitVec 64)} {P : Slvs2Problem}
    (hV : Slvs2ValidInput ws P) :
    let mU32 := slvs1Align8 (4 * P.mEqs) / 8
    let wConsts := 8 + 2 * P.nNodes
    let wEq := wConsts + P.nConsts
    let wFree := wEq + mU32
    let wXStar := wFree + mU32
    let wBRad := wXStar + P.nVars
    let wRMat := wBRad + P.mEqs
    let wXRad := wRMat + (if P.resOnly then 0 else P.mEqs * P.mEqs)
    let wGuard := wXRad + (if P.boxGdt then P.nVars else 0)
    wGuard + (if P.boxGdt ∧ P.nGuards > 0 then slvs1Align8 (4 * P.nGuards) / 8 else 0) =
      ws.length := by
  have hPV := validInput_valid hV
  have hE := validInput_extract hV
  have hlen := hE.2.2.2.2.2.2.2.2.1
  have hfl := hPV.hflags
  have hws8 : 8 ≤ ws.length := by
    have hh := hE.1; unfold slvs2CheckHeader at hh
    by_cases h8 : ws.length < 8
    · rw [ite_eq_left h8] at hh; cases hh
    · omega
  have hval : slvs1ValidDims P.flags P.nVars P.mEqs P.nNodes P.nConsts P.nGuards = true :=
    Classical.byContradiction fun hnf => by
      have h0 : slvs1ExpectedBytes P.flags P.nVars P.mEqs P.nNodes P.nConsts P.nGuards = 0 := by
        unfold slvs1ExpectedBytes; rw [ite_eq_right hnf]
      omega
  unfold slvs1ExpectedBytes slvs1PayloadBytesRaw slvs1HdrBytes at hlen
  rw [ite_eq_left hval] at hlen
  have ha1 := slvs1Align8_div8_mul8 (4 * P.mEqs)
  have ha2 := slvs1Align8_div8_mul8 (4 * P.nGuards)
  rw [← hfl.2.1, ← hfl.2.2, Nat.mul_assoc 8 P.mEqs P.mEqs] at hlen
  dsimp only
  by_cases hro : P.resOnly = true <;> by_cases hbg : P.boxGdt = true <;>
      by_cases hng0 : 0 < P.nGuards <;>
    simp only [hro, hbg, hng0, Bool.false_eq_true, and_self, and_false, false_and,
      ↓reduceIte] at hlen ⊢ <;> omega

private theorem brep_fb64_sgn_pos_lo {wa : Fb64Word}
    (hpos : ∀ x : CReal, wa.Encloses x → (0 : CReal) < x) :
    wa.rad_m ≠ fb64IndetRad ∧ (0 : Rat) < (fb64ToKrawIv wa).lo := by
  have hfin : wa.rad_m ≠ fb64IndetRad := fun hind => by
    have h0 : (0 : CReal) < 0 := hpos 0 (Or.inl hind)
    exact absurd ((CReal.ofRat_lt_iff 0 0).mp h0) (by decide)
  have hlo := hpos (CReal.ofRat (fb64ToKrawIv wa).lo) (fb64_encloses_endpoints wa).1
  exact ⟨hfin, (CReal.ofRat_lt_iff 0 _).mp hlo⟩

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
      have hmi : wb.mid_m.toInt - Int.ofNat wb.rad_m.toNat ≤ 0 := by omega
      have hmr : ((wb.mid_m.toInt - Int.ofNat wb.rad_m.toNat : Int) : Rat) ≤ (0 : Int) :=
        Rat.intCast_le_intCast.mpr hmi
      have hmul := Rat.mul_le_mul_of_nonneg_right hmr (Rat.le_of_lt hp)
      rw [show ((0 : Int) : Rat) = 0 from rfl, Rat.zero_mul] at hmul
      grind
  · right
    rw [dyadicVal_eq_zpow] at hneg
    have hp : (0 : Rat) < (2 : Rat) ^ wb.exp.toInt := Rat.zpow_pos (by decide)
    exact Classical.byContradiction fun hge => by
      have hmi : (0 : Int) ≤ wb.mid_m.toInt + Int.ofNat wb.rad_m.toNat := by omega
      have hmr : ((0 : Int) : Rat) ≤ ((wb.mid_m.toInt + Int.ofNat wb.rad_m.toNat : Int) : Rat) :=
        Rat.intCast_le_intCast.mpr hmi
      have hmul := Rat.mul_le_mul_of_nonneg_right hmr (Rat.le_of_lt hp)
      rw [show ((0 : Int) : Rat) = 0 from rfl, Rat.zero_mul] at hmul
      grind

private theorem fb64List_getD_set_ne {ws : List Fb64Word} {i j : Nat} {w : Fb64Word}
    (hne : j ≠ i) :
    (ws.set i w).getD j slvs2Fb64IndetWord = ws.getD j slvs2Fb64IndetWord := by
  unfold List.getD; rw [List.getElem?_set_ne (Ne.symm hne)]

private theorem fb64List_getD_set_self {ws : List Fb64Word} {i : Nat} {w : Fb64Word}
    (hi : i < ws.length) :
    (ws.set i w).getD i slvs2Fb64IndetWord = w := by
  unfold List.getD; rw [List.getElem?_set_self hi]; rfl

private theorem fb64WordAt_reads {p : BitVec 64} {w : Fb64Word} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Fb64WordAt p w ⋆ R) m) (hwf : w.Wf) : Fb64Reads m p w := by
  unfold Fb64WordAt at hm
  exact ⟨loadVal_cell64 (by fperm hm),
    loadVal_cell (t := i32) (by decide) (by fperm hm),
    loadVal_cell (t := i32) (by decide) (by fperm hm), hwf⟩

private theorem adPrefixOk_set_at {P : Slvs2Problem} (hPV : P.Valid) {valWs dWs : List Fb64Word}
    {targetVar : Fin P.nVars} {i : Nat} {w : Fb64Word}
    (hi : i < P.nNodes) (hpre : Slvs2AdPrefixOk P valWs dWs targetVar i)
    (hcur : Slvs2SlopeNodeOkAt P valWs (dWs.set i w) targetVar ⟨i, hi⟩) :
    Slvs2AdPrefixOk P valWs (dWs.set i w) targetVar (i + 1) := by
  intro k hkLt
  by_cases heq : k.val = i
  · have hkeq : k = ⟨i, hi⟩ := Fin.ext heq; rw [hkeq]; exact hcur
  · have hkPre : k.val < i := by omega
    have hold := hpre k hkPre
    have hnd := (hPV.hnodes k).2
    have hwk : (dWs.set i w).getD k.val slvs2Fb64IndetWord = dWs.getD k.val slvs2Fb64IndetWord :=
      fb64List_getD_set_ne heq
    have hivK : slvs2Fb64ListToKrawIv (dWs.set i w) k = slvs2Fb64ListToKrawIv dWs k := by
      unfold slvs2Fb64ListToKrawIv; rw [hwk]
    unfold Slvs2SlopeNodeOkAt at hold ⊢
    dsimp only at hold ⊢
    rw [hwk, hivK]
    refine ⟨hold.1, hold.2.1, ?_⟩
    have hm := hold.2.2
    have hdi : ∀ j : Fin P.nNodes, j.val < k.val →
        slvs2Fb64ListToKrawIv (dWs.set i w) j = slvs2Fb64ListToKrawIv dWs j := fun j hj => by
      unfold slvs2Fb64ListToKrawIv; rw [fb64List_getD_set_ne (by omega)]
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
    · intro ha u u' su hu hu' hsu
      rw [hdi ⟨nd.a, ha⟩ hnd.1] at hsu; exact hm ha u u' su hu hu' hsu
    · intro ha u u' su hu hu' hsu
      rw [hdi ⟨nd.a, ha⟩ hnd.1] at hsu; exact hm ha u u' su hu hu' hsu
    · intro ha u u' su hu hu' hsu
      rw [hdi ⟨nd.a, ha⟩ hnd.1] at hsu; exact hm ha u u' su hu hu' hsu
    · intro ha u u' su hu hu' hsu
      rw [hdi ⟨nd.a, ha⟩ hnd.1] at hsu; exact hm ha u u' su hu hu' hsu

private theorem scr_read_val {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs2Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {j : Nat}
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hj : j < valWs.length) (hwf : (valWs.getD j slvs2Fb64IndetWord).Wf) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars) + BitVec.ofNat 64 (16 * j))
      (valWs.getD j slvs2Fb64IndetWord) := by
  unfold Slvs2ScrMem at hm
  have hm' : (Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)) valWs ⋆
      (array64 inPtr ws ⋆ Slvs2Fb64ArrayAt scrPtr tmps ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆
       (if P.resOnly then emp
        else Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
             Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)) jWs) ⋆
       R)) m := by fperm hm
  exact slvs2Fb64ArrayAt_reads hj hm' hwf

private theorem scr_read_tmp {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs2Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {j : Nat}
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hj : j < tmps.length) (hwf : (tmps.getD j slvs2Fb64IndetWord).Wf) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (16 * j)) (tmps.getD j slvs2Fb64IndetWord) := by
  unfold Slvs2ScrMem at hm
  have hm' : (Slvs2Fb64ArrayAt scrPtr tmps ⋆
      (array64 inPtr ws ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)) valWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆
       (if P.resOnly then emp
        else Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
             Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)) jWs) ⋆
       R)) m := by fperm hm
  exact slvs2Fb64ArrayAt_reads hj hm' hwf

private theorem scr_read_d {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs2Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {j : Nat} (hroF : P.resOnly = false)
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hj : j < dWs.length) (hwf : (dWs.getD j slvs2Fb64IndetWord).Wf) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes) +
      BitVec.ofNat 64 (16 * j)) (dWs.getD j slvs2Fb64IndetWord) := by
  unfold Slvs2ScrMem at hm; rw [hroF] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
  have hm' : (Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
      (array64 inPtr ws ⋆ Slvs2Fb64ArrayAt scrPtr tmps ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)) valWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)) jWs ⋆
       R)) m := by fperm hm
  exact slvs2Fb64ArrayAt_reads hj hm' hwf

private theorem scr_focus_tmp {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs2Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Nat} (hk : k < tmps.length)
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m) :
    ∃ F : Mem 64 → Prop,
      (Fb64Slot (scrPtr + BitVec.ofNat 64 (16 * k)) ⋆ F) m ∧
      ∀ (w' : Fb64Word) (m' : Mem 64),
        (Fb64WordAt (scrPtr + BitVec.ofNat 64 (16 * k)) w' ⋆ F) m' →
        (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P (tmps.set k w') v2fWs
          valWs resWs dWs jWs ⋆ R) m' := by
  unfold Slvs2ScrMem at hm ⊢
  let rest : Mem 64 → Prop :=
    array64 inPtr ws ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
    Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)) valWs ⋆
    Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆
    (if P.resOnly then emp
     else Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
          Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)) jWs) ⋆ R
  have hm1 : (Slvs2Fb64ArrayAt scrPtr tmps ⋆ rest) m := by dsimp only [rest]; fperm hm
  have hm2 := slvs2Fb64ArrayAt_focus_slot hk hm1
  refine ⟨(Slvs2Fb64ArrayAt scrPtr (tmps.take k) ⋆
      Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (16 * (k + 1))) (tmps.drop (k + 1))) ⋆ rest,
    hm2, fun w' m' hm' => ?_⟩
  have hm3 : (Slvs2Fb64ArrayAt scrPtr (tmps.set k w') ⋆ rest) m' :=
    slvs2Fb64ArrayAt_set hk w' (by fperm hm')
  dsimp only [rest] at hm3; fperm hm3

private theorem scr_focus_d {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs2Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Nat} (hroF : P.resOnly = false) (hk : k < dWs.length)
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m) :
    ∃ F : Mem 64 → Prop,
      (Fb64Slot (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes) +
        BitVec.ofNat 64 (16 * k)) ⋆ F) m ∧
      ∀ (w' : Fb64Word) (m' : Mem 64),
        (Fb64WordAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes) +
          BitVec.ofNat 64 (16 * k)) w' ⋆ F) m' →
        (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs
          (dWs.set k w') jWs ⋆ R) m' := by
  unfold Slvs2ScrMem at hm ⊢; rw [hroF] at hm ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
  let dp := scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)
  let rest : Mem 64 → Prop :=
    array64 inPtr ws ⋆ Slvs2Fb64ArrayAt scrPtr tmps ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
    Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)) valWs ⋆
    Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆
    Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)) jWs ⋆ R
  have hm1 : (Slvs2Fb64ArrayAt dp dWs ⋆ rest) m := by dsimp only [dp, rest]; fperm hm
  have hm2 := slvs2Fb64ArrayAt_focus_slot hk hm1
  refine ⟨(Slvs2Fb64ArrayAt dp (dWs.take k) ⋆
      Slvs2Fb64ArrayAt (dp + BitVec.ofNat 64 (16 * (k + 1))) (dWs.drop (k + 1))) ⋆ rest,
    hm2, fun w' m' hm' => ?_⟩
  have hm3 : (Slvs2Fb64ArrayAt dp (dWs.set k w') ⋆ rest) m' :=
    slvs2Fb64ArrayAt_set hk w' (by fperm hm')
  dsimp only [dp, rest] at hm3; fperm hm3

private theorem scr_focus_ad_trig {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {P : Slvs2Problem} {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {a idx : Nat}
    (hroF : P.resOnly = false) (haLt : a < idx) (hiD : idx < dWs.length) (haV : a < valWs.length)
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m) :
    ∃ F : Mem 64 → Prop,
      (Fb64WordAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes) +
          BitVec.ofNat 64 (16 * idx)) (dWs.getD idx slvs2Fb64IndetWord) ⋆
       Fb64WordAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars) +
          BitVec.ofNat 64 (16 * a)) (valWs.getD a slvs2Fb64IndetWord) ⋆
       Fb64WordAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes) +
          BitVec.ofNat 64 (16 * a)) (dWs.getD a slvs2Fb64IndetWord) ⋆
       Slvs2Fb64ArrayAt scrPtr tmps ⋆ F) m ∧
      ∀ (w : Fb64Word) (tmps' : List Fb64Word) (m' : Mem 64),
        (Fb64WordAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes) +
            BitVec.ofNat 64 (16 * idx)) w ⋆
         Fb64WordAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars) +
            BitVec.ofNat 64 (16 * a)) (valWs.getD a slvs2Fb64IndetWord) ⋆
         Fb64WordAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes) +
            BitVec.ofNat 64 (16 * a)) (dWs.getD a slvs2Fb64IndetWord) ⋆
         Slvs2Fb64ArrayAt scrPtr tmps' ⋆ F) m' →
        (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps' v2fWs valWs resWs
          (dWs.set idx w) jWs ⋆ R) m' := by
  unfold Slvs2ScrMem at hm ⊢; rw [hroF] at hm ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
  let vp := scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)
  let dp := scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)
  have hSplitDI := slvs2Fb64ArrayAt_split dWs idx hiD (p := dp)
  have hTakeL : (dWs.take idx).length = idx := List.length_take_of_le (by omega)
  have hSplitDA := slvs2Fb64ArrayAt_split (dWs.take idx) a (by omega) (p := dp)
  have hSplitVA := slvs2Fb64ArrayAt_split valWs a haV (p := vp)
  have hgdi : dWs[idx]'hiD = dWs.getD idx slvs2Fb64IndetWord := by simp [List.getD, hiD]
  have hgda : (dWs.take idx)[a]'(by omega) = dWs.getD a slvs2Fb64IndetWord := by
    simp [List.getD, show a < dWs.length by omega]
  have hgva : valWs[a]'haV = valWs.getD a slvs2Fb64IndetWord := by simp [List.getD, haV]
  rw [hSplitDI, hSplitDA, hSplitVA, hgdi, hgda, hgva] at hm
  refine ⟨_, by fperm hm, fun w tmps' m' hm' => ?_⟩
  have hReVal : (Slvs2Fb64ArrayAt vp valWs ⋆
      (Slvs2Fb64ArrayAt dp ((dWs.take idx).take a) ⋆
       Fb64WordAt (dp + BitVec.ofNat 64 (16 * a)) (dWs.getD a slvs2Fb64IndetWord) ⋆
       Slvs2Fb64ArrayAt (dp + BitVec.ofNat 64 (16 * (a + 1))) ((dWs.take idx).drop (a + 1)) ⋆
       Fb64WordAt (dp + BitVec.ofNat 64 (16 * idx)) w ⋆
       Slvs2Fb64ArrayAt (dp + BitVec.ofNat 64 (16 * (idx + 1))) (dWs.drop (idx + 1)) ⋆
       Slvs2Fb64ArrayAt scrPtr tmps' ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)) jWs ⋆
       array64 inPtr ws ⋆ R)) m' := by
    rw [hSplitVA, hgva]; fperm hm'
  have hReDA : (Slvs2Fb64ArrayAt dp (dWs.take idx) ⋆
      (Fb64WordAt (dp + BitVec.ofNat 64 (16 * idx)) w ⋆
       Slvs2Fb64ArrayAt (dp + BitVec.ofNat 64 (16 * (idx + 1))) (dWs.drop (idx + 1)) ⋆
       Slvs2Fb64ArrayAt vp valWs ⋆ Slvs2Fb64ArrayAt scrPtr tmps' ⋆
       array (t := i32) (scrPtr + 512#64) v2fWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)) jWs ⋆
       array64 inPtr ws ⋆ R)) m' := by
    rw [hSplitDA, hgda]; fperm hReVal
  have hSet := slvs2Fb64ArrayAt_set hiD w (by fperm hReDA)
  dsimp only [vp, dp] at hSet; fperm hSet

private theorem fb64_copy_sep {srcPtr dstPtr : BitVec 64} {w : Fb64Word} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Fb64WordAt srcPtr w ⋆ Fb64Slot dstPtr ⋆ R) m) :
    let m1 := storeMem m i64 dstPtr w.mid_m
    let m2 := storeMem m1 i32 (dstPtr + 8#64) w.rad_m
    let m3 := storeMem m2 i32 (dstPtr + 12#64) w.exp
    loadVal m i64 srcPtr = some w.mid_m ∧ storeOk m i64 dstPtr ∧
    loadVal m1 i32 (srcPtr + 8#64) = some w.rad_m ∧ storeOk m1 i32 (dstPtr + 8#64) ∧
    loadVal m2 i32 (srcPtr + 12#64) = some w.exp ∧ storeOk m2 i32 (dstPtr + 12#64) ∧
    (Fb64WordAt srcPtr w ⋆ Fb64WordAt dstPtr w ⋆ R) m3 := by
  obtain ⟨mD, mR, hu1, hd1, ⟨dm, dr, de, hDst⟩, hRm⟩ :=
    sep_iff.mp (by fperm hm : (Fb64Slot dstPtr ⋆ (Fb64WordAt srcPtr w ⋆ R)) m)
  have hall : (Fb64WordAt srcPtr w ⋆ (cell64 dstPtr dm ⋆ cell (t := i32) (dstPtr + 8#64) dr ⋆
      cell (t := i32) (dstPtr + 12#64) de) ⋆ R) m :=
    by have h1 := sep_iff.mpr ⟨mD, mR, hu1, hd1, hDst, hRm⟩; fperm h1
  have hLd0 : loadVal m i64 srcPtr = some w.mid_m := by
    unfold Fb64WordAt at hall; exact loadVal_cell64 (by fperm hall : (cell64 srcPtr w.mid_m ⋆ _) m)
  obtain ⟨hok0, hm1⟩ := store_cell64 w.mid_m (by fperm hall : (cell64 dstPtr dm ⋆ _) m)
  have hLd1 : loadVal (storeMem m i64 dstPtr w.mid_m) i32 (srcPtr + 8#64) = some w.rad_m := by
    unfold Fb64WordAt at hm1
    exact loadVal_cell (t := i32) (by decide)
      (by fperm hm1 : (cell (t := i32) (srcPtr + 8#64) _ ⋆ _) _)
  obtain ⟨hok1, hm2⟩ := store_cell (t := i32) w.rad_m (by decide)
    (by fperm hm1 : (cell (t := i32) (dstPtr + 8#64) dr ⋆ _) _)
  have hLd2 : loadVal (storeMem (storeMem m i64 dstPtr w.mid_m) i32 (dstPtr + 8#64) w.rad_m)
      i32 (srcPtr + 12#64) = some w.exp := by
    unfold Fb64WordAt at hm2
    exact loadVal_cell (t := i32) (by decide)
      (by fperm hm2 : (cell (t := i32) (srcPtr + 12#64) _ ⋆ _) _)
  obtain ⟨hok2, hm3⟩ := store_cell (t := i32) w.exp (by decide)
    (by fperm hm2 : (cell (t := i32) (dstPtr + 12#64) de ⋆ _) _)
  refine ⟨hLd0, hok0, hLd1, hok1, hLd2, hok2, ?_⟩
  change (Fb64WordAt srcPtr w ⋆ (cell64 dstPtr w.mid_m ⋆ cell (t := i32) (dstPtr + 8#64) w.rad_m ⋆
    cell (t := i32) (dstPtr + 12#64) w.exp) ⋆ R) _; fperm hm3

private theorem scr_copy_d_to_j {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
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

private theorem fb64Word_zero_inIv :
    CReal.inIv (0 : CReal) (fb64ToKrawIv ⟨0#64, 0#32, 0#32⟩) := by
  unfold CReal.inIv fb64ToKrawIv
  have hd0 : dyadicVal (0 - Int.ofNat 0) 0 = 0 := dyadicVal_zero 0
  have hd1 : dyadicVal (0 + Int.ofNat 0) 0 = 0 := dyadicVal_zero 0
  change CReal.ofRat (dyadicVal (0 - Int.ofNat 0) 0) ≤ 0 ∧
    0 ≤ CReal.ofRat (dyadicVal (0 + Int.ofNat 0) 0)
  rw [hd0, hd1]; exact ⟨CReal.le_refl 0, CReal.le_refl 0⟩

private theorem scr_read_tmp_set_self {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {P : Slvs2Problem} {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Nat} {w : Fb64Word} (hk : k < tmps.length) (hwf : w.Wf)
    (hm : (array64 inPtr ws ⋆
      Slvs2ScrMem scrPtr P (tmps.set k w) v2fWs valWs resWs dWs jWs ⋆ R) m) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (16 * k)) w := by
  have h := scr_read_tmp hm (j := k) (by rw [List.length_set]; exact hk)
    (by rw [fb64List_getD_set_self hk]; exact hwf)
  rwa [fb64List_getD_set_self hk] at h

private theorem scr_read_tmp_set0_after1 {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {P : Slvs2Problem} {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {w0 w1 : Fb64Word} (hL : tmps.length = slvs2TmpBalls)
    (hwf0 : w0.Wf)
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P ((tmps.set 0 w0).set 1 w1) v2fWs
      valWs resWs dWs jWs ⋆ R) m) :
    Fb64Reads m scrPtr w0 := by
  have h := scr_read_tmp hm (j := 0) (by rw [List.length_set, List.length_set, hL]; decide)
    (by rw [fb64List_getD_set_ne (by decide), fb64List_getD_set_self (by rw [hL]; decide)]
        exact hwf0)
  rw [fb64List_getD_set_ne (by decide), fb64List_getD_set_self (by rw [hL]; decide),
    show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at h
  exact h

private theorem scr_read_tmp_set2_after34 {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {P : Slvs2Problem} {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {w2 w3 w4 : Fb64Word} (hL : tmps.length = slvs2TmpBalls)
    (hwf2 : w2.Wf)
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P (((tmps.set 2 w2).set 3 w3).set 4 w4) v2fWs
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

private theorem f64_one_bits_rat :
    f64BitsIsFinite (4607182418800017408 : BitVec 64) = true ∧
    f64BitsToRat (4607182418800017408 : BitVec 64) = 1 := by
  have h := slvs_pack_normal_f64_rat (bexp := 1023) (sig := 2 ^ 52)
    (by decide) (by decide) (by decide) (by decide)
  have hu : BitVec.ofNat 64 (1023 * 2 ^ 52 + (2 ^ 52 - 2 ^ 52)) =
      (4607182418800017408 : BitVec 64) := by decide
  rw [hu] at h
  refine ⟨h.1, ?_⟩
  rw [h.2.2]
  have hs := slvs_dyadicVal_shift_nat 1 52 (-52)
  rw [show (1 : Int) * Int.ofNat (2 ^ 52) = Int.ofNat (2 ^ 52) by decide,
    show (-52 : Int) + Int.ofNat 52 = 0 by decide] at hs
  rw [show (Int.ofNat 1023 : Int) - 1075 = -52 by decide, hs, dyadicVal_eq_zpow,
    show ((1 : Int) : Rat) = 1 from rfl, show (2 : Rat) ^ (0 : Int) = 1 from rfl, Rat.mul_one]

private theorem ad_node_op_word {idx : BitVec 64} (hidx : idx.toNat < slvs1MaxNodes) :
    (64#64 + 16#64 * idx).toNat / 8 = 8 + 4 * idx.toNat / 2 := by
  unfold slvs1MaxNodes at hidx
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (64#64 : BitVec 64).toNat = 64 from rfl,
    show (16#64 : BitVec 64).toNat = 16 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem ad_node_b_word {idx : BitVec 64} (hidx : idx.toNat < slvs1MaxNodes) :
    (64#64 + 16#64 * idx + 8#64).toNat / 8 = 8 + (4 * idx.toNat + 2) / 2 := by
  unfold slvs1MaxNodes at hidx
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul,
    show (64#64 : BitVec 64).toNat = 64 from rfl,
    show (16#64 : BitVec 64).toNat = 16 from rfl,
    show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]; omega

private theorem ad_node_a_off {idx : BitVec 64} (hidx : idx.toNat < slvs1MaxNodes) :
    (64#64 + 16#64 * idx + 4#64).toNat = 8 * 8 + 4 * (4 * idx.toNat + 1) := by
  unfold slvs1MaxNodes at hidx
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul,
    show (64#64 : BitVec 64).toNat = 64 from rfl,
    show (16#64 : BitVec 64).toNat = 16 from rfl,
    show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]; omega

private theorem ad_node_val_ptr_eq (scrPtr : BitVec 64) (nv : Nat) (hnv : nv ≤ 2048) :
    scrPtr + 512 + (4 * (BitVec.ofNat 32 nv).setWidth 64 + 7 &&& ~~~7) =
      scrPtr + BitVec.ofNat 64 (slvs2OffVal nv) := by
  rw [bv64_align8_4x nv (by omega)]
  unfold slvs2OffVal slvs2TmpBytes slvs2Align8 slvs1Align8
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    show (512 : BitVec 64).toNat = 512 from rfl]
  rw [Nat.add_mod 512, Nat.mod_mod, ← Nat.add_mod]

private theorem ad_node_d_ptr_eq (scrPtr : BitVec 64) (nv me nn : Nat)
    (hnv : nv ≤ 2048) (hme : me ≤ 2048) (hnn : nn ≤ 65536) :
    scrPtr + BitVec.ofNat 64 (slvs2OffVal nv) +
        (BitVec.ofNat 32 nn).setWidth 64 * 16 +
        (BitVec.ofNat 32 me).setWidth 64 * 16 =
      scrPtr + BitVec.ofNat 64 (slvs2OffD nv me nn) := by
  rw [bv32_setWidth64_ofNat nn (by omega), bv32_setWidth64_ofNat me (by omega)]
  unfold slvs2OffD slvs2OffRes slvs2OffVal slvs2TmpBytes slvs2Align8
  rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hAlB : slvs1Align8 (4 * nv) ≤ 8200 := by unfold slvs1Align8; omega
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    show (16 : BitVec 64).toNat = 16 from rfl]
  repeat rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ad_node_mul16_eq (p : BitVec 64) (k : Nat) :
    p + BitVec.ofNat 64 k * 16 = p + BitVec.ofNat 64 (16 * k) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (16 : BitVec 64).toNat = 16 from rfl]
  rw [Nat.mul_comm, Nat.mul_mod 16 (k % 2 ^ 64), Nat.mod_mod, ← Nat.mul_mod]

private theorem ad_node_idx16_eq (p idx : BitVec 64) :
    p + idx * 16 = p + BitVec.ofNat 64 (16 * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (16 : BitVec 64).toNat = 16 from rfl]
  rw [Nat.mul_comm]

private theorem ad_col_d_ptr (scrPtr : BitVec 64) {P : Slvs2Problem} (hPV : P.Valid) {rt : Nat}
    (hrt : rt < P.nNodes) :
    scrPtr + 512 + (4 * (BitVec.ofNat 32 P.nVars).setWidth 64 + 7 &&& ~~~7) +
      (BitVec.ofNat 32 P.nNodes).setWidth 64 * 16 +
      (BitVec.ofNat 32 P.mEqs).setWidth 64 * 16 +
      (BitVec.ofNat 32 rt).setWidth 64 * 16 =
      scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes) + BitVec.ofNat 64 (16 * rt) := by
  have hnv := hPV.hnVars; have hme := hPV.hmEqs; have hnn := hPV.hnNodes
  unfold slvs2MaxVars slvs2MaxEqs slvs2MaxNodes at *
  rw [ad_node_val_ptr_eq scrPtr P.nVars (by omega),
    ad_node_d_ptr_eq scrPtr P.nVars P.mEqs P.nNodes (by omega) (by omega) (by omega),
    bv32_setWidth64_ofNat rt (by omega), ad_node_mul16_eq]

private theorem ad_col_j_ptr (scrPtr : BitVec 64) {P : Slvs2Problem} (hPV : P.Valid)
    (row colBV : BitVec 64) :
    scrPtr + 512 + (4 * (BitVec.ofNat 32 P.nVars).setWidth 64 + 7 &&& ~~~7) +
      (BitVec.ofNat 32 P.nNodes).setWidth 64 * 16 +
      (BitVec.ofNat 32 P.mEqs).setWidth 64 * 16 +
      (BitVec.ofNat 32 P.nNodes).setWidth 64 * 16 +
      (row * (BitVec.ofNat 32 P.mEqs).setWidth 64 + colBV) * 16 =
      scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes) +
        BitVec.ofNat 64 (16 * (row.toNat * P.mEqs + colBV.toNat)) := by
  have hnv := hPV.hnVars; have hme := hPV.hmEqs; have hnn := hPV.hnNodes
  unfold slvs2MaxVars slvs2MaxEqs slvs2MaxNodes at *
  rw [ad_node_val_ptr_eq scrPtr P.nVars (by omega),
    ad_node_d_ptr_eq scrPtr P.nVars P.mEqs P.nNodes (by omega) (by omega) (by omega),
    bv32_setWidth64_ofNat P.nNodes (by omega), bv32_setWidth64_ofNat P.mEqs (by omega)]
  unfold slvs2OffJ
  rw [BitVec.add_assoc scrPtr, BitVec.add_assoc scrPtr, BitVec.add_assoc scrPtr]
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem ad_col_rt_off {P : Slvs2Problem} (hPV : P.Valid) (row : BitVec 64)
    (hrow : row.toNat < P.mEqs) :
    (64#64 + 16#64 * (BitVec.ofNat 32 P.nNodes).setWidth 64 +
      8#64 * (BitVec.ofNat 32 P.nConsts).setWidth 64 + 4#64 * row).toNat =
      8 * (8 + 2 * P.nNodes + P.nConsts) + 4 * row.toNat := by
  have hme := hPV.hmEqs; have hnn := hPV.hnNodes; have hnc := hPV.hnConsts
  unfold slvs2MaxEqs slvs2MaxNodes slvs2MaxConsts at *
  rw [bv32_setWidth64_ofNat P.nNodes (by omega), bv32_setWidth64_ofNat P.nConsts (by omega)]
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have heq : 64#64 + 16#64 * BitVec.ofNat 64 P.nNodes + 8#64 * BitVec.ofNat 64 P.nConsts +
      4#64 * row = BitVec.ofNat 64 (8 * (8 + 2 * P.nNodes + P.nConsts) + 4 * row.toNat) := by
    apply BitVec.eq_of_toNat_eq; c0_grind
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem ad_node_op_le_12 {ws : List (BitVec 64)} {P : Slvs2Problem} {idx : Nat}
    (hV : Slvs2ValidInput ws P) (hidx : idx < P.nNodes) :
    slvs1GetU32 ws 8 (4 * idx) ≤ 12 := by
  have hpay := (validInput_extract hV).2.1
  unfold slvs2CheckPayload slvs2CheckPayloadCore at hpay
  simp only [Bool.and_eq_true] at hpay
  have hchk := slvs1_allFin_sound _ hpay.1.1.1.1.1.1 ⟨idx, hidx⟩
  unfold slvs2CheckNodeWord at hchk; dsimp only at hchk
  by_cases hbad : (slvs2GetU32 ws 8 (4 * idx + 3) != 0 ||
      slvs2GetU32 ws 8 (4 * idx) > (if P.isV2 then 12 else 8)) = true
  · rw [hbad] at hchk; cases hchk
  · simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or] at hbad
    cases hp : P.isV2 <;> rw [hp] at hbad <;> simp at hbad <;>
      change slvs2GetU32 ws 8 (4 * idx) ≤ 12 <;> omega

private theorem ad_node_op_of_eq {ws : List (BitVec 64)} {P : Slvs2Problem} {idx : Nat}
    (n : Nat) (hidx : idx < P.nNodes) (hNdEq : P.nodes ⟨idx, hidx⟩ = slvs2ExtractNode ws idx)
    (hOpLt : slvs1GetU32 ws 8 (4 * idx) ≤ 12) (hn : n ≤ 12)
    (heq : BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * idx)) = BitVec.ofNat 32 n) :
    (P.nodes ⟨idx, hidx⟩).op = (Slvs2Op.ofNat? n).getD .const := by
  have hEqN : slvs1GetU32 ws 8 (4 * idx) = n := by
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; exact h1
  rw [hNdEq]; unfold slvs2ExtractNode
  change (Slvs2Op.ofNat? (slvs1GetU32 ws 8 (4 * idx))).getD .const = _
  rw [hEqN]

private theorem ad_node_op_trig_cases {u : Nat} (hle : u ≤ 12)
    (h0 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 0) (h1 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 1)
    (h2 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 2) (h3 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 3)
    (h4 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 4) (h5 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 5)
    (h6 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 6) (h7 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 7)
    (h8 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 8) :
    u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 := by
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨
      u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h0
  · exact absurd rfl h1
  · exact absurd rfl h2
  · exact absurd rfl h3
  · exact absurd rfl h4
  · exact absurd rfl h5
  · exact absurd rfl h6
  · exact absurd rfl h7
  · exact absurd rfl h8
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private theorem ad_node_trig_a_lt {ws : List (BitVec 64)} {P : Slvs2Problem} {idx aNat : Nat}
    (hidx : idx < P.nNodes) (hNd : (P.nodes ⟨idx, hidx⟩).ValidWireAt P.isV2 P.nVars P.nConsts idx)
    (hNdEq : P.nodes ⟨idx, hidx⟩ = slvs2ExtractNode ws idx)
    (hOpLt : slvs1GetU32 ws 8 (4 * idx) ≤ 12) (haEq : (P.nodes ⟨idx, hidx⟩).a = aNat)
    (hTrigC : slvs1GetU32 ws 8 (4 * idx) = 9 ∨ slvs1GetU32 ws 8 (4 * idx) = 10 ∨
      slvs1GetU32 ws 8 (4 * idx) = 11 ∨ slvs1GetU32 ws 8 (4 * idx) = 12) :
    aNat < idx := by
  have hnd := hNd.2
  rcases hTrigC with h | h | h | h
  · have hop := ad_node_op_of_eq 9 hidx hNdEq hOpLt (by decide) (by rw [h])
    rw [hop, haEq] at hnd; exact hnd.1
  · have hop := ad_node_op_of_eq 10 hidx hNdEq hOpLt (by decide) (by rw [h])
    rw [hop, haEq] at hnd; exact hnd.1
  · have hop := ad_node_op_of_eq 11 hidx hNdEq hOpLt (by decide) (by rw [h])
    rw [hop, haEq] at hnd; exact hnd.1
  · have hop := ad_node_op_of_eq 12 hidx hNdEq hOpLt (by decide) (by rw [h])
    rw [hop, haEq] at hnd; exact hnd.1

/-! ### Postcondition Assembly Helpers for All 13 Opcodes -/

private theorem ad_post_const {P : Slvs2Problem} {valWs dWs : List Fb64Word} {tv : Fin P.nVars}
    {i : Nat} (hi : i < P.nNodes) (hdL : dWs.length = P.nNodes)
    (hop : (P.nodes ⟨i, hi⟩).op = .const) :
    let w0 : Fb64Word := ⟨0#64, 0#32, 0#32⟩
    w0.rad_m ≠ fb64IndetRad → Slvs2SlopeNodeOkAt P valWs (dWs.set i w0) tv ⟨i, hi⟩ := by
  intro w0 hne
  have hwf0 : w0.Wf := Or.inr ⟨by decide, by decide, by decide⟩
  unfold Slvs2SlopeNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  refine ⟨hwf0, hne, ?_⟩; rw [hop]
  unfold slvs2Fb64ListToKrawIv; rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  exact fb64Word_zero_inIv

private theorem ad_post_param_eq {P : Slvs2Problem} {valWs dWs : List Fb64Word} {tv : Fin P.nVars}
    {i aNat : Nat} {w : Fb64Word} (hi : i < P.nNodes) (hdL : dWs.length = P.nNodes)
    (hop : (P.nodes ⟨i, hi⟩).op = .param) (haEq : (P.nodes ⟨i, hi⟩).a = aNat)
    (heqV : tv.val = aNat) (hwf : w.Wf)
    (h1 : w.Encloses (CReal.ofRat (1 : Rat))) (hne : w.rad_m ≠ fb64IndetRad) :
    Slvs2SlopeNodeOkAt P valWs (dWs.set i w) tv ⟨i, hi⟩ := by
  unfold Slvs2SlopeNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  refine ⟨hwf, hne, ?_⟩; rw [hop]
  intro ha
  have htvEq : tv = ⟨(P.nodes ⟨i, hi⟩).a, ha⟩ :=
    Fin.ext (by change tv.val = (P.nodes ⟨i, hi⟩).a; rw [haEq]; exact heqV)
  rw [ite_eq_left htvEq]
  unfold slvs2Fb64ListToKrawIv; rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  have h1c : CReal.ofRat (1 : Rat) = (1 : CReal) := rfl
  rw [h1c] at h1
  exact (fb64_encloses_iff_inIv hne 1).mp h1

private theorem ad_post_param_ne {P : Slvs2Problem} {valWs dWs : List Fb64Word} {tv : Fin P.nVars}
    {i aNat : Nat} (hi : i < P.nNodes) (hdL : dWs.length = P.nNodes)
    (hop : (P.nodes ⟨i, hi⟩).op = .param) (haEq : (P.nodes ⟨i, hi⟩).a = aNat)
    (hneV : tv.val ≠ aNat) :
    let w0 : Fb64Word := ⟨0#64, 0#32, 0#32⟩
    w0.rad_m ≠ fb64IndetRad → Slvs2SlopeNodeOkAt P valWs (dWs.set i w0) tv ⟨i, hi⟩ := by
  intro w0 hne
  have hwf0 : w0.Wf := Or.inr ⟨by decide, by decide, by decide⟩
  unfold Slvs2SlopeNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  refine ⟨hwf0, hne, ?_⟩; rw [hop]
  intro ha
  have htvNe : tv ≠ ⟨(P.nodes ⟨i, hi⟩).a, ha⟩ := fun h =>
    hneV (by
      have hv := congrArg Fin.val h
      change tv.val = (P.nodes ⟨i, hi⟩).a at hv; rwa [haEq] at hv)
  rw [ite_eq_right htvNe]
  unfold slvs2Fb64ListToKrawIv; rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  exact fb64Word_zero_inIv

private theorem ad_post_addsub {P : Slvs2Problem} {valWs dWs : List Fb64Word} {tv : Fin P.nVars}
    {i aNat bNat : Nat} {w : Fb64Word} {op : Slvs2Op}
    (hi : i < P.nNodes) (hdL : dWs.length = P.nNodes)
    (hop : (P.nodes ⟨i, hi⟩).op = op) (haEq : (P.nodes ⟨i, hi⟩).a = aNat)
    (hbEq : (P.nodes ⟨i, hi⟩).b = bNat) (haLt : aNat < i) (hbLt : bNat < i) (hwf : w.Wf)
    (hne : w.rad_m ≠ fb64IndetRad)
    (hspec : ∀ (f : CReal → CReal → CReal), (op = .add → f = (· + ·)) → (op = .sub → f = (· - ·)) →
      ∀ x y : CReal, (dWs.getD aNat slvs2Fb64IndetWord).Encloses x →
        (dWs.getD bNat slvs2Fb64IndetWord).Encloses y → w.Encloses (f x y))
    (hcase : op = .add ∨ op = .sub) :
    Slvs2SlopeNodeOkAt P valWs (dWs.set i w) tv ⟨i, hi⟩ := by
  unfold Slvs2SlopeNodeOkAt; dsimp only; rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  refine ⟨hwf, hne, ?_⟩; rw [hop]
  rcases hcase with rfl | rfl
  · intro ha hb su sv hsu hsv; unfold slvs2Fb64ListToKrawIv at hsu hsv ⊢
    rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
    have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
    have hbF : (⟨(P.nodes ⟨i, hi⟩).b, hb⟩ : Fin P.nNodes).val = bNat := hbEq
    rw [haF, fb64List_getD_set_ne (by omega)] at hsu
    rw [hbF, fb64List_getD_set_ne (by omega)] at hsv
    exact (fb64_encloses_iff_inIv hne _).mp
      (hspec _ (fun _ => rfl) (fun h => by cases h)
        su sv (fb64_encloses_of_inIv hsu) (fb64_encloses_of_inIv hsv))
  · intro ha hb su sv hsu hsv; unfold slvs2Fb64ListToKrawIv at hsu hsv ⊢
    rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
    have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
    have hbF : (⟨(P.nodes ⟨i, hi⟩).b, hb⟩ : Fin P.nNodes).val = bNat := hbEq
    rw [haF, fb64List_getD_set_ne (by omega)] at hsu
    rw [hbF, fb64List_getD_set_ne (by omega)] at hsv
    exact (fb64_encloses_iff_inIv hne _).mp
      (hspec _ (fun h => by cases h) (fun _ => rfl)
        su sv (fb64_encloses_of_inIv hsu) (fb64_encloses_of_inIv hsv))

private theorem ad_post_mul {P : Slvs2Problem} {valWs dWs : List Fb64Word} {tv : Fin P.nVars}
    {i aNat bNat : Nat} {w0 w1 w : Fb64Word} (hi : i < P.nNodes) (hdL : dWs.length = P.nNodes)
    (hop : (P.nodes ⟨i, hi⟩).op = .mul)
    (haEq : (P.nodes ⟨i, hi⟩).a = aNat) (hbEq : (P.nodes ⟨i, hi⟩).b = bNat)
    (haLt : aNat < i) (hbLt : bNat < i) (hwf : w.Wf)
    (hmul0 : ∀ x y : CReal, (dWs.getD aNat slvs2Fb64IndetWord).Encloses x →
      (valWs.getD bNat slvs2Fb64IndetWord).Encloses y → w0.Encloses (x * y))
    (hmul1 : ∀ x y : CReal, (valWs.getD aNat slvs2Fb64IndetWord).Encloses x →
      (dWs.getD bNat slvs2Fb64IndetWord).Encloses y → w1.Encloses (x * y))
    (hadd : ∀ x y : CReal, w0.Encloses x → w1.Encloses y → w.Encloses (x + y))
    (hne : w.rad_m ≠ fb64IndetRad) :
    Slvs2SlopeNodeOkAt P valWs (dWs.set i w) tv ⟨i, hi⟩ := by
  unfold Slvs2SlopeNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  refine ⟨hwf, hne, ?_⟩; rw [hop]
  intro ha hb u v' su sv hu hv' hsu hsv
  unfold slvs2Fb64ListToKrawIv at hu hv' hsu hsv ⊢
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
  have hbF : (⟨(P.nodes ⟨i, hi⟩).b, hb⟩ : Fin P.nNodes).val = bNat := hbEq
  rw [haF] at hu; rw [hbF] at hv'
  rw [haF, fb64List_getD_set_ne (by omega)] at hsu
  rw [hbF, fb64List_getD_set_ne (by omega)] at hsv
  have h1 := hmul0 su v' (fb64_encloses_of_inIv hsu) (fb64_encloses_of_inIv hv')
  have h2 := hmul1 u sv (fb64_encloses_of_inIv hu) (fb64_encloses_of_inIv hsv)
  have h3 := hadd (su * v') (u * sv) h1 h2
  rw [show su * v' + u * sv = v' * su + u * sv by grind] at h3
  exact (fb64_encloses_iff_inIv hne _).mp h3

private theorem ad_post_div {P : Slvs2Problem} {valWs dWs : List Fb64Word} {tv : Fin P.nVars}
    {i aNat bNat : Nat} {w0 w1 w2 w3 w4 w : Fb64Word}
    (hi : i < P.nNodes) (hdL : dWs.length = P.nNodes)
    (hop : (P.nodes ⟨i, hi⟩).op = .div)
    (haEq : (P.nodes ⟨i, hi⟩).a = aNat) (hbEq : (P.nodes ⟨i, hi⟩).b = bNat)
    (haLt : aNat < i) (hbLt : bNat < i) (hwf : w.Wf)
    (hvbFin : (valWs.getD bNat slvs2Fb64IndetWord).rad_m ≠ fb64IndetRad)
    (hDivNz : Int.ofNat (valWs.getD bNat slvs2Fb64IndetWord).rad_m.toNat <
        (valWs.getD bNat slvs2Fb64IndetWord).mid_m.toInt ∨
      (valWs.getD bNat slvs2Fb64IndetWord).mid_m.toInt <
        -(Int.ofNat (valWs.getD bNat slvs2Fb64IndetWord).rad_m.toNat))
    (hmul0 : ∀ x y : CReal, (dWs.getD aNat slvs2Fb64IndetWord).Encloses x →
      (valWs.getD bNat slvs2Fb64IndetWord).Encloses y → w0.Encloses (x * y))
    (hmul1 : ∀ x y : CReal, (valWs.getD aNat slvs2Fb64IndetWord).Encloses x →
      (dWs.getD bNat slvs2Fb64IndetWord).Encloses y → w1.Encloses (x * y))
    (hsub2 : ∀ x y : CReal, w0.Encloses x → w1.Encloses y → w2.Encloses (x - y))
    (hsqr3 : ∀ x : CReal, (valWs.getD bNat slvs2Fb64IndetWord).Encloses x → w3.Encloses (x * x))
    (hw3Pos : ∀ z : CReal, w3.Encloses z → (0 : CReal) < z)
    (hinv4 : ∀ x : CReal, w3.Encloses x → x ≠ 0 → w4.Encloses x⁻¹)
    (hmul6 : ∀ x y : CReal, w2.Encloses x → w4.Encloses y → w.Encloses (x * y))
    (hne : w.rad_m ≠ fb64IndetRad) :
    Slvs2SlopeNodeOkAt P valWs (dWs.set i w) tv ⟨i, hi⟩ := by
  unfold Slvs2SlopeNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  refine ⟨hwf, hne, ?_⟩; rw [hop]
  intro ha hb u v v' su sv hu hv hv' hsu hsv
  unfold slvs2Fb64ListToKrawIv at hu hv hv' hsu hsv ⊢
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
  have hbF : (⟨(P.nodes ⟨i, hi⟩).b, hb⟩ : Fin P.nNodes).val = bNat := hbEq
  rw [haF] at hu; rw [hbF] at hv hv'
  rw [haF, fb64List_getD_set_ne (by omega)] at hsu
  rw [hbF, fb64List_getD_set_ne (by omega)] at hsv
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

private theorem ad_post_neg {P : Slvs2Problem} {valWs dWs : List Fb64Word} {tv : Fin P.nVars}
    {i aNat : Nat} {w : Fb64Word} (hi : i < P.nNodes) (hdL : dWs.length = P.nNodes)
    (hop : (P.nodes ⟨i, hi⟩).op = .neg) (haEq : (P.nodes ⟨i, hi⟩).a = aNat)
    (haLt : aNat < i) (hwf : w.Wf)
    (hneg : ∀ x : CReal, (dWs.getD aNat slvs2Fb64IndetWord).Encloses x → w.Encloses (-x))
    (hne : w.rad_m ≠ fb64IndetRad) :
    Slvs2SlopeNodeOkAt P valWs (dWs.set i w) tv ⟨i, hi⟩ := by
  unfold Slvs2SlopeNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  refine ⟨hwf, hne, ?_⟩; rw [hop]
  intro ha su hsu
  unfold slvs2Fb64ListToKrawIv at hsu ⊢
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
  rw [haF, fb64List_getD_set_ne (by omega)] at hsu
  exact (fb64_encloses_iff_inIv hne _).mp (hneg su (fb64_encloses_of_inIv hsu))

private theorem ad_post_sqrt {P : Slvs2Problem} {valWs dWs : List Fb64Word} {tv : Fin P.nVars}
    {i aNat : Nat} {w0 w1 w : Fb64Word} (hi : i < P.nNodes) (hdL : dWs.length = P.nNodes)
    (hop : (P.nodes ⟨i, hi⟩).op = .sqrt) (haEq : (P.nodes ⟨i, hi⟩).a = aNat)
    (haLt : aNat < i) (hwf : w.Wf)
    (hviOk : Slvs2ValNodeOkAt P true valWs ⟨i, hi⟩)
    (hLoPos : (0 : Rat) < (fb64ToKrawIv (valWs.getD aNat slvs2Fb64IndetWord)).lo)
    (hadd0 : ∀ x y : CReal, (valWs.getD i slvs2Fb64IndetWord).Encloses x →
      (valWs.getD i slvs2Fb64IndetWord).Encloses y → w0.Encloses (x + y))
    (hw0Pos : ∀ z : CReal, w0.Encloses z → (0 : CReal) < z)
    (hinv1 : ∀ x : CReal, w0.Encloses x → x ≠ 0 → w1.Encloses x⁻¹)
    (hmul3 : ∀ x y : CReal, (dWs.getD aNat slvs2Fb64IndetWord).Encloses x →
      w1.Encloses y → w.Encloses (x * y))
    (hne : w.rad_m ≠ fb64IndetRad) :
    Slvs2SlopeNodeOkAt P valWs (dWs.set i w) tv ⟨i, hi⟩ := by
  unfold Slvs2SlopeNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  refine ⟨hwf, hne, ?_⟩; rw [hop]
  intro ha
  have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
  have hia : slvs2Fb64ListToKrawIv valWs ⟨(P.nodes ⟨i, hi⟩).a, ha⟩ =
      fb64ToKrawIv (valWs.getD aNat slvs2Fb64IndetWord) := by
    unfold slvs2Fb64ListToKrawIv; rw [haF]
  refine ⟨by rw [hia]; exact hLoPos, fun u u' su hu hu' hsu => ?_⟩
  have hValSq := hviOk.2.2; rw [hop] at hValSq
  have hcu := (hValSq ha).2 u hu
  have hcu' := (hValSq ha).2 u' hu'
  unfold slvs2Fb64ListToKrawIv at hcu hcu' hsu ⊢
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  rw [haF, fb64List_getD_set_ne (by omega)] at hsu
  have hsum := hadd0 (cSqrt u') (cSqrt u) (fb64_encloses_of_inIv hcu') (fb64_encloses_of_inIv hcu)
  have hsumNe : cSqrt u' + cSqrt u ≠ 0 := fun h0 => by
    have hlt := hw0Pos _ hsum; rw [h0] at hlt
    exact absurd ((CReal.ofRat_lt_iff 0 0).mp hlt) (by decide)
  have hq := hmul3 su (cSqrt u' + cSqrt u)⁻¹
    (fb64_encloses_of_inIv hsu) (hinv1 _ hsum hsumNe)
  rw [← CReal.div_eq_mul_inv] at hq
  exact (fb64_encloses_iff_inIv hne _).mp hq

private theorem ad_post_square {P : Slvs2Problem} {valWs dWs : List Fb64Word} {tv : Fin P.nVars}
    {i aNat : Nat} {w0 w : Fb64Word} (hi : i < P.nNodes) (hdL : dWs.length = P.nNodes)
    (hop : (P.nodes ⟨i, hi⟩).op = .square) (haEq : (P.nodes ⟨i, hi⟩).a = aNat)
    (haLt : aNat < i) (hwf : w.Wf)
    (hadd0 : ∀ x y : CReal, (valWs.getD aNat slvs2Fb64IndetWord).Encloses x →
      (valWs.getD aNat slvs2Fb64IndetWord).Encloses y → w0.Encloses (x + y))
    (hmul2 : ∀ x y : CReal, w0.Encloses x →
      (dWs.getD aNat slvs2Fb64IndetWord).Encloses y → w.Encloses (x * y))
    (hne : w.rad_m ≠ fb64IndetRad) :
    Slvs2SlopeNodeOkAt P valWs (dWs.set i w) tv ⟨i, hi⟩ := by
  unfold Slvs2SlopeNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  refine ⟨hwf, hne, ?_⟩; rw [hop]
  intro ha u u' su hu hu' hsu
  unfold slvs2Fb64ListToKrawIv at hu hu' hsu ⊢
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
  rw [haF] at hu hu'
  rw [haF, fb64List_getD_set_ne (by omega)] at hsu
  exact (fb64_encloses_iff_inIv hne _).mp
    (hmul2 (u' + u) su
      (hadd0 u' u (fb64_encloses_of_inIv hu') (fb64_encloses_of_inIv hu))
      (fb64_encloses_of_inIv hsu))

private theorem ad_post_trig {ws : List (BitVec 64)} {P : Slvs2Problem}
    {valWs dWs : List Fb64Word} {tv : Fin P.nVars} {i aNat opN : Nat} {w : Fb64Word}
    (hi : i < P.nNodes) (hdL : dWs.length = P.nNodes)
    (hNdEq : P.nodes ⟨i, hi⟩ = slvs2ExtractNode ws i)
    (hOpEq : slvs1GetU32 ws 8 (4 * i) = opN)
    (hOpTrig : opN = 9 ∨ opN = 10 ∨ opN = 11 ∨ opN = 12)
    (haEq : (P.nodes ⟨i, hi⟩).a = aNat) (haLt : aNat < i) (hwf : w.Wf)
    (hSin : opN = 9 → ∀ u u' su : CReal,
      CReal.inIv u (fb64ToKrawIv (valWs.getD aNat slvs2Fb64IndetWord)) →
      CReal.inIv u' (fb64ToKrawIv (valWs.getD aNat slvs2Fb64IndetWord)) →
      (dWs.getD aNat slvs2Fb64IndetWord).Encloses su → w.Encloses (slopeSin u u' * su))
    (hCos : opN = 10 → ∀ u u' su : CReal,
      CReal.inIv u (fb64ToKrawIv (valWs.getD aNat slvs2Fb64IndetWord)) →
      CReal.inIv u' (fb64ToKrawIv (valWs.getD aNat slvs2Fb64IndetWord)) →
      (dWs.getD aNat slvs2Fb64IndetWord).Encloses su → w.Encloses (slopeCos u u' * su))
    (hAsin : opN = 11 → ∀ u u' su : CReal,
      CReal.inIv u (fb64ToKrawIv (valWs.getD aNat slvs2Fb64IndetWord)) →
      CReal.inIv u' (fb64ToKrawIv (valWs.getD aNat slvs2Fb64IndetWord)) →
      (dWs.getD aNat slvs2Fb64IndetWord).Encloses su → w.Encloses (slopeAsin u u' * su))
    (hAcos : opN = 12 → ∀ u u' su : CReal,
      CReal.inIv u (fb64ToKrawIv (valWs.getD aNat slvs2Fb64IndetWord)) →
      CReal.inIv u' (fb64ToKrawIv (valWs.getD aNat slvs2Fb64IndetWord)) →
      (dWs.getD aNat slvs2Fb64IndetWord).Encloses su → w.Encloses (slopeAcos u u' * su))
    (hne : w.rad_m ≠ fb64IndetRad) :
    Slvs2SlopeNodeOkAt P valWs (dWs.set i w) tv ⟨i, hi⟩ := by
  unfold Slvs2SlopeNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
  refine ⟨hwf, hne, ?_⟩
  have hOp : (P.nodes ⟨i, hi⟩).op = (Slvs2Op.ofNat? opN).getD .const := by
    rw [hNdEq]; unfold slvs2ExtractNode
    change (Slvs2Op.ofNat? (slvs1GetU32 ws 8 (4 * i))).getD .const = _
    rw [hOpEq]
  rcases hOpTrig with rfl | rfl | rfl | rfl
  · rw [hOp]; intro ha u u' su hu hu' hsu
    unfold slvs2Fb64ListToKrawIv at hu hu' hsu ⊢
    rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
    have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
    rw [haF] at hu hu'; rw [haF, fb64List_getD_set_ne (by omega)] at hsu
    exact (fb64_encloses_iff_inIv hne _).mp (hSin rfl u u' su hu hu' (fb64_encloses_of_inIv hsu))
  · rw [hOp]; intro ha u u' su hu hu' hsu
    unfold slvs2Fb64ListToKrawIv at hu hu' hsu ⊢
    rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
    have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
    rw [haF] at hu hu'; rw [haF, fb64List_getD_set_ne (by omega)] at hsu
    exact (fb64_encloses_iff_inIv hne _).mp (hCos rfl u u' su hu hu' (fb64_encloses_of_inIv hsu))
  · rw [hOp]; intro ha u u' su hu hu' hsu
    unfold slvs2Fb64ListToKrawIv at hu hu' hsu ⊢
    rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
    have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
    rw [haF] at hu hu'; rw [haF, fb64List_getD_set_ne (by omega)] at hsu
    exact (fb64_encloses_iff_inIv hne _).mp (hAsin rfl u u' su hu hu' (fb64_encloses_of_inIv hsu))
  · rw [hOp]; intro ha u u' su hu hu' hsu
    unfold slvs2Fb64ListToKrawIv at hu hu' hsu ⊢
    rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
    have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
    rw [haF] at hu hu'; rw [haF, fb64List_getD_set_ne (by omega)] at hsu
    exact (fb64_encloses_iff_inIv hne _).mp (hAcos rfl u u' su hu hu' (fb64_encloses_of_inIv hsu))

/-! ### Transcendental MVT Enclosure & Local Scratch Helpers for `slvs2_ad_trig_node_wp` -/

private theorem ad_trig_sin_encl {wa wda wc w : Fb64Word}
    (hCos : ∀ t : CReal, wa.Encloses t → wc.Encloses (cCos t))
    (hMul : ∀ x y : CReal, wc.Encloses x → wda.Encloses y → w.Encloses (x * y))
    {u u' su : CReal} (hu : CReal.inIv u (fb64ToKrawIv wa))
    (hu' : CReal.inIv u' (fb64ToKrawIv wa)) (hsu : wda.Encloses su) :
    w.Encloses (slopeSin u u' * su) := by
  have hSlope : wc.Encloses (slopeSin u u') := by
    unfold slopeSin
    by_cases h : u = u'
    · subst h; simp only [↓reduceIte]; exact hCos u (fb64_encloses_of_inIv hu)
    · simp only [h, ↓reduceIte]
      obtain ⟨ξ, hξ, heq⟩ := cSin_mvt_inIv hu hu'
      have hne : u' - u ≠ 0 := fun h0 => h (by grind)
      have hdiv : (cSin u' - cSin u) / (u' - u) = cCos ξ := by
        rw [heq, CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_inv_cancel hne, CReal.mul_one]
      rw [hdiv]; exact hCos ξ (fb64_encloses_of_inIv hξ)
  exact hMul (slopeSin u u') su hSlope hsu

private theorem ad_trig_cos_encl {wa wda ws wn w : Fb64Word}
    (hSin : ∀ t : CReal, wa.Encloses t → ws.Encloses (cSin t))
    (hNeg : ∀ x : CReal, ws.Encloses x → wn.Encloses (-x))
    (hMul : ∀ x y : CReal, wn.Encloses x → wda.Encloses y → w.Encloses (x * y))
    {u u' su : CReal} (hu : CReal.inIv u (fb64ToKrawIv wa))
    (hu' : CReal.inIv u' (fb64ToKrawIv wa)) (hsu : wda.Encloses su) :
    w.Encloses (slopeCos u u' * su) := by
  have hSlope : wn.Encloses (slopeCos u u') := by
    unfold slopeCos
    by_cases h : u = u'
    · subst h; simp only [↓reduceIte]; exact hNeg _ (hSin u (fb64_encloses_of_inIv hu))
    · simp only [h, ↓reduceIte]
      obtain ⟨ξ, hξ, heq⟩ := cCos_mvt_inIv hu hu'
      have hne : u' - u ≠ 0 := fun h0 => h (by grind)
      have hdiv : (cCos u' - cCos u) / (u' - u) = -cSin ξ := by
        rw [heq, CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_inv_cancel hne, CReal.mul_one]
      rw [hdiv]; exact hNeg _ (hSin ξ (fb64_encloses_of_inIv hξ))
  exact hMul (slopeCos u u') su hSlope hsu

private theorem ad_trig_asin_deriv_encl {wa w0 w1 w2 w3 w4 : Fb64Word}
    (hSqr : ∀ x : CReal, wa.Encloses x → w0.Encloses (x * x))
    (hOne : w1.Encloses (1 : CReal))
    (hSub : ∀ x y : CReal, w1.Encloses x → w0.Encloses y → w2.Encloses (x - y))
    (hw2Pos : ∀ z : CReal, w2.Encloses z → (0 : CReal) < z)
    (hSqrt : ∀ z : CReal, w2.Encloses z → (0 : CReal) ≤ z → w3.Encloses (cSqrt z))
    (hw3Pos : ∀ z : CReal, w3.Encloses z → (0 : CReal) < z)
    (hInv : ∀ z : CReal, w3.Encloses z → z ≠ 0 → w4.Encloses z⁻¹)
    {t : CReal} (ht : CReal.inIv t (fb64ToKrawIv wa)) :
    w4.Encloses (1 / cSqrt (1 - t * t)) := by
  have ht2 := hSqr t (fb64_encloses_of_inIv ht)
  have hd := hSub 1 (t * t) hOne ht2
  have hdPos := hw2Pos (1 - t * t) hd
  have hsq := hSqrt (1 - t * t) hd hdPos.1
  have hsqPos := hw3Pos (cSqrt (1 - t * t)) hsq
  have hsqNe : cSqrt (1 - t * t) ≠ 0 := fun h0 => by
    rw [h0] at hsqPos; exact absurd ((CReal.ofRat_lt_iff 0 0).mp hsqPos) (by decide)
  have hinv := hInv (cSqrt (1 - t * t)) hsq hsqNe
  rwa [show (cSqrt (1 - t * t))⁻¹ = 1 / cSqrt (1 - t * t) by
    rw [CReal.div_eq_mul_inv, CReal.one_mul]] at hinv

private theorem ad_trig_asin_encl {wa wda w4 w : Fb64Word}
    (hLo : (-1 : Rat) < (fb64ToKrawIv wa).lo) (hHi : (fb64ToKrawIv wa).hi < 1)
    (hDer : ∀ t : CReal, CReal.inIv t (fb64ToKrawIv wa) → w4.Encloses (1 / cSqrt (1 - t * t)))
    (hMul : ∀ x y : CReal, w4.Encloses x → wda.Encloses y → w.Encloses (x * y))
    {u u' su : CReal} (hu : CReal.inIv u (fb64ToKrawIv wa))
    (hu' : CReal.inIv u' (fb64ToKrawIv wa)) (hsu : wda.Encloses su) :
    w.Encloses (slopeAsin u u' * su) := by
  have hSlope : w4.Encloses (slopeAsin u u') := by
    unfold slopeAsin
    by_cases h : u = u'
    · subst h; simp only [↓reduceIte]; exact hDer u hu
    · simp only [h, ↓reduceIte]
      obtain ⟨ξ, hξ, heq⟩ := cAsin_mvt_inIv hLo hHi hu hu'
      have hne : u' - u ≠ 0 := fun h0 => h (by grind)
      have hdiv : (cAsin u' - cAsin u) / (u' - u) = 1 / cSqrt (1 - ξ * ξ) := by
        rw [heq, CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_inv_cancel hne, CReal.mul_one]
      rw [hdiv]; exact hDer ξ hξ
  exact hMul (slopeAsin u u') su hSlope hsu

private theorem ad_trig_acos_encl {wa wda w4 w5 w : Fb64Word}
    (hLo : (-1 : Rat) < (fb64ToKrawIv wa).lo) (hHi : (fb64ToKrawIv wa).hi < 1)
    (hDer : ∀ t : CReal, CReal.inIv t (fb64ToKrawIv wa) → w4.Encloses (1 / cSqrt (1 - t * t)))
    (hNeg : ∀ x : CReal, w4.Encloses x → w5.Encloses (-x))
    (hMul : ∀ x y : CReal, w5.Encloses x → wda.Encloses y → w.Encloses (x * y))
    {u u' su : CReal} (hu : CReal.inIv u (fb64ToKrawIv wa))
    (hu' : CReal.inIv u' (fb64ToKrawIv wa)) (hsu : wda.Encloses su) :
    w.Encloses (slopeAcos u u' * su) := by
  have hSlope : w5.Encloses (slopeAcos u u') := by
    unfold slopeAcos
    by_cases h : u = u'
    · subst h; simp only [↓reduceIte]; exact hNeg _ (hDer u hu)
    · simp only [h, ↓reduceIte]
      obtain ⟨ξ, hξ, heq⟩ := cAcos_mvt_inIv hLo hHi hu hu'
      have hne : u' - u ≠ 0 := fun h0 => h (by grind)
      have hdiv : (cAcos u' - cAcos u) / (u' - u) = -(1 / cSqrt (1 - ξ * ξ)) := by
        rw [heq, CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_inv_cancel hne, CReal.mul_one]
      rw [hdiv]; exact hNeg _ (hDer ξ hξ)
  exact hMul (slopeAcos u u') su hSlope hsu

private theorem ad_trig_tmp_focus {diPtr vaPtr daPtr tmpPtr : BitVec 64} {wd wa wda : Fb64Word}
    {tmps : List Fb64Word} {R : Mem 64 → Prop} {m : Mem 64} {k : Nat} (hk : k < tmps.length)
    (hm : (Fb64WordAt diPtr wd ⋆ Fb64WordAt vaPtr wa ⋆ Fb64WordAt daPtr wda ⋆
      Slvs2Fb64ArrayAt tmpPtr tmps ⋆ R) m) :
    ∃ F : Mem 64 → Prop,
      (Fb64Slot (tmpPtr + BitVec.ofNat 64 (16 * k)) ⋆ F) m ∧
      ∀ (w' : Fb64Word) (m' : Mem 64),
        (Fb64WordAt (tmpPtr + BitVec.ofNat 64 (16 * k)) w' ⋆ F) m' →
        (Fb64WordAt diPtr wd ⋆ Fb64WordAt vaPtr wa ⋆ Fb64WordAt daPtr wda ⋆
          Slvs2Fb64ArrayAt tmpPtr (tmps.set k w') ⋆ R) m' := by
  let rest : Mem 64 → Prop := Fb64WordAt diPtr wd ⋆ Fb64WordAt vaPtr wa ⋆ Fb64WordAt daPtr wda ⋆ R
  have hm1 : (Slvs2Fb64ArrayAt tmpPtr tmps ⋆ rest) m := by dsimp only [rest]; fperm hm
  have hm2 := slvs2Fb64ArrayAt_focus_slot hk hm1
  refine ⟨(Slvs2Fb64ArrayAt tmpPtr (tmps.take k) ⋆
      Slvs2Fb64ArrayAt (tmpPtr + BitVec.ofNat 64 (16 * (k + 1))) (tmps.drop (k + 1))) ⋆ rest,
    hm2, fun w' m' hm' => ?_⟩
  have hm3 : (Slvs2Fb64ArrayAt tmpPtr (tmps.set k w') ⋆ rest) m' :=
    slvs2Fb64ArrayAt_set hk w' (by fperm hm')
  dsimp only [rest] at hm3; fperm hm3

private theorem ad_trig_tmp_read {diPtr vaPtr daPtr tmpPtr : BitVec 64} {wd wa wda : Fb64Word}
    {tmps : List Fb64Word} {R : Mem 64 → Prop} {m : Mem 64} {k : Nat} {wk : Fb64Word}
    (hk : k < tmps.length) (hget : tmps.getD k slvs2Fb64IndetWord = wk) (hwf : wk.Wf)
    (hm : (Fb64WordAt diPtr wd ⋆ Fb64WordAt vaPtr wa ⋆ Fb64WordAt daPtr wda ⋆
      Slvs2Fb64ArrayAt tmpPtr tmps ⋆ R) m) :
    Fb64Reads m (tmpPtr + BitVec.ofNat 64 (16 * k)) wk := by
  rw [← hget]
  exact slvs2Fb64ArrayAt_reads hk (by fperm hm) (by rw [hget]; exact hwf)

private theorem ad_trig_sincos_focus {diPtr vaPtr daPtr tmpPtr : BitVec 64} {wd wa wda : Fb64Word}
    {tmps : List Fb64Word} {R : Mem 64 → Prop} {m : Mem 64} (hTL : tmps.length = slvs2TmpBalls)
    (hm : (Fb64WordAt diPtr wd ⋆ Fb64WordAt vaPtr wa ⋆ Fb64WordAt daPtr wda ⋆
      Slvs2Fb64ArrayAt tmpPtr tmps ⋆ R) m) :
    ∃ F : Mem 64 → Prop,
      (Fb64Slot tmpPtr ⋆ Fb64Slot (tmpPtr + 16#64) ⋆ Fb64WordAt vaPtr wa ⋆
        Slvs2Fb64ArrayAt (tmpPtr + 160#64) ((tmps.drop 10).take 13) ⋆ F) m ∧
      ∀ (w0 w1 : Fb64Word) (wks' : List Fb64Word) (m' : Mem 64),
        wks'.length = 13 →
        (Fb64WordAt tmpPtr w0 ⋆ Fb64WordAt (tmpPtr + 16#64) w1 ⋆ Fb64WordAt vaPtr wa ⋆
          Slvs2Fb64ArrayAt (tmpPtr + 160#64) wks' ⋆ F) m' →
        let tmps' := ((tmps.take 10).set 0 w0).set 1 w1 ++ wks' ++ tmps.drop 23
        tmps'.length = slvs2TmpBalls ∧
        tmps'.getD 0 slvs2Fb64IndetWord = w0 ∧
        tmps'.getD 1 slvs2Fb64IndetWord = w1 ∧
        (Fb64WordAt diPtr wd ⋆ Fb64WordAt vaPtr wa ⋆ Fb64WordAt daPtr wda ⋆
          Slvs2Fb64ArrayAt tmpPtr tmps' ⋆ R) m' := by
  obtain ⟨hPreL, _, hSufL, hSl⟩ := slvs2Fb64ArrayAt_slice (k := 10) (len := 13)
    (by rw [hTL]; decide) (by fperm hm : (Slvs2Fb64ArrayAt tmpPtr tmps ⋆ _) m)
  rw [show BitVec.ofNat 64 (16 * 10) = 160#64 from rfl] at hSl
  let pre := tmps.take 10
  have hPreL' : pre.length = 10 := hPreL
  have hSp0 := slvs2Fb64ArrayAt_split pre 0 (by omega) (p := tmpPtr)
  have hDrop1L : (pre.drop 1).length = 9 := by simp [hPreL']
  have hSp1 := slvs2Fb64ArrayAt_split (pre.drop 1) 0 (by omega) (p := tmpPtr + 16#64)
  rw [show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero,
    show BitVec.ofNat 64 (16 * (0 + 1)) = 16#64 from rfl] at hSp0 hSp1
  rw [show (tmpPtr + 16#64 + 16#64 : BitVec 64) = tmpPtr + 32#64 from by
    rw [BitVec.add_assoc]; rfl] at hSp1
  have hSl' : (Fb64WordAt tmpPtr (pre[0]'(by omega)) ⋆
      Fb64WordAt (tmpPtr + 16#64) ((pre.drop 1)[0]'(by omega)) ⋆
      Fb64WordAt vaPtr wa ⋆ Slvs2Fb64ArrayAt (tmpPtr + 160#64) ((tmps.drop 10).take 13) ⋆
      (Slvs2Fb64ArrayAt tmpPtr (pre.take 0) ⋆
       Slvs2Fb64ArrayAt (tmpPtr + 16#64) ((pre.drop 1).take 0) ⋆
       Slvs2Fb64ArrayAt (tmpPtr + 32#64) ((pre.drop 1).drop 1) ⋆
       Slvs2Fb64ArrayAt (tmpPtr + BitVec.ofNat 64 (16 * (10 + 13))) (tmps.drop 23) ⋆
       Fb64WordAt diPtr wd ⋆ Fb64WordAt daPtr wda ⋆ R)) m := by
    have hSl0 : (Slvs2Fb64ArrayAt tmpPtr pre ⋆
        (Slvs2Fb64ArrayAt (tmpPtr + 160#64) ((tmps.drop 10).take 13) ⋆
         Slvs2Fb64ArrayAt (tmpPtr + BitVec.ofNat 64 (16 * (10 + 13))) (tmps.drop 23) ⋆
         Fb64WordAt diPtr wd ⋆ Fb64WordAt vaPtr wa ⋆ Fb64WordAt daPtr wda ⋆ R)) m := by
      dsimp only [pre]; fperm hSl
    rw [hSp0, hSp1] at hSl0; fperm hSl0
  have hS0 : (Fb64Slot tmpPtr ⋆ (Fb64WordAt (tmpPtr + 16#64) ((pre.drop 1)[0]'(by omega)) ⋆
      Fb64WordAt vaPtr wa ⋆ Slvs2Fb64ArrayAt (tmpPtr + 160#64) ((tmps.drop 10).take 13) ⋆
      (Slvs2Fb64ArrayAt tmpPtr (pre.take 0) ⋆
       Slvs2Fb64ArrayAt (tmpPtr + 16#64) ((pre.drop 1).take 0) ⋆
       Slvs2Fb64ArrayAt (tmpPtr + 32#64) ((pre.drop 1).drop 1) ⋆
       Slvs2Fb64ArrayAt (tmpPtr + BitVec.ofNat 64 (16 * (10 + 13))) (tmps.drop 23) ⋆
       Fb64WordAt diPtr wd ⋆ Fb64WordAt daPtr wda ⋆ R))) m :=
    fb64WordAt_to_slot (by fperm hSl')
  have hS1 : (Fb64Slot (tmpPtr + 16#64) ⋆ (Fb64Slot tmpPtr ⋆ Fb64WordAt vaPtr wa ⋆
      Slvs2Fb64ArrayAt (tmpPtr + 160#64) ((tmps.drop 10).take 13) ⋆
      (Slvs2Fb64ArrayAt tmpPtr (pre.take 0) ⋆
       Slvs2Fb64ArrayAt (tmpPtr + 16#64) ((pre.drop 1).take 0) ⋆
       Slvs2Fb64ArrayAt (tmpPtr + 32#64) ((pre.drop 1).drop 1) ⋆
       Slvs2Fb64ArrayAt (tmpPtr + BitVec.ofNat 64 (16 * (10 + 13))) (tmps.drop 23) ⋆
       Fb64WordAt diPtr wd ⋆ Fb64WordAt daPtr wda ⋆ R))) m :=
    fb64WordAt_to_slot (by fperm hS0)
  refine ⟨_, by fperm hS1, fun w0 w1 wks' m' hwkL hm' => ?_⟩
  have hRe1 : (Slvs2Fb64ArrayAt (tmpPtr + 16#64) ((pre.drop 1).set 0 w1) ⋆
      (Fb64WordAt tmpPtr w0 ⋆ Slvs2Fb64ArrayAt tmpPtr (pre.take 0) ⋆
       Fb64WordAt vaPtr wa ⋆ Slvs2Fb64ArrayAt (tmpPtr + 160#64) wks' ⋆
       Slvs2Fb64ArrayAt (tmpPtr + BitVec.ofNat 64 (16 * (10 + 13))) (tmps.drop 23) ⋆
       Fb64WordAt diPtr wd ⋆ Fb64WordAt daPtr wda ⋆ R)) m' := by
    have h := slvs2Fb64ArrayAt_set (p := tmpPtr + 16#64) (ws := pre.drop 1) (i := 0) (by omega) w1
      (by rw [show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero,
            show BitVec.ofNat 64 (16 * (0 + 1)) = 16#64 from rfl,
            show (tmpPtr + 16#64 + 16#64 : BitVec 64) = tmpPtr + 32#64 from by
              rw [BitVec.add_assoc]; rfl]; fperm hm')
    fperm h
  have hSetEq : ((pre.set 0 w0).set 1 w1) = w0 :: (pre.drop 1).set 0 w1 := by
    cases hpre : pre with
    | nil => simp [hpre] at hPreL'
    | cons x xs =>
      cases hxs : xs with
      | nil => simp [hpre, hxs] at hPreL'
      | cons y ys => rfl
  have hRe0 : (Slvs2Fb64ArrayAt tmpPtr ((pre.set 0 w0).set 1 w1) ⋆
      (Fb64WordAt vaPtr wa ⋆ Slvs2Fb64ArrayAt (tmpPtr + 160#64) wks' ⋆
       Slvs2Fb64ArrayAt (tmpPtr + BitVec.ofNat 64 (16 * (10 + 13))) (tmps.drop 23) ⋆
       Fb64WordAt diPtr wd ⋆ Fb64WordAt daPtr wda ⋆ R)) m' := by
    rw [hSetEq]
    have hCons : Slvs2Fb64ArrayAt tmpPtr (w0 :: (pre.drop 1).set 0 w1) =
        (Fb64WordAt tmpPtr w0 ⋆ Slvs2Fb64ArrayAt (tmpPtr + 16#64) ((pre.drop 1).set 0 w1)) := by
      simp [Slvs2Fb64ArrayAt]
    have hEmp0 : Slvs2Fb64ArrayAt tmpPtr (pre.take 0) = emp := rfl
    rw [hEmp0, sep_emp] at hRe1
    rw [hCons]; fperm hRe1
  have hUn := slvs2Fb64ArrayAt_unslice (p := tmpPtr) (pre := (pre.set 0 w0).set 1 w1)
    (k := 10) (len := 13) (by rw [List.length_set, List.length_set, hPreL']) hwkL
    (by rw [show BitVec.ofNat 64 (16 * 10) = 160#64 from rfl]; fperm hRe0)
  refine ⟨by rw [hUn.1]; simp [List.length_drop, hTL, slvs2TmpBalls], ?_, ?_, by fperm hUn.2.2.2.2⟩
  · rw [hUn.2.1 0 (by decide), fb64List_getD_set_ne (by decide),
      fb64List_getD_set_self (by omega)]
  · rw [hUn.2.1 1 (by decide), fb64List_getD_set_self (by rw [List.length_set]; omega)]

/-! ## 2. `slvs2_ad_trig_node_wp` (fn 46) -/

private def AdTrigJoinInv (diPtr vaPtr daPtr tmpPtr opBV : BitVec 64) (wa wda : Fb64Word)
    (R : Mem 64 → Prop) (st : Fb64Word × List Fb64Word) (m' : Mem 64) : Prop :=
  st.2.length = slvs2TmpBalls ∧
  (Fb64WordAt diPtr st.1 ⋆ Fb64WordAt vaPtr wa ⋆ Fb64WordAt daPtr wda ⋆
    Slvs2Fb64ArrayAt tmpPtr st.2 ⋆ R) m' ∧
  st.1.Wf ∧
  (opBV = 9#64 → ∀ u u' su : CReal, CReal.inIv u (fb64ToKrawIv wa) →
    CReal.inIv u' (fb64ToKrawIv wa) → wda.Encloses su → st.1.Encloses (slopeSin u u' * su)) ∧
  (opBV = 10#64 → ∀ u u' su : CReal, CReal.inIv u (fb64ToKrawIv wa) →
    CReal.inIv u' (fb64ToKrawIv wa) → wda.Encloses su → st.1.Encloses (slopeCos u u' * su)) ∧
  (opBV = 11#64 → ∀ u u' su : CReal, CReal.inIv u (fb64ToKrawIv wa) →
    CReal.inIv u' (fb64ToKrawIv wa) → wda.Encloses su → st.1.Encloses (slopeAsin u u' * su)) ∧
  (opBV = 12#64 → ∀ u u' su : CReal, CReal.inIv u (fb64ToKrawIv wa) →
    CReal.inIv u' (fb64ToKrawIv wa) → wda.Encloses su → st.1.Encloses (slopeAcos u u' * su))

public theorem slvs2_ad_trig_node_wp (Γ : Env)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hNeg : Γ.Has "brep_fb64_neg" brepFb64NegSpec)
    (hSqr : Γ.Has "brep_fb64_sqr" brepFb64SqrSpec)
    (hSgn : Γ.Has "brep_fb64_sgn" brepFb64SgnSpec)
    (hInv : Γ.Has "slvs_ball_inv" slvs2BallInvSpec)
    (hSqrt : Γ.Has "slvs_ball_sqrt" slvs2BallSqrtSpec)
    (hAbsLt1 : Γ.Has "slvs2_ball_abs_lt_one" slvs2BallAbsLtOneSpec)
    (hSinCosCore : Γ.Has "slvs2_ball_sin_cos_core" slvs2BallSinCosCoreSpec) :
    ∀ xs m Q X, slvs2AdTrigNodeSpec xs m Q X → Func.wp Γ slvs2_ad_trig_node.body xs m Q X := by
  dsimp [slvs2_ad_trig_node]
  rintro ⟨diPtr, vaPtr, daPtr, tmpPtr, opBV, ⟨⟩⟩ m Q X
    ⟨wdInit, wa, wda, tmps, R, hWfA, hWfDa, hTL, hOpC, hMem, hQ⟩
  unfold Func.wp slvs2_ad_trig_node_body
  have hTW : tmpPtr + 10 * 16 = tmpPtr + 160#64 := rfl
  have hT1 : tmpPtr + 1 * 16 = tmpPtr + 16#64 := rfl
  have hT2 : tmpPtr + 2 * 16 = tmpPtr + 32#64 := rfl
  have hT3 : tmpPtr + 3 * 16 = tmpPtr + 48#64 := rfl
  have hT4 : tmpPtr + 4 * 16 = tmpPtr + 64#64 := rfl
  have hT5 : tmpPtr + 5 * 16 = tmpPtr + 80#64 := rfl
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_state0 (α := Fb64Word × List Fb64Word)
    (Inv := AdTrigJoinInv diPtr vaPtr daPtr tmpPtr opBV wa wda R)
    (fun _ ⟨w, tmps'⟩ m' ⟨htL', hm', hwf, h9, h10, h11, h12⟩ => by
      sym => fsteps; tactic =>
        exact hQ 0#64 w tmps' m' (Or.inl rfl) htL' hm' fun _ => ⟨hwf, h9, h10, h11, h12⟩)
    (fun Jend hJend => ?_)
  sym =>
    fsteps_nogrp
    · ftactic => -- op == 9 (SIN): sin_cos_core(tmp+1, tmp, va, twork); mul(di, tmp, da)
        have h9 : opBV = 9#64 := hc
        obtain ⟨Fsc, hSsc, hUsc⟩ := ad_trig_sincos_focus hTL hMem
        apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hTW, hT1]
        refine hSinCosCore _ m _ X ⟨wa, (tmps.drop 10).take 13, _, hWfA,
          by simp [hTL], by fperm hSsc,
          fun ws wc wks' m1 _ hwfC hwkL hSC hm1 => ?_⟩
        obtain ⟨htL1, hget0, _, hm1'⟩ := hUsc wc ws wks' m1 hwkL (by fperm hm1)
        have hRc := ad_trig_tmp_read (k := 0) (by rw [htL1]; decide) hget0 hwfC hm1'
        rw [show tmpPtr + BitVec.ofNat 64 (16 * 0) = tmpPtr by simp] at hRc
        have hRda := fb64WordAt_reads (by fperm hm1' : (Fb64WordAt daPtr wda ⋆ _) m1) hWfDa
        have hSdi : (Fb64Slot diPtr ⋆ (Fb64WordAt vaPtr wa ⋆ Fb64WordAt daPtr wda ⋆
            Slvs2Fb64ArrayAt tmpPtr (((tmps.take 10).set 0 wc).set 1 ws ++ wks' ++ tmps.drop 23) ⋆
            R)) m1 := fb64WordAt_to_slot (by fperm hm1')
        clear hMem hm1 hSsc hUsc; sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hMul _ m1 _ X ⟨wc, wda, _, hRc, hRda, hSdi, fun w m2 hwf hmul hm2 =>
          hJend (w, _) m2 ⟨htL1, by fperm hm2, hwf,
            fun _ _ _ _ hu hu' hsu => ad_trig_sin_encl (fun t ht => (hSC t ht).2) hmul hu hu' hsu,
            fun h => absurd (h9.symm.trans h) (by decide),
            fun h => absurd (h9.symm.trans h) (by decide),
            fun h => absurd (h9.symm.trans h) (by decide)⟩⟩
    · ftactic => -- op != 9
        refine wp_join0_jump hJend fun Jend hJend => ?_
        sym =>
          fsteps_nogrp
          · ftactic => -- op == 10 (COS): sin_cos_core(tmp, tmp+1, va, twork); neg(tmp+1, tmp); mul
              have h10 : opBV = 10#64 := hc
              obtain ⟨Fsc, hSsc, hUsc⟩ := ad_trig_sincos_focus hTL hMem
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hTW, hT1]
              refine hSinCosCore _ m _ X ⟨wa, (tmps.drop 10).take 13, _, hWfA,
                by simp [hTL], by fperm hSsc,
                fun ws wc wks' m1 hwfS _ hwkL hSC hm1 => ?_⟩
              obtain ⟨htL1, hget0, _, hm1'⟩ := hUsc ws wc wks' m1 hwkL (by fperm hm1)
              have hRs := ad_trig_tmp_read (k := 0) (by rw [htL1]; decide) hget0 hwfS hm1'
              rw [show tmpPtr + BitVec.ofNat 64 (16 * 0) = tmpPtr by simp] at hRs
              obtain ⟨F1, hS1, hU1⟩ := ad_trig_tmp_focus (k := 1) (by rw [htL1]; decide) hm1'
              clear hMem hm1 hSsc hUsc; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hT1]
              refine hNeg _ m1 _ X ⟨ws, F1, hRs, hS1, fun wn m2 hwfN hneg hm2 => ?_⟩
              have hm2' := hU1 wn m2 hm2
              let tmps2 := (((tmps.take 10).set 0 ws).set 1 wc ++ wks' ++ tmps.drop 23).set 1 wn
              have htL2 : tmps2.length = slvs2TmpBalls := by rw [List.length_set, htL1]
              have hRn := ad_trig_tmp_read (k := 1) (by rw [htL2]; decide)
                (fb64List_getD_set_self (by rw [htL1]; decide)) hwfN hm2'
              have hRda := fb64WordAt_reads (by fperm hm2' : (Fb64WordAt daPtr wda ⋆ _) m2) hWfDa
              have hSdi : (Fb64Slot diPtr ⋆ (Fb64WordAt vaPtr wa ⋆ Fb64WordAt daPtr wda ⋆
                  Slvs2Fb64ArrayAt tmpPtr tmps2 ⋆ R)) m2 :=
                fb64WordAt_to_slot (by dsimp only [tmps2]; fperm hm2')
              clear hm1' hm2 hS1 hU1; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hT1]
              refine hMul _ m2 _ X ⟨wn, wda, _, hRn, hRda, hSdi, fun w m3 hwf hmul hm3 =>
                hJend (w, _) m3 ⟨htL2, by fperm hm3, hwf,
                  fun h => absurd (h10.symm.trans h) (by decide),
                  fun _ _ _ _ hu hu' hsu =>
                    ad_trig_cos_encl (fun t ht => (hSC t ht).1) hneg hmul hu hu' hsu,
                  fun h => absurd (h10.symm.trans h) (by decide),
                  fun h => absurd (h10.symm.trans h) (by decide)⟩⟩
          · ftactic => -- else: ASIN (11) or ACOS (12)
              have h1112 : opBV = 11#64 ∨ opBV = 12#64 := by
                rcases hOpC with h | h | h | h
                · exact absurd h (by assumption)
                · exact absurd h (by assumption)
                · exact Or.inl h
                · exact Or.inr h
              obtain ⟨hPreL1, hMidL1, _, hSl1⟩ := slvs2Fb64ArrayAt_slice (k := 10) (len := 2)
                (by rw [hTL]; decide) (by fperm hMem : (Slvs2Fb64ArrayAt tmpPtr tmps ⋆ _) m)
              rw [show BitVec.ofNat 64 (16 * 10) = 160#64 from rfl] at hSl1
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hTW]
              refine hAbsLt1 _ m _ X ⟨wa, (tmps.drop 10).take 2, _, hWfA, hMidL1, by fperm hSl1,
                fun ok w2' m1 hOk01 hw2L hm1 hOk1 => ?_⟩
              have hUn1 := slvs2Fb64ArrayAt_unslice (p := tmpPtr) (k := 10) (len := 2)
                hPreL1 hw2L (by rw [show BitVec.ofNat 64 (16 * 10) = 160#64 from rfl]; fperm hm1)
              let tmps1 := tmps.take 10 ++ w2' ++ tmps.drop 12
              have hTL1 : tmps1.length = slvs2TmpBalls := by
                dsimp only [tmps1]; rw [hUn1.1]; simp [List.length_drop, hTL, slvs2TmpBalls]
              have hm1' : (Fb64WordAt diPtr wdInit ⋆ Fb64WordAt vaPtr wa ⋆ Fb64WordAt daPtr wda ⋆
                  Slvs2Fb64ArrayAt tmpPtr tmps1 ⋆ R) m1 := by fperm hUn1.2.2.2.2
              clear hMem hm1 hSl1 hUn1
              sym =>
                fsteps_nogrp
                · tactic =>
                    exact hQ _ wdInit tmps1 m1 (Or.inr rfl) hTL1 hm1'
                      (fun h0 => absurd h0 (by decide))
                · ftactic =>
                    have hOkEq : ok = 1#64 := hOk01.resolve_left (by assumption)
                    obtain ⟨_, hLo, hHi, _⟩ := hOk1 hOkEq
                    have hRva := fb64WordAt_reads
                      (by fperm hm1' : (Fb64WordAt vaPtr wa ⋆ _) m1) hWfA
                    obtain ⟨F0, hS0, hU0⟩ := ad_trig_tmp_focus (k := 0) (by rw [hTL1]; decide) hm1'
                    rw [show tmpPtr + BitVec.ofNat 64 (16 * 0) = tmpPtr by simp] at hS0 hU0
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine hSqr _ m1 _ X ⟨wa, F0, hRva, hS0, fun w0 m2 hwf0 hsqr0 hm2 => ?_⟩
                    have hm2' := hU0 w0 m2 hm2
                    let tmps2 := tmps1.set 0 w0
                    have hTL2 : tmps2.length = slvs2TmpBalls := by rw [List.length_set, hTL1]
                    obtain ⟨F1, hS1, hU1⟩ := ad_trig_tmp_focus (k := 1) (by rw [hTL2]; decide) hm2'
                    clear hm1' hm2 hS0 hU0; sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hT1]
                    refine hFromF64 _ m2 _ X ⟨F1, hS1, fun w1 m3 hwf1 hfin1 _ hm3 => ?_⟩
                    have hOne1 : w1.Encloses (1 : CReal) := by
                      have h := hfin1 f64_one_bits_rat.1; rw [f64_one_bits_rat.2] at h; exact h
                    have hm3' := hU1 w1 m3 hm3
                    let tmps3 := tmps2.set 1 w1
                    have hTL3 : tmps3.length = slvs2TmpBalls := by rw [List.length_set, hTL2]
                    have hR1 := ad_trig_tmp_read (k := 1) (by rw [hTL3]; decide)
                      (fb64List_getD_set_self (by rw [hTL2]; decide)) hwf1 hm3'
                    have hR0 := ad_trig_tmp_read (k := 0) (by rw [hTL3]; decide)
                      (by rw [fb64List_getD_set_ne (by decide),
                            fb64List_getD_set_self (by rw [hTL1]; decide)]) hwf0 hm3'
                    rw [show tmpPtr + BitVec.ofNat 64 (16 * 0) = tmpPtr by simp] at hR0
                    obtain ⟨F2, hS2, hU2⟩ := ad_trig_tmp_focus (k := 2) (by rw [hTL3]; decide) hm3'
                    clear hm2' hm3 hS1 hU1; sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hT2, hT1]
                    refine hSub _ m3 _ X ⟨w1, w0, F2, hR1, hR0, hS2, fun w2 m4 hwf2 hsub2 hm4 => ?_⟩
                    have hm4' := hU2 w2 m4 hm4
                    let tmps4 := tmps3.set 2 w2
                    have hTL4 : tmps4.length = slvs2TmpBalls := by rw [List.length_set, hTL3]
                    have hR2 := ad_trig_tmp_read (k := 2) (by rw [hTL4]; decide)
                      (fb64List_getD_set_self (by rw [hTL3]; decide)) hwf2 hm4'
                    clear hm3' hm4 hS2 hU2; sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hT2]
                    refine hSgn _ m4 _ X ⟨w2, _, hR2, hm4', fun rc2 _ hsgn2 _ => ?_⟩
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          exact hQ _ wdInit tmps4 m4 (Or.inr rfl) hTL4 hm4'
                            (fun h0 => absurd h0 (by decide))
                      · ftactic =>
                          have hw2Pos := hsgn2 hc
                          obtain ⟨F3, hS3, hU3⟩ := ad_trig_tmp_focus (k := 3)
                            (by rw [hTL4]; decide) hm4'
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hT3, hT2]
                          refine hSqrt _ m4 _ X ⟨w2, F3, hR2, hS3,
                            fun w3 m5 hwf3 _ hsq3 hm5 => ?_⟩
                          have hm5' := hU3 w3 m5 hm5
                          let tmps5 := tmps4.set 3 w3
                          have hTL5 : tmps5.length = slvs2TmpBalls := by rw [List.length_set, hTL4]
                          have hR3 := ad_trig_tmp_read (k := 3) (by rw [hTL5]; decide)
                            (fb64List_getD_set_self (by rw [hTL4]; decide)) hwf3 hm5'
                          clear hm4' hm5 hS3 hU3; sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hT3]
                          refine hSgn _ m5 _ X ⟨w3, _, hR3, hm5', fun rc3 _ hsgn3 _ => ?_⟩
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                exact hQ _ wdInit tmps5 m5 (Or.inr rfl) hTL5 hm5'
                                  (fun h0 => absurd h0 (by decide))
                            · ftactic =>
                                have hw3Pos := hsgn3 hc
                                obtain ⟨F4, hS4, hU4⟩ := ad_trig_tmp_focus (k := 4)
                                  (by rw [hTL5]; decide) hm5'
                                apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hT4, hT3]
                                refine hInv _ m5 _ X ⟨w3, F4, hR3, hS4,
                                  fun w4 m6 hwf4 _ hinv4 hm6 => ?_⟩
                                have hm6' := hU4 w4 m6 hm6
                                let tmps6 := tmps5.set 4 w4
                                have hTL6 : tmps6.length = slvs2TmpBalls := by
                                  rw [List.length_set, hTL5]
                                have hDer := fun t ht => ad_trig_asin_deriv_encl hsqr0 hOne1 hsub2
                                  hw2Pos hsq3 hw3Pos hinv4 (t := t) ht
                                clear hm5' hm6 hS4 hU4; sym => fsteps_nogrp; ftactic =>
                                refine wp_join0_jump hJend fun Jend hJend => ?_
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => -- op == 12 (ACOS)
                                      have h12 : opBV = 12#64 := hc
                                      have hR4 := ad_trig_tmp_read (k := 4) (by rw [hTL6]; decide)
                                        (fb64List_getD_set_self (by rw [hTL5]; decide)) hwf4 hm6'
                                      obtain ⟨F5, hS5, hU5⟩ := ad_trig_tmp_focus (k := 5)
                                        (by rw [hTL6]; decide) hm6'
                                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                      rw [hT5, hT4]
                                      refine hNeg _ m6 _ X ⟨w4, F5, hR4, hS5,
                                        fun w5 m7 hwf5 hneg5 hm7 => ?_⟩
                                      have hm7' := hU5 w5 m7 hm7
                                      have hTL7 : (tmps6.set 5 w5).length = slvs2TmpBalls := by
                                        rw [List.length_set, hTL6]
                                      have hR5 := ad_trig_tmp_read (k := 5) (by rw [hTL7]; decide)
                                        (fb64List_getD_set_self (by rw [hTL6]; decide)) hwf5 hm7'
                                      have hRda := fb64WordAt_reads
                                        (by fperm hm7' : (Fb64WordAt daPtr wda ⋆ _) m7) hWfDa
                                      have hSdi : (Fb64Slot diPtr ⋆ (Fb64WordAt vaPtr wa ⋆
                                          Fb64WordAt daPtr wda ⋆
                                          Slvs2Fb64ArrayAt tmpPtr (tmps6.set 5 w5) ⋆ R)) m7 :=
                                        fb64WordAt_to_slot (by fperm hm7')
                                      clear hm6' hm7 hS5 hU5; sym => fsteps_nogrp; ftactic =>
                                      apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hT5]
                                      refine hMul _ m7 _ X ⟨w5, wda, _, hR5, hRda, hSdi,
                                        fun w m8 hwf hmul hm8 =>
                                          hJend (w, tmps6.set 5 w5) m8 ⟨hTL7, by fperm hm8, hwf,
                                            fun h => absurd (h12.symm.trans h) (by decide),
                                            fun h => absurd (h12.symm.trans h) (by decide),
                                            fun h => absurd (h12.symm.trans h) (by decide),
                                            fun _ _ _ _ hu hu' hsu =>
                                              ad_trig_acos_encl hLo hHi hDer hneg5 hmul
                                                hu hu' hsu⟩⟩
                                  · ftactic => -- op == 11 (ASIN)
                                      have h11 : opBV = 11#64 := h1112.resolve_right hc
                                      have hR4 := ad_trig_tmp_read (k := 4) (by rw [hTL6]; decide)
                                        (fb64List_getD_set_self (by rw [hTL5]; decide)) hwf4 hm6'
                                      have hRda := fb64WordAt_reads
                                        (by fperm hm6' : (Fb64WordAt daPtr wda ⋆ _) m6) hWfDa
                                      have hSdi : (Fb64Slot diPtr ⋆ (Fb64WordAt vaPtr wa ⋆
                                          Fb64WordAt daPtr wda ⋆
                                          Slvs2Fb64ArrayAt tmpPtr tmps6 ⋆ R)) m6 :=
                                        fb64WordAt_to_slot (by fperm hm6')
                                      apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hT4]
                                      refine hMul _ m6 _ X ⟨w4, wda, _, hR4, hRda, hSdi,
                                        fun w m7 hwf hmul hm7 =>
                                          hJend (w, tmps6) m7 ⟨hTL6, by fperm hm7, hwf,
                                            fun h => absurd (h11.symm.trans h) (by decide),
                                            fun h => absurd (h11.symm.trans h) (by decide),
                                            fun _ _ _ _ hu hu' hsu =>
                                              ad_trig_asin_encl hLo hHi hDer hmul hu hu' hsu,
                                            fun h => absurd (h11.symm.trans h) (by decide)⟩⟩

/-! ## 3. `slvs2_ad_node_wp` (fn 47) -/

private def AdNodeJoinInv (inPtr scrPtr : BitVec 64) (ws : List (BitVec 64)) (P : Slvs2Problem)
    (v2fWs : List (BitVec 32)) (valWs resWs dWs jWs : List Fb64Word) (R : Mem 64 → Prop)
    (idx : Nat) (hidx : idx < P.nNodes) (tvFin : Fin P.nVars)
    (st : List Fb64Word × Fb64Word) (m' : Mem 64) : Prop :=
  st.1.length = slvs2TmpBalls ∧ st.2.Wf ∧
  (array64 inPtr ws ⋆
    Slvs2ScrMem scrPtr P st.1 v2fWs valWs resWs (dWs.set idx st.2) jWs ⋆ R) m' ∧
  (st.2.rad_m ≠ fb64IndetRad →
    Slvs2SlopeNodeOkAt P valWs (dWs.set idx st.2) tvFin ⟨idx, hidx⟩)

public theorem slvs2_ad_node_wp (Γ : Env)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hNeg : Γ.Has "brep_fb64_neg" brepFb64NegSpec)
    (hSqr : Γ.Has "brep_fb64_sqr" brepFb64SqrSpec)
    (hSgn : Γ.Has "brep_fb64_sgn" brepFb64SgnSpec)
    (hInv : Γ.Has "slvs_ball_inv" slvs2BallInvSpec)
    (hAdTrig : Γ.Has "slvs2_ad_trig_node" slvs2AdTrigNodeSpec) :
    ∀ xs m Q X, slvs2AdNodeSpec xs m Q X → Func.wp Γ slvs2_ad_node.body xs m Q X := by
  dsimp [slvs2_ad_node]
  rintro ⟨inPtr, scrPtr, idx, targetVarBV, ⟨⟩⟩ m Q X
    ⟨ws, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hroF, hLens, hidx, htv, hValOk,
      hAdPre, hQ⟩
  unfold Func.wp slvs2_ad_node_body
  have hPV := validInput_valid hV
  have hE := validInput_extract hV
  have hWB := slvs1_valid_word_bounds hV
  have hnv := hPV.hnVars; have hme := hPV.hmEqs; have hnn := hPV.hnNodes
  unfold slvs2MaxVars slvs2MaxEqs slvs2MaxNodes at *
  have htL := hLens.1; have hvL := hLens.2.2.1
  have hdL : dWs.length = P.nNodes := (hLens.2.2.2.2 hroF).1
  have hiD : idx.toNat < dWs.length := by rw [hdL]; exact hidx
  have hNvEq := hE.2.2.2.1.symm; have hMeEq := hE.2.2.2.2.1.symm; have hNnEq := hE.2.2.2.2.2.1.symm
  have hNd := (hPV.hnodes ⟨idx.toNat, hidx⟩).2
  have hNdEq := hE.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨idx.toNat, hidx⟩
  have hOpLt := ad_node_op_le_12 hV hidx
  have hWsLenGe : 8 + 2 * P.nNodes ≤ ws.length := by dsimp only at hWB; omega
  clear hE hWB
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i ldNv ldMe ldNn ldOp ldA ldB
      rw [show ldNv = BitVec.ofNat 32 P.nVars from
            (u32_hi_eq_at (w0 := 0) (j := 3) rfl rfl (by omega)).trans (by rw [hNvEq]),
          show ldMe = BitVec.ofNat 32 P.mEqs from
            (u32_lo_eq_at (w0 := 0) (j := 4) rfl rfl (by omega)).trans (by rw [hMeEq]),
          show ldNn = BitVec.ofNat 32 P.nNodes from
            (u32_hi_eq_at (w0 := 0) (j := 5) rfl rfl (by omega)).trans (by rw [hNnEq]),
          show ldOp = BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * idx.toNat)) from
            u32_lo_eq_at (w0 := 8) (j := 4 * idx.toNat)
              (ad_node_op_word (by unfold slvs1MaxNodes; omega)) (by omega)
              (by rw [ad_node_op_word (by unfold slvs1MaxNodes; omega)]; omega),
          show ldA = BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * idx.toNat + 1)) from
            u32_load_at_eq (w0 := 8) (j := 4 * idx.toNat + 1)
              (ad_node_a_off (by unfold slvs1MaxNodes; omega))
              (by rw [ad_node_a_off (by unfold slvs1MaxNodes; omega)]; omega),
          show ldB = BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * idx.toNat + 2)) from
            u32_lo_eq_at (w0 := 8) (j := 4 * idx.toNat + 2)
              (ad_node_b_word (by unfold slvs1MaxNodes; omega)) (by omega)
              (by rw [ad_node_b_word (by unfold slvs1MaxNodes; omega)]; omega)]
      clear ldNv ldMe ldNn ldOp ldA ldB hNvEq hMeEq hNnEq
      let valPtr := scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)
      let dPtr := scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)
      rw [ad_node_val_ptr_eq scrPtr P.nVars (by omega),
        ad_node_d_ptr_eq scrPtr P.nVars P.mEqs P.nNodes (by omega) (by omega) (by omega)]
      have hPdi := ad_node_idx16_eq dPtr idx
      let aNat := slvs1GetU32 ws 8 (4 * idx.toNat + 1)
      let bNat := slvs1GetU32 ws 8 (4 * idx.toNat + 2)
      have haEq : (P.nodes ⟨idx.toNat, hidx⟩).a = aNat := by rw [hNdEq]; rfl
      have hbEq : (P.nodes ⟨idx.toNat, hidx⟩).b = bNat := by rw [hNdEq]; rfl
      let tvFin : Fin P.nVars := ⟨targetVarBV.toNat, htv⟩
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
                (fun _ => adPrefixOk_set_at hPV hidx hAdPre (hOkW hc))
      · sym =>
          fsteps_nogrp
          · ftactic => -- op == 0 (CONST)
              have hop : _ = Slvs2Op.const :=
                ad_node_op_of_eq 0 hidx hNdEq hOpLt (by decide) (by assumption)
              let w0 : Fb64Word := ⟨0#64, 0#32, 0#32⟩
              have hWf0 : w0.Wf := Or.inr ⟨by decide, by decide, by decide⟩
              obtain ⟨Fd, hSd, hUd⟩ := scr_focus_d hroF (k := idx.toNat) hiD hm
              obtain ⟨hs0, hs1, hs2, hm'⟩ := fb64Slot_store w0 hSd
              clear hm hSd; sym => fsteps_nogrp; ftactic =>
              refine ⟨by rw [hPdi]; exact hs0, ?_⟩; sym => fsteps_nogrp; ftactic =>
              refine ⟨by rw [hPdi]; exact hs1, ?_⟩; sym => fsteps_nogrp; ftactic =>
              refine ⟨by rw [hPdi]; exact hs2, ?_⟩; sym => fsteps_nogrp; ftactic =>
              exact hJend (tmps, w0) _ ⟨htL, hWf0,
                hUd w0 _ (by rw [ad_store_zero_eq hPdi]; exact hm'), ad_post_const hidx hdL hop⟩
          ftactic => -- op != 0
        refine wp_join0_jump hJend fun Jend hJend => ?_
        sym =>
          fsteps_nogrp
          · ftactic => -- op == 1 (PARAM)
              have hop : _ = Slvs2Op.param :=
                ad_node_op_of_eq 1 hidx hNdEq hOpLt (by decide) (by assumption)
              rw [hop, haEq] at hNd; have haLtV : aNat < P.nVars := hNd.1
              have ha64 := bv32_setWidth64_ofNat aNat (by omega)
              refine wp_join0_jump hJend fun Jend hJend => ?_
              sym =>
                fsteps_nogrp
                · ftactic => -- a == target_var -> 1.0
                    have heqV : tvFin.val = aNat := by
                      have h1 : (BitVec.ofNat 32 aNat).setWidth 64 = targetVarBV := by assumption
                      rw [ha64] at h1; have h2 := congrArg BitVec.toNat h1
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2; exact h2.symm
                    obtain ⟨Fd, hSd, hUd⟩ := scr_focus_d hroF (k := idx.toNat)
                      (by rw [hdL]; exact hidx) hm
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hPdi]
                    refine hFromF64 _ m _ X ⟨Fd, hSd, fun w m1 hwf hfinW _ hm1 => ?_⟩
                    have h1 := hfinW f64_one_bits_rat.1; rw [f64_one_bits_rat.2] at h1
                    exact hJend (tmps, w) m1 ⟨htL, hwf, hUd w m1 hm1,
                      ad_post_param_eq hidx hdL hop haEq heqV hwf h1⟩
                · ftactic => -- a != target_var -> 0.0
                    have hneV : tvFin.val ≠ aNat := fun heq => by
                      have hne : (BitVec.ofNat 32 aNat).setWidth 64 ≠ targetVarBV := by assumption
                      apply hne; rw [ha64]; apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact heq.symm
                    let w0 : Fb64Word := ⟨0#64, 0#32, 0#32⟩
                    have hWf0 : w0.Wf := Or.inr ⟨by decide, by decide, by decide⟩
                    obtain ⟨Fd, hSd, hUd⟩ := scr_focus_d hroF (k := idx.toNat)
                      (by rw [hdL]; exact hidx) hm
                    obtain ⟨hs0, hs1, hs2, hm'⟩ := fb64Slot_store w0 hSd
                    clear hm hSd; sym => fsteps_nogrp; ftactic =>
                    refine ⟨by rw [hPdi]; exact hs0, ?_⟩; sym => fsteps_nogrp; ftactic =>
                    refine ⟨by rw [hPdi]; exact hs1, ?_⟩; sym => fsteps_nogrp; ftactic =>
                    refine ⟨by rw [hPdi]; exact hs2, ?_⟩; sym => fsteps_nogrp; ftactic =>
                    exact hJend (tmps, w0) _ ⟨htL, hWf0,
                      hUd w0 _ (by rw [ad_store_zero_eq hPdi]; exact hm'),
                      ad_post_param_ne hidx hdL hop haEq hneV⟩
          ftactic => -- op != 1
        refine wp_join0_jump hJend fun Jend hJend => ?_
        sym =>
          fsteps_nogrp
          · ftactic => -- op == 2 (ADD)
              have hop : _ = Slvs2Op.add :=
                ad_node_op_of_eq 2 hidx hNdEq hOpLt (by decide) (by assumption)
              rw [hop, haEq, hbEq] at hNd
              have hRa := scr_read_d hroF hm (by rw [hdL]; omega) (hAdPre ⟨aNat, by omega⟩ hNd.1).1
              have hRb := scr_read_d hroF hm (by rw [hdL]; omega) (hAdPre ⟨bNat, by omega⟩ hNd.2).1
              obtain ⟨Fd, hSd, hUd⟩ := scr_focus_d hroF (k := idx.toNat) hiD hm
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [hPdi, bv32_setWidth64_ofNat aNat (by omega),
                bv32_setWidth64_ofNat bNat (by omega),
                ad_node_mul16_eq dPtr aNat, ad_node_mul16_eq dPtr bNat]
              refine hAdd _ m _ X ⟨_, _, Fd, hRa, hRb, hSd, fun w m1 hwf hadd hm1 =>
                hJend (tmps, w) m1 ⟨htL, hwf, hUd w m1 hm1, fun hne =>
                  ad_post_addsub hidx hdL hop haEq hbEq hNd.1 hNd.2 hwf hne
                    (fun _ hf _ x y hx hy => by rw [hf rfl]; exact hadd x y hx hy) (Or.inl rfl)⟩⟩
          ftactic => -- op != 2
        refine wp_join0_jump hJend fun Jend hJend => ?_
        sym =>
          fsteps_nogrp
          · ftactic => -- op == 3 (SUB)
              have hop : _ = Slvs2Op.sub :=
                ad_node_op_of_eq 3 hidx hNdEq hOpLt (by decide) (by assumption)
              rw [hop, haEq, hbEq] at hNd
              have hRa := scr_read_d hroF hm (by rw [hdL]; omega) (hAdPre ⟨aNat, by omega⟩ hNd.1).1
              have hRb := scr_read_d hroF hm (by rw [hdL]; omega) (hAdPre ⟨bNat, by omega⟩ hNd.2).1
              obtain ⟨Fd, hSd, hUd⟩ := scr_focus_d hroF (k := idx.toNat) hiD hm
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [hPdi, bv32_setWidth64_ofNat aNat (by omega),
                bv32_setWidth64_ofNat bNat (by omega),
                ad_node_mul16_eq dPtr aNat, ad_node_mul16_eq dPtr bNat]
              refine hSub _ m _ X ⟨_, _, Fd, hRa, hRb, hSd, fun w m1 hwf hsub hm1 =>
                hJend (tmps, w) m1 ⟨htL, hwf, hUd w m1 hm1, fun hne =>
                  ad_post_addsub hidx hdL hop haEq hbEq hNd.1 hNd.2 hwf hne
                    (fun _ _ hf x y hx hy => by rw [hf rfl]; exact hsub x y hx hy) (Or.inr rfl)⟩⟩
          ftactic => -- op != 3
        refine wp_join0_jump hJend fun Jend hJend => ?_
        sym =>
          fsteps_nogrp
          · ftactic => -- op == 4 (MUL)
              have hop : _ = Slvs2Op.mul :=
                ad_node_op_of_eq 4 hidx hNdEq hOpLt (by decide) (by assumption)
              rw [hop, haEq, hbEq] at hNd
              have hRda := scr_read_d hroF hm (by rw [hdL]; omega) (hAdPre ⟨aNat, by omega⟩ hNd.1).1
              have hRvb := scr_read_val hm (by rw [hvL]; omega)
                (hValOk ⟨bNat, by omega⟩ (by omega)).1
              obtain ⟨F0, hS0, hU0⟩ := scr_focus_tmp (k := 0) (by rw [htL]; decide) hm
              rw [show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hS0 hU0
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [bv32_setWidth64_ofNat aNat (by omega), bv32_setWidth64_ofNat bNat (by omega),
                ad_node_mul16_eq dPtr aNat, ad_node_mul16_eq valPtr bNat]
              refine hMul _ m _ X ⟨_, _, F0, hRda, hRvb, hS0, fun w0 m1 hwf0 hmul0 hm1 => ?_⟩
              have hm1' := hU0 w0 m1 hm1
              have hRva := scr_read_val hm1' (by rw [hvL]; omega)
                (hValOk ⟨aNat, by omega⟩ (by omega)).1
              have hRdb := scr_read_d hroF hm1' (by rw [hdL]; omega)
                (hAdPre ⟨bNat, by omega⟩ hNd.2).1
              obtain ⟨F1, hS1, hU1⟩ := scr_focus_tmp (k := 1)
                (by rw [List.length_set, htL]; decide) hm1'
              clear hm hm1 hS0 hU0; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [ad_node_mul16_eq valPtr aNat, ad_node_mul16_eq dPtr bNat]
              refine hMul _ m1 _ X ⟨_, _, F1, hRva, hRdb, hS1, fun w1 m2 hwf1 hmul1 hm2 => ?_⟩
              have hm2' := hU1 w1 m2 hm2
              have hR0 := scr_read_tmp_set0_after1 htL hwf0 hm2'
              have hR1 := scr_read_tmp_set_self (by rw [List.length_set, htL]; decide) hwf1 hm2'
              obtain ⟨Fd, hSd, hUd⟩ := scr_focus_d hroF (k := idx.toNat) hiD hm2'
              clear hm1' hm2 hS1 hU1; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hPdi]
              refine hAdd _ m2 _ X ⟨w0, w1, Fd, hR0, hR1, hSd, fun w m3 hwf hadd hm3 =>
                hJend ((tmps.set 0 w0).set 1 w1, w) m3
                  ⟨by rw [List.length_set, List.length_set, htL], hwf, hUd w m3 hm3,
                   ad_post_mul hidx hdL hop haEq hbEq hNd.1 hNd.2 hwf hmul0 hmul1 hadd⟩⟩
          ftactic => -- op != 4
        refine wp_join0_jump hJend fun Jend hJend => ?_
        sym =>
          fsteps_nogrp
          · ftactic => -- op == 5 (DIV)
              have hop : _ = Slvs2Op.div :=
                ad_node_op_of_eq 5 hidx hNdEq hOpLt (by decide) (by assumption)
              rw [hop, haEq, hbEq] at hNd
              have hvaOk := hValOk ⟨aNat, by omega⟩ (by omega)
              have hvbOk := hValOk ⟨bNat, by omega⟩ (by omega)
              have hDivNz := div_hnz_of_krawIv (by
                have h := (hValOk ⟨idx.toNat, hidx⟩ hidx).2.2; rw [hop] at h
                have h1 := (h (by rw [haEq]; omega) (by rw [hbEq]; omega)).1
                unfold slvs2Fb64ListToKrawIv at h1
                have hbF : (⟨(P.nodes ⟨idx.toNat, hidx⟩).b, by rw [hbEq]; omega⟩ : Fin P.nNodes).val
                    = bNat := hbEq
                rwa [hbF] at h1)
              have hRda := scr_read_d hroF hm (by rw [hdL]; omega) (hAdPre ⟨aNat, by omega⟩ hNd.1).1
              have hRvb := scr_read_val hm (by rw [hvL]; omega) hvbOk.1
              obtain ⟨F0, hS0, hU0⟩ := scr_focus_tmp (k := 0) (by rw [htL]; decide) hm
              rw [show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hS0 hU0
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [bv32_setWidth64_ofNat aNat (by omega), bv32_setWidth64_ofNat bNat (by omega),
                ad_node_mul16_eq dPtr aNat, ad_node_mul16_eq valPtr bNat]
              refine hMul _ m _ X ⟨_, _, F0, hRda, hRvb, hS0, fun w0 m1 hwf0 hmul0 hm1 => ?_⟩
              have hm1' := hU0 w0 m1 hm1
              have hRva := scr_read_val hm1' (by rw [hvL]; omega) hvaOk.1
              have hRdb := scr_read_d hroF hm1' (by rw [hdL]; omega)
                (hAdPre ⟨bNat, by omega⟩ hNd.2).1
              obtain ⟨F1, hS1, hU1⟩ := scr_focus_tmp (k := 1)
                (by rw [List.length_set, htL]; decide) hm1'
              clear hm hm1 hS0 hU0; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [ad_node_mul16_eq valPtr aNat, ad_node_mul16_eq dPtr bNat]
              refine hMul _ m1 _ X ⟨_, _, F1, hRva, hRdb, hS1, fun w1 m2 hwf1 hmul1 hm2 => ?_⟩
              have hm2' := hU1 w1 m2 hm2
              let tmps2 := (tmps.set 0 w0).set 1 w1
              have htL2 : tmps2.length = slvs2TmpBalls := by
                rw [List.length_set, List.length_set, htL]
              have hR0 := scr_read_tmp_set0_after1 htL hwf0 hm2'
              have hR1 := scr_read_tmp_set_self (by rw [List.length_set, htL]; decide) hwf1 hm2'
              obtain ⟨F2, hS2, hU2⟩ := scr_focus_tmp (k := 2) (by rw [htL2]; decide) hm2'
              clear hm1' hm2 hS1 hU1; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine hSub _ m2 _ X ⟨w0, w1, F2, hR0, hR1, hS2, fun w2 m3 hwf2 hsub2 hm3 => ?_⟩
              have hm3' := hU2 w2 m3 hm3
              let tmps3 := tmps2.set 2 w2
              have htL3 : tmps3.length = slvs2TmpBalls := by rw [List.length_set, htL2]
              have hRvb3 := scr_read_val hm3' (by rw [hvL]; omega) hvbOk.1
              obtain ⟨F3, hS3, hU3⟩ := scr_focus_tmp (k := 3) (by rw [htL3]; decide) hm3'
              clear hm2' hm3 hS2 hU2; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [ad_node_mul16_eq valPtr bNat]
              refine hSqr _ m3 _ X ⟨_, F3, hRvb3, hS3, fun w3 m4 hwf3 hsqr3 hm4 => ?_⟩
              have hm4' := hU3 w3 m4 hm4
              let tmps4 := tmps3.set 3 w3
              have htL4 : tmps4.length = slvs2TmpBalls := by rw [List.length_set, htL3]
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
                    have htL5 : tmps5.length = slvs2TmpBalls := by rw [List.length_set, htL4]
                    have hR2 := scr_read_tmp_set2_after34 htL2 hwf2 hm5'
                    have hR4 := scr_read_tmp_set_self (by rw [htL4]; decide) hwf4 hm5'
                    obtain ⟨Fd, hSd, hUd⟩ := scr_focus_d hroF (k := idx.toNat)
                      (by rw [hdL]; exact hidx) hm5'
                    clear hm4' hm5 hS4 hU4; sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hPdi]
                    refine hMul _ m5 _ X ⟨w2, w4, Fd, hR2, hR4, hSd, fun w m6 hwf hmul6 hm6 =>
                      hJend (tmps5, w) m6 ⟨htL5, hwf, hUd w m6 hm6,
                        ad_post_div hidx hdL hop haEq hbEq hNd.1 hNd.2 hwf hvbOk.2.1 hDivNz
                          hmul0 hmul1 hsub2 hsqr3 (hsgnP hc) hinv4 hmul6⟩⟩
          ftactic => -- op != 5
        refine wp_join0_jump hJend fun Jend hJend => ?_
        sym =>
          fsteps_nogrp
          · ftactic => -- op == 6 (NEG)
              have hop : _ = Slvs2Op.neg :=
                ad_node_op_of_eq 6 hidx hNdEq hOpLt (by decide) (by assumption)
              rw [hop, haEq] at hNd
              have hRa := scr_read_d hroF hm (by rw [hdL]; omega) (hAdPre ⟨aNat, by omega⟩ hNd.1).1
              obtain ⟨Fd, hSd, hUd⟩ := scr_focus_d hroF (k := idx.toNat) hiD hm
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [hPdi, bv32_setWidth64_ofNat aNat (by omega), ad_node_mul16_eq dPtr aNat]
              refine hNeg _ m _ X ⟨_, Fd, hRa, hSd, fun w m1 hwf hneg hm1 =>
                hJend (tmps, w) m1 ⟨htL, hwf, hUd w m1 hm1,
                  ad_post_neg hidx hdL hop haEq hNd.1 hwf hneg⟩⟩
          ftactic => -- op != 6
        refine wp_join0_jump hJend fun Jend hJend => ?_
        sym =>
          fsteps_nogrp
          · ftactic => -- op == 7 (SQRT)
              have hop : _ = Slvs2Op.sqrt :=
                ad_node_op_of_eq 7 hidx hNdEq hOpLt (by decide) (by assumption)
              rw [hop, haEq] at hNd
              have hviOk := hValOk ⟨idx.toNat, hidx⟩ hidx
              have hRva := scr_read_val hm (by rw [hvL]; omega)
                (hValOk ⟨aNat, by omega⟩ (by omega)).1
              have hRvi := scr_read_val hm (by rw [hvL]; exact hidx) hviOk.1
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [bv32_setWidth64_ofNat aNat (by omega), ad_node_mul16_eq valPtr aNat]
              refine hSgn _ m _ X ⟨_, _, hRva, hm, fun rc1 _ hsgn1 _ => ?_⟩
              sym =>
                fsteps_nogrp
                · tactic =>
                    exact hQ _ tmps dWs m (by decide) (by decide) htL hdL hm
                      (fun h0 => absurd h0 (by decide))
                · ftactic =>
                    have hLoPos := (brep_fb64_sgn_pos_lo (hsgn1 hc)).2
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [ad_node_idx16_eq valPtr]
                    refine hSgn _ m _ X ⟨_, _, hRvi, hm, fun rc2 _ _ _ => ?_⟩
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          exact hQ _ tmps dWs m (by decide) (by decide) htL hdL hm
                            (fun h0 => absurd h0 (by decide))
                      · ftactic =>
                          obtain ⟨F0, hS0, hU0⟩ := scr_focus_tmp (k := 0) (by rw [htL]; decide) hm
                          rw [show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hS0 hU0
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          rw [ad_node_idx16_eq valPtr]
                          refine hAdd _ m _ X ⟨_, _, F0, hRvi, hRvi, hS0,
                            fun w0 m1 hwf0 hadd0 hm1 => ?_⟩
                          have hm1' := hU0 w0 m1 hm1
                          let tmps1 := tmps.set 0 w0
                          have htL1 : tmps1.length = slvs2TmpBalls := by rw [List.length_set, htL]
                          have hR0 := scr_read_tmp_set_self (by rw [htL]; decide) hwf0 hm1'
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
                                have htL2 : tmps2.length = slvs2TmpBalls := by
                                  rw [List.length_set, htL1]
                                have hRda2 := scr_read_d hroF hm2' (by rw [hdL]; omega)
                                  (hAdPre ⟨aNat, by omega⟩ hNd.1).1
                                have hR1 := scr_read_tmp_set_self (by rw [htL1]; decide) hwf1 hm2'
                                obtain ⟨Fd, hSd, hUd⟩ := scr_focus_d hroF (k := idx.toNat)
                                  (by rw [hdL]; exact hidx) hm2'
                                clear hm1' hm2 hS1 hU1; sym => fsteps_nogrp; ftactic =>
                                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                rw [hPdi, ad_node_mul16_eq dPtr aNat]
                                refine hMul _ m2 _ X ⟨_, w1, Fd, hRda2, hR1, hSd,
                                  fun w m3 hwf hmul3 hm3 => hJend (tmps2, w) m3
                                    ⟨htL2, hwf, hUd w m3 hm3, ad_post_sqrt hidx hdL hop haEq hNd.1
                                      hwf hviOk hLoPos hadd0 (hsgn3 hc) hinv1 hmul3⟩⟩
          ftactic => -- op != 7
        refine wp_join0_jump hJend fun Jend hJend => ?_
        sym =>
          fsteps_nogrp
          · ftactic => -- op == 8 (SQUARE)
              have hop : _ = Slvs2Op.square :=
                ad_node_op_of_eq 8 hidx hNdEq hOpLt (by decide) (by assumption)
              rw [hop, haEq] at hNd
              have hRva := scr_read_val hm (by rw [hvL]; omega)
                (hValOk ⟨aNat, by omega⟩ (by omega)).1
              obtain ⟨F0, hS0, hU0⟩ := scr_focus_tmp (k := 0) (by rw [htL]; decide) hm
              rw [show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hS0 hU0
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [bv32_setWidth64_ofNat aNat (by omega), ad_node_mul16_eq valPtr aNat]
              refine hAdd _ m _ X ⟨_, _, F0, hRva, hRva, hS0, fun w0 m1 hwf0 hadd0 hm1 => ?_⟩
              have hm1' := hU0 w0 m1 hm1
              let tmps1 := tmps.set 0 w0
              have htL1 : tmps1.length = slvs2TmpBalls := by rw [List.length_set, htL]
              have hR0 := scr_read_tmp_set_self (by rw [htL]; decide) hwf0 hm1'
              rw [show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hR0
              have hRda1 := scr_read_d hroF hm1' (by rw [hdL]; omega)
                (hAdPre ⟨aNat, by omega⟩ hNd.1).1
              obtain ⟨Fd, hSd, hUd⟩ := scr_focus_d hroF (k := idx.toNat) hiD hm1'
              clear hm hm1 hS0 hU0; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [hPdi, ad_node_mul16_eq dPtr aNat]
              refine hMul _ m1 _ X ⟨w0, _, Fd, hR0, hRda1, hSd, fun w m2 hwf hmul2 hm2 =>
                hJend (tmps1, w) m2 ⟨htL1, hwf, hUd w m2 hm2,
                  ad_post_square hidx hdL hop haEq hNd.1 hwf hadd0 hmul2⟩⟩
          · ftactic => -- else: trig ops 9..12 via slvs2_ad_trig_node
              have hTrigC := ad_node_op_trig_cases hOpLt (by assumption) (by assumption)
                (by assumption) (by assumption) (by assumption) (by assumption)
                (by assumption) (by assumption) (by assumption)
              have haLtI := ad_node_trig_a_lt hidx (hPV.hnodes ⟨idx.toNat, hidx⟩) hNdEq hOpLt
                haEq hTrigC
              obtain ⟨Ft, hSt, hUt⟩ := scr_focus_ad_trig hroF haLtI (by rw [hdL]; exact hidx)
                (by rw [hvL]; omega) hm
              have hOp64 := bv32_setWidth64_ofNat (slvs1GetU32 ws 8 (4 * idx.toNat)) (by omega)
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [hPdi, bv32_setWidth64_ofNat aNat (by omega), ad_node_mul16_eq valPtr aNat,
                ad_node_mul16_eq dPtr aNat, hOp64]
              refine hAdTrig _ m _ X ⟨_, _, _, tmps, Ft, (hValOk ⟨aNat, by omega⟩ (by omega)).1,
                (hAdPre ⟨aNat, by omega⟩ haLtI).1, htL,
                by rcases hTrigC with h | h | h | h <;> rw [h] <;> simp, hSt,
                fun rc w tmps' m1 _ htL' hm1 hOk => ?_⟩
              have hm1' := hUt w tmps' m1 hm1
              sym =>
                fsteps_nogrp
                · tactic =>
                    exact hQ _ tmps' (dWs.set idx.toNat w) m1 (by decide) (by decide) htL'
                      (by rw [List.length_set, hdL]) hm1' (fun h0 => absurd h0 (by decide))
                · tactic =>
                    obtain ⟨hwf, h9, h10, h11, h12⟩ := hOk hc
                    exact hJend (tmps', w) m1 ⟨htL', hwf, hm1',
                      ad_post_trig hidx hdL hNdEq rfl hTrigC haEq haLtI hwf
                        (fun h => h9 (by rw [h])) (fun h => h10 (by rw [h]))
                        (fun h => h11 (by rw [h])) (fun h => h12 (by rw [h]))⟩

/-! ## 4. `slvs2_ad_column_wp` (fn 48) -/

public theorem slvs2_ad_column_wp (Γ : Env)
    (hAdNode : Γ.Has "slvs2_ad_node" slvs2AdNodeSpec) :
    ∀ xs m Q X, slvs2AdColumnSpec xs m Q X → Func.wp Γ slvs2_ad_column.body xs m Q X := by
  dsimp [slvs2_ad_column]
  rintro ⟨inPtr, scrPtr, colBV, ⟨⟩⟩ m Q X
    ⟨ws, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hroF, hLens, hcol, hValOk, hJacPre, hQ⟩
  unfold Func.wp slvs2_ad_column_body
  have hPV := validInput_valid hV
  have hE := validInput_extract hV
  have hWB := slvs1_valid_word_bounds hV
  have hnv := hPV.hnVars; have hme := hPV.hmEqs; have hnn := hPV.hnNodes; have hnc := hPV.hnConsts
  unfold slvs2MaxVars slvs2MaxEqs slvs2MaxNodes slvs2MaxConsts at *
  have hdL : dWs.length = P.nNodes := (hLens.2.2.2.2 hroF).1
  have hjL : jWs.length = P.mEqs * P.mEqs := (hLens.2.2.2.2 hroF).2
  have hmIn : (array64 inPtr ws ⋆ (Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R)) m :=
    by fperm hm
  have hLdNv := inBuf_load_u32 (j := 3) (by omega) hmIn
  have hLdMe := inBuf_load_u32 (j := 4) (by omega) hmIn
  have hLdNn := inBuf_load_u32 (j := 5) (by omega) hmIn
  have hLdNc := inBuf_load_u32 (j := 6) (by omega) hmIn
  rw [← hE.2.2.2.1] at hLdNv; rw [← hE.2.2.2.2.1] at hLdMe
  rw [← hE.2.2.2.2.2.1] at hLdNn; rw [← hE.2.2.2.2.2.2.1] at hLdNc
  have hNn64 := bv32_setWidth64_ofNat P.nNodes (by omega)
  have hNc64 := bv32_setWidth64_ofNat P.nConsts (by omega)
  have hAlMe := bv64_align8_4x P.mEqs (by omega)
  let wEq := 8 + 2 * P.nNodes + P.nConsts
  let mU32 := slvs1Align8 (4 * P.mEqs) / 8
  let wFree := wEq + mU32
  have ha8 := slvs1Align8_div8_mul8 (4 * P.mEqs)
  have hcolBnd : 2 * wFree + colBV.toNat < 2 * ws.length := by
    have h4m : 4 * P.mEqs ≤ slvs1Align8 (4 * P.mEqs) := by unfold slvs1Align8; omega
    dsimp only [wFree, wEq, mU32]; omega
  let colFin : Fin P.mEqs := ⟨colBV.toNat, hcol⟩
  have hTvEq : slvs1GetU32 ws wFree colBV.toNat = (P.freeIdx colFin).val :=
    (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 colFin).symm
  have hTvLt : (P.freeIdx colFin).val < P.nVars := (P.freeIdx colFin).isLt
  have hTv64 : (BitVec.ofNat 32 (slvs1GetU32 ws wFree colBV.toNat)).setWidth 64 =
      BitVec.ofNat 64 (P.freeIdx colFin).val := by
    rw [hTvEq]; exact bv32_setWidth64_ofNat (P.freeIdx colFin).val (by omega)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ⟨_, by simpa using hLdNv, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨_, by simpa using hLdMe, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨_, by simpa using hLdNn, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨_, by simpa using hLdNc, ?_⟩; sym => fsteps_nogrp; ftactic =>
      rename_i ldTv
      have hTvOff : (64#64 + 16#64 * (BitVec.ofNat 32 P.nNodes).setWidth 64 +
          8#64 * (BitVec.ofNat 32 P.nConsts).setWidth 64 +
          (4 * (BitVec.ofNat 32 P.mEqs).setWidth 64 + 7 &&& ~~~7) + 4#64 * colBV).toNat =
          8 * wFree + 4 * colBV.toNat := by
        have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
        have h4m : slvs1Align8 (4 * P.mEqs) ≤ 8200 := by unfold slvs1Align8; omega
        rw [hNn64, hNc64, hAlMe, ← ha8, bv64_free_off, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]
      have hldTv : ldTv = BitVec.ofNat 32 (slvs1GetU32 ws wFree colBV.toNat) :=
        u32_load_at_eq (w0 := wFree) (j := colBV.toNat) hTvOff (by rw [hTvOff]; omega)
      rw [hldTv]; clear ldTv hldTv hTvOff
      floop_inv
        (inv := fun (i, ()) ml =>
          ∃ (tmps' dWs' : List Fb64Word),
            i.toNat ≤ P.nNodes ∧
            tmps'.length = slvs2TmpBalls ∧
            dWs'.length = P.nNodes ∧
            (array64 inPtr ws ⋆
              Slvs2ScrMem scrPtr P tmps' v2fWs valWs resWs dWs' jWs ⋆ R) ml ∧
            Slvs2AdPrefixOk P valWs dWs' (P.freeIdx colFin) i.toNat)
        (μ := fun (i, ()) => P.nNodes - i.toNat)
      · fjump
        exact ⟨tmps, dWs, Nat.zero_le _, hLens.1, hdL, hm,
          fun k hk => by change k.val < 0 at hk; omega⟩
      · rename_i ih tmps' dWs' hiLe htL' hdL' hm' hAdPre'
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < P.nNodes := by
                have hlt : i.toNat < P.nNodes % 2 ^ 32 % 2 ^ 64 := by assumption
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hlt; exact hlt
              have hLens' : Slvs2ScrLens P tmps' v2fWs valWs resWs dWs' jWs :=
                ⟨htL', hLens.2.1, hLens.2.2.1, hLens.2.2.2.1, fun _ => ⟨hdL', hjL⟩⟩
              have htvToN :
                  ((BitVec.ofNat 32 (slvs1GetU32 ws wFree colBV.toNat)).setWidth 64).toNat =
                  (P.freeIdx colFin).val := by
                rw [hTv64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have htvFinEq : (⟨((BitVec.ofNat 32
                  (slvs1GetU32 ws wFree colBV.toNat)).setWidth 64).toNat,
                  by rw [htvToN]; exact hTvLt⟩ : Fin P.nVars) = P.freeIdx colFin :=
                Fin.ext htvToN
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine hAdNode _ _ _ X ⟨ws, P, tmps', valWs, resWs, dWs', jWs, v2fWs, R,
                hm', hV, hroF, hLens', hiLt, by rw [htvToN]; exact hTvLt, hValOk,
                by rw [htvFinEq]; exact hAdPre',
                fun rc tmps'' dWs'' m'' hNe1 hNe2 htL'' hdL'' hm'' hOk => ?_⟩
              sym =>
                fsteps_nogrp
                · tactic =>
                    exact hQ rc tmps'' dWs'' jWs m'' hNe1 hNe2 htL'' hdL'' hjL hm''
                      (fun h0 => absurd h0 hc)
                · tactic =>
                    have hi1 : (i + 1).toNat = i.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    rw [hi1]; omega
                · tactic =>
                    have hrc0 : rc = 0#64 := hc
                    have hi1 : (i + 1).toNat = i.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    refine ⟨tmps'', dWs'', by rw [hi1]; omega, htL'', hdL'', hm'', ?_⟩
                    rw [hi1]
                    have hok1 := hOk hrc0
                    rwa [htvFinEq] at hok1
          · ftactic =>
              have hiEq : i.toNat = P.nNodes := by
                have hnot : ¬(i.toNat < P.nNodes % 2 ^ 32 % 2 ^ 64) := by assumption
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnot; omega
              rw [hiEq] at hAdPre'
              let dPtr := scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)
              let jPtr := scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)
              floop_inv
                (inv := fun (row, ()) ml2 =>
                  ∃ jWs' : List Fb64Word,
                    row.toNat ≤ P.mEqs ∧
                    jWs'.length = P.mEqs * P.mEqs ∧
                    (array64 inPtr ws ⋆
                      Slvs2ScrMem scrPtr P tmps' v2fWs valWs resWs dWs' jWs' ⋆ R) ml2 ∧
                    (∀ (r c : Fin P.mEqs), c.val < colBV.toNat →
                      jWs'.getD (r.val * P.mEqs + c.val) slvs2Fb64IndetWord =
                        jWs.getD (r.val * P.mEqs + c.val) slvs2Fb64IndetWord) ∧
                    (∀ r : Fin P.mEqs, r.val < row.toNat →
                      jWs'.getD (r.val * P.mEqs + colBV.toNat) slvs2Fb64IndetWord =
                        dWs'.getD (P.eqRoots r).val slvs2Fb64IndetWord))
                (μ := fun (row, ()) => P.mEqs - row.toNat)
              · fjump
                exact ⟨jWs, Nat.zero_le _, hjL, hm', fun _ _ _ => rfl,
                  fun r hr => by change r.val < 0 at hr; omega⟩
              · rename_i ih2 jWs' hrowLe hjL' hm2' hOldCols hCurCol
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rename_i ldRt
                      have hrowLt : row.toNat < P.mEqs := by
                        have hlt : row.toNat < P.mEqs % 2 ^ 32 % 2 ^ 64 := by assumption
                        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hlt
                        exact hlt
                      have hLdRtEq : ldRt = BitVec.ofNat 32 (slvs1GetU32 ws wEq row.toNat) := by
                        dsimp only [ldRt]
                        have hRtOff := ad_col_rt_off hPV row hrowLt
                        exact u32_load_at_eq (w0 := wEq) (j := row.toNat) hRtOff
                          (by rw [hRtOff]; omega)
                      rw [hLdRtEq]
                      let rootFin : Fin P.nNodes := P.eqRoots ⟨row.toNat, hrowLt⟩
                      have hRtEq : slvs1GetU32 ws wEq row.toNat = rootFin.val :=
                        (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨row.toNat, hrowLt⟩).symm
                      have hRtLt : rootFin.val < P.nNodes := rootFin.isLt
                      let dstNat := row.toNat * P.mEqs + colBV.toNat
                      have hdstLt : dstNat < P.mEqs * P.mEqs := by
                        have h1 : (row.toNat + 1) * P.mEqs ≤ P.mEqs * P.mEqs :=
                          Nat.mul_le_mul_right _ (by omega)
                        rw [Nat.add_mul, Nat.one_mul] at h1; dsimp only [dstNat]; omega
                      have hPDrt : scrPtr + 512 +
                          (4 * (BitVec.ofNat 32 P.nVars).setWidth 64 + 7 &&& ~~~7) +
                          (BitVec.ofNat 32 P.nNodes).setWidth 64 * 16 +
                          (BitVec.ofNat 32 P.mEqs).setWidth 64 * 16 +
                          (BitVec.ofNat 32 (slvs1GetU32 ws wEq row.toNat)).setWidth 64 * 16 =
                          dPtr + BitVec.ofNat 64 (16 * rootFin.val) := by
                        rw [hRtEq]; exact ad_col_d_ptr scrPtr hPV hRtLt
                      have hPJdst : scrPtr + 512 +
                          (4 * (BitVec.ofNat 32 P.nVars).setWidth 64 + 7 &&& ~~~7) +
                          (BitVec.ofNat 32 P.nNodes).setWidth 64 * 16 +
                          (BitVec.ofNat 32 P.mEqs).setWidth 64 * 16 +
                          (BitVec.ofNat 32 P.nNodes).setWidth 64 * 16 +
                          (row * (BitVec.ofNat 32 P.mEqs).setWidth 64 + colBV) * 16 =
                          jPtr + BitVec.ofNat 64 (16 * dstNat) :=
                        ad_col_j_ptr scrPtr hPV row colBV
                      obtain ⟨hL0, hS0c, hL1, hS1c, hL2, hS2c, hmCpy⟩ :=
                        scr_copy_d_to_j (rt := rootFin.val) (dst := dstNat) hroF
                          (by rw [hdL']; exact hRtLt) (by rw [hjL']; exact hdstLt) hm2'
                      rw [← hPDrt] at hL0 hL1 hL2; rw [← hPJdst] at hS0c hS1c hS2c hL1 hL2
                      refine ⟨_, by simpa using hL0, ?_⟩; sym => fsteps_nogrp; ftactic =>
                      refine ⟨by simpa using hS0c, ?_⟩; sym => fsteps_nogrp; ftactic =>
                      refine ⟨_, by simpa using hL1, ?_⟩; sym => fsteps_nogrp; ftactic =>
                      refine ⟨by simpa using hS1c, ?_⟩; sym => fsteps_nogrp; ftactic =>
                      refine ⟨_, by simpa using hL2, ?_⟩; sym => fsteps_nogrp; ftactic =>
                      refine ⟨by simpa using hS2c, ?_⟩
                      have hrow1 : (row + 1).toNat = row.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      sym =>
                        fsteps_nogrp
                        · tactic => rw [hrow1]; omega
                        · tactic =>
                            refine ⟨jWs'.set dstNat (dWs'.getD rootFin.val slvs2Fb64IndetWord),
                              by rw [hrow1]; omega, by rw [List.length_set, hjL'],
                              by rw [hPJdst]; exact hmCpy,
                              fun r c hcLt => ?_, fun r hrLt => ?_⟩
                            · have hne : r.val * P.mEqs + c.val ≠ dstNat := fun heq => by
                                dsimp only [dstNat] at heq
                                have hm1 := congrArg (· % P.mEqs) heq
                                rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
                                  Nat.mod_eq_of_lt c.isLt, Nat.mod_eq_of_lt hcol] at hm1
                                omega
                              rw [fb64List_getD_set_ne hne]; exact hOldCols r c hcLt
                            · rw [hrow1] at hrLt
                              by_cases hre : r.val = row.toNat
                              · have hrf : r = ⟨row.toNat, hrowLt⟩ := Fin.ext hre
                                rw [hrf]
                                exact fb64List_getD_set_self (by rw [hjL']; exact hdstLt)
                              · have hne : r.val * P.mEqs + colBV.toNat ≠ dstNat := fun heq => by
                                  dsimp only [dstNat] at heq
                                  have hdiv := congrArg (· / P.mEqs) heq
                                  have hmP : 0 < P.mEqs := by omega
                                  rw [Nat.mul_comm r.val, Nat.mul_comm row.toNat,
                                    Nat.mul_add_div hmP, Nat.mul_add_div hmP,
                                    Nat.div_eq_of_lt hcol] at hdiv
                                  omega
                                rw [fb64List_getD_set_ne hne]; exact hCurCol r (by omega)
                  · tactic =>
                      have hrowEq : row.toNat = P.mEqs := by
                        have hnot : ¬(row.toNat < P.mEqs % 2 ^ 32 % 2 ^ 64) := by assumption
                        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnot; omega
                      refine hQ 0#64 tmps' dWs' jWs' _ (by decide) (by decide)
                        htL' hdL' hjL' hm2' (fun _ => ?_)
                      refine ⟨fun r c hc => ?_, fun c hc => ?_⟩
                      · by_cases hce : c.val = colBV.toNat
                        · rw [hce, hCurCol r (by omega)]
                          have hok := hAdPre' (P.eqRoots r) (P.eqRoots r).isLt
                          exact ⟨hok.1, hok.2.1⟩
                        · rw [hOldCols r c (by omega)]
                          exact hJacPre.1 r c (by omega)
                      · by_cases hce : c.val = colBV.toNat
                        · have hcf : c = colFin := Fin.ext hce
                          rw [hcf]
                          exact ⟨dWs', hAdPre', fun r => hCurCol r (by omega)⟩
                        · obtain ⟨dCol, hdColOk, hdColEq⟩ := hJacPre.2 c (by omega)
                          exact ⟨dCol, hdColOk, fun r => by
                            rw [hOldCols r c (by omega)]; exact hdColEq r⟩

/-! ## 5. `slvs2_ad_jacobian_wp` (fn 49) -/

private theorem jacColsOk_to_strict_and_slope {P : Slvs2Problem} (hPV : P.Valid)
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
  have h0Col : Fin P.mEqs := ⟨0, by have := hPV.hmEqs; omega⟩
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

public theorem slvs2_ad_jacobian_wp (Γ : Env)
    (hAdCol : Γ.Has "slvs2_ad_column" slvs2AdColumnSpec) :
    ∀ xs m Q X, slvs2AdJacobianSpec xs m Q X → Func.wp Γ slvs2_ad_jacobian.body xs m Q X := by
  dsimp [slvs2_ad_jacobian]
  rintro ⟨inPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨ws, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hroF, hLens, hValOk, hQ⟩
  unfold Func.wp slvs2_ad_jacobian_body
  have hPV := validInput_valid hV
  have hE := validInput_extract hV
  have hWB := slvs1_valid_word_bounds hV
  have hme := hPV.hmEqs; unfold slvs2MaxEqs at hme
  have hdL : dWs.length = P.nNodes := (hLens.2.2.2.2 hroF).1
  have hjL : jWs.length = P.mEqs * P.mEqs := (hLens.2.2.2.2 hroF).2
  have hmIn : (array64 inPtr ws ⋆ (Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R)) m :=
    by fperm hm
  have hLdMe := inBuf_load_u32 (j := 4) (by omega) hmIn
  rw [← hE.2.2.2.2.1] at hLdMe
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ⟨_, by simpa using hLdMe, ?_⟩; sym => fsteps_nogrp; ftactic =>
      floop_inv
        (inv := fun (col, ()) ml =>
          ∃ (tmps' dWs' jWs' : List Fb64Word),
            col.toNat ≤ P.mEqs ∧
            tmps'.length = slvs2TmpBalls ∧
            dWs'.length = P.nNodes ∧
            jWs'.length = P.mEqs * P.mEqs ∧
            (array64 inPtr ws ⋆
              Slvs2ScrMem scrPtr P tmps' v2fWs valWs resWs dWs' jWs' ⋆ R) ml ∧
            Slvs2JacColsOk P valWs jWs' col.toNat)
        (μ := fun (col, ()) => P.mEqs - col.toNat)
      · fjump
        exact ⟨tmps, dWs, jWs, Nat.zero_le _, hLens.1, hdL, hjL, hm,
          ⟨fun _ _ hc => by change _ < 0 at hc; omega,
           fun _ hc => by change _ < 0 at hc; omega⟩⟩
      · rename_i ih tmps' dWs' jWs' hcolLe htL' hdL' hjL' hm' hJac'
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hcolLt : col.toNat < P.mEqs := by
                have hlt : col.toNat < P.mEqs % 2 ^ 32 % 2 ^ 64 := by assumption
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hlt; exact hlt
              have hLens' : Slvs2ScrLens P tmps' v2fWs valWs resWs dWs' jWs' :=
                ⟨htL', hLens.2.1, hLens.2.2.1, hLens.2.2.2.1, fun _ => ⟨hdL', hjL'⟩⟩
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine hAdCol _ _ _ X ⟨ws, P, tmps', valWs, resWs, dWs', jWs', v2fWs, R,
                hm', hV, hroF, hLens', hcolLt, hValOk, hJac',
                fun rc tmps'' dWs'' jWs'' m'' hNe1 hNe2 htL'' hdL'' hjL'' hm'' hOk => ?_⟩
              sym =>
                fsteps_nogrp
                · tactic =>
                    exact hQ rc tmps'' dWs'' jWs'' m'' hNe1 hNe2 htL'' hdL'' hjL'' hm''
                      (fun h0 => absurd h0 hc)
                · tactic =>
                    have hc1 : (col + 1).toNat = col.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    rw [hc1]; omega
                · tactic =>
                    have hrc0 : rc = 0#64 := hc
                    have hc1 : (col + 1).toNat = col.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    exact ⟨tmps'', dWs'', jWs'', by rw [hc1]; omega, htL'', hdL'', hjL'', hm'',
                      by rw [hc1]; exact hOk hrc0⟩
          · tactic =>
              have hcolEq : col.toNat = P.mEqs := by
                have hnot : ¬(col.toNat < P.mEqs % 2 ^ 32 % 2 ^ 64) := by assumption
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnot; omega
              rw [hcolEq] at hJac'
              have ⟨hStrict, hSlope⟩ := jacColsOk_to_strict_and_slope hPV hValOk hJac'
              exact hQ 0#64 tmps' dWs' jWs' _ (by decide) (by decide) htL' hdL' hjL' hm'
                (fun _ => ⟨hJac', hStrict, hSlope⟩)

#assert_std3 slvs2_ad_trig_node_wp
#assert_std3 slvs2_ad_node_wp
#assert_std3 slvs2_ad_column_wp
#assert_std3 slvs2_ad_jacobian_wp

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2AdWp
