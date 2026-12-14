/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckSpecs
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
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Src.KrawczykCheck
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Specs
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Helpers
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Join, Pointer, Scratch-Memory & 2-Point Slope Helpers -/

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

private theorem slvs1_valid_word_bounds {ws : List (BitVec 64)} {P : Slvs1Problem}
    (hV : Slvs1ValidInput ws P) :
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
  have hE := validInput_extract hV
  have hlen := hE.2.2.2.2.2.2.2.2.1
  have hfl := P.hflags
  have hws8 : 8 ≤ ws.length := by
    have hh := hE.1; unfold slvs1CheckHeader at hh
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
    (ws.set i w).getD j fb64IndetWord = ws.getD j fb64IndetWord := by
  unfold List.getD; rw [List.getElem?_set_ne (Ne.symm hne)]

private theorem fb64List_getD_set_self {ws : List Fb64Word} {i : Nat} {w : Fb64Word}
    (hi : i < ws.length) :
    (ws.set i w).getD i fb64IndetWord = w := by
  unfold List.getD; rw [List.getElem?_set_self hi]; rfl

private theorem adPrefixOk_set_at {P : Slvs1Problem} {valWs dWs : List Fb64Word}
    {targetVar : Fin P.nVars} {i : Nat} {w : Fb64Word}
    (hi : i < P.nNodes) (hpre : AdPrefixOk P valWs dWs targetVar i)
    (hcur : SlopeNodeOkAt P valWs (dWs.set i w) targetVar ⟨i, hi⟩) :
    AdPrefixOk P valWs (dWs.set i w) targetVar (i + 1) := by
  intro k hkLt
  by_cases heq : k.val = i
  · have hkeq : k = ⟨i, hi⟩ := Fin.ext heq; rw [hkeq]; exact hcur
  · have hkPre : k.val < i := by omega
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
      unfold fb64ListToKrawIv; rw [fb64List_getD_set_ne (by omega)]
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

private theorem scr_read_val {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs1Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {j : Nat}
    (hm : (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hj : j < valWs.length) (hwf : (valWs.getD j fb64IndetWord).Wf) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (slvs1OffVal P.nVars) + BitVec.ofNat 64 (16 * j))
      (valWs.getD j fb64IndetWord) := by
  unfold Slvs1ScrMem at hm
  have hm' : (Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffVal P.nVars)) valWs ⋆
      (array64 inPtr ws ⋆ Fb64ArrayAt scrPtr tmps ⋆ array (t := i32) (scrPtr + 160#64) v2fWs ⋆
       Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffRes P.nVars P.nNodes)) resWs ⋆
       (if P.resOnly then emp
        else Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
             Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffJ P.nVars P.mEqs P.nNodes)) jWs) ⋆
       R)) m := by fperm hm
  exact fb64ArrayAt_reads hj hm' hwf

private theorem scr_read_tmp {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs1Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {j : Nat}
    (hm : (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hj : j < tmps.length) (hwf : (tmps.getD j fb64IndetWord).Wf) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (16 * j)) (tmps.getD j fb64IndetWord) := by
  unfold Slvs1ScrMem at hm
  have hm' : (Fb64ArrayAt scrPtr tmps ⋆
      (array64 inPtr ws ⋆ array (t := i32) (scrPtr + 160#64) v2fWs ⋆
       Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffVal P.nVars)) valWs ⋆
       Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffRes P.nVars P.nNodes)) resWs ⋆
       (if P.resOnly then emp
        else Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
             Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffJ P.nVars P.mEqs P.nNodes)) jWs) ⋆
       R)) m := by fperm hm
  exact fb64ArrayAt_reads hj hm' hwf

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

private theorem scr_focus_tmp {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs1Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Nat} (hk : k < tmps.length)
    (hm : (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m) :
    ∃ F : Mem 64 → Prop,
      (Fb64Slot (scrPtr + BitVec.ofNat 64 (16 * k)) ⋆ F) m ∧
      ∀ (w' : Fb64Word) (m' : Mem 64),
        (Fb64WordAt (scrPtr + BitVec.ofNat 64 (16 * k)) w' ⋆ F) m' →
        (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P (tmps.set k w') v2fWs
          valWs resWs dWs jWs ⋆ R) m' := by
  unfold Slvs1ScrMem at hm ⊢
  let rest : Mem 64 → Prop :=
    array64 inPtr ws ⋆ array (t := i32) (scrPtr + 160#64) v2fWs ⋆
    Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffVal P.nVars)) valWs ⋆
    Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffRes P.nVars P.nNodes)) resWs ⋆
    (if P.resOnly then emp
     else Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
          Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffJ P.nVars P.mEqs P.nNodes)) jWs) ⋆ R
  have hm1 : (Fb64ArrayAt scrPtr tmps ⋆ rest) m := by dsimp only [rest]; fperm hm
  have hm2 := fb64ArrayAt_focus_slot hk hm1
  refine ⟨(Fb64ArrayAt scrPtr (tmps.take k) ⋆
      Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (16 * (k + 1))) (tmps.drop (k + 1))) ⋆ rest,
    hm2, fun w' m' hm' => ?_⟩
  have hm3 : (Fb64ArrayAt scrPtr (tmps.set k w') ⋆ rest) m' := fb64ArrayAt_set hk w' (by fperm hm')
  dsimp only [rest] at hm3; fperm hm3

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

private theorem scr_read_tmp_set_self {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {P : Slvs1Problem} {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Nat} {w : Fb64Word} (hk : k < tmps.length) (hwf : w.Wf)
    (hm : (array64 inPtr ws ⋆
      Slvs1ScrMem scrPtr P (tmps.set k w) v2fWs valWs resWs dWs jWs ⋆ R) m) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (16 * k)) w := by
  have h := scr_read_tmp hm (j := k) (by rw [List.length_set]; exact hk)
    (by rw [fb64List_getD_set_self hk]; exact hwf)
  rwa [fb64List_getD_set_self hk] at h

private theorem scr_read_tmp_set0_after1 {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {P : Slvs1Problem} {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {w0 w1 : Fb64Word} (hL : tmps.length = slvs1TmpBalls)
    (hwf0 : w0.Wf)
    (hm : (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P ((tmps.set 0 w0).set 1 w1) v2fWs
      valWs resWs dWs jWs ⋆ R) m) :
    Fb64Reads m scrPtr w0 := by
  have h := scr_read_tmp hm (j := 0) (by rw [List.length_set, List.length_set, hL]; decide)
    (by rw [fb64List_getD_set_ne (by decide), fb64List_getD_set_self (by rw [hL]; decide)]
        exact hwf0)
  rw [fb64List_getD_set_ne (by decide), fb64List_getD_set_self (by rw [hL]; decide),
    show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at h
  exact h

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
    scrPtr + 160 + (4 * (BitVec.ofNat 32 nv).setWidth 64 + 7 &&& ~~~7) =
      scrPtr + BitVec.ofNat 64 (slvs1OffVal nv) := by
  rw [bv64_align8_4x nv (by omega)]
  unfold slvs1OffVal slvs1TmpBytes
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    show (160 : BitVec 64).toNat = 160 from rfl]
  rw [Nat.add_mod 160, Nat.mod_mod, ← Nat.add_mod]

private theorem ad_node_d_ptr_eq (scrPtr : BitVec 64) (nv me nn : Nat)
    (hnv : nv ≤ 2048) (hme : me ≤ 2048) (hnn : nn ≤ 65536) :
    scrPtr + BitVec.ofNat 64 (slvs1OffVal nv) +
        (BitVec.ofNat 32 nn).setWidth 64 * 16 +
        (BitVec.ofNat 32 me).setWidth 64 * 16 =
      scrPtr + BitVec.ofNat 64 (slvs1OffD nv me nn) := by
  rw [bv32_setWidth64_ofNat nn (by omega), bv32_setWidth64_ofNat me (by omega)]
  unfold slvs1OffD slvs1OffRes slvs1OffVal slvs1TmpBytes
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

private theorem ad_col_d_ptr (scrPtr : BitVec 64) {P : Slvs1Problem} {rt : Nat}
    (hrt : rt < P.nNodes) :
    scrPtr + 160 + (4 * (BitVec.ofNat 32 P.nVars).setWidth 64 + 7 &&& ~~~7) +
      (BitVec.ofNat 32 P.nNodes).setWidth 64 * 16 +
      (BitVec.ofNat 32 P.mEqs).setWidth 64 * 16 +
      (BitVec.ofNat 32 rt).setWidth 64 * 16 =
      scrPtr + BitVec.ofNat 64 (slvs1OffD P.nVars P.mEqs P.nNodes) + BitVec.ofNat 64 (16 * rt) := by
  have hnv := P.hnVars; have hme := P.hmEqs; have hnn := P.hnNodes
  unfold slvs1MaxVars slvs1MaxEqs slvs1MaxNodes at *
  rw [ad_node_val_ptr_eq scrPtr P.nVars (by omega),
    ad_node_d_ptr_eq scrPtr P.nVars P.mEqs P.nNodes (by omega) (by omega) (by omega),
    bv32_setWidth64_ofNat rt (by omega), ad_node_mul16_eq]

private theorem ad_col_j_ptr (scrPtr : BitVec 64) {P : Slvs1Problem} (row colBV : BitVec 64) :
    scrPtr + 160 + (4 * (BitVec.ofNat 32 P.nVars).setWidth 64 + 7 &&& ~~~7) +
      (BitVec.ofNat 32 P.nNodes).setWidth 64 * 16 +
      (BitVec.ofNat 32 P.mEqs).setWidth 64 * 16 +
      (BitVec.ofNat 32 P.nNodes).setWidth 64 * 16 +
      (row * (BitVec.ofNat 32 P.mEqs).setWidth 64 + colBV) * 16 =
      scrPtr + BitVec.ofNat 64 (slvs1OffJ P.nVars P.mEqs P.nNodes) +
        BitVec.ofNat 64 (16 * (row.toNat * P.mEqs + colBV.toNat)) := by
  have hnv := P.hnVars; have hme := P.hmEqs; have hnn := P.hnNodes
  unfold slvs1MaxVars slvs1MaxEqs slvs1MaxNodes at *
  rw [ad_node_val_ptr_eq scrPtr P.nVars (by omega),
    ad_node_d_ptr_eq scrPtr P.nVars P.mEqs P.nNodes (by omega) (by omega) (by omega),
    bv32_setWidth64_ofNat P.nNodes (by omega), bv32_setWidth64_ofNat P.mEqs (by omega)]
  unfold slvs1OffJ
  rw [BitVec.add_assoc scrPtr, BitVec.add_assoc scrPtr, BitVec.add_assoc scrPtr]
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem ad_col_rt_off {P : Slvs1Problem} (row : BitVec 64) (hrow : row.toNat < P.mEqs) :
    (64#64 + 16#64 * (BitVec.ofNat 32 P.nNodes).setWidth 64 +
      8#64 * (BitVec.ofNat 32 P.nConsts).setWidth 64 + 4#64 * row).toNat =
      8 * (8 + 2 * P.nNodes + P.nConsts) + 4 * row.toNat := by
  have hme := P.hmEqs; have hnn := P.hnNodes; have hnc := P.hnConsts
  unfold slvs1MaxEqs slvs1MaxNodes slvs1MaxConsts at *
  rw [bv32_setWidth64_ofNat P.nNodes (by omega), bv32_setWidth64_ofNat P.nConsts (by omega)]
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have heq : 64#64 + 16#64 * BitVec.ofNat 64 P.nNodes + 8#64 * BitVec.ofNat 64 P.nConsts +
      4#64 * row = BitVec.ofNat 64 (8 * (8 + 2 * P.nNodes + P.nConsts) + 4 * row.toNat) := by
    apply BitVec.eq_of_toNat_eq; c0_grind
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem ad_node_op_le_8 {ws : List (BitVec 64)} {P : Slvs1Problem} {idx : Nat}
    (hV : Slvs1ValidInput ws P) (hidx : idx < P.nNodes) :
    slvs1GetU32 ws 8 (4 * idx) ≤ 8 := by
  have hpay := (validInput_extract hV).2.1
  unfold slvs1CheckPayload slvs1CheckPayloadCore at hpay
  simp only [Bool.and_eq_true] at hpay
  have hchk := slvs1_allFin_sound _ hpay.1.1.1.1.1.1 ⟨idx, hidx⟩
  unfold slvs1CheckNodeWord at hchk; dsimp only at hchk
  by_cases hbad : (slvs1GetU32 ws 8 (4 * idx + 3) != 0 ||
      slvs1GetU32 ws 8 (4 * idx) > 8) = true
  · rw [hbad] at hchk; cases hchk
  · simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or] at hbad; omega

private theorem ad_node_op_of_eq {ws : List (BitVec 64)} {P : Slvs1Problem} {idx : Nat}
    (n : Nat) (hidx : idx < P.nNodes) (hNdEq : P.nodes ⟨idx, hidx⟩ = slvs1ExtractNode ws idx)
    (hOpLt : slvs1GetU32 ws 8 (4 * idx) ≤ 8) (hn : n ≤ 8)
    (heq : BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * idx)) = BitVec.ofNat 32 n) :
    (P.nodes ⟨idx, hidx⟩).op = (SlvsOp.ofNat? n).getD .const := by
  have hEqN : slvs1GetU32 ws 8 (4 * idx) = n := by
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; exact h1
  rw [hNdEq]; unfold slvs1ExtractNode; rw [hEqN]

private theorem ad_node_op_eq_8 {u : Nat} (hle : u ≤ 8)
    (h0 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 0) (h1 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 1)
    (h2 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 2) (h3 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 3)
    (h4 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 4) (h5 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 5)
    (h6 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 6) (h7 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 7) :
    BitVec.ofNat 32 u = BitVec.ofNat 32 8 := by
  have heq : u = 8 := by
    by_cases hc : u = 8
    · exact hc
    · rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd rfl (by assumption)
  rw [heq]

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
    rw [haF, fb64List_getD_set_ne (by omega)] at hsu
    rw [hbF, fb64List_getD_set_ne (by omega)] at hsv
    exact (fb64_encloses_iff_inIv hne _).mp
      (hspec _ (fun _ => rfl) (fun h => by cases h)
        su sv (fb64_encloses_of_inIv hsu) (fb64_encloses_of_inIv hsv))
  · intro ha hb su sv hsu hsv; unfold fb64ListToKrawIv at hsu hsv ⊢
    rw [fb64List_getD_set_self (by rw [hdL]; exact hi)]
    have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
    have hbF : (⟨(P.nodes ⟨i, hi⟩).b, hb⟩ : Fin P.nNodes).val = bNat := hbEq
    rw [haF, fb64List_getD_set_ne (by omega)] at hsu
    rw [hbF, fb64List_getD_set_ne (by omega)] at hsv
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
  rw [haF, fb64List_getD_set_ne (by omega)] at hsu
  rw [hbF, fb64List_getD_set_ne (by omega)] at hsv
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
  rw [haF, fb64List_getD_set_ne (by omega)] at hsu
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
  rw [haF, fb64List_getD_set_ne (by omega)] at hsu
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
  rw [haF, fb64List_getD_set_ne (by omega)] at hsu
  exact (fb64_encloses_iff_inIv hne _).mp
    (hmul2 (u' + u) su
      (hadd0 u' u (fb64_encloses_of_inIv hu') (fb64_encloses_of_inIv hu))
      (fb64_encloses_of_inIv hsu))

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
  unfold Func.wp slvs1_ad_node_body
  have hE := validInput_extract hV
  have hWB := slvs1_valid_word_bounds hV
  have hnv := P.hnVars; have hme := P.hmEqs; have hnn := P.hnNodes
  unfold slvs1MaxVars slvs1MaxEqs slvs1MaxNodes at *
  have hdL : dWs.length = P.nNodes := (hLens.2.2.2.2 hroF).1
  have hmIn : (array64 inPtr ws ⋆ (Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R)) m :=
    by fperm hm
  have hNvEq : slvs1GetU32 ws 0 3 = P.nVars := hE.2.2.2.1.symm
  have hMeEq : slvs1GetU32 ws 0 4 = P.mEqs := hE.2.2.2.2.1.symm
  have hNnEq : slvs1GetU32 ws 0 5 = P.nNodes := hE.2.2.2.2.2.1.symm
  have hNd := P.hnodes ⟨idx.toNat, hidx⟩
  have hNdEq := hE.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨idx.toNat, hidx⟩
  have hOpLt := ad_node_op_le_8 hV hidx
  have hWsLenGe : 8 + 2 * P.nNodes ≤ ws.length := by dsimp only at hWB; omega
  clear hE hWB hmIn
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i ldNv ldMe ldNn ldOp ldA ldB
      have hldNv : ldNv = BitVec.ofNat 32 P.nVars :=
        (u32_hi_eq_at (w0 := 0) (j := 3) rfl rfl (by omega)).trans (by rw [hNvEq])
      have hldMe : ldMe = BitVec.ofNat 32 P.mEqs :=
        (u32_lo_eq_at (w0 := 0) (j := 4) rfl rfl (by omega)).trans (by rw [hMeEq])
      have hldNn : ldNn = BitVec.ofNat 32 P.nNodes :=
        (u32_hi_eq_at (w0 := 0) (j := 5) rfl rfl (by omega)).trans (by rw [hNnEq])
      have hldOp : ldOp = BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * idx.toNat)) :=
        u32_lo_eq_at (w0 := 8) (j := 4 * idx.toNat)
          (ad_node_op_word (by unfold slvs1MaxNodes; omega)) (by omega)
          (by rw [ad_node_op_word (by unfold slvs1MaxNodes; omega)]; omega)
      have hldA : ldA = BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * idx.toNat + 1)) :=
        u32_load_at_eq (w0 := 8) (j := 4 * idx.toNat + 1)
          (ad_node_a_off (by unfold slvs1MaxNodes; omega))
          (by rw [ad_node_a_off (by unfold slvs1MaxNodes; omega)]; omega)
      have hldB : ldB = BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * idx.toNat + 2)) :=
        u32_lo_eq_at (w0 := 8) (j := 4 * idx.toNat + 2)
          (ad_node_b_word (by unfold slvs1MaxNodes; omega)) (by omega)
          (by rw [ad_node_b_word (by unfold slvs1MaxNodes; omega)]; omega)
      rw [hldNv, hldMe, hldNn, hldOp, hldA, hldB]
      clear ldNv ldMe ldNn ldOp ldA ldB hldNv hldMe hldNn hldOp hldA hldB hNvEq hMeEq hNnEq
      let valPtr := scrPtr + BitVec.ofNat 64 (slvs1OffVal P.nVars)
      let dPtr := scrPtr + BitVec.ofNat 64 (slvs1OffD P.nVars P.mEqs P.nNodes)
      have hValPtrEq := ad_node_val_ptr_eq scrPtr P.nVars (by omega)
      have hDPtrEq := ad_node_d_ptr_eq scrPtr P.nVars P.mEqs P.nNodes
        (by omega) (by omega) (by omega)
      rw [hValPtrEq, hDPtrEq]
      clear hValPtrEq hDPtrEq
      have hPdi := ad_node_idx16_eq dPtr idx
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
                    exact hJend (tmps, w) m1 ⟨hLens.1, hwf, hUd w m1 hm1,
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
              have hRa := scr_read_d hroF hm (j := aNat) (by rw [hdL]; omega)
                (hAdPre ⟨aNat, by omega⟩ hNd.1).1
              have hRb := scr_read_d hroF hm (j := bNat) (by rw [hdL]; omega)
                (hAdPre ⟨bNat, by omega⟩ hNd.2).1
              obtain ⟨Fd, hSd, hUd⟩ := scr_focus_d hroF (k := idx.toNat)
                (by rw [hdL]; exact hidx) hm
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [hPdi, bv32_setWidth64_ofNat aNat (by omega),
                bv32_setWidth64_ofNat bNat (by omega), ad_node_mul16_eq dPtr aNat,
                ad_node_mul16_eq dPtr bNat]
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
              have hRa := scr_read_d hroF hm (j := aNat) (by rw [hdL]; omega)
                (hAdPre ⟨aNat, by omega⟩ hNd.1).1
              have hRb := scr_read_d hroF hm (j := bNat) (by rw [hdL]; omega)
                (hAdPre ⟨bNat, by omega⟩ hNd.2).1
              obtain ⟨Fd, hSd, hUd⟩ := scr_focus_d hroF (k := idx.toNat)
                (by rw [hdL]; exact hidx) hm
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [hPdi, bv32_setWidth64_ofNat aNat (by omega),
                bv32_setWidth64_ofNat bNat (by omega), ad_node_mul16_eq dPtr aNat,
                ad_node_mul16_eq dPtr bNat]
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
              have hRda := scr_read_d hroF hm (j := aNat) (by rw [hdL]; omega)
                (hAdPre ⟨aNat, by omega⟩ hNd.1).1
              have hRvb := scr_read_val hm (j := bNat) (by rw [hLens.2.2.1]; omega)
                (hValOk ⟨bNat, by omega⟩ (by omega)).1
              obtain ⟨F0, hS0, hU0⟩ := scr_focus_tmp (k := 0) (by rw [hLens.1]; decide) hm
              rw [show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hS0 hU0
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [bv32_setWidth64_ofNat aNat (by omega), bv32_setWidth64_ofNat bNat (by omega),
                ad_node_mul16_eq dPtr aNat, ad_node_mul16_eq valPtr bNat]
              refine hMul _ m _ X ⟨_, _, F0, hRda, hRvb, hS0, fun w0 m1 hwf0 hmul0 hm1 => ?_⟩
              have hm1' := hU0 w0 m1 hm1
              have hRva := scr_read_val hm1' (j := aNat) (by rw [hLens.2.2.1]; omega)
                (hValOk ⟨aNat, by omega⟩ (by omega)).1
              have hRdb := scr_read_d hroF hm1' (j := bNat) (by rw [hdL]; omega)
                (hAdPre ⟨bNat, by omega⟩ hNd.2).1
              obtain ⟨F1, hS1, hU1⟩ := scr_focus_tmp (k := 1)
                (by rw [List.length_set, hLens.1]; decide) hm1'
              clear hm hm1 hS0 hU0; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [ad_node_mul16_eq valPtr aNat, ad_node_mul16_eq dPtr bNat]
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
              have hvaOk := hValOk ⟨aNat, by omega⟩ (by omega)
              have hvbOk := hValOk ⟨bNat, by omega⟩ (by omega)
              have hDivNz := div_hnz_of_krawIv (by
                have h := (hValOk ⟨idx.toNat, hidx⟩ hidx).2.2; rw [hop] at h
                have h1 := (h (by rw [haEq]; omega) (by rw [hbEq]; omega)).1
                unfold fb64ListToKrawIv at h1
                have hbF :
                    (⟨(P.nodes ⟨idx.toNat, hidx⟩).b, by rw [hbEq]; omega⟩ : Fin P.nNodes).val =
                    bNat := hbEq
                rwa [hbF] at h1)
              have hRda := scr_read_d hroF hm (j := aNat) (by rw [hdL]; omega)
                (hAdPre ⟨aNat, by omega⟩ hNd.1).1
              have hRvb := scr_read_val hm (j := bNat) (by rw [hLens.2.2.1]; omega) hvbOk.1
              obtain ⟨F0, hS0, hU0⟩ := scr_focus_tmp (k := 0) (by rw [hLens.1]; decide) hm
              rw [show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hS0 hU0
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [bv32_setWidth64_ofNat aNat (by omega), bv32_setWidth64_ofNat bNat (by omega),
                ad_node_mul16_eq dPtr aNat, ad_node_mul16_eq valPtr bNat]
              refine hMul _ m _ X ⟨_, _, F0, hRda, hRvb, hS0, fun w0 m1 hwf0 hmul0 hm1 => ?_⟩
              have hm1' := hU0 w0 m1 hm1
              have hRva := scr_read_val hm1' (j := aNat) (by rw [hLens.2.2.1]; omega) hvaOk.1
              have hRdb := scr_read_d hroF hm1' (j := bNat) (by rw [hdL]; omega)
                (hAdPre ⟨bNat, by omega⟩ hNd.2).1
              obtain ⟨F1, hS1, hU1⟩ := scr_focus_tmp (k := 1)
                (by rw [List.length_set, hLens.1]; decide) hm1'
              clear hm hm1 hS0 hU0; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [ad_node_mul16_eq valPtr aNat, ad_node_mul16_eq dPtr bNat]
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
              have hRvb3 := scr_read_val hm3' (j := bNat) (by rw [hLens.2.2.1]; omega) hvbOk.1
              obtain ⟨F3, hS3, hU3⟩ := scr_focus_tmp (k := 3) (by rw [htL3]; decide) hm3'
              clear hm2' hm3 hS2 hU2; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [ad_node_mul16_eq valPtr bNat]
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
              have hRa := scr_read_d hroF hm (j := aNat) (by rw [hdL]; omega)
                (hAdPre ⟨aNat, by omega⟩ hNd.1).1
              obtain ⟨Fd, hSd, hUd⟩ := scr_focus_d hroF (k := idx.toNat)
                (by rw [hdL]; exact hidx) hm
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [hPdi, bv32_setWidth64_ofNat aNat (by omega), ad_node_mul16_eq dPtr aNat]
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
              have hRva := scr_read_val hm (j := aNat) (by rw [hLens.2.2.1]; omega)
                (hValOk ⟨aNat, by omega⟩ (by omega)).1
              have hRvi := scr_read_val hm (j := idx.toNat) (by rw [hLens.2.2.1]; exact hidx)
                hviOk.1
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [bv32_setWidth64_ofNat aNat (by omega), ad_node_mul16_eq valPtr aNat]
              refine hSgn _ m _ X ⟨_, _, hRva, hm, fun rc1 _ hsgn1 _ => ?_⟩
              sym =>
                fsteps_nogrp
                · tactic =>
                    exact hQ _ tmps dWs m (by decide) (by decide) hLens.1 hdL hm
                      (fun h0 => absurd h0 (by decide))
                · ftactic =>
                    have hLoPos := (brep_fb64_sgn_pos_lo (hsgn1 hc)).2
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    rw [ad_node_idx16_eq valPtr]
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
                          rw [ad_node_idx16_eq valPtr]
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
                                have hRda2 := scr_read_d hroF hm2' (j := aNat)
                                  (by rw [hdL]; omega) (hAdPre ⟨aNat, by omega⟩ hNd.1).1
                                have hR1 := scr_read_tmp_set_self (by rw [htL1]; decide) hwf1 hm2'
                                obtain ⟨Fd, hSd, hUd⟩ := scr_focus_d hroF (k := idx.toNat)
                                  (by rw [hdL]; exact hidx) hm2'
                                clear hm1' hm2 hS1 hU1; sym => fsteps_nogrp; ftactic =>
                                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                rw [hPdi, ad_node_mul16_eq dPtr aNat]
                                refine hMul _ m2 _ X ⟨_, w1, Fd, hRda2, hR1, hSd,
                                  fun w m3 hwf hmul3 hm3 => ?_⟩
                                exact hJend (tmps2, w) m3 ⟨htL2, hwf, hUd w m3 hm3,
                                  ad_post_sqrt hidx hdL hop haEq hNd.1 hwf hviOk hLoPos
                                    hadd0 (hsgn3 hc) hinv1 hmul3⟩
          · ftactic => -- else: op == 8 (SQUARE)
              have hop : (P.nodes ⟨idx.toNat, hidx⟩).op = .square :=
                ad_node_op_of_eq 8 hidx hNdEq hOpLt (by decide)
                  (ad_node_op_eq_8 hOpLt (by assumption) (by assumption) (by assumption)
                    (by assumption) (by assumption) (by assumption) (by assumption) (by assumption))
              unfold SlvsNode.ValidWireAt at hNd; rw [hop, haEq] at hNd
              have hRva := scr_read_val hm (j := aNat) (by rw [hLens.2.2.1]; omega)
                (hValOk ⟨aNat, by omega⟩ (by omega)).1
              obtain ⟨F0, hS0, hU0⟩ := scr_focus_tmp (k := 0) (by rw [hLens.1]; decide) hm
              rw [show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hS0 hU0
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [bv32_setWidth64_ofNat aNat (by omega), ad_node_mul16_eq valPtr aNat]
              refine hAdd _ m _ X ⟨_, _, F0, hRva, hRva, hS0, fun w0 m1 hwf0 hadd0 hm1 => ?_⟩
              have hm1' := hU0 w0 m1 hm1
              let tmps1 := tmps.set 0 w0
              have htL1 : tmps1.length = slvs1TmpBalls := by rw [List.length_set, hLens.1]
              have hR0 := scr_read_tmp_set_self (by rw [hLens.1]; decide) hwf0 hm1'
              rw [show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hR0
              have hRda1 := scr_read_d hroF hm1' (j := aNat) (by rw [hdL]; omega)
                (hAdPre ⟨aNat, by omega⟩ hNd.1).1
              obtain ⟨Fd, hSd, hUd⟩ := scr_focus_d hroF (k := idx.toNat)
                (by rw [hdL]; exact hidx) hm1'
              clear hm hm1 hS0 hU0; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [hPdi, ad_node_mul16_eq dPtr aNat]
              refine hMul _ m1 _ X ⟨w0, _, Fd, hR0, hRda1, hSd, fun w m2 hwf hmul2 hm2 => ?_⟩
              exact hJend (tmps1, w) m2 ⟨htL1, hwf, hUd w m2 hm2,
                ad_post_square hidx hdL hop haEq hNd.1 hwf hadd0 hmul2⟩

/-! ## 3. `slvs1_ad_column_wp` (fn 27) -/

public theorem slvs1_ad_column_wp (Γ : Env)
    (hAdNode : Γ.Has "slvs1_ad_node" slvs1AdNodeSpec) :
    ∀ xs m Q X, slvs1AdColumnSpec xs m Q X → Func.wp Γ slvs1_ad_column.body xs m Q X := by
  dsimp [slvs1_ad_column]
  rintro ⟨inPtr, scrPtr, colBV, ⟨⟩⟩ m Q X
    ⟨ws, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hroF, hLens, hcol, hValOk, hJacPre, hQ⟩
  unfold Func.wp slvs1_ad_column_body
  have hE := validInput_extract hV
  have hWB := slvs1_valid_word_bounds hV
  have hnv := P.hnVars; have hme := P.hmEqs; have hnn := P.hnNodes; have hnc := P.hnConsts
  unfold slvs1MaxVars slvs1MaxEqs slvs1MaxNodes slvs1MaxConsts at *
  have hdL : dWs.length = P.nNodes := (hLens.2.2.2.2 hroF).1
  have hjL : jWs.length = P.mEqs * P.mEqs := (hLens.2.2.2.2 hroF).2
  have hmIn : (array64 inPtr ws ⋆ (Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R)) m :=
    by fperm hm
  have hLdNv := inBuf_load_u32 (j := 3) (by omega) hmIn
  have hLdMe := inBuf_load_u32 (j := 4) (by omega) hmIn
  have hLdNn := inBuf_load_u32 (j := 5) (by omega) hmIn
  have hLdNc := inBuf_load_u32 (j := 6) (by omega) hmIn
  rw [← hE.2.2.2.1] at hLdNv; rw [← hE.2.2.2.2.1] at hLdMe
  rw [← hE.2.2.2.2.2.1] at hLdNn; rw [← hE.2.2.2.2.2.2.1] at hLdNc
  have hNv64 : (BitVec.ofNat 32 P.nVars).setWidth 64 = BitVec.ofNat 64 P.nVars :=
    bv32_setWidth64_ofNat P.nVars (by omega)
  have hMe64 : (BitVec.ofNat 32 P.mEqs).setWidth 64 = BitVec.ofNat 64 P.mEqs :=
    bv32_setWidth64_ofNat P.mEqs (by omega)
  have hNn64 : (BitVec.ofNat 32 P.nNodes).setWidth 64 = BitVec.ofNat 64 P.nNodes :=
    bv32_setWidth64_ofNat P.nNodes (by omega)
  have hNc64 : (BitVec.ofNat 32 P.nConsts).setWidth 64 = BitVec.ofNat 64 P.nConsts :=
    bv32_setWidth64_ofNat P.nConsts (by omega)
  have hAlMe := bv64_align8_4x P.mEqs (by omega)
  have hAlNv := bv64_align8_4x P.nVars (by omega)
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
      -- Loop 1: AD sweep over all nodes `0 .. nNodes - 1`
      floop_inv
        (inv := fun (i, ()) ml =>
          ∃ (tmps' dWs' : List Fb64Word),
            i.toNat ≤ P.nNodes ∧
            tmps'.length = slvs1TmpBalls ∧
            dWs'.length = P.nNodes ∧
            (array64 inPtr ws ⋆
              Slvs1ScrMem scrPtr P tmps' v2fWs valWs resWs dWs' jWs ⋆ R) ml ∧
            AdPrefixOk P valWs dWs' (P.freeIdx colFin) i.toNat)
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
              have hLens' : Slvs1ScrLens P tmps' v2fWs valWs resWs dWs' jWs :=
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
              let dPtr := scrPtr + BitVec.ofNat 64 (slvs1OffD P.nVars P.mEqs P.nNodes)
              let jPtr := scrPtr + BitVec.ofNat 64 (slvs1OffJ P.nVars P.mEqs P.nNodes)
              -- Loop 2: copy `d[eq_roots[row]] -> jmat[row * m_eqs + col]`
              floop_inv
                (inv := fun (row, ()) ml2 =>
                  ∃ jWs' : List Fb64Word,
                    row.toNat ≤ P.mEqs ∧
                    jWs'.length = P.mEqs * P.mEqs ∧
                    (array64 inPtr ws ⋆
                      Slvs1ScrMem scrPtr P tmps' v2fWs valWs resWs dWs' jWs' ⋆ R) ml2 ∧
                    (∀ (r c : Fin P.mEqs), c.val < colBV.toNat →
                      jWs'.getD (r.val * P.mEqs + c.val) fb64IndetWord =
                        jWs.getD (r.val * P.mEqs + c.val) fb64IndetWord) ∧
                    (∀ r : Fin P.mEqs, r.val < row.toNat →
                      jWs'.getD (r.val * P.mEqs + colBV.toNat) fb64IndetWord =
                        dWs'.getD (P.eqRoots r).val fb64IndetWord))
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
                        have hRtOff := ad_col_rt_off row hrowLt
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
                      have hPDrt : scrPtr + 160 +
                          (4 * (BitVec.ofNat 32 P.nVars).setWidth 64 + 7 &&& ~~~7) +
                          (BitVec.ofNat 32 P.nNodes).setWidth 64 * 16 +
                          (BitVec.ofNat 32 P.mEqs).setWidth 64 * 16 +
                          (BitVec.ofNat 32 (slvs1GetU32 ws wEq row.toNat)).setWidth 64 * 16 =
                          dPtr + BitVec.ofNat 64 (16 * rootFin.val) := by
                        rw [hRtEq]; exact ad_col_d_ptr scrPtr hRtLt
                      have hPJdst : scrPtr + 160 +
                          (4 * (BitVec.ofNat 32 P.nVars).setWidth 64 + 7 &&& ~~~7) +
                          (BitVec.ofNat 32 P.nNodes).setWidth 64 * 16 +
                          (BitVec.ofNat 32 P.mEqs).setWidth 64 * 16 +
                          (BitVec.ofNat 32 P.nNodes).setWidth 64 * 16 +
                          (row * (BitVec.ofNat 32 P.mEqs).setWidth 64 + colBV) * 16 =
                          jPtr + BitVec.ofNat 64 (16 * dstNat) :=
                        ad_col_j_ptr scrPtr row colBV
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
                            refine ⟨jWs'.set dstNat (dWs'.getD rootFin.val fb64IndetWord),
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

/-! ## 4. `slvs1_ad_jacobian_wp` (fn 28) -/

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
  have h0Col : Fin P.mEqs := ⟨0, by have := P.hmEqs; omega⟩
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

public theorem slvs1_ad_jacobian_wp (Γ : Env)
    (hAdCol : Γ.Has "slvs1_ad_column" slvs1AdColumnSpec) :
    ∀ xs m Q X, slvs1AdJacobianSpec xs m Q X → Func.wp Γ slvs1_ad_jacobian.body xs m Q X := by
  dsimp [slvs1_ad_jacobian]
  rintro ⟨inPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨ws, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hroF, hLens, hValOk, hQ⟩
  unfold Func.wp slvs1_ad_jacobian_body
  have hE := validInput_extract hV
  have hWB := slvs1_valid_word_bounds hV
  have hme := P.hmEqs; unfold slvs1MaxEqs at hme
  have hdL : dWs.length = P.nNodes := (hLens.2.2.2.2 hroF).1
  have hjL : jWs.length = P.mEqs * P.mEqs := (hLens.2.2.2.2 hroF).2
  have hmIn : (array64 inPtr ws ⋆ (Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R)) m :=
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
            tmps'.length = slvs1TmpBalls ∧
            dWs'.length = P.nNodes ∧
            jWs'.length = P.mEqs * P.mEqs ∧
            (array64 inPtr ws ⋆
              Slvs1ScrMem scrPtr P tmps' v2fWs valWs resWs dWs' jWs' ⋆ R) ml ∧
            JacColsOk P valWs jWs' col.toNat)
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
              have hLens' : Slvs1ScrLens P tmps' v2fWs valWs resWs dWs' jWs' :=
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
              have ⟨hStrict, hSlope⟩ := jacColsOk_to_strict_and_slope hValOk hJac'
              exact hQ 0#64 tmps' dWs' jWs' _ (by decide) (by decide) htL' hdL' hjL' hm'
                (fun _ => ⟨hJac', hStrict, hSlope⟩)

#assert_std3 slvs1_ad_node_wp
#assert_std3 slvs1_ad_column_wp
#assert_std3 slvs1_ad_jacobian_wp

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.AdWp
