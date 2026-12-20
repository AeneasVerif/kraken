/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Lfk3
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Examples.GrindCheckers.Linarith.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Native.Std3Guard

/-!
# Shared Linear Arithmetic (`LFK1` / `ORD1`) Sub-Checker WP Proofs, Part 4 (`Sub.Lfk4`)

FrameCalc `<= std3` (`set_option framecalc.check true`) WP proof for `cpc_check_sub_lfk`
(`cpc_check_sub_lfk_wp`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Native
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC CpcWpKit

/-! ## 7. `cpc_check_sub_lfk_wp` (`LFK1` & `ORD1`) -/

private theorem mul8_pos_add_le {baseOff posW nt plenW len : Nat}
    (hfit : baseOff + 8 * plenW ≤ len) (hpos : posW + 1 + 2 * nt ≤ plenW) :
    baseOff + 8 * posW + 8 * (1 + 2 * nt) ≤ len := by
  rw [Nat.add_assoc, ← Nat.mul_add, ← Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hpos) baseOff) hfit

private theorem aux_span_le_cert {auxOff auxBytes x y len : Nat}
    (haux : auxOff + auxBytes ≤ len) (hx : x ≤ auxBytes) (hy : y ≤ auxBytes - x) :
    auxOff + x + y ≤ len := by
  rw [Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_left
    (Nat.add_sub_of_le hx ▸ Nat.add_le_add_left hy x) auxOff) haux

private theorem len_le_2_64 {p : BitVec 64} {n : Nat} (h : p.toNat + n < 2 ^ 64) : n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n p.toNat) h)

private theorem bv64_add_of_lt {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := (BitVec.toNat_add a b).trans (Nat.mod_eq_of_lt h)

private theorem bv64_addk_shl2 {x : BitVec 64} {k : Nat} (hx : x.toNat ≤ 0x04000000) (hk : k ≤ 2) :
    ((x + BitVec.ofNat 64 k) <<< (2 : Nat)).toNat = 4 * (x.toNat + k) := by
  have hk64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt hk (by decide)
  have hsum : x.toNat + k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.add_le_add hx hk) (by decide)
  have h4 : (x.toNat + k) * 4 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 4 (Nat.add_le_add hx hk)) (by decide)
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64,
    Nat.mod_eq_of_lt hsum, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h4, Nat.mul_comm]

private theorem bv64_addk_shl3_add {x : BitVec 64} {k c : Nat}
    (hx : x.toNat ≤ 0x04000000) (hk : k ≤ 1) (hc : c ≤ 128) :
    (((x + BitVec.ofNat 64 k) <<< (3 : Nat)) + BitVec.ofNat 64 c).toNat =
      8 * (x.toNat + k) + c := by
  have hk64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt hk (by decide)
  have hc64 : c < 2 ^ 64 := Nat.lt_of_le_of_lt hc (by decide)
  have hsum : x.toNat + k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.add_le_add hx hk) (by decide)
  have h8 : (x.toNat + k) * 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 (Nat.add_le_add hx hk)) (by decide)
  have hall : (x.toNat + k) * 8 + c < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right 8 (Nat.add_le_add hx hk)) hc)
      (by decide)
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt hsum,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt h8, Nat.mod_eq_of_lt hall, Nat.mul_comm]

private theorem bytes64_inj_eq {w1 w2 : List (BitVec 64)} (h : bytes64 w1 = bytes64 w2) :
    w1 = w2 := by
  have hlen : w1.length = w2.length := by
    have h1 := congrArg List.length h
    rw [Common.bytes64_length_eq, Common.bytes64_length_eq] at h1
    exact Nat.eq_of_mul_eq_mul_left (by decide) h1
  apply List.ext_getElem hlen; intro k hk1 hk2
  have hr1 := bytes64_getD_auxRd64 w1 k hk1
  have hr2 := bytes64_getD_auxRd64 w2 k hk2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some] at hr1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some, ← h] at hr2
  exact hr1.symm.trans hr2

private theorem sub_lfk_mem_pack {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {ws : CpcWork}
    {auxOff lpOff lpLen lcOff lcLen subWlen scrLen : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hlpEnd : auxOff + lpOff + lpLen ≤ cert.length)
    (hlcEnd : auxOff + lcOff + lcLen ≤ cert.length)
    (hdisj : lpOff + lpLen ≤ lcOff ∨ lcOff + lcLen ≤ lpOff)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hscrFit : (workPtr + BitVec.ofNat 64 wl.scratchOff).toNat + scrLen < 2 ^ 64)
    (hwLe : subWlen ≤ scrLen)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl scrLen ws ⋆ F) m) :
    let pb := (cert.drop (auxOff + lpOff)).take lpLen
    let cb := (cert.drop (auxOff + lcOff)).take lcLen
    let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
    ∃ (wb : List UInt8) (Flfk : Mem 64 → Prop),
      pb.length = lpLen ∧ cb.length = lcLen ∧ wb.length = subWlen ∧
      (bytes (certPtr + BitVec.ofNat 64 (auxOff + lpOff)) pb ⋆
        bytes (certPtr + BitVec.ofNat 64 (auxOff + lcOff)) cb ⋆
        bytes scrBase wb ⋆ Flfk) m ∧
      ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes (certPtr + BitVec.ofNat 64 (auxOff + lpOff)) pb ⋆
          bytes (certPtr + BitVec.ofNat 64 (auxOff + lcOff)) cb ⋆
          bytes scrBase wb' ⋆ Flfk) m' →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl scrLen ws ⋆ F) m' := by
  obtain ⟨hpbL, hcbL, wb, Flfk, hwbL, hmWb, hUnf⟩ :=
    cpc_sub_aux_two_spans_ok rfl rfl hlpEnd hlcEnd (Or.inr hdisj) hcertFit hscrFit hwLe hm
  exact ⟨wb, Flfk, hpbL, hcbL, hwbL, hmWb, fun wb' m' hL => hUnf wb' m' (hL.trans hwbL)⟩

private theorem sub_ord_mem_pack {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {ws : CpcWork}
    {auxOff lpOff lpLen subWlen scrLen : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hlpEnd : auxOff + lpOff + lpLen ≤ cert.length)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hscrFit : (workPtr + BitVec.ofNat 64 wl.scratchOff).toNat + scrLen < 2 ^ 64)
    (hwLe : subWlen ≤ scrLen)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl scrLen ws ⋆ F) m) :
    let pb := (cert.drop (auxOff + lpOff)).take lpLen
    let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
    ∃ (wb : List UInt8) (Ford : Mem 64 → Prop),
      pb.length = lpLen ∧ wb.length = subWlen ∧
      (bytes (certPtr + BitVec.ofNat 64 (auxOff + lpOff)) pb ⋆
        bytes 0#64 [] ⋆ bytes scrBase wb ⋆ Ford) m ∧
      ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes (certPtr + BitVec.ofNat 64 (auxOff + lpOff)) pb ⋆
          bytes 0#64 [] ⋆ bytes scrBase wb' ⋆ Ford) m' →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl scrLen ws ⋆ F) m' := by
  obtain ⟨hpbL, _, wb, Ford, hwbL, hmWb, hUnf⟩ := cpc_sub_aux_two_spans_ok (o2 := 0) (l2 := 0)
    rfl rfl hlpEnd (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      hlpEnd) (Or.inl rfl) hcertFit hscrFit hwLe hm
  simp only [sliceBytes, List.take_zero, bytes_nil] at hmWb hUnf
  exact ⟨wb, Ford, hpbL, hwbL, by simpa only [bytes_nil] using hmWb,
    fun wb' m' hL hm' => hUnf wb' m' (hL.trans hwbL) (by simpa only [bytes_nil] using hm')⟩

private theorem sub_work_st_mem {p0 pC pW : BitVec 64} {in0 cert : List UInt8}
    {wl : WorkLayout} {scrLen : Nat} {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (bytes p0 in0 ⋆ bytes pC cert ⋆ CpcWork.At pW wl scrLen ws ⋆ F) m) :
    (bytes pW ws.state.toBytes ⋆
      (bytes p0 in0 ⋆ bytes pC cert ⋆
        array (t := i32) (pW + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (pW + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (pW + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
        region (pW + BitVec.ofNat 64 wl.scratchOff) scrLen ⋆ F)) m := by
  rw [cpcWork_at_eq] at h; fperm h

private theorem sub_work_vmap_mem {p0 pC pW : BitVec 64} {in0 cert : List UInt8}
    {wl : WorkLayout} {scrLen : Nat} {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (bytes p0 in0 ⋆ bytes pC cert ⋆ CpcWork.At pW wl scrLen ws ⋆ F) m) :
    (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW ws.state.toBytes ⋆
      (array (t := i32) (pW + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (pW + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (pW + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
        region (pW + BitVec.ofNat 64 wl.scratchOff) scrLen ⋆ F)) m := by
  rw [cpcWork_at_eq] at h; fperm h

private def lfkLoopStart (hs : List (Nat × Nat)) (posW : Nat) : Prop :=
  hs.head?.elim (posW = 2) (fun h => h.1 = 2)
private def lfkLoopHeadEq (hs : List (Nat × Nat)) (off : Nat) : Prop :=
  hs.head?.elim True (fun h => h.1 = off)

private theorem decodeKind_of_le2 {k : Nat} (hk : k ≤ 2) :
    ∃ kd, Linarith.decodeKind k = some kd := by
  cases k with
  | zero => exact ⟨.le, rfl⟩
  | succ k1 =>
    cases k1 with
    | zero => exact ⟨.lt, rfl⟩
    | succ k2 =>
      cases k2 with
      | zero => exact ⟨.eq, rfl⟩
      | succ k3 =>
        exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hk)) (Nat.not_succ_le_zero k3)

private theorem decodeOneLfkHyp_of_slice {cert : List UInt8} {baseOff posW plenW : Nat}
    (hfitCert : baseOff + 8 * plenW ≤ cert.length)
    (hkindLe : (auxRd64 cert (baseOff + 8 * posW)).toNat % 256 ≤ 2)
    (hposFit : posW + 1 + 2 * ((auxRd64 cert (baseOff + 8 * posW)).toNat / 256) ≤ plenW) :
    let nt := (auxRd64 cert (baseOff + 8 * posW)).toNat / 256
    let hypBs := (cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt))
    ∃ h : Linarith.LinHyp,
      hypBs.length = 8 * (1 + 2 * nt) ∧ decodeOneLfkHyp? hypBs = some h := by
  dsimp only; generalize hntDef : (auxRd64 cert (baseOff + 8 * posW)).toNat / 256 = nt at hposFit ⊢
  have h8le : 8 ≤ 8 * (1 + 2 * nt) := Nat.mul_le_mul_left 8 (Nat.le_add_right 1 _)
  have hfitH : baseOff + 8 * posW + 8 * (1 + 2 * nt) ≤ cert.length :=
    mul8_pos_add_le hfitCert hposFit
  have hhLen : ((cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt))).length =
      8 * (1 + 2 * nt) :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hfitH)
  have hrd0 : auxRd64 ((cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt))) 0 =
      auxRd64 cert (baseOff + 8 * posW) := by
    rw [auxRd64_take (Nat.zero_add 8 ▸ h8le), auxRd64_drop, Nat.add_zero]
  rcases decodeKind_of_le2 hkindLe with ⟨kd, hkd⟩
  refine ⟨⟨kd, (List.range nt).map fun j =>
      { var := (auxRd64 ((cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt)))
          (8 * (1 + 2 * j))).toNat
        coeff := (auxRd64 ((cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt)))
          (8 * (2 + 2 * j))).toInt }⟩, hhLen, ?_⟩
  unfold decodeOneLfkHyp?
  have hnot8 : ¬ ((cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt))).length < 8 := by
    rw [hhLen]; exact Nat.not_lt.mpr h8le
  have hfitH' : 8 * (1 + 2 * nt) ≤
      ((cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt))).length := by
    rw [hhLen]; exact Nat.le_refl _
  simp only [hnot8, ↓reduceIte, hrd0, hkd, hntDef, hfitH']

private theorem term_idx_le {off j nt n : Nat} (h : off + 1 + 2 * (j + (nt + 1)) ≤ n) :
    8 * (1 + 2 * j) + 8 ≤ 8 * (1 + 2 * (j + (nt + 1))) ∧
    8 * (2 + 2 * j) + 8 ≤ 8 * (1 + 2 * (j + (nt + 1))) ∧
    off + 1 + 2 * j < n ∧ off + 1 + 2 * j + 1 < n := by
  have hstep : 2 + 2 * j < 1 + 2 * (j + (nt + 1)) := by
    rw [Nat.mul_add, Nat.mul_succ]; change 2 + 2 * j < 1 + (2 * j + (2 * nt + 2))
    rw [Nat.add_left_comm 1 (2 * j), Nat.add_comm 2 (2 * j)]
    exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide : 2 < 3)
      (by rw [Nat.add_left_comm 1 (2 * nt) 2]; exact Nat.le_add_left 3 (2 * nt))) (2 * j)
  have h1 : 8 * (2 + 2 * j) + 8 ≤ 8 * (1 + 2 * (j + (nt + 1))) :=
    Nat.mul_succ 8 (2 + 2 * j) ▸ Nat.mul_le_mul_left 8 hstep
  have h0 : 8 * (1 + 2 * j) + 8 ≤ 8 * (1 + 2 * (j + (nt + 1))) :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.add_le_add_right (by decide) _))
      8) h1
  have hlt1 : off + 1 + 2 * j + 1 < n := Nat.lt_of_lt_of_le (by
    rw [Nat.add_assoc off 1 (2 * j), Nat.add_assoc off, Nat.add_assoc off 1]
    exact Nat.add_lt_add_left (by
      rw [Nat.add_right_comm 1 (2 * j) 1]; exact hstep) off) h
  exact ⟨h0, h1, Nat.lt_of_succ_lt hlt1, hlt1⟩

private theorem lfk_decodeTerms_eq_aux {pws : List (BitVec 64)} {cert : List UInt8}
    {baseOff lpLen : Nat} (hfit : baseOff + lpLen ≤ cert.length)
    (hbo : bytes64 pws = (cert.drop baseOff).take lpLen) {off : Nat} :
    ∀ (nt j : Nat), off + 1 + 2 * (j + nt) ≤ pws.length →
      Linarith.decodeTerms pws (off + 1 + 2 * j) nt =
        ((List.range nt).map fun i =>
          let hypBs := (cert.drop (baseOff + 8 * off)).take (8 * (1 + 2 * (j + nt)))
          { var := (auxRd64 hypBs (8 * (1 + 2 * (j + i)))).toNat
            coeff := (auxRd64 hypBs (8 * (2 + 2 * (j + i)))).toInt })
  | 0, _, _ => rfl
  | nt + 1, j, hle => by
    have hpwsLen : 8 * pws.length = lpLen := by
      have h1 := congrArg List.length hbo
      rw [Common.bytes64_length_eq,
        List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hfit)] at h1
      exact h1
    have hwEq : ∀ w < pws.length, pws.getD w 0#64 = auxRd64 cert (baseOff + 8 * w) := by
      intro w hw
      rw [← bytes64_getD_auxRd64 pws w hw, hbo,
        auxRd64_take (hpwsLen ▸ Nat.mul_succ 8 w ▸ Nat.mul_le_mul_left 8 hw), auxRd64_drop]
    have ⟨ht0, ht1, hlt0, hlt1⟩ := term_idx_le hle
    unfold Linarith.decodeTerms; rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hvar : (pws.getD (off + 1 + 2 * j) 0#64).toNat =
        (auxRd64 ((cert.drop (baseOff + 8 * off)).take (8 * (1 + 2 * (j + (nt + 1)))))
          (8 * (1 + 2 * (j + 0)))).toNat := by
      simp only [Nat.add_zero]
      rw [auxRd64_take ht0, auxRd64_drop,
        show baseOff + 8 * off + 8 * (1 + 2 * j) = baseOff + 8 * (off + 1 + 2 * j) by
          rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_assoc off 1],
        hwEq _ hlt0]
    have hcoef : (pws.getD (off + 1 + 2 * j + 1) 0#64).toInt =
        (auxRd64 ((cert.drop (baseOff + 8 * off)).take (8 * (1 + 2 * (j + (nt + 1)))))
          (8 * (2 + 2 * (j + 0)))).toInt := by
      simp only [Nat.add_zero]
      rw [auxRd64_take ht1, auxRd64_drop,
        show baseOff + 8 * off + 8 * (2 + 2 * j) = baseOff + 8 * (off + 1 + 2 * j + 1) by
          rw [Nat.add_assoc, ← Nat.mul_add]; congr 2
          rw [Nat.add_assoc off 1 (2 * j), Nat.add_assoc off, Nat.add_right_comm 1 (2 * j) 1],
        hwEq _ hlt1]
    dsimp only; rw [List.cons.injEq]; refine ⟨by simp only [hvar, hcoef], ?_⟩
    have hjnt : j + 1 + nt = j + (nt + 1) := Nat.add_right_comm j 1 nt
    have ih := lfk_decodeTerms_eq_aux hfit hbo (off := off) nt (j + 1) (hjnt.symm ▸ hle)
    rw [hjnt] at ih
    rw [show off + 1 + 2 * j + 2 = off + 1 + 2 * (j + 1) by rw [Nat.mul_succ, Nat.add_assoc], ih]
    apply List.map_congr_left; intro i _; dsimp only [Function.comp_apply]
    rw [Nat.add_assoc j 1 i, Nat.add_comm 1 i]

private theorem lfk_decodeHyps_of_loop {pws : List (BitVec 64)} {cert : List UInt8}
    {baseOff lpLen : Nat} (hfit : baseOff + lpLen ≤ cert.length)
    (hbo : bytes64 pws = (cert.drop baseOff).take lpLen) (hs : List (Nat × Nat)) :
    ∀ (off : Nat),
      (∀ (idx p nt : Nat), hs[idx]? = some (p, nt) →
        p < pws.length ∧ nt < 2 ^ 24 ∧ nt = (pws.getD p 0#64).toNat / 256 ∧
        p + 1 + 2 * nt ≤ pws.length ∧
        ∃ k, Linarith.decodeKind ((pws.getD p 0#64).toNat % 256) = some k) →
      lfkLoopHeadEq hs off →
      (∀ idx, idx + 1 < hs.length →
        match hs[idx]?, hs[idx + 1]? with
        | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
        | _, _ => True) →
      let endOff := match hs.getLast? with | none => off | some (p, nt) => p + 1 + 2 * nt
      ∃ (hyps : List Linarith.LinHyp),
        Linarith.decodeHyps pws hs.length off = some (hyps, endOff) ∧ hyps.length = hs.length ∧
        ∀ (idx p nt : Nat) (h : Linarith.LinHyp),
          hs[idx]? = some (p, nt) → hyps[idx]? = some h →
          decodeOneLfkHyp? ((cert.drop (baseOff + 8 * p)).take (8 * (1 + 2 * nt))) = some h := by
  have hpwsLen : 8 * pws.length = lpLen := by
    have h1 := congrArg List.length hbo
    rw [Common.bytes64_length_eq,
      List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hfit)] at h1
    exact h1
  induction hs with
  | nil => intro off _ _ _; exact ⟨[], rfl, rfl, fun _ _ _ _ h => by cases h⟩
  | cons hd tl ih =>
    intro off hall hhd hchain; rcases hd with ⟨p, nt⟩; dsimp only [lfkLoopHeadEq] at hhd; subst hhd
    obtain ⟨hpLt, hntLt, hntEq, hfitP, hk, hkDec⟩ := hall 0 p nt rfl
    have hntMod : ((pws.getD p 0#64).toNat / 256) % 2 ^ 24 = nt := by
      rw [← hntEq, Nat.mod_eq_of_lt hntLt]
    have htlHd : lfkLoopHeadEq tl (p + 1 + 2 * nt) := by
      cases tl with | nil => trivial | cons _ _ => exact hchain 0 (by simp)
    obtain ⟨rest, hdecR, hlenR, hmemR⟩ := ih (p + 1 + 2 * nt)
      (fun idx p' nt' hg => hall (idx + 1) p' nt' hg) htlHd
      (fun idx hi => hchain (idx + 1) (by rw [List.length_cons]; exact Nat.add_lt_add_right hi 1))
    have hdec : Linarith.decodeHyps pws (tl.length + 1) p =
        some (⟨hk, Linarith.decodeTerms pws (p + 1) nt⟩ :: rest,
          match tl.getLast? with
          | none => p + 1 + 2 * nt | some (p', nt') => p' + 1 + 2 * nt') := by
      unfold Linarith.decodeHyps; dsimp only
      simp only [hpLt, ↓reduceIte, hkDec, hntMod, hfitP, hdecR]
    have hend : (match ((p, nt) :: tl).getLast? with
        | none => p | some (p', nt') => p' + 1 + 2 * nt') =
        (match tl.getLast? with
        | none => p + 1 + 2 * nt | some (p', nt') => p' + 1 + 2 * nt') := by cases tl <;> rfl
    rw [hend]
    refine ⟨⟨hk, Linarith.decodeTerms pws (p + 1) nt⟩ :: rest, hdec, by simp [hlenR], ?_⟩
    intro idx p' nt' h' hget1 hget2
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget1 hget2
      obtain ⟨rfl, rfl⟩ := hget1; subst hget2
      have h8le : 8 ≤ 8 * (1 + 2 * nt) := Nat.mul_le_mul_left 8 (Nat.le_add_right 1 _)
      have htkLen : ((cert.drop (baseOff + 8 * p)).take (8 * (1 + 2 * nt))).length =
          8 * (1 + 2 * nt) := List.length_take_of_le (by
        rw [List.length_drop]
        exact Nat.le_sub_of_add_le' (mul8_pos_add_le (hpwsLen.symm ▸ hfit) hfitP))
      have hrd0 : auxRd64 ((cert.drop (baseOff + 8 * p)).take (8 * (1 + 2 * nt))) 0 =
          pws.getD p 0#64 := by
        rw [auxRd64_take (Nat.zero_add 8 ▸ h8le), auxRd64_drop, Nat.add_zero,
          ← bytes64_getD_auxRd64 pws p hpLt, hbo,
          auxRd64_take (hpwsLen ▸ Nat.mul_succ 8 p ▸ Nat.mul_le_mul_left 8 hpLt), auxRd64_drop]
      unfold decodeOneLfkHyp?
      have hnot8 : ¬ ((cert.drop (baseOff + 8 * p)).take (8 * (1 + 2 * nt))).length < 8 := by
        rw [htkLen]; exact Nat.not_lt.mpr h8le
      have hleTk : 8 * (1 + 2 * nt) ≤
          ((cert.drop (baseOff + 8 * p)).take (8 * (1 + 2 * nt))).length := by
        rw [htkLen]; exact Nat.le_refl _
      simp only [hnot8, ↓reduceIte, hrd0, hkDec, ← hntEq, hleTk, Option.some.injEq]; congr 1
      have hdt := lfk_decodeTerms_eq_aux hfit hbo (off := p) nt 0
        (by rw [Nat.zero_add]; exact hfitP)
      simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] using hdt.symm
    | succ idx' => exact hmemR idx' p' nt' h' hget1 hget2

private theorem lfk_hyp_list_snoc {hs : List (Nat × Nat)} {posW nt : Nat}
    (hstart : lfkLoopStart hs posW)
    (hend : match hs.getLast? with | none => posW = 2 | some (pl, ntl) => posW = pl + 1 + 2 * ntl)
    (hchain : ∀ i, i + 1 < hs.length →
      match hs[i]?, hs[i + 1]? with
      | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
      | _, _ => True) :
    lfkLoopStart (hs ++ [(posW, nt)]) (posW + 1 + 2 * nt) ∧
    (match (hs ++ [(posW, nt)]).getLast? with
      | none => posW + 1 + 2 * nt = 2
      | some (pl, ntl) => posW + 1 + 2 * nt = pl + 1 + 2 * ntl) ∧
    (∀ i, i + 1 < (hs ++ [(posW, nt)]).length →
      match (hs ++ [(posW, nt)])[i]?, (hs ++ [(posW, nt)])[i + 1]? with
      | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
      | _, _ => True) := by
  refine ⟨?_, ?_, ?_⟩
  · cases hs with
    | nil => dsimp only [lfkLoopStart] at hstart ⊢; exact hstart
    | cons _ _ => dsimp only [lfkLoopStart, List.cons_append] at hstart ⊢; exact hstart
  · rw [List.getLast?_eq_getElem?, List.length_append, List.length_singleton,
      Nat.add_sub_cancel, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero]
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi; by_cases h1 : i + 1 < hs.length
    · rw [List.getElem?_append_left (Nat.lt_of_succ_lt h1), List.getElem?_append_left h1]
      exact hchain i h1
    · have hiEq : i + 1 = hs.length :=
        Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt h1)
      have hiLt : i < hs.length := hiEq ▸ Nat.lt_succ_self i
      have hlast : hs.getLast? = hs[i]? := by
        rw [List.getLast?_eq_getElem?, ← hiEq, Nat.add_sub_cancel]
      rw [hlast, List.getElem?_eq_getElem hiLt] at hend
      rw [List.getElem?_append_left hiLt, List.getElem?_append_right (Nat.le_of_eq hiEq.symm),
        hiEq, Nat.sub_self, List.getElem?_cons_zero, List.getElem?_eq_getElem hiLt]
      rcases hsi : hs[i] with ⟨pl, ntl⟩; rw [hsi] at hend; exact hend

private theorem sub_lfk_flag0_close {modeFlags : BitVec 64}
    {p : Prob} {c : Cert} {s : StepRec} {premTerms : List TermId}
    {cert : List UInt8} {pws : List (BitVec 64)}
    {auxOff lpOff lpLen vmapOff nVars arithSort : Nat} {hs : List (Nat × Nat)}
    (hsArgs : s.args.size = 4) (hflags0 : s.header.flags = 0)
    (hlpOEq : lpOff = (s.args[0]'(hsArgs ▸ by decide)).toNat)
    (hlpLEq : lpLen = (s.args[1]'(hsArgs ▸ by decide)).toNat)
    (hasLe : arithSort ≤ 1) (hasRealOk : arithSort = 1 → modeAllowReal modeFlags = true)
    (hlpEnd : auxOff + lpOff + lpLen ≤ cert.length) (hlpGe16 : 16 ≤ lpLen)
    (hbo : bytes64 pws = (cert.drop (auxOff + lpOff)).take lpLen)
    (hwit : Linarith.LfkUnsatWitness pws) (hnvPos : 1 ≤ nVars)
    (hnvHdr : (auxRd64 cert (auxOff + lpOff) >>> 32).toNat = nVars)
    (hnhHdr : hs.length = (auxRd64 cert (auxOff + lpOff + 8) &&& 0xFFFFFFFF#64).toNat)
    (hvmapOk : ∀ vt ∈ auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1),
      vt.toNat < (⟨p, c⟩ : DagView).nNodes ∧
      (if arithSort = 0 then (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = .int
       else (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = .int ∨
         (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = .real))
    (hstart : lfkLoopStart hs (lpLen / 8)) (hnhPos : 0 < hs.length)
    (hchain : ∀ i, i + 1 < hs.length →
      match hs[i]?, hs[i + 1]? with
      | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
      | _, _ => True)
    (hall : ∀ (i pIdx nt : Nat), hs[i]? = some (pIdx, nt) →
      pIdx < lpLen / 8 ∧ nt < 2 ^ 24 ∧
      nt = (auxRd64 cert (auxOff + lpOff + 8 * pIdx)).toNat / 256 ∧
      (auxRd64 cert (auxOff + lpOff + 8 * pIdx)).toNat % 256 ≤ 2 ∧
      pIdx + 1 + 2 * nt ≤ lpLen / 8 ∧
      ∃ h, decodeOneLfkHyp?
          ((cert.drop (auxOff + lpOff + 8 * pIdx)).take (8 * (1 + 2 * nt))) = some h ∧
        DagLinHypJustified ⟨p, c⟩ premTerms s.header.concl arithSort
          (auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)) h) :
    RawSubLfkStepOk modeFlags p c s premTerms := by
  have hpwsLen8 : 8 * pws.length = lpLen := by
    have h1 := congrArg List.length hbo
    rw [Common.bytes64_length_eq,
      List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hlpEnd)] at h1
    exact h1
  have hpwsDiv : lpLen / 8 = pws.length := by
    rw [← hpwsLen8, Nat.mul_div_cancel_left _ (by decide)]
  have hpwsGe2 : 2 ≤ pws.length :=
    Nat.le_of_mul_le_mul_left (show 8 * 2 ≤ 8 * pws.length from hpwsLen8.symm ▸ hlpGe16) (by decide)
  have hwEq : ∀ w < pws.length, pws.getD w 0#64 = auxRd64 cert (auxOff + lpOff + 8 * w) := by
    intro w hw
    rw [← bytes64_getD_auxRd64 pws w hw, hbo,
      auxRd64_take (hpwsLen8 ▸ Nat.mul_succ 8 w ▸ Nat.mul_le_mul_left 8 hw), auxRd64_drop]
  have hhd2 : lfkLoopHeadEq hs 2 := by
    cases hs with | nil => simp at hnhPos | cons _ _ => exact hstart
  obtain ⟨hyps, hdecH, hlenH, hlink⟩ := lfk_decodeHyps_of_loop hlpEnd hbo hs 2
    (fun i pIdx nt hg => by
      obtain ⟨hp, hnt, hntE, hkLe, hfi, _⟩ := hall i pIdx nt hg
      have hpPws : pIdx < pws.length := hpwsDiv ▸ hp
      rw [← hwEq pIdx hpPws] at hntE hkLe
      exact ⟨hpPws, hnt, hntE, hpwsDiv ▸ hfi, decodeKind_of_le2 hkLe⟩)
    hhd2 hchain
  have hnhEq : hs.length = (pws.getD 1 0#64).toNat % 2 ^ 32 := by
    rw [hnhHdr, hwEq 1 (Nat.lt_of_lt_of_le (by decide) hpwsGe2), Nat.mul_one,
      BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  let vmapTids := auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)
  have hnvEq : (pws.getD 0 0#64 >>> 32).toNat = 1 + vmapTids.length := by
    rw [hwEq 0 (Nat.lt_of_lt_of_le (by decide) hpwsGe2), Nat.mul_zero, Nat.add_zero, hnvHdr]
    simp only [vmapTids, auxVmapTids, List.length_map, List.length_range]
    rw [Nat.add_comm, Nat.sub_add_cancel hnvPos]
  have hsLfk : s.subLfkArgs? = some ⟨(s.args[0]'(hsArgs ▸ by decide)).toNat,
      (s.args[1]'(hsArgs ▸ by decide)).toNat, (s.args[2]'(hsArgs ▸ by decide)).toNat,
      (s.args[3]'(hsArgs ▸ by decide)).toNat, false⟩ := by
    unfold StepRec.subLfkArgs?; simp [hsArgs, hflags0]
  have _ := hlpOEq; have _ := hlpLEq
  refine ⟨_, arithSort, vmapTids, hsLfk, hasLe, hasRealOk, hvmapOk,
    Or.inl ⟨rfl, pws, hyps, _, hwit, hnvEq, by rwa [← hnhEq], fun h hhMem => ?_⟩⟩
  rcases List.mem_iff_getElem.mp hhMem with ⟨i, hiLt, rfl⟩
  have hiHs : i < hs.length := hlenH ▸ hiLt
  have hhyGet : hyps[i]? = some (hyps[i]'hiLt) := List.getElem?_eq_getElem hiLt
  obtain ⟨⟨pIdx, nt⟩, hhsGet⟩ : ∃ pr, hs[i]? = some pr :=
    ⟨hs[i]'hiHs, List.getElem?_eq_getElem hiHs⟩
  obtain ⟨_, _, _, _, _, h', hh'Dec, hh'Ok⟩ := hall i pIdx nt hhsGet
  have hEq : h' = hyps[i]'hiLt :=
    Option.some.inj (hh'Dec.symm.trans (hlink i pIdx nt _ hhsGet hhyGet))
  rwa [← hEq]

private def SubWorkMem (p0 pC pW : BitVec 64) (in0 cert : List UInt8)
    (wl : WorkLayout) (scrLen : Nat) (ws : CpcWork) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  bytes p0 in0 ⋆ bytes pC cert ⋆ CpcWork.At pW wl scrLen ws ⋆ F

private def SubWorkMemScr (p0 pC pW : BitVec 64) (in0 cert : List UInt8)
    (wl : WorkLayout) (ws : CpcWork) (ScrPred F : Mem 64 → Prop) : Mem 64 → Prop :=
  bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW ws.state.toBytes ⋆
    array (t := i32) (pW + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
    array (t := i32) (pW + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
    array (t := i32) (pW + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
    ScrPred ⋆ F

private theorem wp_sub_vmap_call {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hVmap : Γ.Has "cpc_validate_vmap" cpcValidateVmapSpec)
    {wfMode : WfMode} {p0 l0 pC lC lW pW : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array ValidNodeInfo}
    {wl : WorkLayout} {ws : CpcWork} {vmapOff scrLen : Nat} {F : Mem 64 → Prop}
    {aW aVm aNv aSt aAs : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    (hstEq : ws.state = mkExpectedCpcState p0 l0 pC lC pW lW p c ws.state.cur_depth)
    (haW : aW.val = pW) (haSt : aSt.val = 1#64)
    (hvmPtr : aVm.val = pC + BitVec.ofNat 64 (c.header.layout.auxOff + vmapOff))
    (hnvPos : 1 ≤ aNv.val.toNat) (hnvLe : aNv.val.toNat ≤ 0x04000001)
    (hasLe : aAs.val.toNat ≤ 1)
    (hvmBnd : c.header.layout.auxOff + vmapOff + 4 * (1 + aNv.val.toNat) ≤ cert.length)
    (hm : SubWorkMem p0 pC pW in0 cert wl scrLen ws F m)
    (hk : ∀ rVm : BitVec 64, (rVm = 0#64 ∨ rVm = 1#64) →
      (rVm = 1#64 →
        ∀ vt ∈ auxVmapTids (cert.drop (c.header.layout.auxOff + vmapOff)) 1 (aNv.val.toNat - 1),
          vt.toNat < (⟨p, c⟩ : DagView).nNodes ∧
          (if aAs.val.toNat = 0 then (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = .int
           else (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = .int ∨
             (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = .real)) →
      wp Γ Q X (k (rVm, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) "cpc_validate_vmap"
      (aW, aVm, aNv, aSt, aAs, ()) k) m := by
  unfold SubWorkMem at hm; apply wp_call_of_spec; dsimp only [vals]; rw [haW, haSt]
  refine hVmap _ m _ X ⟨wfMode, p0, l0, pC, lC, lW, in0, cert, p, rom, c,
    aSr, aSy, aNd, ws.state, vmapOff, _, hctx, hstEq,
    by show 1 ≤ aNv.val.toNat; exact hnvPos, hnvLe, hasLe, hvmPtr, hvmBnd,
    sub_work_vmap_mem hm, fun rVm hr01 hrOk => hk rVm hr01 fun hr1 vt hvt => ?_⟩
  rcases hrOk hr1 vt hvt with ⟨hL, hS⟩
  refine ⟨hL, ?_⟩
  by_cases ha0 : aAs.val.toNat = 0
  · have h0 : aAs.val = 0#64 := BitVec.eq_of_toNat_eq ha0; simpa [ha0, h0] using hS
  · have hne : aAs.val ≠ 0#64 := fun h0 => ha0 (by rw [h0]; rfl); simpa [ha0, hne] using hS

private theorem wp_sub_just_call {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    (hJust : Γ.Has "cpc_justify_lfk_hyp" cpcJustifyLfkHypSpec)
    {wfMode : WfMode} {p0 l0 pC lC lW pW stepPtr fmBv : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array ValidNodeInfo}
    {stepIdx pos vmapOff lpOff lpLen posW nt nVars arithSort : Nat}
    {ws : CpcWork} {s : StepRec} {premTerms : List TermId} {ScrPred F : Mem 64 → Prop}
    {aW aStp aVm aNvs aHyp aScr : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hstepPtr : stepPtr = pC + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hact : RawStepRuleActiveCtx wfMode p0 l0 pC lC pW lW in0 cert p rom c aSr aSy aNd
      stepIdx pos ws s premTerms)
    (hscrOffLe : (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff ≤ lW.toNat)
    (hscrBaseNat : (pW + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff).toNat =
      pW.toNat + (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (haW : aW.val = pW) (haStp : aStp.val = stepPtr)
    (haVm : aVm.val = pC + BitVec.ofNat 64 (c.header.layout.auxOff + vmapOff))
    (haHyp : aHyp.val = pC + BitVec.ofNat 64 (c.header.layout.auxOff + (lpOff + 8 * posW)))
    (haScr : aScr.val = pW + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (hnvsLo : (aNvs.val &&& 0xFFFFFFFF#64).toNat = nVars)
    (hnvsHi : ((aNvs.val >>> 32) &&& 1#64).toNat = arithSort)
    (hnvsFm : ((aNvs.val >>> 33) &&& 1#64) = fmBv)
    (hfm0 : fmBv = 0#64 → ScrPred = region (pW + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
      (lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff))
    (hfm1 : fmBv ≠ 0#64 → ∃ htCap remB htWs,
      ScrPred = LfkFastReady (pW + BitVec.ofNat 64
        (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) nVars htCap remB htWs ∧
      LfkFastReadyWf pW lW (pW + BitVec.ofNat 64
        (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) nVars htCap remB htWs)
    (hnvPos : 1 ≤ nVars) (hnvMax : nVars ≤ 0x04000000) (hasLe1 : arithSort ≤ 1)
    (hvmapBnd : c.header.layout.auxOff + vmapOff + 4 * (1 + nVars) ≤ cert.length)
    (hscrGe : 8 * nVars + 64 ≤ lW.toNat -
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (hposFitCert : (c.header.layout.auxOff + lpOff) + 8 * (lpLen / 8) ≤ cert.length)
    (hkindLe : (auxRd64 cert (c.header.layout.auxOff + lpOff + 8 * posW)).toNat % 256 ≤ 2)
    (hntEq : nt = (auxRd64 cert (c.header.layout.auxOff + lpOff + 8 * posW)).toNat / 256)
    (hfitPlen : posW + 1 + 2 * nt ≤ lpLen / 8)
    (hmL : SubWorkMemScr p0 pC pW in0 cert
      (computeWorkLayout p.header.nNodes.toNat c.header) ws ScrPred F ml)
    (hk : ∀ (rJ : BitVec 64) (mlJ : Mem 64) (hyp : Linarith.LinHyp),
      (rJ = 0#64 ∨ rJ = 1#64) →
      SubWorkMemScr p0 pC pW in0 cert
        (computeWorkLayout p.header.nNodes.toNat c.header) ws ScrPred F mlJ →
      decodeOneLfkHyp?
        ((cert.drop (c.header.layout.auxOff + lpOff + 8 * posW)).take (8 * (1 + 2 * nt))) =
        some hyp →
      (rJ = 1#64 → DagLinHypJustified ⟨p, c⟩ premTerms s.header.concl arithSort
        (auxVmapTids (cert.drop (c.header.layout.auxOff + vmapOff)) 1 (nVars - 1)) hyp) →
      wp Γ Q X (k (rJ, ())) mlJ) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) "cpc_justify_lfk_hyp"
      (aW, aStp, aVm, aNvs, aHyp, aScr, ()) k) ml := by
  rcases decodeOneLfkHyp_of_slice (cert := cert) (baseOff := c.header.layout.auxOff + lpOff)
    (posW := posW) (plenW := lpLen / 8) hposFitCert hkindLe
    (by rw [← hntEq]; exact hfitPlen) with ⟨hyp, hhypLen, hhypDec⟩
  rw [← hntEq] at hhypLen hhypDec
  apply wp_call_of_spec; dsimp only [vals]; rw [haW, haStp, haScr]
  apply hJust; unfold cpcJustifyLfkHypSpec; dsimp only; rw [hnvsFm]
  by_cases hfm : fmBv = 0#64
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hfm)]
    have hScrEq := hfm0 hfm
    have hmIn : (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW ws.state.toBytes ⋆
        array (t := i32) (pW + BitVec.ofNat 64
          (computeWorkLayout p.header.nNodes.toNat c.header).factOff) ws.fact ⋆
        emp ⋆ region (pW + BitVec.ofNat 64
          (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
          (lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ⋆
        (array (t := i32) (pW + BitVec.ofNat 64
          (computeWorkLayout p.header.nNodes.toNat c.header).scopeOff) ws.scope ⋆
         array (t := i32) (pW + BitVec.ofNat 64
          (computeWorkLayout p.header.nNodes.toNat c.header).markOff) ws.mark ⋆ F)) ml := by
      unfold SubWorkMemScr at hmL; rw [hScrEq] at hmL; fperm hmL
    refine ⟨wfMode, p0, l0, pC, lC, lW, in0, cert, p, rom, c,
      aSr, aSy, aNd, stepIdx, pos, ws, s, premTerms, vmapOff,
      (cert.drop (c.header.layout.auxOff + lpOff + 8 * posW)).take (8 * (1 + 2 * nt)),
      hyp, lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff, emp, _,
      hstepPtr, hact,
      by rw [hnvsLo]; exact hnvPos,
      by rw [hnvsLo]; exact Nat.le_trans hnvMax (by decide),
      by rw [hnvsHi]; exact hasLe1,
      haVm, by rw [hnvsLo]; exact hvmapBnd, hhypDec, by rw [hnvsLo]; exact hscrGe,
      by rw [hscrBaseNat]; exact Nat.le_refl _,
      by rw [hscrBaseNat, Nat.add_assoc, Nat.add_sub_of_le hscrOffLe],
      Or.inr ⟨lpOff + 8 * posW, rfl, haHyp,
        by rw [hhypLen, ← Nat.add_assoc]; exact mul8_pos_add_le hposFitCert hfitPlen,
        by rw [hhypLen, ← Nat.add_assoc]⟩,
      hmIn, fun rJ mlJ hr01 hmJ' hrOk => ?_⟩
    have hmOut : SubWorkMemScr p0 pC pW in0 cert
        (computeWorkLayout p.header.nNodes.toNat c.header) ws ScrPred F mlJ := by
      unfold SubWorkMemScr; rw [hScrEq]; fperm hmJ'
    refine hk rJ mlJ hyp hr01 hmOut hhypDec fun hr1 => ?_
    have hj := hrOk hr1; dsimp only at hj; rwa [hnvsLo, hnvsHi] at hj
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hfm)]
    rcases hfm1 hfm with ⟨htCap, remB, htWs, hScrEq, hreadyWf⟩
    have hmIn : (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW ws.state.toBytes ⋆
        array (t := i32) (pW + BitVec.ofNat 64
          (computeWorkLayout p.header.nNodes.toNat c.header).factOff) ws.fact ⋆
        emp ⋆ LfkFastReady (pW + BitVec.ofNat 64
          (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
          (aNvs.val &&& 0xFFFFFFFF#64).toNat htCap remB htWs ⋆
        (array (t := i32) (pW + BitVec.ofNat 64
          (computeWorkLayout p.header.nNodes.toNat c.header).scopeOff) ws.scope ⋆
         array (t := i32) (pW + BitVec.ofNat 64
          (computeWorkLayout p.header.nNodes.toNat c.header).markOff) ws.mark ⋆ F)) ml := by
      unfold SubWorkMemScr at hmL; rw [hScrEq] at hmL; rw [hnvsLo]
      fperm hmL
    refine ⟨wfMode, p0, l0, pC, lC, lW, in0, cert, p, rom, c,
      aSr, aSy, aNd, stepIdx, pos, ws, s, premTerms, vmapOff,
      (cert.drop (c.header.layout.auxOff + lpOff + 8 * posW)).take (8 * (1 + 2 * nt)),
      hyp, htCap, remB, htWs, emp, _,
      hstepPtr, hact,
      by rw [hnvsLo]; exact hnvPos,
      by rw [hnvsLo]; exact Nat.le_trans hnvMax (by decide),
      by rw [hnvsHi]; exact hasLe1,
      haVm, by rw [hnvsLo]; exact hvmapBnd, hhypDec, by rw [hnvsLo]; exact hreadyWf,
      Or.inr ⟨lpOff + 8 * posW, rfl, haHyp,
        by rw [hhypLen, ← Nat.add_assoc]; exact mul8_pos_add_le hposFitCert hfitPlen,
        by rw [hhypLen, ← Nat.add_assoc]⟩,
      hmIn, fun rJ mlJ hr01 hmJ' hrOk => ?_⟩
    have hmOut : SubWorkMemScr p0 pC pW in0 cert
        (computeWorkLayout p.header.nNodes.toNat c.header) ws ScrPred F mlJ := by
      unfold SubWorkMemScr; rw [hScrEq]; rw [hnvsLo] at hmJ'; fperm hmJ'
    refine hk rJ mlJ hyp hr01 hmOut hhypDec fun hr1 => ?_
    have hj := hrOk hr1; dsimp only at hj; rwa [hnvsLo, hnvsHi] at hj

private theorem wp_sub_lfk_bytes_call {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    (hLfk : Γ.Has "lfk_check_bytes" lfkCheckBytesSpec)
    {p0 pC pW : BitVec 64} {in0 cert : List UInt8}
    {wl : WorkLayout} {ws : CpcWork}
    {auxOff lpOff lpLen lcOff lcLen subWlen scrLen : Nat} {F : Mem 64 → Prop}
    {aLp aLpL aLc aLcL aScr aSw : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hlpEnd : auxOff + lpOff + lpLen ≤ cert.length)
    (hlcEnd : auxOff + lcOff + lcLen ≤ cert.length)
    (hdisj : lpOff + lpLen ≤ lcOff ∨ lcOff + lcLen ≤ lpOff)
    (hcertFit : pC.toNat + cert.length < 2 ^ 64)
    (hscrFit : (pW + BitVec.ofNat 64 wl.scratchOff).toNat + scrLen < 2 ^ 64)
    (hwLe : subWlen ≤ scrLen)
    (hlp60 : lpLen < 2 ^ 60) (hlc60 : lcLen < 2 ^ 60) (hsw60 : subWlen < 2 ^ 60)
    (haLp : aLp.val = pC + BitVec.ofNat 64 (auxOff + lpOff))
    (haLpL : aLpL.val.toNat = lpLen)
    (haLc : aLc.val = pC + BitVec.ofNat 64 (auxOff + lcOff))
    (haLcL : aLcL.val.toNat = lcLen)
    (haScr : aScr.val = pW + BitVec.ofNat 64 wl.scratchOff)
    (haSw : aSw.val.toNat = subWlen)
    (hmL : SubWorkMem p0 pC pW in0 cert wl scrLen ws F ml)
    (hk : ∀ (lr : BitVec 64) (mlF : Mem 64),
      SubWorkMem p0 pC pW in0 cert wl scrLen ws F mlF →
      (lr = 1#64 → ∃ pws : List (BitVec 64),
        bytes64 pws = (cert.drop (auxOff + lpOff)).take lpLen ∧
        Linarith.LfkUnsatWitness pws) →
      wp Γ Q X (k (lr, ())) mlF) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) "lfk_check_bytes"
      (aLp, aLpL, aLc, aLcL, aScr, aSw, ()) k) ml := by
  unfold SubWorkMem at hmL
  rcases sub_lfk_mem_pack hlpEnd hlcEnd hdisj hcertFit hscrFit hwLe hmL
    with ⟨wb, Flfk, hpbL, hcbL, hwbL, hmLfk, hUnfLfk⟩
  apply wp_call_of_spec; dsimp only [vals]; rw [haLp, haLc, haScr]
  refine hLfk _ ml _ X ⟨_, _, wb, Flfk, hmLfk,
    haLpL.trans hpbL.symm, haLcL.trans hcbL.symm, haSw.trans hwbL.symm,
    by rw [hpbL]; exact hlp60, by rw [hcbL]; exact hlc60, by rw [hwbL]; exact hsw60,
    fun lr wb' mlF hwb'L hmF hlrOk => hk lr mlF (hUnfLfk wb' mlF hwb'L hmF) hlrOk⟩

private theorem wp_let_tail1 {α : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → Expr Val Cont [i64]} {a : α} (h : ∀ k1, a = k1 → wp Γ Q X (f k1) m) :
    wp Γ Q X (f a) m := h a rfl
private theorem wp_let_tail2 {α β : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → β → Expr Val Cont [i64]} {a : α} {b : β}
    (h : ∀ k1 k2, a = k1 → b = k2 → wp Γ Q X (f k1 k2) m) :
    wp Γ Q X (f a b) m := h a b rfl rfl

private c0_subexpr_slice! lfkTopSlice from cpc_check_sub_lfk_body at []
  cut [kLfkFlag0 at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0,
         to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
         to_group, body 0, to_jnz, jnzT],
       kLfkFlag1 at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0,
         to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
         to_group, body 0, to_jnz, jnzF]]
private c0_subexpr! lfkFlag0Raw from cpc_check_sub_lfk_body
  at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0,
      to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
      to_group, body 0, to_jnz, jnzT]
private c0_subexpr_slice! lfkFlag0Slice from lfkFlag0Raw at []
  cut [kLfkFlag0Run at [to_loop]]
private c0_subexpr! lfkFlag0RunRaw from lfkFlag0Raw at [to_loop]
private c0_subexpr_slice! lfkFlag0RunSlice from lfkFlag0RunRaw at []
  cut [kLfkHyps at [to_group, body 0, to_group, body 0, to_group, body 0]]
private c0_subexpr! lfkFlag0HypsRaw from lfkFlag0RunRaw
  at [to_group, body 0, to_group, body 0, to_group, body 0]
private c0_subexpr_slice! lfkFlag0HypsSlice from lfkFlag0HypsRaw at []
  cut [kLfkHypBody at [to_loop, body 0, to_jnz, jnzT],
       kLfkHypExit at [to_loop, body 0, to_jnz, jnzF]]
private c0_subexpr! lfkFlag1Raw from cpc_check_sub_lfk_body
  at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0,
      to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
      to_group, body 0, to_jnz, jnzF]
private c0_subexpr_slice! lfkFlag1Slice from lfkFlag1Raw at []
  cut [kLfkOrdTail at [after_call "cpc_aux_rd32", to_jnz, jnzF, to_group, body 0,
         after_call "cpc_validate_vmap", to_jnz, jnzF, to_jnz, jnzF]]

private theorem step_arg_rd_bnd {stepOff pos nPrem sw len k : Nat}
    (hstep4 : stepOff % 4 = 0) (hstepBnd : stepOff + 4 * sw ≤ len)
    (hnextLe : pos + 4 + nPrem + 4 ≤ sw) (hk : k < 4) :
    4 * (stepOff / 4 + pos + (4 + nPrem + k)) + 4 ≤ len := by
  have h4 : 4 * (stepOff / 4) = stepOff := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hstep4)
  rw [Nat.mul_add, Nat.mul_add, h4, Nat.add_assoc stepOff, ← Nat.mul_add,
    Nat.add_assoc stepOff, ← Nat.mul_succ]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 ?_) stepOff) hstepBnd
  rw [← Nat.add_assoc pos, ← Nat.add_assoc pos 4 nPrem]
  exact Nat.le_trans (Nat.add_le_add_left hk (pos + 4 + nPrem)) hnextLe

private theorem wp_sub_lfk_hyps {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hJust : Γ.Has "cpc_justify_lfk_hyp" cpcJustifyLfkHypSpec)
    (hLfk : Γ.Has "lfk_check_bytes" lfkCheckBytesSpec)
    {wfMode : WfMode} {p0 l0 pC lC lW pW stepPtr modeFlags : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array ValidNodeInfo}
    {stepIdx pos : Nat} {ws : CpcWork} {s : StepRec} {premTerms : List TermId}
    {ScrPred F : Mem 64 → Prop}
    {lpOffBv lpLenBv lcOffBv lcLenBv vmapOffBv nVarsBv nHypsBv asBv swBv fmBv : BitVec 64}
    (hstepPtr : stepPtr = pC + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hact : RawStepRuleActiveCtx wfMode p0 l0 pC lC pW lW in0 cert p rom c aSr aSy aNd
      stepIdx pos ws s premTerms)
    (hcertFit : pC.toNat + cert.length < 2 ^ 64)
    (hscrOffLe : (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff ≤ lW.toNat)
    (hscrBaseNat : (pW + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff).toNat =
      pW.toNat + (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (hscrFit : (pW + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff).toNat +
      (lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) < 2 ^ 64)
    (hsArgs4 : s.args.size = 4) (hflags0 : s.header.flags = 0)
    (harg0Eq : lpOffBv.toNat = (s.args[0]'(hsArgs4 ▸ by decide)).toNat)
    (harg1Eq : lpLenBv.toNat = (s.args[1]'(hsArgs4 ▸ by decide)).toNat)
    (hlpEnd : c.header.layout.auxOff + lpOffBv.toNat + lpLenBv.toNat ≤ cert.length)
    (hlcEnd : c.header.layout.auxOff + lcOffBv.toNat + lcLenBv.toNat ≤ cert.length)
    (hvmapEnd : c.header.layout.auxOff + vmapOffBv.toNat + 4 * (1 + nVarsBv.toNat) ≤ cert.length)
    (hdisj : lpOffBv.toNat + lpLenBv.toNat ≤ lcOffBv.toNat ∨
      lcOffBv.toNat + lcLenBv.toNat ≤ lpOffBv.toNat)
    (hlpGe16 : 16 ≤ lpLenBv.toNat)
    (hlp60 : lpLenBv.toNat < 2 ^ 60) (hlc60 : lcLenBv.toNat < 2 ^ 60)
    (hnvPos : 1 ≤ nVarsBv.toNat) (hnvMax : nVarsBv.toNat ≤ 0x04000000)
    (hnhPos : 1 ≤ nHypsBv.toNat) (hnh32 : nHypsBv.toNat < 2 ^ 32)
    (hasLe1 : asBv.toNat ≤ 1) (hasRealOk : asBv.toNat = 1 → modeAllowReal modeFlags = true)
    (hnvHdrEq : (auxRd64 cert (c.header.layout.auxOff + lpOffBv.toNat) >>> 32).toNat =
      nVarsBv.toNat)
    (hnhHdrEq : (auxRd64 cert (c.header.layout.auxOff + lpOffBv.toNat + 8) &&& 0xFFFFFFFF#64) =
      nHypsBv)
    (hvmapOk : ∀ vt ∈ auxVmapTids
        (cert.drop (c.header.layout.auxOff + vmapOffBv.toNat)) 1 (nVarsBv.toNat - 1),
      vt.toNat < (⟨p, c⟩ : DagView).nNodes ∧
      (if asBv.toNat = 0 then (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = .int
       else (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = .int ∨
         (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = .real))
    (hscrGe : 8 * nVarsBv.toNat + 64 ≤
      lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (hswLeScr : swBv.toNat ≤
      lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (hswCap : swBv.toNat ≤ 0x40000000)
    (hfm01 : fmBv = 0#64 ∨ fmBv = 1#64)
    (hfm0 : fmBv = 0#64 → ScrPred = region (pW + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
      (lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff))
    (hfm1 : fmBv ≠ 0#64 → ∃ htCap remB htWs,
      ScrPred = LfkFastReady (pW + BitVec.ofNat 64
        (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
        nVarsBv.toNat htCap remB htWs ∧
      LfkFastReadyWf pW lW (pW + BitVec.ofNat 64
        (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
        nVarsBv.toNat htCap remB htWs)
    (hUncarve : ∀ (m2 : Mem 64) (R2 : Mem 64 → Prop), (ScrPred ⋆ R2) m2 →
      (region (pW + BitVec.ofNat 64
        (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
        (lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ⋆ R2) m2)
    (hm : SubWorkMemScr p0 pC pW in0 cert
      (computeWorkLayout p.header.nNodes.toNat c.header) ws ScrPred F m)
    (hQ : ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
      SubWorkMem p0 pC pW in0 cert
        (computeWorkLayout p.header.nNodes.toNat c.header)
        (lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws F m' →
      (r = 1#64 → RawSubLfkStepOk modeFlags p c s premTerms) → Q (r, ()) m') :
    let auxBase := pC + BitVec.ofNat 64 c.header.layout.auxOff
    let lpPtr := auxBase + lpOffBv
    let scrBase := pW + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff
    let vmPtr := auxBase + vmapOffBv
    wp Γ Q X (lfkFlag0HypsRaw pW stepPtr auxBase lpLenBv lcOffBv lcLenBv lpPtr scrBase swBv
      nVarsBv nHypsBv vmPtr asBv fmBv) m := by
  dsimp only
  let d : DagView := ⟨p, c⟩; let auxOff := c.header.layout.auxOff
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let scrLen := lW.toNat - wl.scratchOff
  let MemInv := SubWorkMemScr p0 pC pW in0 cert wl ws ScrPred F
  have hUnc : ∀ m', MemInv m' → SubWorkMem p0 pC pW in0 cert wl scrLen ws F m' := by
    intro m' hm'
    dsimp only [MemInv] at hm'; unfold SubWorkMemScr at hm'
    have h1 := hUncarve m'
      (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW ws.state.toBytes ⋆
        array (t := i32) (pW + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (pW + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (pW + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ F)
      (by fperm hm')
    unfold SubWorkMem; rw [cpcWork_at_eq]; fperm h1
  have herr0 : ∀ m', MemInv m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) (hUnc m' hm') (fun hc => absurd hc (by decide))
  have hfmLe : fmBv.toNat ≤ 1 := by rcases hfm01 with rfl | rfl <;> decide
  have hlpPtrEq : pC + BitVec.ofNat 64 auxOff + lpOffBv =
      pC + BitVec.ofNat 64 (auxOff + lpOffBv.toNat) := by
    conv => lhs; rw [cpc_bv64_eq_ofNat_toNat lpOffBv]
    exact ptr_add_ofNat_assoc pC auxOff lpOffBv.toNat
  have hvmPtrEq : pC + BitVec.ofNat 64 auxOff + vmapOffBv =
      pC + BitVec.ofNat 64 (auxOff + vmapOffBv.toNat) := by
    conv => lhs; rw [cpc_bv64_eq_ofNat_toNat vmapOffBv]
    exact ptr_add_ofNat_assoc pC auxOff vmapOffBv.toNat
  let plenWBv := lpLenBv >>> (3 : Nat)
  have hplenWN : plenWBv.toNat = lpLenBv.toNat / 8 := by
    dsimp only [plenWBv]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hplenGe2 : 2 ≤ lpLenBv.toNat / 8 := (Nat.le_div_iff_mul_le (by decide)).mpr hlpGe16
  fsplit_wp lfkFlag0HypsSlice_eq
  refine wp_let_tail2 fun kHypBody kHypExit hkHypBody hkHypExit => ?_
  unfold lfkFlag0HypsSlice; fsteps_straight
  refine wp_loop_inv (ts := [i64, i64])
    (fun q ml =>
      q.2.1.toNat ≤ nHypsBv.toNat ∧ q.1.toNat ≤ plenWBv.toNat ∧ MemInv ml ∧
      ∃ hs : List (Nat × Nat), hs.length = q.2.1.toNat ∧
        lfkLoopStart hs q.1.toNat ∧
        (match hs.getLast? with
          | none => q.1.toNat = 2 | some (pl, ntl) => q.1.toNat = pl + 1 + 2 * ntl) ∧
        (∀ idx, idx + 1 < hs.length →
          match hs[idx]?, hs[idx + 1]? with
          | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
          | _, _ => True) ∧
        (∀ (idx pIdx nt : Nat), hs[idx]? = some (pIdx, nt) →
          pIdx < lpLenBv.toNat / 8 ∧ nt < 2 ^ 24 ∧
          nt = (auxRd64 cert (auxOff + lpOffBv.toNat + 8 * pIdx)).toNat / 256 ∧
          (auxRd64 cert (auxOff + lpOffBv.toNat + 8 * pIdx)).toNat % 256 ≤ 2 ∧
          pIdx + 1 + 2 * nt ≤ lpLenBv.toNat / 8 ∧
          ∃ h, decodeOneLfkHyp?
              ((cert.drop (auxOff + lpOffBv.toNat + 8 * pIdx)).take (8 * (1 + 2 * nt))) = some h ∧
            DagLinHypJustified d premTerms s.header.concl asBv.toNat
              (auxVmapTids (cert.drop (auxOff + vmapOffBv.toNat)) 1 (nVarsBv.toNat - 1)) h))
    (fun q _ => nHypsBv.toNat - q.2.1.toNat)
    (fun _ hJh => by
      fsteps_straight
      exact hJh (2#64, 0#64, ()) m
        ⟨Nat.zero_le _, by rw [hplenWN]; exact hplenGe2, hm,
         [], rfl, rfl, rfl, fun _ h => by simp at h, fun _ _ _ h => by cases h⟩)
    (fun _ ⟨posW, hi, ⟨⟩⟩ ml ⟨hhiLe, _hposLe, hmL, hs, hhsLen, hhsStart, hhsEnd,
      hhsChain, hhsAll⟩ ihH => ?_)
  try dsimp only [Blocks.get]
  fguard_split hhiLtB hhiGeB
  · have hhiLt : hi.toNat < nHypsBv.toNat := hhiLtB
    have herr0L : Q (0#64, ()) ml := herr0 ml hmL
    rw [← hkHypBody]; (try dsimp only)
    fguard_ok herr0L => hposLtB
    have hposLt : posW.toNat < lpLenBv.toNat / 8 := by rwa [hplenWN] at hposLtB
    have hmCertL : (bytes pC cert ⋆
        (bytes p0 in0 ⋆ bytes pW ws.state.toBytes ⋆
          array (t := i32) (pW + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          array (t := i32) (pW + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
          array (t := i32) (pW + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
          ScrPred ⋆ F)) ml := by
      have hmL' : SubWorkMemScr p0 pC pW in0 cert wl ws ScrPred F ml := hmL
      unfold SubWorkMemScr at hmL'; fperm hmL'
    have hposFitCert : (auxOff + lpOffBv.toNat) + 8 * (lpLenBv.toNat / 8) ≤ cert.length :=
      Nat.le_trans (Nat.add_le_add_left (Nat.mul_div_le _ 8) _) hlpEnd
    have hpos8Le : 8 * posW.toNat + 8 ≤ 8 * (lpLenBv.toNat / 8) :=
      Nat.mul_succ 8 posW.toNat ▸ Nat.mul_le_mul_left 8 hposLt
    have hposBnd : (auxOff + lpOffBv.toNat) + 8 * posW.toNat + 8 ≤ cert.length :=
      Nat.add_assoc (auxOff + lpOffBv.toNat) (8 * posW.toNat) 8 ▸
        Nat.le_trans (Nat.add_le_add_left hpos8Le _) hposFitCert
    have hp8Lt64 : 8 * posW.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 8)
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans hposBnd (Nat.le_add_left _ pC.toNat))))
        hcertFit
    have hp8 : (posW <<< (3 : Nat)).toNat = 8 * posW.toNat := cpc_bv64_shl3_nat_toNat hp8Lt64
    fsteps_straight
    refine wp_call_aux_rd64_off hAux64 hlpPtrEq hp8 hcertFit hposBnd hmCertL ?_
    generalize hhhDef : auxRd64 cert (auxOff + lpOffBv.toNat + 8 * posW.toNat) = hhdrBv
    fguard_ok herr0L => hkindB; fguard_ok herr0L => hnt24B
    fguard_ok herr0L; fguard_ok herr0L => hfitPlenB
    let ntBv : BitVec 64 := hhdrBv >>> (8 : Nat)
    have hntLt24 : ntBv.toNat < 0x1000000 := hnt24B
    have hntEq : ntBv.toNat =
        (auxRd64 cert (auxOff + lpOffBv.toNat + 8 * posW.toNat)).toNat / 256 := by
      dsimp only [ntBv]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hhhDef]
    have hkindLe : (auxRd64 cert (auxOff + lpOffBv.toNat + 8 * posW.toNat)).toNat % 256 ≤ 2 := by
      rw [BitVec.toNat_and, show (0xFF#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, ← hhhDef] at hkindB; exact hkindB
    have hposLt60 : posW.toNat < 2 ^ 60 :=
      Nat.lt_trans hposLt (Nat.lt_of_le_of_lt (Nat.div_le_self _ 8) hlp60)
    have hpos1Lt : posW.toNat + 1 < 2 ^ 64 :=
      Nat.lt_trans (Nat.add_lt_add_right hposLt60 1) (by decide)
    have hnt2Lt : ntBv.toNat * 2 < 2 ^ 64 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hntLt24 (by decide)) (by decide)
    have hsumLt : posW.toNat + 1 + 2 * ntBv.toNat < 2 ^ 64 :=
      Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right hposLt60 1)
        (Nat.mul_lt_mul_of_pos_left hntLt24 (by decide))) (by decide)
    have hposNext : ((posW + 1#64) + (ntBv <<< (1 : Nat))).toNat =
        posW.toNat + 1 + 2 * ntBv.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hpos1Lt,
        Nat.mod_eq_of_lt hnt2Lt, Nat.mul_comm ntBv.toNat 2, Nat.mod_eq_of_lt hsumLt]
    have hfitPlen : posW.toNat + 1 + 2 * ntBv.toNat ≤ lpLenBv.toNat / 8 := by
      change ((posW + 1#64) + (ntBv <<< (1 : Nat))).toNat ≤ plenWBv.toNat at hfitPlenB
      rwa [hposNext, hplenWN] at hfitPlenB
    have hhypPtrEq : (pC + BitVec.ofNat 64 auxOff + lpOffBv) + (posW <<< (3 : Nat)) =
        pC + BitVec.ofNat 64 (auxOff + (lpOffBv.toNat + 8 * posW.toNat)) := by
      rw [hlpPtrEq, show (posW <<< (3 : Nat)) = BitVec.ofNat 64 (8 * posW.toNat) by
        apply BitVec.eq_of_toNat_eq; rw [hp8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp8Lt64]]
      rw [ptr_add_ofNat_assoc, Nat.add_assoc]
    rcases bv64_pack_nv_as_fm_hint (nv := nVarsBv) (asBv := asBv) (fmBv := fmBv) (hintBv := hi)
      (Nat.lt_of_le_of_lt hnvMax (by decide)) hasLe1 hfmLe with ⟨hnvsLo, hnvsHi, hnvsFm⟩
    fsteps_straight
    refine wp_sub_just_call hJust hstepPtr hact hscrOffLe hscrBaseNat
      rfl rfl hvmPtrEq hhypPtrEq rfl
      (by exact hnvsLo) (by exact hnvsHi) (by exact hnvsFm)
      hfm0 hfm1 hnvPos hnvMax hasLe1 hvmapEnd hscrGe hposFitCert hkindLe hntEq hfitPlen
      hmL fun rJ mlJ hyp hrJ01 hmJ hhypDec hrJOk => ?_
    have herr0J : Q (0#64, ()) mlJ := herr0 mlJ hmJ
    fguard_ok herr0J => hrJNe0; fsteps_straight
    have hj := hrJOk (hrJ01.resolve_left hrJNe0)
    have hhi1 : (hi + 1#64).toNat = hi.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hhiLt (Nat.lt_trans hnh32 (by decide)))]
    obtain ⟨hs1, hs2, hs3⟩ := lfk_hyp_list_snoc (nt := ntBv.toNat) hhsStart hhsEnd hhsChain
    refine ihH _ mlJ
      (by dsimp only; change _ - (hi + 1#64).toNat < _
          rw [hhi1]; exact Nat.sub_lt_sub_left hhiLt (Nat.lt_succ_self _))
      ⟨by change (hi + 1#64).toNat ≤ _; rw [hhi1]; exact hhiLt,
       by show ((posW + 1#64) + (ntBv <<< (1 : Nat))).toNat ≤ plenWBv.toNat
          rw [hposNext, hplenWN]; exact hfitPlen,
       hmJ, hs ++ [(posW.toNat, ntBv.toNat)],
       by change _ = (hi + 1#64).toNat; rw [List.length_append, hhsLen, hhi1]; rfl,
       by show lfkLoopStart _ ((posW + 1#64) + (ntBv <<< (1 : Nat))).toNat
          rw [hposNext]; exact hs1,
       by show (match (hs ++ [(posW.toNat, ntBv.toNat)]).getLast? with
            | none => ((posW + 1#64) + (ntBv <<< (1 : Nat))).toNat = 2
            | some (pl, ntl) => ((posW + 1#64) + (ntBv <<< (1 : Nat))).toNat = pl + 1 + 2 * ntl)
          rw [hposNext]; exact hs2,
       hs3, fun i p' nt' hget => ?_⟩
    by_cases hilt : i < hs.length
    · rw [List.getElem?_append_left hilt] at hget; exact hhsAll i p' nt' hget
    · have hiEq : i = hs.length := by
        cases Nat.lt_or_ge i (hs ++ [(posW.toNat, ntBv.toNat)]).length with
        | inl hlt2 =>
          rw [List.length_append, List.length_singleton] at hlt2
          exact Nat.le_antisymm (Nat.le_of_lt_succ hlt2) (Nat.le_of_not_lt hilt)
        | inr hge2 => rw [List.getElem?_eq_none hge2] at hget; cases hget
      rw [List.getElem?_append_right (Nat.le_of_eq hiEq.symm), hiEq, Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
      rcases hget with ⟨rfl, rfl⟩
      exact ⟨hposLt, hntLt24, hntEq, hkindLe, hfitPlen, hyp, hhypDec, hj⟩
  · have hhiEq : hi.toNat = nHypsBv.toNat := Nat.le_antisymm hhiLe hhiGeB
    have herr0L : Q (0#64, ()) ml := herr0 ml hmL
    rw [← hkHypExit]; (try dsimp only)
    fguard_ok herr0L => hposEqB
    have hposEq : posW.toNat = lpLenBv.toNat / 8 := by rw [hposEqB, hplenWN]
    have hlcPtrEq : pC + BitVec.ofNat 64 auxOff + lcOffBv =
        pC + BitVec.ofNat 64 (auxOff + lcOffBv.toNat) := by
      conv => lhs; rw [cpc_bv64_eq_ofNat_toNat lcOffBv]
      exact ptr_add_ofNat_assoc pC auxOff lcOffBv.toNat
    fsteps_straight
    refine wp_sub_lfk_bytes_call hLfk hlpEnd hlcEnd hdisj hcertFit hscrFit hswLeScr
      hlp60 hlc60 (Nat.lt_of_le_of_lt hswCap (by decide)) hlpPtrEq rfl hlcPtrEq rfl rfl rfl
      (hUnc ml hmL) fun lr mlF hmF' hlrOk => ?_
    refine wp_join_grp_mem (ts := [i64])
      (fun q => (q.1 = 0#64 ∨ q.1 = 1#64) ∧ (q.1 = 1#64 → lr = 1#64))
      (fun ⟨retV, ⟨⟩⟩ ⟨hr01, hrImp⟩ => by
        fsteps_straight
        refine hQ retV mlF hr01 hmF' fun hr1 => ?_
        rcases hlrOk (hrImp hr1) with ⟨pws, hbo, hwit⟩
        exact sub_lfk_flag0_close hsArgs4 hflags0 harg0Eq harg1Eq hasLe1 hasRealOk
          hlpEnd hlpGe16 hbo hwit hnvPos hnvHdrEq
          (by rw [hhsLen, hhiEq, hnhHdrEq]) hvmapOk (by rwa [← hposEq])
          (by rw [hhsLen, hhiEq]; exact hnhPos) hhsChain hhsAll)
      (fun _ hJRet => by
        fguard_split hlr1 => exact hJRet (1#64, ()) ⟨Or.inr rfl, fun _ => hlr1⟩
        fsteps_straight; exact hJRet (0#64, ()) ⟨Or.inl rfl, fun h => absurd h (by decide)⟩)

private theorem wp_sub_lfk_flag0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hVmap : Γ.Has "cpc_validate_vmap" cpcValidateVmapSpec)
    (hJust : Γ.Has "cpc_justify_lfk_hyp" cpcJustifyLfkHypSpec)
    (hLfk : Γ.Has "lfk_check_bytes" lfkCheckBytesSpec)
    {wfMode : WfMode} {p0 l0 pC lC lW pW stepPtr modeFlags : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array ValidNodeInfo}
    {stepIdx pos : Nat} {ws : CpcWork} {s : StepRec} {premTerms : List TermId}
    {F : Mem 64 → Prop} {auxBytesBv lpOffBv lpLenBv lcOffBv lcLenBv swBv : BitVec 64}
    (hstepPtr : stepPtr = pC + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hact : RawStepRuleActiveCtx wfMode p0 l0 pC lC pW lW in0 cert p rom c aSr aSy aNd
      stepIdx pos ws s premTerms)
    (hcertFit : pC.toNat + cert.length < 2 ^ 64) (hworkFit : pW.toNat + lW.toNat < 2 ^ 64)
    (hscrOffLe : (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff ≤ lW.toNat)
    (hscrBaseNat : (pW + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff).toNat =
      pW.toNat + (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (hscrFit : (pW + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff).toNat +
      (lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) < 2 ^ 64)
    (hauxFit : c.header.layout.auxOff + c.header.auxBytes.toNat ≤ cert.length)
    (hauxBytesBvN : auxBytesBv.toNat = c.header.auxBytes.toNat)
    (hsArgs4 : s.args.size = 4) (hflags0 : s.header.flags = 0)
    (harg0Eq : lpOffBv.toNat = (s.args[0]'(hsArgs4 ▸ by decide)).toNat)
    (harg1Eq : lpLenBv.toNat = (s.args[1]'(hsArgs4 ▸ by decide)).toNat)
    (hlpOLe : lpOffBv.toNat ≤ c.header.auxBytes.toNat)
    (hlpLLe : lpLenBv.toNat ≤ c.header.auxBytes.toNat - lpOffBv.toNat)
    (hlpGe16 : 16 ≤ lpLenBv.toNat)
    (hswLeScr : swBv.toNat ≤
      lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (hswCap : swBv.toNat ≤ 0x40000000)
    (hm : SubWorkMem p0 pC pW in0 cert
      (computeWorkLayout p.header.nNodes.toNat c.header)
      (lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws F m)
    (hQ : ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
      SubWorkMem p0 pC pW in0 cert
        (computeWorkLayout p.header.nNodes.toNat c.header)
        (lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws F m' →
      (r = 1#64 → RawSubLfkStepOk modeFlags p c s premTerms) → Q (r, ()) m') :
    let auxBase := pC + BitVec.ofNat 64 c.header.layout.auxOff
    let lpPtr := auxBase + lpOffBv
    let scrBase := pW + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff
    wp Γ Q X (lfkFlag0Raw pW stepPtr modeFlags auxBase auxBytesBv lpOffBv lpLenBv lcOffBv lcLenBv
      lpPtr scrBase swBv) m := by
  dsimp only
  let auxOff := c.header.layout.auxOff; let auxBytes := c.header.auxBytes.toNat
  let wl := computeWorkLayout p.header.nNodes.toNat c.header; let scrLen := lW.toNat - wl.scratchOff
  let scrBase := pW + BitVec.ofNat 64 wl.scratchOff
  have haux32 : auxBytes < 2 ^ 32 := c.header.auxBytes.toBitVec.isLt
  have herr0M : Q (0#64, ()) m := hQ 0#64 m (Or.inl rfl) hm (fun hc => absurd hc (by decide))
  have hmCert0 : (bytes pC cert ⋆ (bytes p0 in0 ⋆ CpcWork.At pW wl scrLen ws ⋆ F)) m := by
    unfold SubWorkMem at hm; fperm hm
  have hlpPtrEq : pC + BitVec.ofNat 64 auxOff + lpOffBv =
      pC + BitVec.ofNat 64 (auxOff + lpOffBv.toNat) := by
    conv => lhs; rw [cpc_bv64_eq_ofNat_toNat lpOffBv]
    exact ptr_add_ofNat_assoc pC auxOff lpOffBv.toNat
  have hlpEnd : auxOff + lpOffBv.toNat + lpLenBv.toNat ≤ cert.length :=
    aux_span_le_cert hauxFit hlpOLe hlpLLe
  have hlpSumLe : lpOffBv.toNat + lpLenBv.toNat ≤ auxBytes := by
    dsimp only [auxBytes]; rw [← Nat.add_sub_of_le hlpOLe]; exact Nat.add_le_add_left hlpLLe _
  have hlpAddN : (lpOffBv + lpLenBv).toNat = lpOffBv.toNat + lpLenBv.toNat :=
    bv64_add_of_lt (Nat.lt_of_le_of_lt hlpSumLe (Nat.lt_trans haux32 (by decide)))
  fsplit_wp lfkFlag0Slice_eq
  refine wp_let_tail1 fun kRun hkRun => ?_
  unfold lfkFlag0Slice
  fsteps_straight; refine cpc_wp_jnz_err herr0M fun _ => ?_
  fguard_ok herr0M => hlcOLeB; fguard_ok herr0M => hlcLLeB
  fsteps_straight; refine cpc_wp_jnz_err herr0M fun _ => ?_
  fsteps_straight; refine cpc_wp_jnz_err herr0M fun _ => ?_
  have hlcOLe : lcOffBv.toNat ≤ auxBytes := by rwa [hauxBytesBvN] at hlcOLeB
  have hlcLLe : lcLenBv.toNat ≤ auxBytes - lcOffBv.toNat := by
    rw [bv64_sub_toNat hlcOLeB, hauxBytesBvN] at hlcLLeB; exact hlcLLeB
  have hlcSumLe : lcOffBv.toNat + lcLenBv.toNat ≤ auxBytes :=
    Nat.add_sub_of_le hlcOLe ▸ Nat.add_le_add_left hlcLLe lcOffBv.toNat
  have hlcAddN : (lcOffBv + lcLenBv).toNat = lcOffBv.toNat + lcLenBv.toNat :=
    bv64_add_of_lt (Nat.lt_of_le_of_lt hlcSumLe (Nat.lt_trans haux32 (by decide)))
  refine wp_join_grp_mem
    (fun _ => lpOffBv.toNat + lpLenBv.toNat ≤ lcOffBv.toNat ∨
      lcOffBv.toNat + lcLenBv.toNat ≤ lpOffBv.toNat)
    (fun _ hdisj => ?_)
    (fun _ hJDisj => by
      fsteps_straight; refine wp_jnz_split' (fun h1 => ?_) (fun _ => ?_)
      · fsteps_straight; exact hJDisj () (Or.inl (by
          have h := cpc_bv_ule_true h1; rwa [hlpAddN] at h))
      · fsteps_straight
        refine wp_jnz_split' (fun h2 => ?_) (fun _ => by fsteps_straight; exact herr0M)
        fsteps_straight; exact hJDisj () (Or.inr (by
          have h := cpc_bv_ule_true h2; rwa [hlcAddN] at h)))
  fsteps_straight
  refine wp_call_aux_rd64_off hAux64 hlpPtrEq (offN := 0) rfl hcertFit
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (by decide) hlpGe16) _) hlpEnd) hmCert0 ?_
  fsteps_straight
  refine wp_call_aux_rd64_off hAux64 hlpPtrEq (offN := 8) rfl hcertFit
    (Nat.add_assoc _ 8 8 ▸ Nat.le_trans (Nat.add_le_add_left hlpGe16 _) hlpEnd) hmCert0 ?_
  rw [Nat.add_zero]
  generalize hh0Def : auxRd64 cert (auxOff + lpOffBv.toNat) = h0Bv
  generalize hh1Def : auxRd64 cert (auxOff + lpOffBv.toNat + 8) = h1Bv
  fsteps_straight; refine cpc_wp_jnz_err herr0M fun _ => ?_
  fguard_ok herr0M => hnvNzB; fguard_ok herr0M => hnvMaxB; fguard_ok herr0M => hnhNzB
  generalize hnvDef : h0Bv >>> (32 : Nat) = nVarsBv at hnvNzB hnvMaxB ⊢
  have hnvMax : nVarsBv.toNat ≤ 0x04000000 := hnvMaxB
  generalize hnhDef : h1Bv &&& 0xFFFFFFFF#64 = nHypsBv at hnhNzB ⊢
  have hnvPos : 1 ≤ nVarsBv.toNat := Nat.pos_of_ne_zero fun hz => hnvNzB (BitVec.eq_of_toNat_eq hz)
  have hnhPos : 1 ≤ nHypsBv.toNat := Nat.pos_of_ne_zero fun hz => hnhNzB (BitVec.eq_of_toNat_eq hz)
  have hnh32 : nHypsBv.toNat < 2 ^ 32 := by
    rw [← hnhDef, BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  fsteps_straight
  refine wp_join_grp_mem (ts := [i64]) (fun q => q.1.toNat ≤ auxBytes)
    (fun ⟨endAb, ⟨⟩⟩ hendLe => ?_)
    (fun _ hJEnd => by
      fsteps_straight; refine wp_jnz_split' (fun _ => ?_) (fun _ => ?_)
      · fsteps_straight; exact hJEnd _ (by dsimp only; rw [hlpAddN]; exact hlpSumLe)
      · fsteps_straight; exact hJEnd _ (by dsimp only; rw [hlcAddN]; exact hlcSumLe))
  fsteps_straight
  have hendLt : endAb.toNat + 7 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right hendLe 7)
      (Nat.lt_trans (Nat.add_lt_add_right haux32 7) (by decide))
  have hvmapAlign : ((endAb + (7 : BitVec 64)) &&& ~~~(7 : BitVec 64)) =
      BitVec.ofNat 64 (Wire.align8 endAb.toNat) := by
    have hnot7 : (~~~(7 : BitVec 64)) = 0xFFFFFFFFFFFFFFF8#64 := by decide
    change (endAb + 7#64) &&& ~~~(7 : BitVec 64) = _; rw [hnot7, bv64_align8_eq hendLt]
  generalize ((endAb + (7 : BitVec 64)) &&& ~~~(7 : BitVec 64)) = vmapOffBv at hvmapAlign ⊢
  fguard_ok herr0M => hvmapOLeB; fguard_ok herr0M => hvmapLLeB
  have hvmapOLe : vmapOffBv.toNat ≤ auxBytes := by rwa [hauxBytesBvN] at hvmapOLeB
  have hvmapLLe : 4 * (1 + nVarsBv.toNat) ≤ auxBytes - vmapOffBv.toNat := by
    rw [bv64_sub_toNat hvmapOLeB, hauxBytesBvN] at hvmapLLeB
    have hsh := bv64_addk_shl2 hnvMax (k := 1) (by decide)
    change ((nVarsBv + 1#64) <<< (2 : Nat)).toNat ≤ _ at hvmapLLeB
    rw [hsh, Nat.add_comm] at hvmapLLeB; exact hvmapLLeB
  have hvmapEnd : auxOff + vmapOffBv.toNat + 4 * (1 + nVarsBv.toNat) ≤ cert.length :=
    aux_span_le_cert hauxFit hvmapOLe hvmapLLe
  have hvmapPtrEq : pC + BitVec.ofNat 64 auxOff + vmapOffBv =
      pC + BitVec.ofNat 64 (auxOff + vmapOffBv.toNat) := by
    conv => lhs; rw [cpc_bv64_eq_ofNat_toNat vmapOffBv]
    exact ptr_add_ofNat_assoc pC auxOff vmapOffBv.toNat
  fsteps_straight
  refine wp_call_aux_rd32_off hAux32 hvmapPtrEq (offN := 0) rfl hcertFit
    (Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 4 * (1 + 1)) _)
      (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hnvPos 1)) _)
        hvmapEnd)) hmCert0 ?_
  generalize auxRd32 cert (auxOff + vmapOffBv.toNat + 0) = asBv
  fguard_ok herr0M => hasLe1
  refine wp_join_grp_mem
    (fun _ => asBv.toNat = 1 → modeAllowReal modeFlags = true)
    (fun _ hasRealOk => ?_)
    (fun _ hJreal => by
      fsteps_straight; refine wp_jnz_split' (fun _ => ?_) (fun hasNe1 => ?_)
      · fguard_ok herr0M => hmodeReal; fsteps_straight
        exact hJreal () fun _ => bne_iff_ne.mpr hmodeReal
      · fsteps_straight
        exact hJreal () fun h1 => absurd (BitVec.eq_of_toNat_eq h1) (of_decide_eq_false hasNe1))
  fsteps_straight
  refine wp_sub_vmap_call hVmap hact.1 hact.2.2.2.1 rfl rfl hvmapPtrEq hnvPos
    (Nat.le_trans hnvMax (by decide)) hasLe1 hvmapEnd hm fun rVm hrVm01 hrVmOk => ?_
  fguard_ok herr0M => hrVmNe0
  have hvmapOk := hrVmOk (hrVm01.resolve_left hrVmNe0); dsimp only [Arg.val] at hvmapOk
  fguard_ok herr0M => hswMinB
  have hscrGe : 8 * nVarsBv.toNat + 64 ≤ scrLen := by
    have hsh : ((nVarsBv <<< (3 : Nat)) + 64#64).toNat = 8 * nVarsBv.toNat + 64 := by
      have h0 := bv64_addk_shl3_add hnvMax (k := 0) (c := 64) (by decide) (by decide)
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] using h0
    change ((nVarsBv <<< (3 : Nat)) + 64#64).toNat ≤ _ at hswMinB
    rw [hsh] at hswMinB; exact Nat.le_trans hswMinB hswLeScr
  fsteps_straight; rw [← hkRun]; (try dsimp only)
  fsplit_wp lfkFlag0RunSlice_eq
  refine wp_let_tail1 fun kHyps hkHyps => ?_
  unfold lfkFlag0RunSlice
  have hmInitCarve : (bytes pC cert ⋆ region scrBase scrLen ⋆
      (bytes p0 in0 ⋆ bytes pW ws.state.toBytes ⋆
        array (t := i32) (pW + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (pW + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (pW + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ F)) m := by
    unfold SubWorkMem at hm; rw [cpcWork_at_eq] at hm; fperm hm
  refine wp_lfk_fast_init hAux32 (pW := pW) (workLen := lW) (pC := pC)
    (vmapBase := auxOff + vmapOffBv.toNat) (scrLen := scrLen)
    hcertFit hvmapPtrEq hvmapEnd hnvPos (Nat.le_trans hnvMax (by decide)) hswLeScr
    (by rw [hscrBaseNat]; exact Nat.le_add_right _ _)
    (by rw [hscrBaseNat, Nat.add_assoc, Nat.add_sub_of_le hscrOffLe])
    hworkFit hmInitCarve fun fmBv ScrPred mInit hfm01 hfm0 hfm1 hUncarve hmInit => ?_
  fsteps_straight; rw [← hkHyps]; (try dsimp only)
  exact wp_sub_lfk_hyps (fmBv := fmBv) (ScrPred := ScrPred)
    hAux64 hJust hLfk hstepPtr hact hcertFit hscrOffLe hscrBaseNat hscrFit
    hsArgs4 hflags0 harg0Eq harg1Eq hlpEnd (aux_span_le_cert hauxFit hlcOLe hlcLLe) hvmapEnd
    hdisj hlpGe16
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hlpSumLe)
      (Nat.lt_trans haux32 (by decide)))
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hlcSumLe)
      (Nat.lt_trans haux32 (by decide)))
    hnvPos hnvMax hnhPos hnh32 hasLe1 hasRealOk
    (congrArg BitVec.toNat (by rw [hh0Def, hnvDef])) (by rw [hh1Def, hnhDef])
    hvmapOk hscrGe hswLeScr hswCap hfm01 hfm0 hfm1 hUncarve
    (by fperm [SubWorkMemScr] hmInit) hQ

private theorem wp_sub_lfk_flag1 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hVmap : Γ.Has "cpc_validate_vmap" cpcValidateVmapSpec)
    (hOrdE : Γ.Has "cpc_check_ord_edges" cpcCheckOrdEdgesSpec)
    (hOrdB : Γ.Has "order_check_unsat_bytes" orderCheckBytesSpec)
    {wfMode : WfMode} {p0 l0 pC lC lW pW stepPtr modeFlags : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array ValidNodeInfo}
    {stepIdx pos : Nat} {ws : CpcWork} {s : StepRec} {premTerms : List TermId}
    {F : Mem 64 → Prop} {auxBytesBv lpOffBv lpLenBv lcLenBv swBv : BitVec 64}
    (hstepPtr : stepPtr = pC + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hact : RawStepRuleActiveCtx wfMode p0 l0 pC lC pW lW in0 cert p rom c aSr aSy aNd
      stepIdx pos ws s premTerms)
    (hcertFit : pC.toNat + cert.length < 2 ^ 64)
    (hscrFit : (pW + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff).toNat +
      (lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) < 2 ^ 64)
    (hauxFit : c.header.layout.auxOff + c.header.auxBytes.toNat ≤ cert.length)
    (hauxBytesBvN : auxBytesBv.toNat = c.header.auxBytes.toNat)
    (hsArgs4 : s.args.size = 4) (hflags1 : s.header.flags = 1)
    (hSubExt : modeAllowSubExt modeFlags = true)
    (harg3Eq : lcLenBv.toNat = (s.args[3]'(hsArgs4 ▸ by decide)).toNat)
    (hlpOLe : lpOffBv.toNat ≤ c.header.auxBytes.toNat)
    (hlpLLe : lpLenBv.toNat ≤ c.header.auxBytes.toNat - lpOffBv.toNat)
    (hlpGe16 : 16 ≤ lpLenBv.toNat)
    (hswLeScr : swBv.toNat ≤
      lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (hswCap : swBv.toNat ≤ 0x40000000)
    (hm : SubWorkMem p0 pC pW in0 cert
      (computeWorkLayout p.header.nNodes.toNat c.header)
      (lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws F m)
    (hQ : ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
      SubWorkMem p0 pC pW in0 cert
        (computeWorkLayout p.header.nNodes.toNat c.header)
        (lW.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws F m' →
      (r = 1#64 → RawSubLfkStepOk modeFlags p c s premTerms) → Q (r, ()) m') :
    let auxBase := pC + BitVec.ofNat 64 c.header.layout.auxOff
    let lpPtr := auxBase + lpOffBv
    let scrBase := pW + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff
    wp Γ Q X (lfkFlag1Raw pW stepPtr modeFlags auxBase auxBytesBv lpOffBv lpLenBv lcLenBv
      lpPtr scrBase swBv) m := by
  dsimp only
  let d : DagView := ⟨p, c⟩; let auxOff := c.header.layout.auxOff
  let auxBytes := c.header.auxBytes.toNat
  let wl := computeWorkLayout p.header.nNodes.toNat c.header; let scrLen := lW.toNat - wl.scratchOff
  have haux32 : auxBytes < 2 ^ 32 := c.header.auxBytes.toBitVec.isLt
  have herr0M : Q (0#64, ()) m := hQ 0#64 m (Or.inl rfl) hm (fun hc => absurd hc (by decide))
  have hmCert0 : (bytes pC cert ⋆ (bytes p0 in0 ⋆ CpcWork.At pW wl scrLen ws ⋆ F)) m := by
    unfold SubWorkMem at hm; fperm hm
  have hlpPtrEq : pC + BitVec.ofNat 64 auxOff + lpOffBv =
      pC + BitVec.ofNat 64 (auxOff + lpOffBv.toNat) := by
    conv => lhs; rw [cpc_bv64_eq_ofNat_toNat lpOffBv]
    exact ptr_add_ofNat_assoc pC auxOff lpOffBv.toNat
  have hlpEnd : auxOff + lpOffBv.toNat + lpLenBv.toNat ≤ cert.length :=
    aux_span_le_cert hauxFit hlpOLe hlpLLe
  have hlpSumLe : lpOffBv.toNat + lpLenBv.toNat ≤ auxBytes := by
    dsimp only [auxBytes]; rw [← Nat.add_sub_of_le hlpOLe]; exact Nat.add_le_add_left hlpLLe _
  fsplit_wp lfkFlag1Slice_eq
  refine wp_let_tail1 fun kOrdTail hkOrdTail => ?_
  unfold lfkFlag1Slice
  fsteps_straight; refine cpc_wp_jnz_err herr0M fun hlc0B => ?_
  have hlc0 : (s.args[3]'(hsArgs4 ▸ by decide)) = 0 := by
    have h1 : lcLenBv.toNat = 0 := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hlc0B)
    exact UInt32.toNat_inj.mp (harg3Eq.symm.trans h1)
  fsteps_straight
  refine wp_call_aux_rd64_off hAux64 hlpPtrEq (offN := 0) rfl hcertFit
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (by decide) hlpGe16) _) hlpEnd) hmCert0 ?_
  fsteps_straight
  refine wp_call_aux_rd64_off hAux64 hlpPtrEq (offN := 8) rfl hcertFit
    (Nat.add_assoc _ 8 8 ▸ Nat.le_trans (Nat.add_le_add_left hlpGe16 _) hlpEnd) hmCert0 ?_
  rw [Nat.add_zero]
  generalize hoh0Def : auxRd64 cert (auxOff + lpOffBv.toNat) = oh0Bv
  generalize hneDef : auxRd64 cert (auxOff + lpOffBv.toNat + 8) = nEdgesBv
  fsteps_straight; refine cpc_wp_jnz_err herr0M fun _ => ?_
  fguard_ok herr0M => hnvNzB; fguard_ok herr0M => hnvMaxB
  fguard_ok herr0M => hneMax; fguard_ok herr0M => hlpLenEqB
  generalize hnvDef : oh0Bv >>> (32 : Nat) = nVarsBv at hnvNzB hnvMaxB ⊢
  have hnvMax : nVarsBv.toNat ≤ 0x04000000 := hnvMaxB
  have hnvPos : 1 ≤ nVarsBv.toNat := Nat.pos_of_ne_zero fun hz => hnvNzB (BitVec.eq_of_toNat_eq hz)
  have hlpLenEq : lpLenBv.toNat = 8 * (2 + 2 * nEdgesBv.toNat) := by
    have h1 := congrArg BitVec.toNat hlpLenEqB
    change lpLenBv.toNat = ((2#64 + (nEdgesBv <<< (1 : Nat))) <<< (3 : Nat)).toNat at h1
    have hne2 : nEdgesBv.toNat * 2 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 2 hneMax) (by decide)
    have h2ne : 2 + nEdgesBv.toNat * 2 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right 2 hneMax) 2) (by decide)
    have h8ne : (2 + nEdgesBv.toNat * 2) * 8 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8
        (Nat.add_le_add_left (Nat.mul_le_mul_right 2 hneMax) 2)) (by decide)
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt hne2, Nat.mod_eq_of_lt h2ne, Nat.mod_eq_of_lt h8ne,
      Nat.mul_comm _ 8, Nat.mul_comm _ 2] at h1
    exact h1
  fsteps_straight
  have hlpAddN : (lpOffBv + lpLenBv).toNat = lpOffBv.toNat + lpLenBv.toNat :=
    bv64_add_of_lt (Nat.lt_of_le_of_lt hlpSumLe (Nat.lt_trans haux32 (by decide)))
  have hlpAdd7 : (lpOffBv + lpLenBv).toNat + 7 < 2 ^ 64 := by
    rw [hlpAddN]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hlpSumLe 7)
      (Nat.lt_trans (Nat.add_lt_add_right haux32 7) (by decide))
  have hvmapAlign : (((lpOffBv + lpLenBv) + (7 : BitVec 64)) &&& ~~~(7 : BitVec 64)) =
      BitVec.ofNat 64 (Wire.align8 (lpOffBv + lpLenBv).toNat) := by
    have hnot7 : (~~~(7 : BitVec 64)) = 0xFFFFFFFFFFFFFFF8#64 := by decide
    change ((lpOffBv + lpLenBv) + 7#64) &&& ~~~(7 : BitVec 64) = _
    rw [hnot7, bv64_align8_eq hlpAdd7]
  generalize (((lpOffBv + lpLenBv) + (7 : BitVec 64)) &&& ~~~(7 : BitVec 64)) = vmapOffBv
    at hvmapAlign ⊢
  fsteps_straight; refine cpc_wp_jnz_err herr0M fun hvmapOLeB => ?_
  fsteps_straight; refine cpc_wp_jnz_err herr0M fun hvmapLLeB => ?_
  have hvmapOLe : vmapOffBv.toNat ≤ auxBytes := by
    have h1 := cpc_bv_ult_false hvmapOLeB; rwa [hauxBytesBvN] at h1
  have hvmapLLe : 4 * (nVarsBv.toNat + 2) ≤ auxBytes - vmapOffBv.toNat := by
    have h1 := cpc_bv64_sub_le_of_ult_false (by rw [hauxBytesBvN]; exact hvmapOLe) hvmapLLeB
    have hsh := bv64_addk_shl2 hnvMax (k := 2) (by decide)
    change ((nVarsBv + 2#64) <<< (2 : Nat)).toNat ≤ _ at h1
    rw [hsh, hauxBytesBvN] at h1; exact h1
  have hvmapEnd : auxOff + vmapOffBv.toNat + 4 * (nVarsBv.toNat + 2) ≤ cert.length :=
    aux_span_le_cert hauxFit hvmapOLe hvmapLLe
  have hvmapPtrEq : pC + BitVec.ofNat 64 auxOff + vmapOffBv =
      pC + BitVec.ofNat 64 (auxOff + vmapOffBv.toNat) := by
    conv => lhs; rw [cpc_bv64_eq_ofNat_toNat vmapOffBv]
    exact ptr_add_ofNat_assoc pC auxOff vmapOffBv.toNat
  fsteps_straight
  refine wp_call_aux_rd32_off hAux32 hvmapPtrEq (offN := 0) rfl hcertFit
    (Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 4 * 2) _)
      (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.le_add_left 2 _)) _)
        hvmapEnd)) hmCert0 ?_
  generalize auxRd32 cert (auxOff + vmapOffBv.toNat + 0) = asBv
  fsteps_straight; refine cpc_wp_jnz_err herr0M fun hasLe1B => ?_
  have hasLe1 : asBv.toNat ≤ 1 := cpc_bv_ult_false hasLe1B
  refine wp_join_grp_mem
    (fun _ => asBv.toNat = 1 → modeAllowReal modeFlags = true)
    (fun _ hasRealOk => ?_)
    (fun _ hJreal => by
      fsteps_straight; refine wp_jnz_split' (fun _ => ?_) (fun hasNe1 => ?_)
      · fguard_ok herr0M => hmodeReal; fsteps_straight
        exact hJreal () fun _ => bne_iff_ne.mpr hmodeReal
      · fsteps_straight
        exact hJreal () fun h1 => absurd (BitVec.eq_of_toNat_eq h1) (of_decide_eq_false hasNe1))
  have hnv1N : (nVarsBv + (1 : Val i64)).toNat = nVarsBv.toNat + 1 :=
    bv64_add_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right hnvMax 1) (by decide))
  fsteps_straight
  refine wp_sub_vmap_call hVmap hact.1 hact.2.2.2.1 rfl rfl hvmapPtrEq
    (by dsimp only [Arg.val]; rw [hnv1N]; exact Nat.le_add_left 1 _)
    (by dsimp only [Arg.val]; rw [hnv1N]; exact Nat.add_le_add_right hnvMax 1)
    hasLe1 (by dsimp only [Arg.val]; rw [hnv1N, Nat.add_comm 1]; exact hvmapEnd)
    hm fun rVm hrVm01 hrVmOk => ?_
  fsteps_straight; refine cpc_wp_jnz_err herr0M fun hrVmNe0 => ?_
  have hvmapOk : ∀ vt ∈ auxVmapTids (cert.drop (auxOff + vmapOffBv.toNat)) 1 nVarsBv.toNat,
      vt.toNat < d.nNodes ∧
      (if asBv.toNat = 0 then d.nodeSortExt vt.toNat = .int
       else d.nodeSortExt vt.toNat = .int ∨ d.nodeSortExt vt.toNat = .real) := by
    have h1 := hrVmOk (hrVm01.resolve_left (of_decide_eq_false hrVmNe0))
    dsimp only [Arg.val] at h1; rw [hnv1N, Nat.add_sub_cancel] at h1; exact h1
  fsteps_straight; refine cpc_wp_jnz_err herr0M fun hswMinB => ?_
  have hscrGeOrd : 8 * (nVarsBv.toNat + 1) + 128 ≤ scrLen := by
    have h1 := cpc_bv_ult_false hswMinB
    have hsh := bv64_addk_shl3_add hnvMax (k := 1) (c := 128) (by decide) (by decide)
    change (((nVarsBv + 1#64) <<< (3 : Nat)) + 128#64).toNat ≤ _ at h1
    rw [hsh] at h1; exact Nat.le_trans h1 hswLeScr
  rcases bv64_pack32_lo_hi (a := nVarsBv) (b := asBv)
    (Nat.lt_of_le_of_lt hnvMax (by decide)) hasLe1 with ⟨hnvsLo, hnvsHi⟩
  fsteps_straight; rw [← hkOrdTail]; (try dsimp only)
  let pb := (cert.drop (auxOff + lpOffBv.toNat)).take lpLenBv.toNat
  have hpbLen : pb.length = 8 * (2 + 2 * nEdgesBv.toNat) := by
    dsimp only [pb]
    rw [List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hlpEnd),
      hlpLenEq]
  obtain ⟨ordWs, hordLen, hordBo⟩ := Common.exists_words (2 + 2 * nEdgesBv.toNat) pb hpbLen
  have hordGe2 : 2 ≤ ordWs.length := hordLen.symm ▸ Nat.le_add_right 2 _
  have hordGet0 : ordWs.getD 0 0#64 = oh0Bv := by
    rw [← bytes64_getD_auxRd64 ordWs 0 (Nat.lt_of_lt_of_le (by decide) hordGe2), hordBo]
    dsimp only [pb]
    rw [Nat.mul_zero, auxRd64_take (Nat.le_trans (by decide) hlpGe16), auxRd64_drop, Nat.add_zero,
      hoh0Def]
  have hordGet1 : ordWs.getD 1 0#64 = nEdgesBv := by
    rw [← bytes64_getD_auxRd64 ordWs 1 (Nat.lt_of_lt_of_le (by decide) hordGe2), hordBo]
    dsimp only [pb]
    rw [show 8 * 1 = 8 from rfl, auxRd64_take hlpGe16, auxRd64_drop, hneDef]
  fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine hOrdE _ m _ X ⟨wfMode, p0, l0, pC, lC, lW, in0, cert, p, rom, c,
    aSr, aSy, aNd, stepIdx, pos, ws, s, premTerms, lpOffBv.toNat, vmapOffBv.toNat, ordWs, scrLen, F,
    hstepPtr, hact,
    by rw [hnvsLo]; exact hnvPos, by rw [hnvsLo]; exact hnvMax, by rw [hnvsHi]; exact hasLe1,
    by rw [hordGet1]; exact hneMax, hlpPtrEq,
    by rw [hordGet1]; exact hordLen,
    by rw [hordLen, ← hlpLenEq]; exact hlpEnd,
    by rw [hordLen, ← hlpLenEq]; exact hordBo,
    hvmapPtrEq, by rw [hnvsLo]; exact hvmapEnd, rfl, rfl,
    by rw [hnvsLo]; exact hscrGeOrd, hm, fun rOE mOE hrOE01 hmOE hrOEOk => ?_⟩
  fguard_ok (hQ 0#64 mOE (Or.inl rfl) hmOE (fun hc => absurd hc (by decide))) => hrOENe0
  have hEdgesJust := hrOEOk (hrOE01.resolve_left hrOENe0)
  dsimp only [Arg.val] at hEdgesJust; rw [hnvsLo, hnvsHi, hordGet1] at hEdgesJust
  rcases sub_ord_mem_pack hlpEnd hcertFit hscrFit hswLeScr hmOE
    with ⟨wb, Ford, hpbL, hwbL, hmOrd, hUnfOrd⟩
  fsteps_straight; apply wp_call_of_spec; dsimp only [vals]; rw [hlpPtrEq]
  refine hOrdB _ mOE _ X ⟨_, [], wb, Ford, hmOrd, hpbL.symm, rfl, hwbL.symm,
    by rw [hpbL, hlpLenEq]
       exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8
         (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hneMax) 2)) (by decide),
    by decide, by rw [hwbL]; exact Nat.lt_of_le_of_lt hswCap (by decide),
    fun orR wb' mlO hwb'L hmO horOk => ?_⟩
  have hmO' := hUnfOrd wb' mlO hwb'L hmO
  refine wp_join_grp_mem (ts := [i64])
    (fun q => (q.1 = 0#64 ∨ q.1 = 1#64) ∧ (q.1 = 1#64 → orR = 1#64))
    (fun ⟨retV, ⟨⟩⟩ ⟨hr01, hrImp⟩ => by
      fsteps_straight; refine hQ retV mlO hr01 hmO' fun hr1 => ?_
      rcases horOk (hrImp hr1) with ⟨pws, hboPws, hwitOrd⟩
      have hpwsEq : pws = ordWs := bytes64_inj_eq (hboPws.trans hordBo.symm)
      subst hpwsEq
      let vmapTids := auxVmapTids (cert.drop (auxOff + vmapOffBv.toNat)) 1 nVarsBv.toNat
      have hvmapL : vmapTids.length = nVarsBv.toNat := by simp [vmapTids, auxVmapTids]
      have hsLfk1 : s.subLfkArgs? = some ⟨(s.args[0]'(hsArgs4 ▸ by decide)).toNat,
          (s.args[1]'(hsArgs4 ▸ by decide)).toNat, (s.args[2]'(hsArgs4 ▸ by decide)).toNat,
          0, true⟩ := by unfold StepRec.subLfkArgs?; simp [hsArgs4, hflags1, hlc0]
      refine ⟨_, asBv.toNat, vmapTids, hsLfk1, hasLe1, hasRealOk, hvmapOk,
        Or.inr ⟨rfl, hSubExt, pws, nEdgesBv.toNat, hwitOrd,
          by rw [hordGet0, congrArg BitVec.toNat hnvDef, hvmapL], by rw [hordGet1],
          by rw [hvmapL]; exact hEdgesJust⟩⟩)
    (fun _ hJRet => by
      fguard_split hor1 => exact hJRet (1#64, ()) ⟨Or.inr rfl, fun _ => hor1⟩
      fsteps_straight; exact hJRet (0#64, ()) ⟨Or.inl rfl, fun h => absurd h (by decide)⟩)

public theorem cpc_check_sub_lfk_wp (Γ : Env)
    (hAgree : AgreesSharedSubs Γ)
    (hCertAuxOff : Γ.Has "cpc_cert_aux_off" cpcCertAuxOffSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hVmap : Γ.Has "cpc_validate_vmap" cpcValidateVmapSpec)
    (hJust : Γ.Has "cpc_justify_lfk_hyp" cpcJustifyLfkHypSpec)
    (hOrdE : Γ.Has "cpc_check_ord_edges" cpcCheckOrdEdgesSpec) :
    ∀ xs m Q X, cpcCheckSubLfkSpec xs m Q X →
      Func.wp Γ cpc_check_sub_lfk_body xs m Q X := by
  have hLfk := has_lfk_check_bytes hAgree
  have hOrdB := has_order_check_unsat_bytes hAgree
  rintro ⟨workPtr, stepPtr, modeFlags, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
     in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos,
     ws, s, premTerms, F, hstepPtr, hact, hm, hQ⟩
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let auxOff := c.header.layout.auxOff; let auxBytes := c.header.auxBytes.toNat
  let scrLen := workLen.toNat - wl.scratchOff
  let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
  let MemInv : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl scrLen ws ⋆ F
  have herr0 : ∀ m', MemInv m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun hc => absurd hc (by decide))
  have herr0M : Q (0#64, ()) m := herr0 m hm
  have hactCopy := hact
  rcases hact with ⟨hctx, hworkFit, hwlLe, hstEq, _, _, _, _, hstepLt, hsAt,
    hposEnc, _, _, _⟩
  have hinv := rawDagCtx_inv hctx; have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
  rcases hdagC with ⟨hcf, hcertFit, _, _, htotNLt⟩
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    rw [← hinv.2.2.1, ← hinv.2.2.2.1] at htotNLt; exact Nat.lt_trans htotNLt (by decide)
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  have hscrOffLe : wl.scratchOff ≤ workLen.toNat :=
    Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwlLe
  have hscrOffLt64 : wl.scratchOff < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hscrOffLe (Nat.le_add_left _ workPtr.toNat)) hworkFit
  have hscrBaseNat : scrBase.toNat = workPtr.toNat + wl.scratchOff := by
    dsimp only [scrBase]; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hscrOffLt64,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left hscrOffLe _) hworkFit)]
  have hscrFit : scrBase.toNat + scrLen < 2 ^ 64 := by
    dsimp only [scrLen]; rw [hscrBaseNat, Nat.add_assoc, Nat.add_sub_of_le hscrOffLe]
    exact hworkFit
  have hcb := certLayout_bounds hcf; dsimp only at hcb; rw [← hinv.2.2.2.1] at hcb
  have hauxFit : auxOff + auxBytes ≤ cert.length :=
    hcb.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ hcb.2.2.2.2.2.2.2.2.2.2.2.1
  have haux32 : auxBytes < 2 ^ 32 := c.header.auxBytes.toBitVec.isLt
  have hstepLtA : stepIdx < c.steps.size := by
    rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hstepLt
  have hsEq : c.steps[stepIdx]'hstepLtA = s :=
    Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
  have hdrop : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := by simpa using hstepLtA
    simpa [hsEq, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  have hposEncCons := hposEnc; rw [hdrop] at hposEncCons
  rcases cert_step_at_pos_of_decodeCert hctx.2.2.1 hdrop hposEncCons with
    ⟨_, _, hsPremSz, hsArgSz, hstep4, hstepBnd, hnextLe, hhdrMatch, _, hargAt, _⟩
  let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos)
  rcases stepHdr_fields_of_toWire (sh := sh) hhdrMatch with ⟨_, _, _, _, hnPremW, hnArgW⟩
  have hflagsNat : s.header.flags.toNat = (sh.opc_flags >>> 16).toNat := by
    rw [← hhdrMatch]; dsimp only [CpcStepHdr.toWire, StepHeader.ofRaw]
    change (sh.opc_flags >>> 16).toNat % 2 ^ 16 = (sh.opc_flags >>> 16).toNat
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 16)).mpr sh.opc_flags.isLt)
  let ch := certHdrAt cert
  have hmCert0 : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl scrLen ws ⋆ F)) m := by fperm hm
  have hmSt0 := sub_work_st_mem hm
  have hcert64 := len_le_2_64 hcertFit
  have hmCh := bytes_focus_certHdr hcf.1 hcert64 hmCert0
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos) (by
    have h1 : pos + 4 ≤ c.header.stepWords.toNat :=
      Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hnextLe
    rw [Nat.add_assoc, show 16 = 4 * 4 from rfl, ← Nat.mul_add]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h1) stepOff) hstepBnd)
    hcert64 hmCert0
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstWorkLen : ws.state.work_len = workLen := by rw [hstEq]; rfl
  have hstScrOff : ws.state.scratch_off = BitVec.ofNat 64 wl.scratchOff := by rw [hstEq]; rfl
  have hauxBytesBvN : (BitVec.setWidth 64 ch.aux_bytes).toNat = auxBytes := by
    have : ch.toWire.auxBytes.toNat = ch.aux_bytes.toNat := rfl
    rw [bv32_setWidth64_toNat, ← this, ← hinv.2.2.2.1]
  fsplit_wp lfkTopSlice_eq
  refine wp_let_tail2 fun kFlag0 kFlag1 hkFlag0 hkFlag1 => ?_
  unfold lfkTopSlice
  fsteps_straight
  refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  rw [hstCert]; fsteps_straight; c0_hcall hCertAuxOff
  refine ⟨cert, _, hcf, hcertFit, hmCert0, ?_⟩; rw [← hinv.2.2.2.1]; fsteps_straight
  refine wp_load_hdr64_u32 44 hmCh (congrArg (_ + ·) rfl) ch.toBytes_length (by decide)
    ch.slice_aux_bytes ?_
  fsteps_straight
  refine wp_load_bytes_zero rfl (by decide) hmSh hstepPtr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  fsteps_straight
  refine wp_load_bytes_zero rfl (by decide) hmSh hstepPtr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  fsteps_straight
  refine wp_load_bytes_off 8 rfl (by decide) hmSh (congrArg (· + 8#64) hstepPtr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
  fsteps_straight
  refine wp_load_bytes_off 12 rfl (by decide) hmSh (congrArg (· + 12#64) hstepPtr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_arg ?_
  fsteps_straight; refine cpc_wp_jnz_err herr0M fun _ => ?_
  fguard_ok herr0M => hflLe1B; fguard_ok herr0M => hna4B
  have hflagsLe1 : s.header.flags.toNat ≤ 1 := by rwa [hflagsNat]
  have hsArgs4 : s.args.size = 4 := by
    rw [hsArgSz, hnArgW, UInt32.toNat_ofBitVec, hna4B]; rfl
  have hnPremEq : sh.n_prem.toNat = s.header.nPrem.toNat := by rw [hnPremW]; rfl
  refine wp_join_grp_mem
    (fun _ => s.header.flags = 1 → modeAllowSubExt modeFlags = true)
    (fun _ hSubExtOk => ?_)
    (fun _ hJext => by
      fsteps_straight; refine wp_jnz_split' (fun _ => ?_) (fun hflNe1 => ?_)
      · fguard_ok herr0M => hmodeExt; fsteps_straight
        exact hJext () fun _ => bne_iff_ne.mpr hmodeExt
      · fsteps_straight; refine hJext () fun hf1 => absurd ?_ (of_decide_eq_false hflNe1)
        exact BitVec.eq_of_toNat_eq (by rw [← hflagsNat, hf1]; rfl))
  fsteps_straight
  have haidxN : ((4 : Val i64) + BitVec.setWidth 64 sh.n_prem).toNat =
      4 + s.header.nPrem.toNat := by
    change (4#64 + BitVec.setWidth 64 sh.n_prem).toNat = _
    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, bv32_setWidth64_toNat,
      hnPremEq, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left s.header.nPrem.toNat_lt 4)
        (by decide))]
  have haidxK : ∀ (k : Nat) (hk : k < 4),
      (((4 : Val i64) + BitVec.setWidth 64 sh.n_prem) + BitVec.ofNat 64 k).toNat =
        4 + s.header.nPrem.toNat + k := by
    intro k hk; have hk64 : k < 2 ^ 64 := Nat.lt_trans hk (by decide)
    rw [BitVec.toNat_add, haidxN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add
        (Nat.add_lt_add_left s.header.nPrem.toNat_lt 4) hk) (by decide))]
  have hstepSub : stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)) := by
    rw [hstepPtr, Nat.mul_add, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hstep4)]
  have hnext4 : pos + 4 + s.header.nPrem.toNat + 4 ≤ c.header.stepWords.toNat := by
    rw [← hsArgSz] at hnextLe; rwa [hsArgs4] at hnextLe
  fsteps_straight
  refine wp_call_rd_u32_off hRd32 hstepSub haidxN hcertFit
    (step_arg_rd_bnd hstep4 hstepBnd hnext4 (k := 0) (by decide)) hmCert0 ?_
  fsteps_straight
  refine wp_call_rd_u32_off hRd32 hstepSub (haidxK 1 (by decide)) hcertFit
    (step_arg_rd_bnd hstep4 hstepBnd hnext4 (k := 1) (by decide)) hmCert0 ?_
  fsteps_straight
  refine wp_call_rd_u32_off hRd32 hstepSub (haidxK 2 (by decide)) hcertFit
    (step_arg_rd_bnd hstep4 hstepBnd hnext4 (k := 2) (by decide)) hmCert0 ?_
  fsteps_straight
  refine wp_call_rd_u32_off hRd32 hstepSub (haidxK 3 (by decide)) hcertFit
    (step_arg_rd_bnd hstep4 hstepBnd hnext4 (k := 3) (by decide)) hmCert0 ?_
  fsteps_straight
  generalize hlpODef :
    BitVec.setWidth 64 (BitVec.ofNat 32
      (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat)))) = lpOffBv
  generalize hlpLDef :
    BitVec.setWidth 64 (BitVec.ofNat 32
      (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 1)))) = lpLenBv
  generalize hlcODef :
    BitVec.setWidth 64 (BitVec.ofNat 32
      (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 2)))) = lcOffBv
  generalize hlcLDef :
    BitVec.setWidth 64 (BitVec.ofNat 32
      (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 3)))) = lcLenBv
  have hargAt' : ∀ (k : Nat) (hk : k < 4),
      (BitVec.setWidth 64 (BitVec.ofNat 32
        (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + k))))).toNat =
        (s.args[k]'(hsArgs4 ▸ hk)).toNat := fun k hk => by
    rw [← Nat.add_assoc (stepOff / 4 + pos) (4 + s.header.nPrem.toNat) k,
      ← Nat.add_assoc (stepOff / 4 + pos) 4, hargAt k (hsArgs4 ▸ hk), bv32_setWidth64_toNat,
      BitVec.toNat_ofNat, UInt32.toNat_ofNat']
  have harg0Eq : lpOffBv.toNat = (s.args[0]'(hsArgs4 ▸ by decide)).toNat :=
    hlpODef ▸ hargAt' 0 (by decide)
  have harg1Eq : lpLenBv.toNat = (s.args[1]'(hsArgs4 ▸ by decide)).toNat :=
    hlpLDef ▸ hargAt' 1 (by decide)
  have harg2Eq : lcOffBv.toNat = (s.args[2]'(hsArgs4 ▸ by decide)).toNat :=
    hlcODef ▸ hargAt' 2 (by decide)
  have harg3Eq : lcLenBv.toNat = (s.args[3]'(hsArgs4 ▸ by decide)).toNat :=
    hlcLDef ▸ hargAt' 3 (by decide)
  clear hlpODef hlpLDef hlcODef hlcLDef
  fsteps_straight; refine cpc_wp_jnz_err herr0M fun _ => ?_
  fguard_ok herr0M => hlpOLeB; fguard_ok herr0M => hlpLLeB
  fguard_ok herr0M => hlpL8B; fguard_ok herr0M => hlpGe16
  have hlpOLe : lpOffBv.toNat ≤ auxBytes := by rwa [hauxBytesBvN] at hlpOLeB
  have hlpLLe : lpLenBv.toNat ≤ auxBytes - lpOffBv.toNat := by
    rw [bv64_sub_toNat hlpOLeB, hauxBytesBvN] at hlpLLeB; exact hlpLLeB
  have hlpPtrEq : certPtr + BitVec.ofNat 64 c.header.layout.auxOff + lpOffBv =
      certPtr + BitVec.ofNat 64 (auxOff + lpOffBv.toNat) := by
    conv => lhs; rw [cpc_bv64_eq_ofNat_toNat lpOffBv]
    exact ptr_add_ofNat_assoc certPtr auxOff lpOffBv.toNat
  fsteps_straight
  refine wp_load_state_u64 72 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  fsteps_straight
  refine wp_load_state_u64 40 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_work_len ?_
  fsteps_straight
  refine wp_load_state_u64 72 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  fsteps_straight; rw [hstScrOff, hstWorkLen]
  have hrawSubWlenLe :
      (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (3 : Nat)) <<< (3 : Nat)).toNat ≤ scrLen := by
    have hsubN : (workLen - BitVec.ofNat 64 wl.scratchOff).toNat = scrLen := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hscrOffLt64]; exact hscrOffLe)),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hscrOffLt64]
    have hdivLe : (scrLen / 8) * 8 ≤ scrLen := Nat.div_mul_le_self scrLen 8
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hsubN,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hdivLe (Nat.sub_le _ _)) workLen.isLt)]
    exact hdivLe
  refine wp_join_grp_mem (ts := [i64])
    (fun q => q.1.toNat ≤ scrLen ∧ q.1.toNat ≤ 0x40000000)
    (fun ⟨swBv, ⟨⟩⟩ ⟨hswLeScr, hswCap⟩ => ?_)
    (fun _ hJsw => by
      fsteps_straight; refine wp_jnz_split' (fun hgtB => ?_) (fun hleB => ?_)
      · fsteps_straight
        have hgt := cpc_bv_ult_true hgtB
        change 0x40000000 <
          (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (3 : Nat)) <<< (3 : Nat)).toNat at hgt
        exact hJsw _ ⟨Nat.le_trans (Nat.le_of_lt hgt) hrawSubWlenLe, Nat.le_refl _⟩
      · fsteps_straight; exact hJsw _ ⟨hrawSubWlenLe, cpc_bv_ult_false hleB⟩)
  fsteps_straight; refine wp_jnz_split' (fun hfl0B => ?_) (fun hflNe0B => ?_)
  · have hflags0 : s.header.flags = 0 := by
      have h1 : (sh.opc_flags >>> 16).toNat = 0 := congrArg BitVec.toNat (of_decide_eq_true hfl0B)
      apply UInt16.toNat_inj.mp; rw [hflagsNat]; exact h1
    rw [← hkFlag0]; (try dsimp only)
    exact wp_sub_lfk_flag0 hAux32 hAux64 hVmap hJust hLfk hstepPtr hactCopy hcertFit hworkFit
      hscrOffLe hscrBaseNat hscrFit hauxFit hauxBytesBvN hsArgs4 hflags0 harg0Eq harg1Eq
      hlpOLe hlpLLe hlpGe16 hswLeScr hswCap hm hQ
  · have hflags1 : s.header.flags = 1 := by
      have hne0 : s.header.flags.toNat ≠ 0 := fun hz =>
        (of_decide_eq_false hflNe0B) (BitVec.eq_of_toNat_eq (by rw [hflagsNat] at hz; exact hz))
      exact UInt16.toNat_inj.mp (Nat.le_antisymm hflagsLe1 (Nat.pos_of_ne_zero hne0))
    rw [← hkFlag1]; (try dsimp only)
    exact wp_sub_lfk_flag1 hAux32 hAux64 hVmap hOrdE hOrdB hstepPtr hactCopy hcertFit hscrFit
      hauxFit hauxBytesBvN hsArgs4 hflags1 (hSubExtOk hflags1) harg3Eq
      hlpOLe hlpLLe hlpGe16 hswLeScr hswCap hm hQ

#assert_std3 cpc_check_sub_lfk_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
