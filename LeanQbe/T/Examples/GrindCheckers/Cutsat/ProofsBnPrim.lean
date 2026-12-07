/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsCommon
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2cHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step

/-!
# Mode 1 Signed-BigNum Primitive WP Proofs (`GrindCheckers.Cutsat.ProofsBnPrim`)

Complete FrameCalc WP soundness proofs (`<= std3`, zero `sorry`, `set_option framecalc.check true`)
for all `6` signed-magnitude BigNum helper functions in `ProgramBn`:
- `sbn_read_wp`
- `sbn_from_i64_wp`
- `sbn_add_signed_wp`
- `sbn_mul_acc_wp`
- `sbn_finish_wp`
- `sbn_finish_mod_wp`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

/-! ## 1. Shared Signed-BigNum Slot & Accumulator Lemmas -/

public theorem sbnSlot_split2 (p : BitVec 64) (xs : List (BitVec 64)) (h2 : 2 ≤ xs.length) :
    array64 p xs = (array64 p (xs.take 2) ⋆ array64 (p + 16#64) (xs.drop 2)) := by
  simpa only [show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl] using array64_split_at p xs 2 h2

public theorem sbnSlot_join2 (p : BitVec 64) (h0 h1 : BitVec 64) (body : List (BitVec 64)) :
    (array64 p [h0, h1] ⋆ array64 (p + 16#64) body) = array64 p (h0 :: h1 :: body) := by
  have h := array64_append p [h0, h1] body
  simpa only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl] using h.symm

public theorem decodeSbnAt_cons2 (h0 h1 : BitVec 64) (body : List (BitVec 64)) :
    decodeSbnAt (h0 :: h1 :: body) 0 =
      if h0.toNat = 0 then Int.ofNat (limbsVal (body.take h1.toNat))
      else -Int.ofNat (limbsVal (body.take h1.toNat)) := by
  unfold decodeSbnAt; rfl

public theorem decodeSbnAt_eq_of_wf (xs : List (BitVec 64)) (maxLimbs : Nat)
    (hwf : sbnSlotWf xs 0 maxLimbs) :
    let neg := (xs.getD 0 0#64).toNat
    let len := (xs.getD 1 0#64).toNat
    (neg = 0 ∨ neg = 1) ∧ len ≤ maxLimbs ∧ 2 + maxLimbs ≤ xs.length ∧
    (len = 0 → neg = 0) ∧
    (0 < len → xs.getD (2 + len - 1) 0#64 ≠ 0#64) ∧
    decodeSbnAt xs 0 =
      if neg = 0 then Int.ofNat (limbsVal ((xs.drop 2).take len))
      else -Int.ofNat (limbsVal ((xs.drop 2).take len)) := by
  rcases hwf with ⟨hblen, hneg, hlen, hzero, hnz⟩
  exact ⟨hneg, hlen, hblen, hzero, hnz, rfl⟩

public theorem limbsVal_eq_zero_of_take_zero (xs : List (BitVec 64)) :
    limbsVal (xs.take 0) = 0 := rfl

private theorem list_set01_eq {α : Type _} (xs : List α) (a b : α) (h : 2 ≤ xs.length) :
    (xs.set 0 a).set 1 b = a :: b :: xs.drop 2 := by
  cases xs with
  | nil => simp at h
  | cons x r =>
    cases r with
    | nil => simp at h
    | cons y t => rfl

private theorem list_take1_drop2_set012 {α : Type _} (xs : List α) (a b c : α)
    (h : 3 ≤ xs.length) :
    ((((xs.set 0 a).set 1 b).set 2 c).drop 2).take 1 = [c] := by
  cases xs with
  | nil => simp at h
  | cons x r =>
    cases r with
    | nil => simp at h
    | cons y r2 =>
      cases r2 with
      | nil => simp at h
      | cons z t => rfl

private theorem limbLenNat_le_of_lt_pow_lia {n k : Nat} (h : n < 2 ^ (64 * k)) :
    limbLenNat n ≤ k := by
  by_cases h0 : n = 0
  · subst h0; simp [limbLenNat]
  · unfold limbLenNat; simp only [h0, ↓reduceIte]
    have hlog : n.log2 < 64 * k := (Nat.log2_lt h0).mpr h
    omega

public theorem sbnSlotWf_of_trimmed_copy (h0 : BitVec 64) (src dst : List (BitVec 64))
    (maxLimbs len : Nat)
    (hmax : maxLimbs ≤ 64) (hlen : len ≤ maxLimbs) (hsrc : len ≤ src.length)
    (hdst : maxLimbs ≤ dst.length)
    (h01 : h0 = 0#64 ∨ h0 = 1#64)
    (h0z : len = 0 → h0 = 0#64)
    (hval : limbLenNat (limbsVal (src.take len)) = len) :
    sbnSlotWf (h0 :: BitVec.ofNat 64 len :: (src.take len ++ dst.drop len)) 0 maxLimbs ∧
    decodeSbnAt (h0 :: BitVec.ofNat 64 len :: (src.take len ++ dst.drop len)) 0 =
      if h0 = 0#64 then Int.ofNat (limbsVal (src.take len))
      else -Int.ofNat (limbsVal (src.take len)) := by
  have hlenNat : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htake : (src.take len ++ dst.drop len).take len = src.take len := by
    rw [List.take_append_of_le_length (by rw [List.length_take_of_le hsrc]; exact Nat.le_refl _),
      List.take_take, Nat.min_self]
  constructor
  · refine ⟨by simp [List.length_take_of_le hsrc]; omega, ?_, ?_, ?_, ?_⟩
    · rcases h01 with rfl | rfl <;> simp
    · simpa [hlenNat] using hlen
    · intro hz
      simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, hlenNat] at hz ⊢
      rw [h0z hz]; rfl
    · intro hpos
      simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, hlenNat] at hpos ⊢
      have hnz := limb_last_nonzero_of_limbLenNat hsrc hpos hval
      have hidx : 2 + len - 1 = len - 1 + 2 := by omega
      rw [hidx]
      simp only [List.getElem?_cons_succ]
      have hlt : len - 1 < (src.take len ++ dst.drop len).length := by
        simp [List.length_take_of_le hsrc]; omega
      rw [List.getElem?_eq_getElem hlt, Option.getD_some]
      rw [List.getElem_append_left (by rw [List.length_take_of_le hsrc]; omega),
        List.getElem_take]
      simpa [getElem!_pos src (len - 1) (by omega)] using hnz
  · rw [decodeSbnAt_cons2, hlenNat, htake]
    rcases h01 with rfl | rfl <;> simp

public theorem sbnSlotWf_zero_write (os : List (BitVec 64)) (maxLimbs : Nat)
    (hlen : 2 + maxLimbs ≤ os.length) :
    sbnSlotWf ((os.set 0 0#64).set 1 0#64) 0 maxLimbs ∧
    decodeSbnAt ((os.set 0 0#64).set 1 0#64) 0 = 0 := by
  constructor
  · refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
    · left; simp [List.getD_eq_getElem?_getD, show 0 < os.length by omega, List.getElem_set_ne]
    · simp [List.getD_eq_getElem?_getD, show 1 < os.length by omega]
    · intro _; simp [List.getD_eq_getElem?_getD, show 0 < os.length by omega, List.getElem_set_ne]
    · intro h; simp [List.getD_eq_getElem?_getD, show 1 < os.length by omega] at h
  · unfold decodeSbnAt
    simp [List.getD_eq_getElem?_getD, show 0 < os.length by omega, show 1 < os.length by omega,
      List.getElem_set_ne]

private theorem cmpResult64_gt0_iff (x y : Nat) :
    (0#64 : BitVec 64).slt (cmpResult64 x y) = true ↔ y < x := by
  dsimp only [cmpResult64]
  by_cases h1 : x < y <;> by_cases h2 : x > y <;> simp [h1, h2] <;> omega

private theorem cmpResult64_eq0_eq (x y : Nat) : cmpResult64 x y = 0#64 ↔ x = y := by
  have := cmpResult64_eq0_iff x y
  simpa using this

private theorem accBn_split (acc : BitVec 64) (as : List (BitVec 64)) (cap : Nat)
    (hlen : 2 * (cap + 1) ≤ as.length) :
    array64 acc as =
      (cell64 acc (as[0]'(by omega)) ⋆
        array64 (acc + 8#64) ((as.drop 1).take cap) ⋆
        cell64 (acc + BitVec.ofNat 64 (8 * (cap + 1))) (as[cap + 1]'(by omega)) ⋆
        array64 (acc + BitVec.ofNat 64 (8 * (cap + 2))) ((as.drop (cap + 2)).take cap) ⋆
        array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap + 1)))) (as.drop (2 * (cap + 1)))) := by
  have ha : ∀ a b : Nat,
      acc + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 (8 * b) =
        acc + BitVec.ofNat 64 (8 * (a + b)) := by
    intro a b; rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [← Nat.add_mod, Nat.mul_add]
  rw [array64_split_at acc as 1 (by omega)]
  have ht0 : as.take 1 = [as[0]'(by omega)] := by
    cases as with
    | nil => simp at hlen
    | cons _ _ => rfl
  rw [ht0, show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl]
  rw [array64_split_at (acc + 8#64) (as.drop 1) cap (by simp; omega)]
  rw [List.drop_drop, show 1 + cap = cap + 1 by omega]
  have ha1 : acc + 8#64 + BitVec.ofNat 64 (8 * cap) = acc + BitVec.ofNat 64 (8 * (cap + 1)) := by
    simpa only [show 8#64 = BitVec.ofNat 64 (8 * 1) from rfl,
      show 1 + cap = cap + 1 by omega] using ha 1 cap
  rw [ha1]
  rw [array64_split_at (acc + BitVec.ofNat 64 (8 * (cap + 1))) (as.drop (cap + 1)) 1 (by
    simp; omega)]
  have ht1 : (as.drop (cap + 1)).take 1 = [as[cap + 1]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega)]; rfl
  rw [ht1, List.drop_drop, show cap + 1 + 1 = cap + 2 by omega]
  rw [ha (cap + 1) 1, show cap + 1 + 1 = cap + 2 by omega]
  rw [array64_split_at (acc + BitVec.ofNat 64 (8 * (cap + 2))) (as.drop (cap + 2)) cap
    (by simp; omega)]
  rw [List.drop_drop, ha (cap + 2) cap, show cap + 2 + cap = 2 * (cap + 1) by omega]
  simp only [array64, Std.ExtHashMap.sep_emp, sep_assoc]

private theorem accBn_join (acc : BitVec 64) (pLen nLen : BitVec 64)
    (pBody nBody tail : List (BitVec 64)) (cap : Nat)
    (hp : pBody.length = cap) (hn : nBody.length = cap) :
    (cell64 acc pLen ⋆
      array64 (acc + 8#64) pBody ⋆
      cell64 (acc + BitVec.ofNat 64 (8 * (cap + 1))) nLen ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (cap + 2))) nBody ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap + 1)))) tail) =
      array64 acc (pLen :: pBody ++ nLen :: nBody ++ tail) := by
  have ha : ∀ a b : Nat,
      acc + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 (8 * b) =
        acc + BitVec.ofNat 64 (8 * (a + b)) := by
    intro a b; rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [← Nat.add_mod, Nat.mul_add]
  have h1 : array64 acc (pLen :: pBody ++ nLen :: nBody ++ tail) =
      array64 acc ((pLen :: pBody) ++ ((nLen :: nBody) ++ tail)) := by
    simp [List.append_assoc]
  rw [h1, array64_append, array64_append]
  simp only [List.length_cons, hp, hn, array64, sep_assoc]
  have h2 : acc + (8 : BitVec 64) = acc + 8#64 := rfl
  have h3 : acc + BitVec.ofNat 64 (8 * (cap + 1)) + (8 : BitVec 64) =
      acc + BitVec.ofNat 64 (8 * (cap + 2)) := by
    simpa only [show (8 : BitVec 64) = BitVec.ofNat 64 (8 * 1) from rfl,
      show cap + 1 + 1 = cap + 2 by omega] using ha (cap + 1) 1
  have h4 : acc + BitVec.ofNat 64 (8 * (cap + 1)) + BitVec.ofNat 64 (8 * (cap + 1)) =
      acc + BitVec.ofNat 64 (8 * (2 * (cap + 1))) := by
    simpa only [show cap + 1 + (cap + 1) = 2 * (cap + 1) by omega] using ha (cap + 1) (cap + 1)
  rw [h2, h3, h4]

private theorem accBnVal_of_parts (pLen nLen : BitVec 64)
    (pBody nBody tail : List (BitVec 64)) (cap : Nat)
    (hp : pBody.length = cap) (hn : nBody.length = cap)
    (hpl : pLen.toNat ≤ cap) (hnl : nLen.toNat ≤ cap) :
    accBnVal (pLen :: pBody ++ nLen :: nBody ++ tail) 0 cap =
      Int.ofNat (limbsVal (pBody.take pLen.toNat)) -
        Int.ofNat (limbsVal (nBody.take nLen.toNat)) := by
  unfold accBnVal
  have h0 : (pLen :: pBody ++ nLen :: nBody ++ tail).getD 0 0#64 = pLen := rfl
  have h1 : (pLen :: pBody ++ nLen :: nBody ++ tail).getD (0 + cap + 1) 0#64 = nLen := by
    rw [Nat.zero_add, List.getD_eq_getElem?_getD]
    have hidx : cap + 1 = (pLen :: pBody).length := by simp [hp]
    have hl : pLen :: pBody ++ nLen :: nBody ++ tail =
        (pLen :: pBody) ++ (nLen :: (nBody ++ tail)) := by simp [List.append_assoc]
    rw [hl, hidx, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hd1 : ((pLen :: pBody ++ nLen :: nBody ++ tail).drop (0 + 1)).take pLen.toNat =
      pBody.take pLen.toNat := by
    have hl : pLen :: pBody ++ nLen :: nBody ++ tail =
        pLen :: (pBody ++ (nLen :: nBody ++ tail)) := by simp [List.append_assoc]
    rw [hl, Nat.zero_add, List.drop_succ_cons, List.drop_zero,
      List.take_append_of_le_length (by omega)]
  have hd2 : ((pLen :: pBody ++ nLen :: nBody ++ tail).drop (0 + cap + 2)).take nLen.toNat =
      nBody.take nLen.toNat := by
    have hl : pLen :: pBody ++ nLen :: nBody ++ tail =
        (pLen :: pBody ++ [nLen]) ++ (nBody ++ tail) := by simp [List.append_assoc]
    have hlen : (pLen :: pBody ++ [nLen]).length = 0 + cap + 2 := by simp [hp]
    rw [hl, ← hlen, List.drop_left, List.take_append_of_le_length (by omega)]
  dsimp only
  rw [h0, h1, hd1, hd2]

private theorem accBnWf_of_parts (pLen nLen : BitVec 64)
    (pBody nBody tail : List (BitVec 64)) (cap : Nat)
    (hp : pBody.length = cap) (hn : nBody.length = cap)
    (hpl : pLen.toNat ≤ cap) (hnl : nLen.toNat ≤ cap) :
    accBnWf (pLen :: pBody ++ nLen :: nBody ++ tail) 0 cap := by
  refine ⟨by simp [hp, hn]; omega, hpl, ?_⟩
  have hl : pLen :: pBody ++ nLen :: nBody ++ tail =
      (pLen :: pBody) ++ (nLen :: (nBody ++ tail)) := by simp [List.append_assoc]
  have hget : (pLen :: pBody ++ nLen :: nBody ++ tail).getD (0 + cap + 1) 0#64 = nLen := by
    rw [hl, Nat.zero_add, List.getD_eq_getElem?_getD,
      show cap + 1 = (pLen :: pBody).length by simp [hp],
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  rw [hget]; exact hnl

/-! ## 2. `sbn_read_wp` & `sbn_from_i64_wp` -/

/-- WP soundness of `sbn_read(cert, cwords, meta, out, max_limbs)`. -/
public theorem sbn_read_wp (Γ : Env) (hTrim : Γ.Has "bn_trim" bnTrimSpec) :
    ∀ xs m Q X, sbnReadSpec xs m Q X → Func.wp Γ sbn_read_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, out, maxLimbs, ⟨⟩⟩ m Q X
    ⟨cs, ms, os, R, hcw, hcsLt, hmsLen, hoffLe, hmlPos, hmlLe, hosLen, hosLt, hm, hQ⟩
  let off0 := (ms.getD 10 0#64).toNat
  have hms10 : ms[80 / 8]'(by omega) = ms.getD 10 0#64 := by
    simp [List.getD_eq_getElem?_getD, hmsLen]
  have hFail0 : ∀ (os' : List (BitVec 64)) (m' : Mem 64),
      os'.length = os.length →
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 out os' ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun os' m' hol hm' =>
      hQ 0#64 ms os' m' (Or.inl rfl) hmsLen hol hm' (fun h => absurd h (by decide))
  unfold Func.wp sbn_read_body
  sym =>
    fsteps_nogrp
    · tactic => exact hFail0 os m rfl hm
    · tactic => exact hFail0 os m rfl hm
    · tactic => exact hFail0 os m rfl hm
    · tactic =>
        rename_i hcOff hcLen
        have hoffLt : off0 < cs.length := by rw [hms10, hcw] at hcOff; dsimp only [off0]; omega
        have hoffLt58 : off0 < 2 ^ 58 := Nat.lt_trans hoffLt hcsLt
        have hm10Lt : 10 < ms.length := hmsLen ▸ (by decide : 10 < 16)
        have hms10' : ms[10]'hm10Lt = ms.getD 10 0#64 := hms10
        have hcr0 : (ms[10]'hm10Lt).toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = off0 := by
          rw [hms10']; have h8 : 8 % 2 ^ 64 = 8 := by decide
          rw [h8, Nat.mod_eq_of_lt (show off0 * 8 < 2 ^ 64 by omega)]; omega
        have hc80 : (ms[10]'hm10Lt * 8#64).toNat / 8 = off0 := by
          rw [hms10', BitVec.toNat_mul]
          have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
          rw [h8, Nat.mod_eq_of_lt (show off0 * 8 < 2 ^ 64 by omega)]; omega
        let hdr := cs[off0]'hoffLt
        let negBv := hdr &&& 1#64
        let lenBv := hdr >>> 1#64
        have hneg01 : negBv = 0#64 ∨ negBv = 1#64 := by
          have hm : (hdr &&& 1#64).toNat = hdr.toNat % 2 := by
            rw [BitVec.toNat_and]
            have h1 : (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 := rfl
            rw [h1, Nat.and_two_pow_sub_one_eq_mod]
          have hlt2 : negBv.toNat < 2 := by dsimp only [negBv]; rw [hm]; exact Nat.mod_lt _ (by
            decide)
          have h01 : negBv.toNat = 0 ∨ negBv.toNat = 1 := by omega
          rcases h01 with h0 | h1
          · left; exact BitVec.eq_of_toNat_eq h0
          · right; exact BitVec.eq_of_toNat_eq h1
        have hlenLe : lenBv.toNat ≤ maxLimbs.toNat := by
          simp only [hcr0] at hcLen
          have heq : (cs[off0]'hoffLt >>> (OfNat.ofNat 1 : Nat)) = lenBv := rfl
          rw [heq] at hcLen; exact Nat.le_of_not_lt hcLen
        have hoffEnd : off0 + 1 + lenBv.toNat ≤ cs.length := by
          simp only [hcr0] at hc
          have heq : (cs[off0]'hoffLt >>> (OfNat.ofNat 1 : Nat)) = lenBv := rfl
          rw [heq] at hc
          simp only [hms10, hcw] at hc
          have h1 : BitVec.toNat (1 : BitVec 64) = 1 := rfl
          simp only [h1] at hc
          rw [Nat.mod_eq_of_lt (show off0 + 1 + lenBv.toNat < 2 ^ 64 by omega)] at hc
          exact Nat.le_of_not_lt hc
        have hhdrMatch : cs[(ms[10]'hm10Lt * 8#64).toNat / 8]'(by rw [hc80]; exact hoffLt) =
            hdr := by simp only [hc80]; rfl
        simp only [hhdrMatch]
        let I_i : BitVec 64 × PUnit → Mem 64 → Prop :=
          fun ⟨i, ()⟩ mI =>
            ∃ osI : List (BitVec 64),
              osI.length = os.length ∧
              (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 out osI ⋆ R) mI ∧
              i.toNat ≤ lenBv.toNat
        refine wp_while_record_mem id (fun p => lenBv.toNat - p.1.toNat) I_i
          (fun Ji hJi => hJi (0#64, ()) m ⟨os, rfl, hm, by bv_omega⟩) ?_
        rintro Ji ⟨i, ⟨⟩⟩ mI ⟨osI, hosILen, hmI, hiLe⟩ hIRec
        simp only [Blocks.get, id_eq]
        change (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 i lenBv = true → _) ∧
          (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 i lenBv = false → _)
        constructor
        · intro hiCond
          have hiLt : i.toNat < lenBv.toNat := by
            simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hiCond
          have hci : ((ms[80 / 8]'(by omega) + 1#64 + i) * 8#64).toNat / 8 =
              off0 + 1 + i.toNat := by rw [hms10]; bv_omega
          have hoi : ((2#64 + i) * 8#64).toNat / 8 = 2 + i.toNat := by bv_omega
          sym =>
            fsteps
            · tactic => bv_omega
            · tactic =>
                rename_i m' os' os'Eq hos' hm'
                exact ⟨os', by omega, by framecalc, by bv_omega⟩
        · intro hiNotCond
          have hiEq : i.toNat = lenBv.toNat := by
            have h1 : decide (i.toNat < lenBv.toNat) = false := by
              simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hiNotCond
            have h2 := of_decide_eq_false h1; omega
          sym =>
            fsteps
            · tactic =>
                -- Call `bn_trim(out + 16, lenBv)`
                have hmSplit : (array64 (out + (2 : BitVec 64) * (8 : BitVec 64)) (osI.drop 2) ⋆
                    (array64 out (osI.take 2) ⋆ array64 cert cs ⋆ array64 mPtr ms ⋆ R)) mI := by
                  have h1 : (array64 out osI ⋆ (array64 cert cs ⋆ array64 mPtr ms ⋆ R)) mI := by
                    framecalc
                  rw [sbnSlot_split2 out osI (by omega)] at h1
                  have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
                  rw [h16]; clear hmI; framecalc
                apply wp_call_of_spec; apply hTrim
                dsimp only [bnTrimSpec, vals, Tup.map, Arg.val]
                refine ⟨osI.drop 2, _, ?_, hmSplit, ?_⟩
                · change lenBv.toNat ≤ (osI.drop 2).length
                  simp only [List.length_drop]; omega
                clear hmSplit
                let tn := trimLenLoop (osI.drop 2) lenBv.toNat
                have htnLe : tn ≤ lenBv.toNat := trimLenLoop_le (osI.drop 2) lenBv.toNat
                have htnBnd : tn ≤ maxLimbs.toNat := Nat.le_trans htnLe hlenLe
                have htnNat : (BitVec.ofNat 64 tn).toNat = tn := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      refine wp_join_tup _ _ (fun ⟨ng, ()⟩ mJ => mJ = mI ∧
                        ng = if tn = 0 then 0#64 else negBv) ?_ ?_
                      · rintro ⟨ng, ⟨⟩⟩ mJ ⟨hmJ, hng⟩
                        subst hmJ
                        sym =>
                          fsteps
                          · tactic =>
                              rename_i m1 o1 o1Eq ho1 hm1 m2 o2 o2Eq ho2 hm2 m3 mp3 mp3Eq hmp3 hm3
                              have ho2Eq : o2 = ng :: BitVec.ofNat 64 tn :: osI.drop 2 := by
                                rw [o2Eq, o1Eq]; exact list_set01_eq osI ng _ (by omega)
                              have hmp3Eq : mp3 = ms.set 10 (ms.getD 10 0#64 + 1#64 + lenBv) := by
                                rw [mp3Eq]; simp only [hms10']; rfl
                              refine hQ 1#64 mp3 o2 m3 (Or.inr rfl) (by omega) (by omega)
                                (by framecalc) (fun _ => ?_)
                              refine ⟨?_, ?_, ?_, ?_⟩
                              · intro k hk hne
                                rw [hmp3Eq]
                                simp [List.getD_eq_getElem?_getD, hmsLen, hk,
                                  List.getElem_set_ne (Ne.symm hne)]
                              · rw [hmp3Eq]
                                simp only [List.getD_eq_getElem?_getD, List.length_set, hmsLen,
                                  show 10 < 16 by decide, List.getElem?_eq_getElem,
                                    Option.getD_some,
                                  List.getElem_set_self]
                                bv_omega
                              · rw [hmp3Eq]
                                simp only [List.getD_eq_getElem?_getD, List.length_set, hmsLen,
                                  show 10 < 16 by decide, List.getElem?_eq_getElem,
                                    Option.getD_some,
                                  List.getElem_set_self]
                                bv_omega
                              · rw [ho2Eq]
                                refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
                                · rw [hng]; split
                                  · left; rfl
                                  · rcases hneg01 with h | h <;> simp [h]
                                · simp [htnNat]; omega
                                · intro hz; simp [htnNat] at hz; simp [hng, hz]
                                · intro hpos
                                  simp only [Nat.zero_add, List.getD_eq_getElem?_getD,
                                    List.getElem?_cons_zero, List.getElem?_cons_succ,
                                    Option.getD_some, htnNat] at hpos ⊢
                                  have hnz : (osI.drop 2)[tn - 1]! ≠ 0#64 :=
                                    trimLenLoop_nonzero (osI.drop 2) lenBv.toNat hpos
                                  have hidx : 2 + tn - 1 = tn - 1 + 2 := by omega
                                  rw [hidx]; simp only [List.getElem?_cons_succ]
                                  have hlt : tn - 1 < (osI.drop 2).length := by simp; omega
                                  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
                                  rw [getElem!_pos (osI.drop 2) (tn - 1) hlt] at hnz
                                  exact hnz
                      · intro Jng hJng
                        sym =>
                          fsteps_nogrp
                          · tactic =>
                              have h0 : BitVec.ofNat 64 tn = 0#64 := by assumption
                              have ht0 : tn = 0 := by
                                have := congrArg BitVec.toNat h0; simpa [htnNat] using this
                              exact hJng (0#64, ()) mI ⟨rfl, by simp [ht0]⟩
                          · tactic =>
                              have hne : BitVec.ofNat 64 tn ≠ 0#64 := by assumption
                              have htne : tn ≠ 0 := fun h0 => hne (by simp [h0])
                              exact hJng (negBv, ()) mI ⟨rfl, by simp [htne]⟩

/-- WP soundness of `sbn_from_i64(out, x)`. -/
public theorem sbn_from_i64_wp (Γ : Env) :
    ∀ xs m Q X, sbnFromI64Spec xs m Q X → Func.wp Γ sbn_from_i64_body xs m Q X := by
  rintro ⟨out, x, ⟨⟩⟩ m Q X ⟨os, maxLimbs, R, hmlPos, hmlLe, hosLen, hosLt, hm, hQ⟩
  unfold Func.wp sbn_from_i64_body
  sym =>
    fsteps_nogrp
    · tactic => exact hQ 0#64 os m (Or.inl rfl) rfl hm (fun h => absurd h (by decide))
    · tactic =>
        rename_i hxNe m1 o1 o1Eq ho1 hm1 m2 o2 o2Eq ho2 hm2
        have hx0 : x = 0#64 := hc
        have ho2Eq : o2 = (os.set 0 0#64).set 1 0#64 := by rw [o2Eq, o1Eq]
        refine hQ 1#64 o2 m2 (Or.inr rfl) (by omega) hm2 (fun _ => ?_)
        rw [ho2Eq, hx0]
        exact sbnSlotWf_zero_write os maxLimbs (by omega)
    · tactic =>
        rename_i hxNe
        have hxNe0 : x ≠ 0#64 := hc
        have ⟨h01, hmagLt, hxInt⟩ := bv64_signed_mag x hxNe
        refine wp_join_tup _ _ (fun ⟨mag, ()⟩ m1 => m1 = m ∧
          mag = if (x >>> 63#64) ≠ 0#64 then 0#64 - x else x) ?_ ?_
        · rintro ⟨mag, ⟨⟩⟩ m1 ⟨hm1, hmag⟩
          subst hm1
          have hmagNe0 : mag ≠ 0#64 := by
            rw [hmag]; rcases h01 with h0 | h1
            · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte]; exact hxNe0
            · rw [h1]; change 0#64 - x ≠ 0#64
              intro hz; have hx0 : x = 0#64 := by
                have h := congrArg (· + x) hz; simpa using h.symm
              exact hxNe0 hx0
          sym =>
            fsteps
            · tactic =>
                rename_i m1 o1 o1Eq ho1 hm1 m2 o2 o2Eq ho2 hm2 m3 o3 o3Eq ho3 hm3
                have ho3Eq : o3 = ((os.set 0 (x >>> 63#64)).set 1 1#64).set 2 mag := by
                  rw [o3Eq, o2Eq, o1Eq]; rfl
                refine hQ 1#64 o3 m3 (Or.inr rfl) (by omega) hm3 (fun _ => ?_)
                rw [ho3Eq]
                constructor
                · refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
                  · simp only [List.getD_eq_getElem?_getD, List.length_set,
                      show 0 < os.length by omega, List.getElem?_eq_getElem, Option.getD_some,
                      List.getElem_set_ne (by decide : 2 ≠ 0),
                      List.getElem_set_ne (by decide : 1 ≠ 0), List.getElem_set_self]
                    rcases h01 with h | h <;> simp [h]
                  · simp only [List.getD_eq_getElem?_getD, List.length_set,
                      show 1 < os.length by omega, List.getElem?_eq_getElem, Option.getD_some,
                      List.getElem_set_ne (by decide : 2 ≠ 1), List.getElem_set_self]
                    change 1 ≤ maxLimbs; omega
                  · intro h
                    simp only [List.getD_eq_getElem?_getD, List.length_set,
                      show 1 < os.length by omega, List.getElem?_eq_getElem, Option.getD_some,
                      List.getElem_set_ne (by decide : 2 ≠ 1), List.getElem_set_self] at h
                    exact absurd h (by decide)
                  · intro _
                    simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.length_set,
                      show 1 < os.length by omega, List.getElem?_eq_getElem, Option.getD_some,
                      List.getElem_set_ne (by decide : 2 ≠ 1), List.getElem_set_self]
                    have h1n : (1#64 : BitVec 64).toNat = 1 := rfl
                    rw [h1n]
                    have h2l : 2 < (((os.set 0 (x >>> 63#64)).set 1 1#64).set 2 mag).length := by
                      simp; omega
                    simp only [show 2 + 1 - 1 = 2 from rfl, List.getElem?_eq_getElem h2l,
                      Option.getD_some, List.getElem_set_self]
                    exact hmagNe0
                · unfold decodeSbnAt
                  have hd := list_take1_drop2_set012 os (x >>> 63#64) 1#64 mag (by omega)
                  simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.length_set,
                    show 0 < os.length by omega, show 1 < os.length by omega,
                    List.getElem?_eq_getElem, Option.getD_some,
                    List.getElem_set_ne (by decide : 2 ≠ 0),
                    List.getElem_set_ne (by decide : 1 ≠ 0),
                    List.getElem_set_ne (by decide : 2 ≠ 1), List.getElem_set_self]
                  have h1n : (1#64 : BitVec 64).toNat = 1 := rfl
                  rw [h1n, hd, hxInt, hmag]
                  simp only [limbsVal, Nat.mul_zero, Nat.add_zero]
                  rcases h01 with h | h <;> simp [h]
        · intro Jm hJm
          sym =>
            fsteps_nogrp
            · tactic =>
                have hne : x >>> 63#64 ≠ 0#64 := by assumption
                exact hJm (0#64 - x, ()) m ⟨rfl, (ite_eq_left (fun h => absurd h hne)).symm⟩
            · tactic =>
                have heq : x >>> 63#64 = 0#64 := by assumption
                exact hJm (x, ()) m ⟨rfl, (ite_eq_right (fun h => absurd heq h)).symm⟩

/-! ## 3. `sbn_add_signed_wp` -/

/-- Helper for writing a `bn_add` / `bn_sub` result `(rn, tmp0)` into `out` via `bn_copy`. -/
private theorem sbn_write_res_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {out tmp0 : BitVec 64} {oXs tXs' : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {maxLimbs : BitVec 64} {signBv : BitVec 64} {val : Nat}
    (hmlLe : maxLimbs.toNat ≤ 64) (hosLen : maxLimbs.toNat + 2 ≤ oXs.length)
    (htLen : limbLenNat val ≤ tXs'.length) (hval : limbsVal (tXs'.take (limbLenNat val)) = val)
    (hs01 : signBv = 0#64 ∨ signBv = 1#64)
    (hm : (array64 out oXs ⋆ array64 tmp0 tXs' ⋆ R) m)
    (hFail : Q (0#64, ()) m)
    (hOk : ∀ (oXs' : List (BitVec 64)) (m' : Mem 64),
      oXs'.length = oXs.length →
      (array64 out oXs' ⋆ array64 tmp0 tXs' ⋆ R) m' →
      sbnSlotWf oXs' 0 maxLimbs.toNat →
      decodeSbnAt oXs' 0 = (if signBv = 0#64 then Int.ofNat val else -Int.ofNat val) →
      Q (1#64, ()) m') :
    let rn := BitVec.ofNat 64 (limbLenNat val)
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl, args :=
        (Arg.var rn, Arg.var maxLimbs, ()) } fun pgt =>
      Expr.jnz (Arg.var pgt.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 0, Arg.imm 8, ()) } fun o0a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var out, Arg.var o0a.fst, ()) } fun o0 =>
      Expr.group (sig := [[i64]])
        (fun _ =>
          Blocks.cons
            (fun png =>
              Expr.store (t := i64) (Arg.var png.fst) (Arg.var o0.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                (Arg.imm 1, Arg.imm 8, ()) } fun o1a =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                (Arg.var out, Arg.var o1a.fst, ()) } fun o1 =>
              Expr.store (t := i64) (Arg.var rn) (Arg.var o1.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                (Arg.imm 2, Arg.imm 8, ()) } fun o2a =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                (Arg.var out, Arg.var o2a.fst, ()) } fun o2 =>
              Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                (Arg.var o2.fst, Arg.var tmp0, Arg.var rn, ()) fun _ =>
              Expr.ret (Arg.imm (t := i64) 1, ()))))
            Blocks.nil)
        fun Jng =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
            (Arg.var rn, Arg.imm 0, ()) } fun rz =>
          Expr.jnz (Arg.var rz.fst) (Expr.jump Jng.fst (Arg.imm 0, ()))
            (Expr.jump Jng.fst (Arg.var signBv, ())))) m := by
  intro rn
  have hrnLt64 : limbLenNat val < 2 ^ 64 := by
    have htLt : tXs'.length ≤ 2 ^ 61 :=
      array64_length_le_pow61 (by framecalc : (array64 tmp0 tXs' ⋆ (array64 out oXs ⋆ R)) m)
    omega
  have hrnNat : rn.toNat = limbLenNat val := by
    dsimp only [rn]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrnLt64]
  sym =>
    fsteps_nogrp
    · tactic => exact hFail
    · tactic =>
        have hrnLe : limbLenNat val ≤ maxLimbs.toNat := by
          have h : ¬ maxLimbs.toNat < rn.toNat := by assumption
          rw [hrnNat] at h; omega
        refine wp_join_tup _ _ (fun ⟨ng, ()⟩ m1 => m1 = m ∧
          ng = if limbLenNat val = 0 then 0#64 else signBv) ?_ ?_
        · rintro ⟨ng, ⟨⟩⟩ m1 ⟨hm1, hng⟩
          subst hm1
          sym =>
            fsteps
            · tactic =>
                rename_i m1 o1 o1Eq ho1 hm1 m2 o2 o2Eq ho2 hm2
                have ho2Split : o2 = ng :: rn :: oXs.drop 2 := by
                  rw [o2Eq, o1Eq]; exact list_set01_eq oXs ng rn (by omega)
                have hm2Split : (array64 (out + (2 : BitVec 64) * (8 : BitVec 64)) (oXs.drop 2) ⋆
                    array64 tmp0 tXs' ⋆ (array64 out [ng, rn] ⋆ R)) m2 := by
                  have h1 : (array64 out (ng :: rn :: oXs.drop 2) ⋆ (array64 tmp0 tXs' ⋆ R)) m2 :=
                    by
                    rw [← ho2Split]; framecalc
                  rw [← sbnSlot_join2 out ng rn (oXs.drop 2)] at h1
                  have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
                  rw [h16]; clear hm2; framecalc
                apply wp_call_of_spec; apply hCopy
                dsimp only [bnCopySpec, vals, Tup.map, Arg.val]
                refine ⟨oXs.drop 2, tXs', array64 out [ng, rn] ⋆ R,
                  by simp [hrnNat]; omega, by rw [hrnNat]; exact htLen, hm2Split, ?_⟩
                intro m3 hm3
                let body' := tXs'.take (limbLenNat val) ++ (oXs.drop 2).drop (limbLenNat val)
                let oXs' := ng :: rn :: body'
                have hm3Re : (array64 out oXs' ⋆ array64 tmp0 tXs' ⋆ R) m3 := by
                  have h1 : ((array64 out [ng, rn] ⋆ array64 (out + 16#64) body') ⋆
                      (array64 tmp0 tXs' ⋆ R)) m3 := by
                    have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
                    rw [h16, hrnNat] at hm3; framecalc
                  rw [sbnSlot_join2 out ng rn body'] at h1; clear hm3; framecalc
                have hng01 : ng = 0#64 ∨ ng = 1#64 := by
                  rw [hng]; by_cases h : limbLenNat val = 0
                  · simp [h]
                  · simp [h, hs01]
                have ⟨hwf, hdec⟩ := sbnSlotWf_of_trimmed_copy ng tXs' (oXs.drop 2)
                  maxLimbs.toNat (limbLenNat val) hmlLe hrnLe htLen (by simp; omega)
                  hng01 (fun hz => by simp [hng, hz]) (by rw [hval])
                have hdec' : decodeSbnAt oXs' 0 =
                    if signBv = 0#64 then Int.ofNat val else -Int.ofNat val := by
                  change decodeSbnAt (ng :: BitVec.ofNat 64 (limbLenNat val) :: body') 0 = _
                  rw [hdec, hval]
                  by_cases hz : limbLenNat val = 0
                  · have hv0 : val = 0 := by
                      cases hv : val with
                      | zero => rfl
                      | succ k =>
                        have hpos := limbLenNat_pos_iff.mpr (Nat.zero_lt_succ k)
                        rw [hv] at hz; exact absurd hz (Nat.ne_of_gt hpos)
                    subst hv0; simp [hng, hz]
                  · simp [hng, hz]
                exact hOk oXs' m3 (by simp [oXs', body', List.length_take_of_le htLen]; omega)
                  hm3Re hwf hdec'
        · intro Jng hJng
          sym =>
            fsteps_nogrp
            · tactic =>
                have h0 : rn = 0#64 := by assumption
                have ht0 : limbLenNat val = 0 := by
                  have := congrArg BitVec.toNat h0; simpa [hrnNat] using this
                exact hJng (0#64, ()) m ⟨rfl, by simp [ht0]⟩
            · tactic =>
                have hne : rn ≠ 0#64 := by assumption
                have htne : limbLenNat val ≠ 0 := fun h0 => hne (by dsimp only [rn]; simp [h0])
                exact hJng (signBv, ()) m ⟨rfl, by simp [htne]⟩

/-- WP soundness of `sbn_add_signed(a, b, out, tmp0, max_limbs)`. -/
public theorem sbn_add_signed_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hAdd : Γ.Has "bn_add" bnAddSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec) :
    ∀ xs m Q X, sbnAddSignedSpec xs m Q X → Func.wp Γ sbn_add_signed_body xs m Q X := by
  rintro ⟨a, b, out, tmp0, maxLimbs, ⟨⟩⟩ m Q X
    ⟨aXs, bXs, oXs, tXs, R, hmlPos, hmlLe, hAWf, hBWf, hosLen, htLen,
      haLt, hbLt, hoLt, htLt, hm, hQ⟩
  have ⟨haNeg01, haLenLe, haBlen, haZ, haNz, haDec⟩ := decodeSbnAt_eq_of_wf aXs maxLimbs.toNat hAWf
  have ⟨hbNeg01, hbLenLe, hbBlen, hbZ, hbNz, hbDec⟩ := decodeSbnAt_eq_of_wf bXs maxLimbs.toNat hBWf
  let aneg := aXs.getD 0 0#64
  let an := aXs.getD 1 0#64
  let bneg := bXs.getD 0 0#64
  let bn := bXs.getD 1 0#64
  let aMag := limbsVal ((aXs.drop 2).take an.toNat)
  let bMag := limbsVal ((bXs.drop 2).take bn.toNat)
  have haLenLe' : an.toNat ≤ maxLimbs.toNat := haLenLe
  have hbLenLe' : bn.toNat ≤ maxLimbs.toNat := hbLenLe
  have ha0 : aXs[0]'(by omega) = aneg := by simp [aneg, List.getD_eq_getElem?_getD,
    show 0 < aXs.length by omega]
  have ha1 : aXs[8 / 8]'(by omega) = an := by simp [an, List.getD_eq_getElem?_getD,
    show 1 < aXs.length by omega]
  have hb0 : bXs[0]'(by omega) = bneg := by simp [bneg, List.getD_eq_getElem?_getD,
    show 0 < bXs.length by omega]
  have hb1 : bXs[8 / 8]'(by omega) = bn := by simp [bn, List.getD_eq_getElem?_getD,
    show 1 < bXs.length by omega]
  have haNegBv : aneg = 0#64 ∨ aneg = 1#64 := by
    rcases haNeg01 with h0 | h1
    · left; exact BitVec.eq_of_toNat_eq h0
    · right; exact BitVec.eq_of_toNat_eq h1
  have hbNegBv : bneg = 0#64 ∨ bneg = 1#64 := by
    rcases hbNeg01 with h0 | h1
    · left; exact BitVec.eq_of_toNat_eq h0
    · right; exact BitVec.eq_of_toNat_eq h1
  have haTrim : limbLenNat aMag = an.toNat := by
    by_cases h0 : an.toNat = 0
    · simp [aMag, h0, limbLenNat]
    · have hpos : 0 < an.toNat := Nat.pos_of_ne_zero h0
      have hne : (aXs.drop 2).take an.toNat ≠ [] := by
        intro he; have := congrArg List.length he
        simp [List.length_take_of_le (show an.toNat ≤ (aXs.drop 2).length by simp; omega)] at this
        omega
      have hlast : ((aXs.drop 2).take an.toNat).getLast! ≠ 0#64 := by
        rw [list_getLast!_eq_getLast _ hne, List.getLast_eq_getElem hne]
        have hlt : an.toNat ≤ (aXs.drop 2).length := by simp; omega
        simp only [List.length_take_of_le hlt, List.getElem_take, List.getElem_drop]
        have hnz' := haNz hpos
        have hltA : 2 + an.toNat - 1 < aXs.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltA, Option.getD_some] at hnz'
        simpa [show 2 + (an.toNat - 1) = 2 + an.toNat - 1 by omega] using hnz'
      have hlt : an.toNat ≤ (aXs.drop 2).length := by simp; omega
      simpa [List.length_take_of_le hlt] using limbLenNat_eq_length_of_trimmed hne hlast
  have hbTrim : limbLenNat bMag = bn.toNat := by
    by_cases h0 : bn.toNat = 0
    · simp [bMag, h0, limbLenNat]
    · have hpos : 0 < bn.toNat := Nat.pos_of_ne_zero h0
      have hne : (bXs.drop 2).take bn.toNat ≠ [] := by
        intro he; have := congrArg List.length he
        simp [List.length_take_of_le (show bn.toNat ≤ (bXs.drop 2).length by simp; omega)] at this
        omega
      have hlast : ((bXs.drop 2).take bn.toNat).getLast! ≠ 0#64 := by
        rw [list_getLast!_eq_getLast _ hne, List.getLast_eq_getElem hne]
        have hlt : bn.toNat ≤ (bXs.drop 2).length := by simp; omega
        simp only [List.length_take_of_le hlt, List.getElem_take, List.getElem_drop]
        have hnz' := hbNz hpos
        have hltB : 2 + bn.toNat - 1 < bXs.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltB, Option.getD_some] at hnz'
        simpa [show 2 + (bn.toNat - 1) = 2 + bn.toNat - 1 by omega] using hnz'
      have hlt : bn.toNat ≤ (bXs.drop 2).length := by simp; omega
      simpa [List.length_take_of_le hlt] using limbLenNat_eq_length_of_trimmed hne hlast
  have hFail0 : ∀ (oXs' tXs' : List (BitVec 64)) (m' : Mem 64),
      oXs'.length = oXs.length → tXs'.length = tXs.length →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out oXs' ⋆ array64 tmp0 tXs' ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun o' t' m' hol htl hm' =>
      hQ 0#64 o' t' m' (Or.inl rfl) hol htl hm' (fun h => absurd h (by decide))
  unfold Func.wp sbn_add_signed_body
  sym =>
    fsteps_nogrp
    · tactic =>
        -- Case `an == 0`: copy `b` into `out`
        have han0 : an = 0#64 := by rw [← ha1]; assumption
        have haVal0 : decodeSbnAt aXs 0 = 0 := by
          rw [haDec]; change (if aneg.toNat = 0 then Int.ofNat (limbsVal
            ((aXs.drop 2).take an.toNat))
            else -Int.ofNat (limbsVal ((aXs.drop 2).take an.toNat))) = 0
          rw [han0]; simp
        refine wp_join_tup _ _ (fun ⟨ng, ()⟩ m1 => m1 = m ∧
          ng = if bn = 0#64 then 0#64 else bneg) ?_ ?_
        · rintro ⟨ng, ⟨⟩⟩ m1 ⟨hm1, hng⟩
          subst hm1
          sym =>
            fsteps
            · tactic =>
                rename_i m1 o1 o1Eq ho1 hm1 m2 o2 o2Eq ho2 hm2
                have ho2Split : o2 = ng :: bn :: oXs.drop 2 := by
                  rw [o2Eq, o1Eq, hb1]; exact list_set01_eq oXs ng bn (by omega)
                have hm2Split : (array64 (out + (2 : BitVec 64) * (8 : BitVec 64)) (oXs.drop 2) ⋆
                    array64 (b + (2 : BitVec 64) * (8 : BitVec 64)) (bXs.drop 2) ⋆
                    (array64 out [ng, bn] ⋆ array64 b (bXs.take 2) ⋆ array64 a aXs ⋆
                      array64 tmp0 tXs ⋆ R)) m2 := by
                  have h1 : (array64 out (ng :: bn :: oXs.drop 2) ⋆ array64 b bXs ⋆
                      (array64 a aXs ⋆ array64 tmp0 tXs ⋆ R)) m2 := by
                    rw [← ho2Split]; framecalc
                  rw [← sbnSlot_join2 out ng bn (oXs.drop 2), sbnSlot_split2 b bXs (by omega)] at h1
                  have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
                  rw [h16]; clear hm2; framecalc
                apply wp_call_of_spec; apply hCopy
                dsimp only [bnCopySpec, vals, Tup.map, Arg.val]
                refine ⟨oXs.drop 2, bXs.drop 2,
                  array64 out [ng, bn] ⋆ array64 b (bXs.take 2) ⋆ array64 a aXs ⋆ array64 tmp0 tXs ⋆
                    R,
                  by simp [hb1]; omega, by simp [hb1]; omega, hm2Split, ?_⟩
                intro m3 hm3
                let body' := (bXs.drop 2).take bn.toNat ++ (oXs.drop 2).drop bn.toNat
                let oXs' := ng :: bn :: body'
                have hm3Re : (array64 a aXs ⋆ array64 b bXs ⋆ array64 out oXs' ⋆
                    array64 tmp0 tXs ⋆ R) m3 := by
                  have h1 : ((array64 out [ng, bn] ⋆ array64 (out + 16#64) body') ⋆
                      (array64 b (bXs.take 2) ⋆ array64 (b + 16#64) (bXs.drop 2)) ⋆
                      (array64 a aXs ⋆ array64 tmp0 tXs ⋆ R)) m3 := by
                    have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
                    rw [h16, hb1] at hm3; framecalc
                  rw [sbnSlot_join2 out ng bn body', ← sbnSlot_split2 b bXs (by omega)] at h1
                  clear hm3; framecalc
                have hng01 : ng = 0#64 ∨ ng = 1#64 := by
                  rw [hng]; by_cases h : bn = 0#64
                  · simp [h]
                  · simp [h]; exact hbNegBv
                have hbnBv : bn = BitVec.ofNat 64 bn.toNat := (bv64_ofNat_toNat bn).symm
                have ⟨hwf, hdec⟩ := sbnSlotWf_of_trimmed_copy ng (bXs.drop 2) (oXs.drop 2)
                  maxLimbs.toNat bn.toNat hmlLe hbLenLe (by simp; omega) (by simp; omega)
                  hng01 (fun hz => by
                    have hb0 : bn = 0#64 := BitVec.eq_of_toNat_eq (show bn.toNat =
                      (0#64 : BitVec 64).toNat from hz)
                    simp [hng, hb0]) hbTrim
                have hwf' : sbnSlotWf oXs' 0 maxLimbs.toNat := by
                  dsimp only [oXs', body']; rwa [← hbnBv] at hwf
                have hdec' : decodeSbnAt oXs' 0 =
                    if ng = 0#64 then Int.ofNat (limbsVal ((bXs.drop 2).take bn.toNat))
                    else -Int.ofNat (limbsVal ((bXs.drop 2).take bn.toNat)) := by
                  dsimp only [oXs', body']; rwa [← hbnBv] at hdec
                refine hQ 1#64 oXs' tXs m3 (Or.inr rfl)
                  (by simp [oXs', body', List.length_take_of_le (show bn.toNat ≤
                    (bXs.drop 2).length by simp; omega)]; omega)
                  rfl hm3Re (fun _ => ⟨hwf', ?_⟩)
                rw [haVal0, Int.zero_add, hbDec]
                change _ = (if bneg.toNat = 0 then Int.ofNat bMag else -Int.ofNat bMag)
                rw [hdec', hng]
                by_cases hbz : bn = 0#64
                · simp only [hbz, ↓reduceIte]
                  have h0 : bneg.toNat = 0 := hbZ (by change bn.toNat = 0; rw [hbz]; rfl)
                  simp [h0, hbz, bMag]
                · simp only [hbz, ↓reduceIte]; rcases hbNegBv with h | h <;> simp [h, bMag]
        · intro Jng hJng
          sym =>
            fsteps_nogrp
            · tactic =>
                have h0 : bn = 0#64 := by rw [← hb1]; assumption
                exact hJng (0#64, ()) m ⟨rfl, by simp [h0]⟩
            · tactic =>
                have hne : bn ≠ 0#64 := by rw [← hb1]; assumption
                rw [hb0]; exact hJng (bneg, ()) m ⟨rfl, by simp [hne]⟩
    · tactic =>
        -- Case `bn == 0`: copy `a` into `out`
        have hanNe0 : an ≠ 0#64 := by rw [← ha1]; assumption
        have hbn0 : bn = 0#64 := by rw [← hb1]; assumption
        have hbVal0 : decodeSbnAt bXs 0 = 0 := by
          rw [hbDec]; change (if bneg.toNat = 0 then Int.ofNat (limbsVal
            ((bXs.drop 2).take bn.toNat))
            else -Int.ofNat (limbsVal ((bXs.drop 2).take bn.toNat))) = 0
          rw [hbn0]; simp
        sym =>
          fsteps
          · tactic =>
              rename_i m1 o1 o1Eq ho1 hm1 m2 o2 o2Eq ho2 hm2
              have ho2Split : o2 = aneg :: an :: oXs.drop 2 := by
                rw [o2Eq, o1Eq, ha0, ha1]; exact list_set01_eq oXs aneg an (by omega)
              have hm2Split : (array64 (out + (2 : BitVec 64) * (8 : BitVec 64)) (oXs.drop 2) ⋆
                  array64 (a + (2 : BitVec 64) * (8 : BitVec 64)) (aXs.drop 2) ⋆
                  (array64 out [aneg, an] ⋆ array64 a (aXs.take 2) ⋆ array64 b bXs ⋆
                    array64 tmp0 tXs ⋆ R)) m2 := by
                have h1 : (array64 out (aneg :: an :: oXs.drop 2) ⋆ array64 a aXs ⋆
                    (array64 b bXs ⋆ array64 tmp0 tXs ⋆ R)) m2 := by
                  rw [← ho2Split]; framecalc
                rw [← sbnSlot_join2 out aneg an (oXs.drop 2), sbnSlot_split2 a aXs (by omega)] at h1
                have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
                rw [h16]; clear hm2; framecalc
              apply wp_call_of_spec; apply hCopy
              dsimp only [bnCopySpec, vals, Tup.map, Arg.val]
              refine ⟨oXs.drop 2, aXs.drop 2,
                array64 out [aneg, an] ⋆ array64 a (aXs.take 2) ⋆ array64 b bXs ⋆ array64 tmp0 tXs ⋆
                  R,
                by simp [ha1]; omega, by simp [ha1]; omega, hm2Split, ?_⟩
              intro m3 hm3
              let body' := (aXs.drop 2).take an.toNat ++ (oXs.drop 2).drop an.toNat
              let oXs' := aneg :: an :: body'
              have hm3Re : (array64 a aXs ⋆ array64 b bXs ⋆ array64 out oXs' ⋆
                  array64 tmp0 tXs ⋆ R) m3 := by
                have h1 : ((array64 out [aneg, an] ⋆ array64 (out + 16#64) body') ⋆
                    (array64 a (aXs.take 2) ⋆ array64 (a + 16#64) (aXs.drop 2)) ⋆
                    (array64 b bXs ⋆ array64 tmp0 tXs ⋆ R)) m3 := by
                  have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
                  rw [h16, ha1] at hm3; framecalc
                rw [sbnSlot_join2 out aneg an body', ← sbnSlot_split2 a aXs (by omega)] at h1
                clear hm3; framecalc
              have hanBv : an = BitVec.ofNat 64 an.toNat := (bv64_ofNat_toNat an).symm
              have ⟨hwf, hdec⟩ := sbnSlotWf_of_trimmed_copy aneg (aXs.drop 2) (oXs.drop 2)
                maxLimbs.toNat an.toNat hmlLe haLenLe (by simp; omega) (by simp; omega)
                haNegBv (fun hz => absurd (BitVec.eq_of_toNat_eq hz) hanNe0) haTrim
              have hwf' : sbnSlotWf oXs' 0 maxLimbs.toNat := by
                dsimp only [oXs', body']; rwa [← hanBv] at hwf
              have hdec' : decodeSbnAt oXs' 0 =
                  if aneg = 0#64 then Int.ofNat (limbsVal ((aXs.drop 2).take an.toNat))
                  else -Int.ofNat (limbsVal ((aXs.drop 2).take an.toNat)) := by
                dsimp only [oXs', body']; rwa [← hanBv] at hdec
              refine hQ 1#64 oXs' tXs m3 (Or.inr rfl)
                (by simp [oXs', body', List.length_take_of_le (show an.toNat ≤
                  (aXs.drop 2).length by simp; omega)]; omega)
                rfl hm3Re (fun _ => ⟨hwf', ?_⟩)
              rw [hbVal0, Int.add_zero, haDec]
              change _ = (if aneg.toNat = 0 then Int.ofNat aMag else -Int.ofNat aMag)
              rw [hdec']; rcases haNegBv with h | h <;> simp [h, aMag]
    · tactic =>
        -- Case `aneg == bneg`: `bn_add`
        have hsame : aneg = bneg := by rw [← ha0, ← hb0]; assumption
        have hmSplit : (array64 (a + (2 : BitVec 64) * (8 : BitVec 64)) (aXs.drop 2) ⋆
            array64 (b + (2 : BitVec 64) * (8 : BitVec 64)) (bXs.drop 2) ⋆
            array64 tmp0 tXs ⋆
            (array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2) ⋆ array64 out oXs ⋆ R)) m := by
          have h1 : (array64 a aXs ⋆ array64 b bXs ⋆ (array64 out oXs ⋆ array64 tmp0 tXs ⋆ R)) m :=
            by
            framecalc
          rw [sbnSlot_split2 a aXs (by omega), sbnSlot_split2 b bXs (by omega)] at h1
          have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
          rw [h16]; clear hm; framecalc
        apply wp_call_of_spec; apply hAdd
        dsimp only [bnAddSpec, vals, Tup.map, Arg.val]
        refine ⟨aXs.drop 2, bXs.drop 2, tXs,
          array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2) ⋆ array64 out oXs ⋆ R,
          by simp [ha1]; omega, by simp [hb1]; omega, by simp [ha1, hb1]; omega,
          by simp [ha1, hb1]; omega, hmSplit, ?_⟩
        intro tXs' m1 ht1Len htn1Le hsumVal hm1
        have hm1Re : (array64 out oXs ⋆ array64 tmp0 tXs' ⋆
            (array64 a aXs ⋆ array64 b bXs ⋆ R)) m1 := by
          have h1 : ((array64 a (aXs.take 2) ⋆ array64 (a + 16#64) (aXs.drop 2)) ⋆
              (array64 b (bXs.take 2) ⋆ array64 (b + 16#64) (bXs.drop 2)) ⋆
              (array64 out oXs ⋆ array64 tmp0 tXs' ⋆ R)) m1 := by
            have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
            rw [h16] at hm1; framecalc
          rw [← sbnSlot_split2 a aXs (by omega), ← sbnSlot_split2 b bXs (by omega)] at h1
          clear hm1; framecalc
        rw [ha0, ha1, hb1]
        refine sbn_write_res_wp hCopy (val := aMag + bMag) hmlLe hosLen
          (by rw [ht1Len]; simpa [ha1, hb1, aMag, bMag] using htn1Le)
          (by simpa [ha1, hb1, aMag, bMag] using hsumVal) haNegBv hm1Re
          (hFail0 oXs tXs' m1 rfl ht1Len (by framecalc)) ?_
        intro oXs' m2 ho2Len hm2 hwf hdec
        refine hQ 1#64 oXs' tXs' m2 (Or.inr rfl) ho2Len ht1Len (by framecalc) (fun _ => ⟨hwf, ?_⟩)
        rw [hdec, haDec, hbDec]
        change (if aneg = 0#64 then Int.ofNat (aMag + bMag) else -Int.ofNat (aMag + bMag)) =
          (if aneg.toNat = 0 then Int.ofNat aMag else -Int.ofNat aMag) +
          (if bneg.toNat = 0 then Int.ofNat bMag else -Int.ofNat bMag)
        rw [← hsame]
        rcases haNegBv with h0 | h1
        · simp [h0]
        · simp [h1]; omega
    · tactic =>
        -- Case `aneg != bneg`: `bn_cmp`
        have hdiff : aneg ≠ bneg := by rw [← ha0, ← hb0]; assumption
        have hmCmp : (array64 (a + (2 : BitVec 64) * (8 : BitVec 64)) (aXs.drop 2) ⋆
            array64 (b + (2 : BitVec 64) * (8 : BitVec 64)) (bXs.drop 2) ⋆
            (array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2) ⋆ array64 out oXs ⋆
              array64 tmp0 tXs ⋆ R)) m := by
          have h1 : (array64 a aXs ⋆ array64 b bXs ⋆ (array64 out oXs ⋆ array64 tmp0 tXs ⋆ R)) m :=
            by
            framecalc
          rw [sbnSlot_split2 a aXs (by omega), sbnSlot_split2 b bXs (by omega)] at h1
          have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
          rw [h16]; clear hm; framecalc
        clear hm
        apply wp_call_of_spec; apply hCmp
        dsimp only [bnCmpSpec, vals, Tup.map, Arg.val]
        refine ⟨aXs.drop 2, bXs.drop 2,
          array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2) ⋆ array64 out oXs ⋆ array64 tmp0 tXs ⋆ R,
          by simp [ha1]; omega, by simp [hb1]; omega, hmCmp, ?_⟩
        sym =>
          fsteps_nogrp
          · tactic =>
              -- `cmp == 0`
              rename_i m1 o1 o1Eq ho1 hm1 m2 o2 o2Eq ho2 hm2
              have heqMag : aMag = bMag := by
                have h : cmpResult64 (limbsVal ((aXs.drop 2).take (aXs[8 / 8]'(by omega)).toNat))
                    (limbsVal ((bXs.drop 2).take (bXs[8 / 8]'(by omega)).toNat)) = 0#64 := by
                      assumption
                rw [ha1, hb1] at h; exact (cmpResult64_eq0_eq aMag bMag).mp h
              have ho2Eq : o2 = (oXs.set 0 0#64).set 1 0#64 := by rw [o2Eq, o1Eq]
              have hm2Re : (array64 a aXs ⋆ array64 b bXs ⋆ array64 out o2 ⋆
                  array64 tmp0 tXs ⋆ R) m2 := by
                have h1 : ((array64 a (aXs.take 2) ⋆ array64 (a + 16#64) (aXs.drop 2)) ⋆
                    (array64 b (bXs.take 2) ⋆ array64 (b + 16#64) (bXs.drop 2)) ⋆
                    (array64 out o2 ⋆ array64 tmp0 tXs ⋆ R)) m2 := by
                  have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
                  rw [h16] at hm2; framecalc
                rw [← sbnSlot_split2 a aXs (by omega), ← sbnSlot_split2 b bXs (by omega)] at h1
                clear hm2; framecalc
              have ⟨hwf, hdec⟩ := sbnSlotWf_zero_write oXs maxLimbs.toNat (by omega)
              refine hQ 1#64 o2 tXs m2 (Or.inr rfl) (by omega) rfl hm2Re (fun _ => ⟨by
                rwa [ho2Eq], ?_⟩)
              rw [ho2Eq, hdec, haDec, hbDec]
              change 0 = (if aneg.toNat = 0 then Int.ofNat aMag else -Int.ofNat aMag) +
                (if bneg.toNat = 0 then Int.ofNat bMag else -Int.ofNat bMag)
              rw [heqMag]
              rcases haNegBv with h0 | h1 <;> rcases hbNegBv with h2 | h3
              · exact absurd (h0.trans h2.symm) hdiff
              · simp only [h0, h3, BitVec.toNat_ofNat, ↓reduceIte]; omega
              · simp only [h1, h2, BitVec.toNat_ofNat, ↓reduceIte]; omega
              · exact absurd (h1.trans h3.symm) hdiff
          · tactic =>
              -- `cmp > 0`: `aMag > bMag`, call `bn_sub(a+2, an, b+2, bn, tmp0)`
              have hgtMag : bMag < aMag := by
                have h : (0#64 : BitVec 64).slt
                    (cmpResult64 (limbsVal ((aXs.drop 2).take (aXs[8 / 8]'(by omega)).toNat))
                      (limbsVal ((bXs.drop 2).take (bXs[8 / 8]'(by omega)).toNat))) = true := by
                  assumption
                rw [ha1, hb1] at h; exact (cmpResult64_gt0_iff aMag bMag).mp h
              apply wp_call_of_spec; apply hSub
              dsimp only [bnSubSpec, vals, Tup.map, Arg.val]
              refine ⟨aXs.drop 2, bXs.drop 2, tXs,
                array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2) ⋆ array64 out oXs ⋆ R,
                by simp [ha1]; omega, by simp [hb1]; omega, by simp [ha1]; omega,
                by simp [ha1, hb1]; exact Nat.le_of_lt hgtMag, by framecalc, ?_⟩
              intro tXs' m1 ht1Len htn1Le hdiffVal hm1
              have hm1Re : (array64 out oXs ⋆ array64 tmp0 tXs' ⋆
                  (array64 a aXs ⋆ array64 b bXs ⋆ R)) m1 := by
                have h1 : ((array64 a (aXs.take 2) ⋆ array64 (a + 16#64) (aXs.drop 2)) ⋆
                    (array64 b (bXs.take 2) ⋆ array64 (b + 16#64) (bXs.drop 2)) ⋆
                    (array64 out oXs ⋆ array64 tmp0 tXs' ⋆ R)) m1 := by
                  have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
                  rw [h16] at hm1; framecalc
                rw [← sbnSlot_split2 a aXs (by omega), ← sbnSlot_split2 b bXs (by omega)] at h1
                clear hm1; framecalc
              rw [ha0, ha1, hb1]
              refine sbn_write_res_wp hCopy (val := aMag - bMag) hmlLe hosLen
                (by rw [ht1Len]; simpa [ha1, hb1, aMag, bMag] using htn1Le)
                (by simpa [ha1, hb1, aMag, bMag] using hdiffVal) haNegBv hm1Re
                (hFail0 oXs tXs' m1 rfl ht1Len (by framecalc)) ?_
              intro oXs' m2 ho2Len hm2 hwf hdec
              refine hQ 1#64 oXs' tXs' m2 (Or.inr rfl) ho2Len ht1Len (by framecalc) (fun _ =>
                ⟨hwf, ?_⟩)
              rw [hdec, haDec, hbDec]
              change (if aneg = 0#64 then Int.ofNat (aMag - bMag) else -Int.ofNat (aMag - bMag)) =
                (if aneg.toNat = 0 then Int.ofNat aMag else -Int.ofNat aMag) +
                (if bneg.toNat = 0 then Int.ofNat bMag else -Int.ofNat bMag)
              rcases haNegBv with h0 | h1 <;> rcases hbNegBv with h2 | h3
              · exact absurd (h0.trans h2.symm) hdiff
              · simp only [h0, h3, BitVec.toNat_ofNat, ↓reduceIte,
                  Int.ofNat_eq_natCast]; omega
              · simp only [h1, h2, BitVec.toNat_ofNat, ↓reduceIte,
                  show (1#64 : BitVec 64) ≠ 0#64 by decide,
                  Int.ofNat_eq_natCast]; omega
              · exact absurd (h1.trans h3.symm) hdiff
          · tactic =>
              -- `cmp < 0`: `aMag < bMag`, call `bn_sub(b+2, bn, a+2, an, tmp0)`
              have hltMag : aMag < bMag := by
                have hne : cmpResult64 (limbsVal ((aXs.drop 2).take (aXs[8 / 8]'(by omega)).toNat))
                    (limbsVal ((bXs.drop 2).take (bXs[8 / 8]'(by omega)).toNat)) ≠ 0#64 := by
                      assumption
                have hng : (0#64 : BitVec 64).slt
                    (cmpResult64 (limbsVal ((aXs.drop 2).take (aXs[8 / 8]'(by omega)).toNat))
                      (limbsVal ((bXs.drop 2).take (bXs[8 / 8]'(by omega)).toNat))) = false := by
                  assumption
                rw [ha1, hb1] at hne hng
                have h1 : aMag ≠ bMag := fun he => hne ((cmpResult64_eq0_eq aMag bMag).mpr he)
                have h2 : ¬ bMag < aMag := fun hg => by
                  have ht := (cmpResult64_gt0_iff aMag bMag).mpr hg
                  rw [hng] at ht; exact Bool.false_ne_true ht
                omega
              apply wp_call_of_spec; apply hSub
              dsimp only [bnSubSpec, vals, Tup.map, Arg.val]
              refine ⟨bXs.drop 2, aXs.drop 2, tXs,
                array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2) ⋆ array64 out oXs ⋆ R,
                by simp [hb1]; omega, by simp [ha1]; omega, by simp [hb1]; omega,
                by simp [ha1, hb1]; exact Nat.le_of_lt hltMag, by framecalc, ?_⟩
              intro tXs' m1 ht1Len htn1Le hdiffVal hm1
              have hm1Re : (array64 out oXs ⋆ array64 tmp0 tXs' ⋆
                  (array64 a aXs ⋆ array64 b bXs ⋆ R)) m1 := by
                have h1 : ((array64 a (aXs.take 2) ⋆ array64 (a + 16#64) (aXs.drop 2)) ⋆
                    (array64 b (bXs.take 2) ⋆ array64 (b + 16#64) (bXs.drop 2)) ⋆
                    (array64 out oXs ⋆ array64 tmp0 tXs' ⋆ R)) m1 := by
                  have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
                  rw [h16] at hm1; framecalc
                rw [← sbnSlot_split2 a aXs (by omega), ← sbnSlot_split2 b bXs (by omega)] at h1
                clear hm1; framecalc
              rw [hb0, ha1, hb1]
              refine sbn_write_res_wp hCopy (val := bMag - aMag) hmlLe hosLen
                (by rw [ht1Len]; simpa [ha1, hb1, aMag, bMag] using htn1Le)
                (by simpa [ha1, hb1, aMag, bMag] using hdiffVal) hbNegBv hm1Re
                (hFail0 oXs tXs' m1 rfl ht1Len (by framecalc)) ?_
              intro oXs' m2 ho2Len hm2 hwf hdec
              refine hQ 1#64 oXs' tXs' m2 (Or.inr rfl) ho2Len ht1Len (by framecalc) (fun _ =>
                ⟨hwf, ?_⟩)
              rw [hdec, haDec, hbDec]
              change (if bneg = 0#64 then Int.ofNat (bMag - aMag) else -Int.ofNat (bMag - aMag)) =
                (if aneg.toNat = 0 then Int.ofNat aMag else -Int.ofNat aMag) +
                (if bneg.toNat = 0 then Int.ofNat bMag else -Int.ofNat bMag)
              rcases haNegBv with h0 | h1 <;> rcases hbNegBv with h2 | h3
              · exact absurd (h0.trans h2.symm) hdiff
              · simp only [h0, h3, BitVec.toNat_ofNat, ↓reduceIte,
                  show (1#64 : BitVec 64) ≠ 0#64 by decide,
                  Int.ofNat_eq_natCast]; omega
              · simp only [h1, h2, BitVec.toNat_ofNat, ↓reduceIte,
                  Int.ofNat_eq_natCast]; omega
              · exact absurd (h1.trans h3.symm) hdiff

/-! ## 4. `sbn_mul_acc_wp`, `sbn_finish_wp`, `sbn_finish_mod_wp` -/

private theorem bv01_of_toNat {x : BitVec 64} (h : x.toNat = 0 ∨ x.toNat = 1) :
    x = 0#64 ∨ x = 1#64 := by
  rcases h with h0 | h1
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (BitVec.eq_of_toNat_eq h1)

private theorem sbn_mul_acc_split_wa {acc wSlot aSlot tmp0 tmp1 : BitVec 64}
    {accXs wXs aXs t0Xs t1Xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hwLen : 2 ≤ wXs.length) (haLen : 2 ≤ aXs.length)
    (hm : (array64 acc accXs ⋆ array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
      array64 tmp0 t0Xs ⋆ array64 tmp1 t1Xs ⋆ R) m) :
    (array64 (wSlot + (2 : BitVec 64) * (8 : BitVec 64)) (wXs.drop 2) ⋆
      array64 (aSlot + (2 : BitVec 64) * (8 : BitVec 64)) (aXs.drop 2) ⋆
      array64 tmp0 t0Xs ⋆
      (array64 wSlot (wXs.take 2) ⋆ array64 aSlot (aXs.take 2) ⋆ array64 acc accXs ⋆
        array64 tmp1 t1Xs ⋆ R)) m := by
  have h1 : (array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
      (array64 acc accXs ⋆ array64 tmp0 t0Xs ⋆ array64 tmp1 t1Xs ⋆ R)) m := by framecalc
  rw [sbnSlot_split2 wSlot wXs hwLen, sbnSlot_split2 aSlot aXs haLen] at h1
  have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
  rw [h16]; clear hm; framecalc

private theorem sbn_mul_acc_rejoin_wa {acc wSlot aSlot tmp0 tmp1 : BitVec 64}
    {accXs wXs aXs t0Xs' t1Xs : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hwLen : 2 ≤ wXs.length) (haLen : 2 ≤ aXs.length)
    (hm1 : (array64 (wSlot + (2 : BitVec 64) * (8 : BitVec 64)) (wXs.drop 2) ⋆
      array64 (aSlot + (2 : BitVec 64) * (8 : BitVec 64)) (aXs.drop 2) ⋆
      array64 tmp0 t0Xs' ⋆
      (array64 wSlot (wXs.take 2) ⋆ array64 aSlot (aXs.take 2) ⋆ array64 acc accXs ⋆
        array64 tmp1 t1Xs ⋆ R)) m1) :
    (array64 acc accXs ⋆ array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
      array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs ⋆ R) m1 := by
  have h1 : ((array64 wSlot (wXs.take 2) ⋆ array64 (wSlot + 16#64) (wXs.drop 2)) ⋆
      (array64 aSlot (aXs.take 2) ⋆ array64 (aSlot + 16#64) (aXs.drop 2)) ⋆
      (array64 acc accXs ⋆ array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs ⋆ R)) m1 := by
    have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
    rw [h16] at hm1; framecalc
  rw [← sbnSlot_split2 wSlot wXs hwLen, ← sbnSlot_split2 aSlot aXs haLen] at h1
  clear hm1; framecalc

/-- WP soundness of `sbn_mul_acc(acc_slot, w_slot, a_slot, tmp0, tmp1, cap)`. -/
public theorem sbn_mul_acc_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hAdd : Γ.Has "bn_add" bnAddSpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec) :
    ∀ xs m Q X, sbnMulAccSpec xs m Q X → Func.wp Γ sbn_mul_acc_body xs m Q X := by
  rintro ⟨acc, wSlot, aSlot, tmp0, tmp1, cap, ⟨⟩⟩ m Q X
    ⟨accXs, wXs, aXs, t0Xs, t1Xs, maxLimbs, R, hmlPos, hmlLe, hcapEq,
      hAccWf, hWWf, hAWf, ht0Len, ht1Len, haccLt, hwLt, haLt, ht0Lt, ht1Lt, hm, hQ⟩
  have ⟨hwNeg01, hwLenLe, hwBlen, hwZ, _, hwDec⟩ := decodeSbnAt_eq_of_wf wXs maxLimbs hWWf
  have ⟨haNeg01, haLenLe, haBlen, haZ, _, haDec⟩ := decodeSbnAt_eq_of_wf aXs maxLimbs hAWf
  rcases hAccWf with ⟨hAccLen, hpnLe, hnnLe⟩
  let wneg := wXs.getD 0 0#64
  let wn := wXs.getD 1 0#64
  let aneg := aXs.getD 0 0#64
  let an := aXs.getD 1 0#64
  let wMag := limbsVal ((wXs.drop 2).take wn.toNat)
  let aMag := limbsVal ((aXs.drop 2).take an.toNat)
  have hwLenLe' : wn.toNat ≤ maxLimbs := hwLenLe
  have haLenLe' : an.toNat ≤ maxLimbs := haLenLe
  have hw0 : wXs[0]'(by omega) = wneg := by simp [wneg, List.getD_eq_getElem?_getD,
    show 0 < wXs.length by omega]
  have hw1 : wXs[8 / 8]'(by omega) = wn := by simp [wn, List.getD_eq_getElem?_getD,
    show 1 < wXs.length by omega]
  have ha0 : aXs[0]'(by omega) = aneg := by simp [aneg, List.getD_eq_getElem?_getD,
    show 0 < aXs.length by omega]
  have ha1 : aXs[8 / 8]'(by omega) = an := by simp [an, List.getD_eq_getElem?_getD,
    show 1 < aXs.length by omega]
  have hwNegBv : wneg = 0#64 ∨ wneg = 1#64 := bv01_of_toNat hwNeg01
  have haNegBv : aneg = 0#64 ∨ aneg = 1#64 := bv01_of_toNat haNeg01
  have hFail0 : ∀ (acc' t0' t1' : List (BitVec 64)) (m' : Mem 64),
      acc'.length = accXs.length → t0'.length = t0Xs.length → t1'.length = t1Xs.length →
      (array64 acc acc' ⋆ array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ R) m' → Q (0#64, ()) m' :=
    fun a' t0' t1' m' hal ht0l ht1l hm' =>
      hQ 0#64 a' t0' t1' m' (Or.inl rfl) hal ht0l ht1l hm' (fun h => absurd h (by decide))
  unfold Func.wp sbn_mul_acc_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have hwn0 : wn = 0#64 := by rw [← hw1]; assumption
        have hwv0 : decodeSbnAt wXs 0 = 0 := by
          rw [hwDec]; change (if wneg.toNat = 0 then Int.ofNat (limbsVal
            ((wXs.drop 2).take wn.toNat))
            else -Int.ofNat (limbsVal ((wXs.drop 2).take wn.toNat))) = 0
          rw [hwn0]; simp
        refine hQ 1#64 accXs t0Xs t1Xs m (Or.inr rfl) rfl rfl rfl hm (fun _ => ?_)
        rw [hwv0, Int.zero_mul, Int.add_zero]
        exact ⟨⟨hAccLen, hpnLe, hnnLe⟩, rfl⟩
    · tactic =>
        have han0 : an = 0#64 := by rw [← ha1]; assumption
        have hav0 : decodeSbnAt aXs 0 = 0 := by
          rw [haDec]; change (if aneg.toNat = 0 then Int.ofNat (limbsVal
            ((aXs.drop 2).take an.toNat))
            else -Int.ofNat (limbsVal ((aXs.drop 2).take an.toNat))) = 0
          rw [han0]; simp
        refine hQ 1#64 accXs t0Xs t1Xs m (Or.inr rfl) rfl rfl rfl hm (fun _ => ?_)
        rw [hav0, Int.mul_zero, Int.add_zero]
        exact ⟨⟨hAccLen, hpnLe, hnnLe⟩, rfl⟩
    · tactic =>
        have hwaLe : wn.toNat + an.toNat ≤ cap.toNat := by omega
        have hmMul := sbn_mul_acc_split_wa (by omega) (by omega) hm
        apply wp_call_of_spec; apply hMul
        dsimp only [bnMulSpec, vals, Tup.map, Arg.val]
        refine ⟨wXs.drop 2, aXs.drop 2, t0Xs,
          array64 wSlot (wXs.take 2) ⋆ array64 aSlot (aXs.take 2) ⋆ array64 acc accXs ⋆
            array64 tmp1 t1Xs ⋆ R,
          by simp [hw1]; omega, by simp [ha1]; omega, by simp [hw1, ha1]; omega,
          by simp [hw1, ha1]; omega, hmMul, ?_⟩
        intro t0Xs' m1 ht0'Len hpnLeT0 hprodVal hm1
        have hm1Re := sbn_mul_acc_rejoin_wa (by omega) (by omega) hm1
        clear hm1
        let pn := limbLenNat (wMag * aMag)
        have hpnEq : limbLenNat (limbsVal ((wXs.drop 2).take (wXs[8 / 8]'(by omega)).toNat) *
            limbsVal ((aXs.drop 2).take (aXs[8 / 8]'(by omega)).toNat)) = pn := by
          simp [pn, hw1, ha1, wMag, aMag]
        have hpnLeCap : pn ≤ cap.toNat := by
          have h1 : wMag < 2 ^ (64 * wn.toNat) := by
            have := limbsVal_lt_pow ((wXs.drop 2).take wn.toNat)
            rwa [List.length_take_of_le (show wn.toNat ≤ (wXs.drop 2).length by
              simp; omega)] at this
          have h2 : aMag < 2 ^ (64 * an.toNat) := by
            have := limbsVal_lt_pow ((aXs.drop 2).take an.toNat)
            rwa [List.length_take_of_le (show an.toNat ≤ (aXs.drop 2).length by
              simp; omega)] at this
          have h3 : wMag * aMag < 2 ^ (64 * (wn.toNat + an.toNat)) := by
            rw [Nat.mul_add, Nat.pow_add]; exact Nat.mul_lt_mul'' h1 h2
          exact Nat.le_trans (limbLenNat_le_of_lt_pow_lia h3) hwaLe
        have hpnNat : (BitVec.ofNat 64 pn).toNat = pn := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hpnEq] at hpnLeT0 hprodVal ⊢
        sym =>
          fsteps_nogrp
          · tactic =>
              have h0 : BitVec.ofNat 64 pn = 0#64 := by assumption
              have hpn0 : pn = 0 := by have := congrArg BitVec.toNat h0; simpa [hpnNat] using this
              have hmul0 : wMag * aMag = 0 := by
                cases h : wMag * aMag with
                | zero => rfl
                | succ k =>
                  have hpos := limbLenNat_pos_iff.mpr (Nat.zero_lt_succ k)
                  have hpn0' : limbLenNat (k + 1) = 0 := by simpa [pn, h] using hpn0
                  exact absurd hpn0' (Nat.ne_of_gt hpos)
              have hprodInt : decodeSbnAt wXs 0 * decodeSbnAt aXs 0 = 0 := by
                rw [hwDec, haDec]
                change (if wneg.toNat = 0 then Int.ofNat wMag else -Int.ofNat wMag) *
                  (if aneg.toNat = 0 then Int.ofNat aMag else -Int.ofNat aMag) = 0
                have hzm : Int.ofNat wMag * Int.ofNat aMag = 0 := by
                  change Int.ofNat (wMag * aMag) = 0; rw [hmul0]; rfl
                have h0t : (0#64 : BitVec 64).toNat = 0 := rfl
                have h1t : (1#64 : BitVec 64).toNat = 1 := rfl
                rcases hwNegBv with h | h <;> rcases haNegBv with h' | h' <;>
                  simp only [h, h', h0t, h1t, Nat.one_ne_zero, ↓reduceIte,
                    Int.neg_mul, Int.mul_neg, hzm, Int.neg_zero]
              refine hQ 1#64 accXs t0Xs' t1Xs m1 (Or.inr rfl) rfl ht0'Len rfl hm1Re (fun _ => ?_)
              rw [hprodInt, Int.add_zero]
              exact ⟨⟨hAccLen, hpnLe, hnnLe⟩, rfl⟩
          · tactic =>
              -- `pn ≠ 0`: dispatch on `is_neg = wneg ^ aneg` into pos (`dst_off = 0`) or neg
              -- (`dst_off = cap + 1`)
              let pLen0 := accXs[0]'(by omega)
              let pBody0 := (accXs.drop 1).take cap.toNat
              let nLen0 := accXs[cap.toNat + 1]'(by omega)
              let nBody0 := (accXs.drop (cap.toNat + 2)).take cap.toNat
              let tail0 := accXs.drop (2 * (cap.toNat + 1))
              have hpBLen : pBody0.length = cap.toNat := by simp [pBody0]; omega
              have hnBLen : nBody0.length = cap.toNat := by simp [nBody0]; omega
              have hpLenEq : pLen0 = accXs.getD 0 0#64 := by
                simp [pLen0, List.getD_eq_getElem?_getD, show 0 < accXs.length by omega]
              have hnLenEq : nLen0 = accXs.getD (cap.toNat + 1) 0#64 := by
                simp [nLen0, List.getD_eq_getElem?_getD, show cap.toNat + 1 < accXs.length by omega]
              have hAccVal0 : accBnVal accXs 0 cap.toNat =
                  Int.ofNat (limbsVal (pBody0.take pLen0.toNat)) -
                    Int.ofNat (limbsVal (nBody0.take nLen0.toNat)) := by
                unfold accBnVal
                have hpLe : pLen0.toNat ≤ cap.toNat := by rw [hpLenEq]; exact hpnLe
                have hnLe : nLen0.toNat ≤ cap.toNat := by
                  rw [hnLenEq]; simpa only [Nat.zero_add] using hnnLe
                dsimp only [pBody0, nBody0]
                simp only [Nat.zero_add]
                rw [← hpLenEq, ← hnLenEq, List.take_take, List.take_take,
                  Nat.min_eq_left hpLe, Nat.min_eq_left hnLe]
              refine wp_join_tup _ _ (fun ⟨doff, ()⟩ m2 => m2 = m1 ∧
                doff = if (wneg ^^^ aneg) = 0#64 then 0#64 else cap + 1#64) ?_ ?_
              · rintro ⟨doff, ⟨⟩⟩ m2 ⟨hm2, hdoff⟩
                subst hm2
                by_cases hposSign : (wneg ^^^ aneg) = 0#64
                · -- Positive product: add into `pos` side (`doff = 0`)
                  have hdoff0 : doff = 0#64 := by simp [hdoff, hposSign]
                  rw [hdoff0]
                  have hprodPos : decodeSbnAt wXs 0 * decodeSbnAt aXs 0 = Int.ofNat (wMag * aMag) :=
                    by
                    rw [hwDec, haDec]
                    change (if wneg.toNat = 0 then Int.ofNat wMag else -Int.ofNat wMag) *
                      (if aneg.toNat = 0 then Int.ofNat aMag else -Int.ofNat aMag) =
                        Int.ofNat (wMag * aMag)
                    have hmEq : Int.ofNat wMag * Int.ofNat aMag = Int.ofNat (wMag * aMag) := rfl
                    have h0t : (0#64 : BitVec 64).toNat = 0 := rfl
                    have h1t : (1#64 : BitVec 64).toNat = 1 := rfl
                    rcases hwNegBv with h0 | h1 <;> rcases haNegBv with h2 | h3
                    · simp only [h0, h2, h0t, ↓reduceIte, hmEq]
                    · exfalso; rw [h0, h3] at hposSign; exact absurd hposSign (by decide)
                    · exfalso; rw [h1, h2] at hposSign; exact absurd hposSign (by decide)
                    · simp only [h1, h3, h1t, Nat.one_ne_zero, ↓reduceIte,
                        Int.neg_mul, Int.mul_neg, Int.neg_neg, hmEq]
                  sym =>
                    fsteps
                    · tactic =>
                        have hAccSplit : (cell64 acc pLen0 ⋆ array64 (acc + 8#64) pBody0 ⋆
                            cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen0 ⋆
                            array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2))) nBody0 ⋆
                            array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail0 ⋆
                            (array64 wSlot wXs ⋆ array64 aSlot aXs ⋆ array64 tmp0 t0Xs' ⋆
                              array64 tmp1 t1Xs ⋆ R)) m2 := by
                          have h1 : (array64 acc accXs ⋆ (array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
                              array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs ⋆ R)) m2 := by framecalc
                          rw [accBn_split acc accXs cap.toNat (by
                            omega)] at h1; clear hm1Re; framecalc
                        clear hm1Re
                        have haddr8 : acc + 0#64 * (8 : BitVec 64) + (1 : BitVec 64) *
                          (8 : BitVec 64) =
                            acc + 8#64 := by bv_omega
                        have hp0 : accXs[0 / 8]'(by omega) = pLen0 := rfl
                        have hp0Le : pLen0.toNat ≤ cap.toNat := by rw [hpLenEq]; exact hpnLe
                        apply wp_call_of_spec; apply hAdd
                        dsimp only [bnAddSpec, vals, Tup.map, Arg.val]
                        rw [haddr8, hp0]
                        refine ⟨pBody0, t0Xs', t1Xs,
                          cell64 acc pLen0 ⋆ cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat +
                            1))) nLen0 ⋆
                            array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2))) nBody0 ⋆
                            array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail0 ⋆
                            array64 wSlot wXs ⋆ array64 aSlot aXs ⋆ R,
                          by rw [hpBLen]; exact hp0Le, by rw [hpnNat, ht0'Len]; exact hpnLeT0,
                          by omega, by rw [hpnNat]; omega,
                          by framecalc, ?_⟩
                        intro t1Xs' m2 ht1'Len hrnLeT1 hsumP hm2
                        let pSum := limbsVal (pBody0.take pLen0.toNat) + wMag * aMag
                        have hpSumEq : limbsVal (pBody0.take pLen0.toNat) +
                            limbsVal (t0Xs'.take (BitVec.ofNat 64 pn).toNat) = pSum := by
                          rw [hpnNat, show limbsVal (t0Xs'.take pn) = wMag * aMag by
                            simpa [hw1, ha1, wMag, aMag] using hprodVal]
                        rw [hpSumEq] at hrnLeT1 hsumP ⊢
                        have hm2Re : (array64 acc accXs ⋆ array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
                            array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs' ⋆ R) m2 := by
                          have h1 : ((cell64 acc pLen0 ⋆ array64 (acc + 8#64) pBody0 ⋆
                              cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen0 ⋆
                              array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2))) nBody0 ⋆
                              array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail0) ⋆
                              (array64 wSlot wXs ⋆ array64 aSlot aXs ⋆ array64 tmp0 t0Xs' ⋆
                                array64 tmp1 t1Xs' ⋆ R)) m2 := by framecalc
                          rw [← accBn_split acc accXs cap.toNat (by
                            omega)] at h1; clear hm2; framecalc
                        sym =>
                          fsteps_nogrp
                          · tactic => exact hFail0 accXs t0Xs' t1Xs' m2 rfl ht0'Len ht1'Len hm2Re
                          · tactic =>
                              have hrnLt64 : limbLenNat pSum < 2 ^ 64 := by omega
                              have hrnLeCap : limbLenNat pSum ≤ cap.toNat := by
                                have h : ¬ cap.toNat < (BitVec.ofNat 64 (limbLenNat pSum)).toNat :=
                                  by
                                  assumption
                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrnLt64] at h; omega
                              have hrnNat : (BitVec.ofNat 64 (limbLenNat pSum)).toNat =
                                limbLenNat pSum := by
                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrnLt64]
                              apply wp_call_of_spec; apply hCopy
                              dsimp only [bnCopySpec, vals, Tup.map, Arg.val]
                              rw [haddr8]
                              refine ⟨pBody0, t1Xs',
                                cell64 acc pLen0 ⋆
                                  cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen0 ⋆
                                  array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2))) nBody0 ⋆
                                  array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat +
                                    1)))) tail0 ⋆
                                  array64 wSlot wXs ⋆ array64 aSlot aXs ⋆ array64 tmp0 t0Xs' ⋆ R,
                                by rw [hpBLen, hrnNat]; exact hrnLeCap,
                                by rw [hrnNat, ht1'Len]; exact hrnLeT1,
                                by clear hm2Re; framecalc, ?_⟩
                              intro m3 hm3
                              clear hm2 hm2Re
                              sym =>
                                fsteps
                                · tactic =>
                                    rename_i m4 pk pkEq hpk hm4
                                    let pBody' := t1Xs'.take (limbLenNat pSum) ++
                                      pBody0.drop (limbLenNat pSum)
                                    let accXs' := BitVec.ofNat 64 (limbLenNat pSum) :: pBody' ++
                                      nLen0 :: nBody0 ++ tail0
                                    have hpkEq' : pk = pBody' := by rw [pkEq, hrnNat]
                                    have hpB'Len : pBody'.length = cap.toNat := by
                                      simp [pBody', hpBLen]; omega
                                    have hm4Re : (array64 acc accXs' ⋆ array64 wSlot wXs ⋆
                                      array64 aSlot aXs ⋆
                                        array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs' ⋆ R) m4 := by
                                      have h1 : ((cell64 acc (BitVec.ofNat 64 (limbLenNat pSum)) ⋆
                                          array64 (acc + 8#64) pBody' ⋆
                                          cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat +
                                            1))) nLen0 ⋆
                                          array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat +
                                            2))) nBody0 ⋆
                                          array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat +
                                            1)))) tail0) ⋆
                                          (array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
                                            array64 tmp0 t0Xs' ⋆
                                            array64 tmp1 t1Xs' ⋆ R)) m4 := by
                                        rw [hpkEq'] at hm4; framecalc
                                      rw [accBn_join acc _ nLen0 pBody' nBody0 tail0 cap.toNat
                                        hpB'Len hnBLen] at h1
                                      clear hm4; framecalc
                                    have hn0Le : nLen0.toNat ≤ cap.toNat := by
                                      rw [hnLenEq]; simpa only [Nat.zero_add] using hnnLe
                                    refine hQ 1#64 accXs' t0Xs' t1Xs' m4 (Or.inr rfl)
                                      (by simp [accXs', hpB'Len, hnBLen, tail0]; omega)
                                      ht0'Len ht1'Len hm4Re (fun _ => ⟨?_, ?_⟩)
                                    · exact accBnWf_of_parts _ nLen0 pBody' nBody0 tail0 cap.toNat
                                        hpB'Len hnBLen (by rw [hrnNat]; exact hrnLeCap) hn0Le
                                    · rw [accBnVal_of_parts _ nLen0 pBody' nBody0 tail0 cap.toNat
                                        hpB'Len hnBLen (by rw [hrnNat]; exact hrnLeCap) hn0Le,
                                        hrnNat, hAccVal0, hprodPos]
                                      have ht : pBody'.take (limbLenNat pSum) =
                                        t1Xs'.take (limbLenNat pSum) := by
                                        dsimp only [pBody']
                                        rw [List.take_append_of_le_length
                                          (by rw [List.length_take_of_le (by
                                            omega)]; exact Nat.le_refl _),
                                          List.take_take, Nat.min_self]
                                      rw [ht, hsumP]; dsimp only [pSum]
                                      simp only [Int.ofNat_eq_natCast]; omega
                · -- Negative product: add into `neg` side (`doff = cap + 1`)
                  have hdoffN : doff = cap + 1#64 := by simp [hdoff, hposSign]
                  rw [hdoffN]
                  have hprodNeg : decodeSbnAt wXs 0 * decodeSbnAt aXs 0 = -Int.ofNat (wMag *
                    aMag) := by
                    rw [hwDec, haDec]
                    change (if wneg.toNat = 0 then Int.ofNat wMag else -Int.ofNat wMag) *
                      (if aneg.toNat = 0 then Int.ofNat aMag else -Int.ofNat aMag) =
                        -Int.ofNat (wMag * aMag)
                    have hmEq : Int.ofNat wMag * Int.ofNat aMag = Int.ofNat (wMag * aMag) := rfl
                    have h0t : (0#64 : BitVec 64).toNat = 0 := rfl
                    have h1t : (1#64 : BitVec 64).toNat = 1 := rfl
                    rcases hwNegBv with h0 | h1 <;> rcases haNegBv with h2 | h3
                    · exfalso; apply hposSign; rw [h0, h2]; rfl
                    · simp only [h0, h3, h0t, h1t, Nat.one_ne_zero, ↓reduceIte,
                        Int.mul_neg, hmEq]
                    · simp only [h1, h2, h0t, h1t, Nat.one_ne_zero, ↓reduceIte,
                        Int.neg_mul, hmEq]
                    · exfalso; apply hposSign; rw [h1, h3]; rfl
                  have haddrN : acc + (cap + 1#64) * (8 : BitVec 64) =
                      acc + BitVec.ofNat 64 (8 * (cap.toNat + 1)) := by
                    congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
                  have haddrN2 : acc + (cap + 1#64) * (8 : BitVec 64) + (1 : BitVec 64) *
                    (8 : BitVec 64) =
                      acc + BitVec.ofNat 64 (8 * (cap.toNat + 2)) := by
                    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
                  sym =>
                    fsteps
                    · tactic =>
                        have hAccSplit : (cell64 acc pLen0 ⋆ array64 (acc + 8#64) pBody0 ⋆
                            cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen0 ⋆
                            array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2))) nBody0 ⋆
                            array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail0 ⋆
                            (array64 wSlot wXs ⋆ array64 aSlot aXs ⋆ array64 tmp0 t0Xs' ⋆
                              array64 tmp1 t1Xs ⋆ R)) m2 := by
                          have h1 : (array64 acc accXs ⋆ (array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
                              array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs ⋆ R)) m2 := by framecalc
                          rw [accBn_split acc accXs cap.toNat (by
                            omega)] at h1; clear hm1Re; framecalc
                        clear hm1Re
                        apply wp_call_of_spec; apply hAdd
                        dsimp only [bnAddSpec, vals, Tup.map, Arg.val]
                        rw [haddrN2]
                        have hdnEq : accXs[((cap + 1#64) * 8#64).toNat / 8]'(by bv_omega) = nLen0 :=
                          by
                          have hidx : ((cap + 1#64) * 8#64).toNat / 8 = cap.toNat + 1 := by bv_omega
                          simp only [hidx]; rfl
                        have hn0Le : nLen0.toNat ≤ cap.toNat := by
                          rw [hnLenEq]; simpa only [Nat.zero_add] using hnnLe
                        rw [hdnEq]
                        refine ⟨nBody0, t0Xs', t1Xs,
                          cell64 acc pLen0 ⋆ array64 (acc + 8#64) pBody0 ⋆
                            cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen0 ⋆
                            array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail0 ⋆
                            array64 wSlot wXs ⋆ array64 aSlot aXs ⋆ R,
                          by rw [hnBLen]; exact hn0Le, by rw [hpnNat, ht0'Len]; exact hpnLeT0,
                          by omega, by rw [hpnNat]; omega,
                          by framecalc, ?_⟩
                        intro t1Xs' m2 ht1'Len hrnLeT1 hsumN hm2
                        let nSum := limbsVal (nBody0.take nLen0.toNat) + wMag * aMag
                        have hnSumEq : limbsVal (nBody0.take nLen0.toNat) +
                            limbsVal (t0Xs'.take (BitVec.ofNat 64 pn).toNat) = nSum := by
                          rw [hpnNat, show limbsVal (t0Xs'.take pn) = wMag * aMag by
                            simpa [hw1, ha1, wMag, aMag] using hprodVal]
                        rw [hnSumEq] at hrnLeT1 hsumN ⊢
                        have hm2Re : (array64 acc accXs ⋆ array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
                            array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs' ⋆ R) m2 := by
                          have h1 : ((cell64 acc pLen0 ⋆ array64 (acc + 8#64) pBody0 ⋆
                              cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen0 ⋆
                              array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2))) nBody0 ⋆
                              array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail0) ⋆
                              (array64 wSlot wXs ⋆ array64 aSlot aXs ⋆ array64 tmp0 t0Xs' ⋆
                                array64 tmp1 t1Xs' ⋆ R)) m2 := by framecalc
                          rw [← accBn_split acc accXs cap.toNat (by
                            omega)] at h1; clear hm2; framecalc
                        sym =>
                          fsteps_nogrp
                          · tactic => exact hFail0 accXs t0Xs' t1Xs' m2 rfl ht0'Len ht1'Len hm2Re
                          · tactic =>
                              have hrnLt64 : limbLenNat nSum < 2 ^ 64 := by omega
                              have hrnLeCap : limbLenNat nSum ≤ cap.toNat := by
                                have h : ¬ cap.toNat < (BitVec.ofNat 64 (limbLenNat nSum)).toNat :=
                                  by
                                  assumption
                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrnLt64] at h; omega
                              have hrnNat : (BitVec.ofNat 64 (limbLenNat nSum)).toNat =
                                limbLenNat nSum := by
                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrnLt64]
                              apply wp_call_of_spec; apply hCopy
                              dsimp only [bnCopySpec, vals, Tup.map, Arg.val]
                              rw [haddrN2]
                              refine ⟨nBody0, t1Xs',
                                cell64 acc pLen0 ⋆ array64 (acc + 8#64) pBody0 ⋆
                                  cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen0 ⋆
                                  array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat +
                                    1)))) tail0 ⋆
                                  array64 wSlot wXs ⋆ array64 aSlot aXs ⋆ array64 tmp0 t0Xs' ⋆ R,
                                by rw [hnBLen, hrnNat]; exact hrnLeCap,
                                by rw [hrnNat, ht1'Len]; exact hrnLeT1,
                                by clear hm2Re; framecalc, ?_⟩
                              intro m3 hm3
                              clear hm2 hm2Re
                              sym =>
                                fsteps
                                · tactic =>
                                    rename_i m4 pk pkEq hpk hm4
                                    let nBody' := t1Xs'.take (limbLenNat nSum) ++
                                      nBody0.drop (limbLenNat nSum)
                                    let accXs' := pLen0 :: pBody0 ++
                                      BitVec.ofNat 64 (limbLenNat nSum) :: nBody' ++ tail0
                                    have hpkEq' : pk = nBody' := by rw [pkEq, hrnNat]
                                    have hnB'Len : nBody'.length = cap.toNat := by
                                      simp [nBody', hnBLen]; omega
                                    have hm4Re : (array64 acc accXs' ⋆ array64 wSlot wXs ⋆
                                      array64 aSlot aXs ⋆
                                        array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs' ⋆ R) m4 := by
                                      have h1 : ((cell64 acc pLen0 ⋆ array64 (acc + 8#64) pBody0 ⋆
                                          cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1)))
                                            (BitVec.ofNat 64 (limbLenNat nSum)) ⋆
                                          array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat +
                                            2))) nBody' ⋆
                                          array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat +
                                            1)))) tail0) ⋆
                                          (array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
                                            array64 tmp0 t0Xs' ⋆
                                            array64 tmp1 t1Xs' ⋆ R)) m4 := by
                                        rw [hpkEq'] at hm4; framecalc
                                      rw [accBn_join acc pLen0 _ pBody0 nBody' tail0 cap.toNat
                                        hpBLen hnB'Len] at h1
                                      clear hm4; framecalc
                                    have hp0Le : pLen0.toNat ≤ cap.toNat := by
                                      rw [hpLenEq]; exact hpnLe
                                    refine hQ 1#64 accXs' t0Xs' t1Xs' m4 (Or.inr rfl)
                                      (by simp [accXs', hpBLen, hnB'Len, tail0]; omega)
                                      ht0'Len ht1'Len hm4Re (fun _ => ⟨?_, ?_⟩)
                                    · exact accBnWf_of_parts pLen0 _ pBody0 nBody' tail0 cap.toNat
                                        hpBLen hnB'Len hp0Le (by rw [hrnNat]; exact hrnLeCap)
                                    · rw [accBnVal_of_parts pLen0 _ pBody0 nBody' tail0 cap.toNat
                                        hpBLen hnB'Len hp0Le (by rw [hrnNat]; exact hrnLeCap),
                                        hrnNat, hAccVal0, hprodNeg]
                                      have ht : nBody'.take (limbLenNat nSum) =
                                        t1Xs'.take (limbLenNat nSum) := by
                                        dsimp only [nBody']
                                        rw [List.take_append_of_le_length
                                          (by rw [List.length_take_of_le (by
                                            omega)]; exact Nat.le_refl _),
                                          List.take_take, Nat.min_self]
                                      rw [ht, hsumN]; dsimp only [nSum]
                                      simp only [Int.ofNat_eq_natCast]; omega
              · intro Jd hJd
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have h0 : wneg ^^^ aneg = 0#64 := by rw [← hw0, ← ha0]; assumption
                      exact hJd (0#64, ()) m1 ⟨rfl, by simp [h0]⟩
                  · tactic =>
                      have hne : wneg ^^^ aneg ≠ 0#64 := by rw [← hw0, ← ha0]; assumption
                      exact hJd (cap + 1#64, ()) m1 ⟨rfl, by simp [hne]⟩

private theorem sbn_finish_mod_acc_val0 (accXs : List (BitVec 64)) (cap : BitVec 64)
    (hAccLen : 0 + 2 * (cap.toNat + 1) ≤ accXs.length)
    (hpLenLe : (accXs[0]'(by omega)).toNat ≤ cap.toNat)
    (hnLenLe : (accXs[cap.toNat + 1]'(by omega)).toNat ≤ cap.toNat) :
    accBnVal accXs 0 cap.toNat =
      Int.ofNat (limbsVal (((accXs.drop 1).take cap.toNat).take (accXs[0]'(by omega)).toNat)) -
      Int.ofNat (limbsVal (((accXs.drop (cap.toNat + 2)).take cap.toNat).take
        (accXs[cap.toNat + 1]'(by omega)).toNat)) := by
  unfold accBnVal
  have h0 : accXs.getD 0 0#64 = accXs[0]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show 0 < accXs.length by omega]
  have h1 : accXs.getD (0 + cap.toNat + 1) 0#64 = accXs[cap.toNat + 1]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show cap.toNat + 1 < accXs.length by omega]
  rw [h0, h1]
  simp only [Nat.zero_add, List.take_take, Nat.min_eq_left hpLenLe, Nat.min_eq_left hnLenLe]

/-- WP soundness of `sbn_finish(acc_slot, out_slot, tmp0, cap, max_limbs)`. -/
public theorem sbn_finish_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec) :
    ∀ xs m Q X, sbnFinishSpec xs m Q X → Func.wp Γ sbn_finish_body xs m Q X := by
  rintro ⟨acc, out, tmp0, cap, maxLimbs, ⟨⟩⟩ m Q X
    ⟨accXs, oXs, t0Xs, R, hmlPos, hmlLe, hcapEq, hAccWf, hosLen, ht0Len,
      haccLt, hoLt, ht0Lt, hm, hQ⟩
  rcases hAccWf with ⟨hAccLen, hpnLe, hnnLe⟩
  let pLen := accXs[0]'(by omega)
  let pBody := (accXs.drop 1).take cap.toNat
  let nLen := accXs[cap.toNat + 1]'(by omega)
  let nBody := (accXs.drop (cap.toNat + 2)).take cap.toNat
  let tail := accXs.drop (2 * (cap.toNat + 1))
  let pVal := limbsVal (pBody.take pLen.toNat)
  let nVal := limbsVal (nBody.take nLen.toNat)
  have hpBLen : pBody.length = cap.toNat := by simp [pBody]; omega
  have hnBLen : nBody.length = cap.toNat := by simp [nBody]; omega
  have hpLenLe : pLen.toNat ≤ cap.toNat := by
    simpa [pLen, List.getD_eq_getElem?_getD, show 0 < accXs.length by omega] using hpnLe
  have hnLenLe : nLen.toNat ≤ cap.toNat := by
    simpa [nLen, List.getD_eq_getElem?_getD, show cap.toNat + 1 < accXs.length by omega] using hnnLe
  have hAccVal0 : accBnVal accXs 0 cap.toNat = Int.ofNat pVal - Int.ofNat nVal :=
    sbn_finish_mod_acc_val0 accXs cap hAccLen hpLenLe hnLenLe
  have haddrN2 : acc + (cap + (1 : BitVec 64)) * (8 : BitVec 64) + (1 : BitVec 64) *
    (8 : BitVec 64) =
      acc + BitVec.ofNat 64 (8 * (cap.toNat + 2)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
  have hnIdx : ((cap + 1#64) * 8#64).toNat / 8 = cap.toNat + 1 := by bv_omega
  have hFail0 : ∀ (o' t0' : List (BitVec 64)) (m' : Mem 64),
      o'.length = oXs.length → t0'.length = t0Xs.length →
      (array64 acc accXs ⋆ array64 out o' ⋆ array64 tmp0 t0' ⋆ R) m' → Q (0#64, ()) m' :=
    fun o' t0' m' hol ht0l hm' =>
      hQ 0#64 o' t0' m' (Or.inl rfl) hol ht0l hm' (fun h => absurd h (by decide))
  unfold Func.wp sbn_finish_body
  sym =>
    fsteps
    · tactic =>
        have hAccSplit : (array64 (acc + 8#64) pBody ⋆
            array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2))) nBody ⋆
            (cell64 acc pLen ⋆ cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen ⋆
              array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail ⋆
              array64 out oXs ⋆ array64 tmp0 t0Xs ⋆ R)) m := by
          have h1 : (array64 acc accXs ⋆ (array64 out oXs ⋆ array64 tmp0 t0Xs ⋆ R)) m := by
            framecalc
          rw [accBn_split acc accXs cap.toNat (by omega)] at h1; clear hm; framecalc
        apply wp_call_of_spec; apply hCmp
        dsimp only [bnCmpSpec, vals, Tup.map, Arg.val]
        rw [haddrN2]
        have hp0 : accXs[0 / 8]'(by omega) = pLen := rfl
        have hnEq : accXs[((cap + 1#64) * 8#64).toNat / 8]'(by rw [hnIdx]; omega) = nLen := by
          simp only [hnIdx]; rfl
        rw [hp0, hnEq]
        refine ⟨pBody, nBody,
          cell64 acc pLen ⋆ cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen ⋆
            array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail ⋆
            array64 out oXs ⋆ array64 tmp0 t0Xs ⋆ R,
          by rw [hpBLen]; exact hpLenLe,
          by rw [hnBLen]; exact hnLenLe,
          by simpa only [show (1 : BitVec 64) * (8 : BitVec 64) = 8#64 from rfl] using hAccSplit,
            ?_⟩
        clear hm
        sym =>
          fsteps_nogrp
          · tactic =>
              -- `cmp == 0`: `pVal = nVal`, write 0
              rename_i m1 o1 o1Eq ho1 hm1 m2 o2 o2Eq ho2 hm2
              have heq : pVal = nVal := (cmpResult64_eq0_eq pVal nVal).mp (by assumption)
              have ho2Eq : o2 = (oXs.set 0 0#64).set 1 0#64 := by rw [o2Eq, o1Eq]
              have hm2Re : (array64 acc accXs ⋆ array64 out o2 ⋆ array64 tmp0 t0Xs ⋆ R) m2 := by
                have h1 : ((cell64 acc pLen ⋆ array64 (acc + 8#64) pBody ⋆
                    cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen ⋆
                    array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2))) nBody ⋆
                    array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail) ⋆
                    (array64 out o2 ⋆ array64 tmp0 t0Xs ⋆ R)) m2 := by framecalc
                rw [← accBn_split acc accXs cap.toNat (by omega)] at h1; clear hm2; framecalc
              have ⟨hwf, hdec⟩ := sbnSlotWf_zero_write oXs maxLimbs.toNat (by omega)
              refine hQ 1#64 o2 t0Xs m2 (Or.inr rfl) (by omega) rfl hm2Re (fun _ => ⟨by
                rw [ho2Eq]; exact hwf, ?_⟩)
              rw [ho2Eq, hdec, hAccVal0, heq]; omega
          · tactic =>
              -- `cmp > 0`: `pVal > nVal`, `bn_sub(pos, neg, tmp0)`
              have hgt : nVal < pVal := (cmpResult64_gt0_iff pVal nVal).mp (by assumption)
              apply wp_call_of_spec; apply hSub
              dsimp only [bnSubSpec, vals, Tup.map, Arg.val]
              rw [haddrN2]
              refine ⟨pBody, nBody, t0Xs,
                cell64 acc pLen ⋆ cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen ⋆
                  array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail ⋆
                  array64 out oXs ⋆ R,
                by rw [hpBLen]; exact hpLenLe,
                by rw [hnBLen]; exact hnLenLe,
                by omega,
                Nat.le_of_lt hgt,
                by simpa only [show (1 : BitVec 64) * (8 : BitVec 64) = 8#64 from rfl] using
                  (by framecalc : (array64 (acc + 8#64) pBody ⋆
                    array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2))) nBody ⋆
                    array64 tmp0 t0Xs ⋆
                    (cell64 acc pLen ⋆ cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen ⋆
                      array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail ⋆
                      array64 out oXs ⋆ R)) m), ?_⟩
              intro t0Xs' m1 ht0'Len htnLe hdiffVal hm1
              have htnLe' : limbLenNat (pVal - nVal) ≤ t0Xs'.length := by
                rw [ht0'Len]; exact htnLe
              have hm1Re : (array64 out oXs ⋆ array64 tmp0 t0Xs' ⋆ (array64 acc accXs ⋆ R)) m1 := by
                have h1 : ((cell64 acc pLen ⋆ array64 (acc + 8#64) pBody ⋆
                    cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen ⋆
                    array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2))) nBody ⋆
                    array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail) ⋆
                    (array64 out oXs ⋆ array64 tmp0 t0Xs' ⋆ R)) m1 := by
                  have h8 : (1 : BitVec 64) * (8 : BitVec 64) = 8#64 := rfl
                  rw [h8] at hm1; framecalc
                rw [← accBn_split acc accXs cap.toNat (by omega)] at h1; clear hm1; framecalc
              clear hm1
              sym =>
                fsteps_nogrp
                · tactic => exact hFail0 oXs t0Xs' m1 rfl ht0'Len (by framecalc)
                · tactic =>
                    have hrnLt64 : limbLenNat (pVal - nVal) < 2 ^ 64 := by omega
                    have hrnLe : limbLenNat (pVal - nVal) ≤ maxLimbs.toNat := by
                      have h : ¬ maxLimbs.toNat < (BitVec.ofNat 64 (limbLenNat (pVal -
                        nVal))).toNat := by
                        assumption
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrnLt64] at h; omega
                    have hrnNat : (BitVec.ofNat 64 (limbLenNat (pVal - nVal))).toNat =
                        limbLenNat (pVal - nVal) := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrnLt64]
                    rename_i m2 o1 o1Eq ho1 hm2 m3 o2 o2Eq ho2 hm3
                    have ho2Split : o2 = 0#64 :: BitVec.ofNat 64 (limbLenNat (pVal -
                      nVal)) :: oXs.drop 2 := by
                      rw [o2Eq, o1Eq]; exact list_set01_eq oXs 0#64 _ (by omega)
                    have hm3Split : (array64 (out + (2 : BitVec 64) *
                      (8 : BitVec 64)) (oXs.drop 2) ⋆
                        array64 tmp0 t0Xs' ⋆
                        (array64 out [0#64, BitVec.ofNat 64 (limbLenNat (pVal - nVal))] ⋆
                          array64 acc accXs ⋆ R)) m3 := by
                      have h1 : (array64 out (0#64 :: BitVec.ofNat 64 (limbLenNat (pVal -
                        nVal)) :: oXs.drop 2) ⋆
                          (array64 tmp0 t0Xs' ⋆ array64 acc accXs ⋆ R)) m3 := by
                        rw [← ho2Split]; framecalc
                      rw [← sbnSlot_join2 out 0#64 _ (oXs.drop 2)] at h1
                      have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
                      rw [h16]; clear hm3; framecalc
                    apply wp_call_of_spec; apply hCopy
                    dsimp only [bnCopySpec, vals, Tup.map, Arg.val]
                    refine ⟨oXs.drop 2, t0Xs',
                      array64 out [0#64, BitVec.ofNat 64 (limbLenNat (pVal - nVal))] ⋆
                        array64 acc accXs ⋆ R,
                      by simp; omega, by rw [hrnNat]; exact htnLe', hm3Split, ?_⟩
                    intro m4 hm4
                    let body' := t0Xs'.take (limbLenNat (pVal - nVal)) ++
                      (oXs.drop 2).drop (limbLenNat (pVal - nVal))
                    let oXs' := 0#64 :: BitVec.ofNat 64 (limbLenNat (pVal - nVal)) :: body'
                    have hm4Re : (array64 acc accXs ⋆ array64 out oXs' ⋆ array64 tmp0 t0Xs' ⋆
                      R) m4 := by
                      have h1 : ((array64 out [0#64, BitVec.ofNat 64 (limbLenNat (pVal - nVal))] ⋆
                          array64 (out + 16#64) body') ⋆ (array64 acc accXs ⋆ array64 tmp0 t0Xs' ⋆
                            R)) m4 := by
                        have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
                        rw [h16, hrnNat] at hm4; framecalc
                      rw [sbnSlot_join2 out 0#64 _ body'] at h1; clear hm4; framecalc
                    have ⟨hwf, hdec⟩ := sbnSlotWf_of_trimmed_copy 0#64 t0Xs' (oXs.drop 2)
                      maxLimbs.toNat (limbLenNat (pVal - nVal)) hmlLe hrnLe htnLe' (by simp; omega)
                      (Or.inl rfl) (fun _ => rfl) (by rw [hdiffVal])
                    refine hQ 1#64 oXs' t0Xs' m4 (Or.inr rfl)
                      (by simp [oXs', body']; omega) ht0'Len hm4Re
                      (fun _ => ⟨hwf, ?_⟩)
                    rw [hdec, hdiffVal, hAccVal0]; simp; omega
          · tactic =>
              -- `cmp < 0`: `pVal < nVal`, `bn_sub(neg, pos, tmp0)`
              have hlt : pVal < nVal := by
                have hne : cmpResult64 pVal nVal ≠ 0#64 := by assumption
                have hng : (0#64 : BitVec 64).slt (cmpResult64 pVal nVal) = false := by assumption
                have h1 : pVal ≠ nVal := fun he => hne ((cmpResult64_eq0_eq pVal nVal).mpr he)
                have h2 : ¬ nVal < pVal := fun hg => by
                  have ht := (cmpResult64_gt0_iff pVal nVal).mpr hg
                  rw [hng] at ht; exact Bool.false_ne_true ht
                omega
              apply wp_call_of_spec; apply hSub
              dsimp only [bnSubSpec, vals, Tup.map, Arg.val]
              rw [haddrN2]
              refine ⟨nBody, pBody, t0Xs,
                cell64 acc pLen ⋆ cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen ⋆
                  array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail ⋆
                  array64 out oXs ⋆ R,
                by rw [hnBLen]; exact hnLenLe,
                by rw [hpBLen]; exact hpLenLe,
                by omega,
                Nat.le_of_lt hlt,
                by simpa only [show (1 : BitVec 64) * (8 : BitVec 64) = 8#64 from rfl] using
                  (by framecalc : (array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2))) nBody ⋆
                    array64 (acc + 8#64) pBody ⋆
                    array64 tmp0 t0Xs ⋆
                    (cell64 acc pLen ⋆ cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen ⋆
                      array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail ⋆
                      array64 out oXs ⋆ R)) m), ?_⟩
              intro t0Xs' m1 ht0'Len htnLe hdiffVal hm1
              have htnLe' : limbLenNat (nVal - pVal) ≤ t0Xs'.length := by
                rw [ht0'Len]; exact htnLe
              have hm1Re : (array64 out oXs ⋆ array64 tmp0 t0Xs' ⋆ (array64 acc accXs ⋆ R)) m1 := by
                have h1 : ((cell64 acc pLen ⋆ array64 (acc + 8#64) pBody ⋆
                    cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen ⋆
                    array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2))) nBody ⋆
                    array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail) ⋆
                    (array64 out oXs ⋆ array64 tmp0 t0Xs' ⋆ R)) m1 := by
                  have h8 : (1 : BitVec 64) * (8 : BitVec 64) = 8#64 := rfl
                  rw [h8] at hm1; framecalc
                rw [← accBn_split acc accXs cap.toNat (by omega)] at h1; clear hm1; framecalc
              clear hm1
              sym =>
                fsteps_nogrp
                · tactic => exact hFail0 oXs t0Xs' m1 rfl ht0'Len (by framecalc)
                · tactic =>
                    have hrnLt64 : limbLenNat (nVal - pVal) < 2 ^ 64 := by omega
                    have hrnLe : limbLenNat (nVal - pVal) ≤ maxLimbs.toNat := by
                      have h : ¬ maxLimbs.toNat < (BitVec.ofNat 64 (limbLenNat (nVal -
                        pVal))).toNat := by
                        assumption
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrnLt64] at h; omega
                    have hrnNat : (BitVec.ofNat 64 (limbLenNat (nVal - pVal))).toNat =
                        limbLenNat (nVal - pVal) := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrnLt64]
                    have hrnPos : 0 < limbLenNat (nVal - pVal) := limbLenNat_pos_iff.mpr (by omega)
                    rename_i m2 o1 o1Eq ho1 hm2 m3 o2 o2Eq ho2 hm3
                    have ho2Split : o2 = 1#64 :: BitVec.ofNat 64 (limbLenNat (nVal -
                      pVal)) :: oXs.drop 2 := by
                      rw [o2Eq, o1Eq]; exact list_set01_eq oXs 1#64 _ (by omega)
                    have hm3Split : (array64 (out + (2 : BitVec 64) *
                      (8 : BitVec 64)) (oXs.drop 2) ⋆
                        array64 tmp0 t0Xs' ⋆
                        (array64 out [1#64, BitVec.ofNat 64 (limbLenNat (nVal - pVal))] ⋆
                          array64 acc accXs ⋆ R)) m3 := by
                      have h1 : (array64 out (1#64 :: BitVec.ofNat 64 (limbLenNat (nVal -
                        pVal)) :: oXs.drop 2) ⋆
                          (array64 tmp0 t0Xs' ⋆ array64 acc accXs ⋆ R)) m3 := by
                        rw [← ho2Split]; framecalc
                      rw [← sbnSlot_join2 out 1#64 _ (oXs.drop 2)] at h1
                      have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
                      rw [h16]; clear hm3; framecalc
                    apply wp_call_of_spec; apply hCopy
                    dsimp only [bnCopySpec, vals, Tup.map, Arg.val]
                    refine ⟨oXs.drop 2, t0Xs',
                      array64 out [1#64, BitVec.ofNat 64 (limbLenNat (nVal - pVal))] ⋆
                        array64 acc accXs ⋆ R,
                      by simp; omega, by rw [hrnNat]; exact htnLe', hm3Split, ?_⟩
                    intro m4 hm4
                    let body' := t0Xs'.take (limbLenNat (nVal - pVal)) ++
                      (oXs.drop 2).drop (limbLenNat (nVal - pVal))
                    let oXs' := 1#64 :: BitVec.ofNat 64 (limbLenNat (nVal - pVal)) :: body'
                    have hm4Re : (array64 acc accXs ⋆ array64 out oXs' ⋆ array64 tmp0 t0Xs' ⋆
                      R) m4 := by
                      have h1 : ((array64 out [1#64, BitVec.ofNat 64 (limbLenNat (nVal - pVal))] ⋆
                          array64 (out + 16#64) body') ⋆ (array64 acc accXs ⋆ array64 tmp0 t0Xs' ⋆
                            R)) m4 := by
                        have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
                        rw [h16, hrnNat] at hm4; framecalc
                      rw [sbnSlot_join2 out 1#64 _ body'] at h1; clear hm4; framecalc
                    have ⟨hwf, hdec⟩ := sbnSlotWf_of_trimmed_copy 1#64 t0Xs' (oXs.drop 2)
                      maxLimbs.toNat (limbLenNat (nVal - pVal)) hmlLe hrnLe htnLe' (by simp; omega)
                      (Or.inr rfl) (fun hz => by omega) (by rw [hdiffVal])
                    refine hQ 1#64 oXs' t0Xs' m4 (Or.inr rfl)
                      (by simp [oXs', body']; omega) ht0'Len hm4Re
                      (fun _ => ⟨hwf, ?_⟩)
                    rw [hdec, hdiffVal, hAccVal0]; simp; omega

private theorem sbn_finish_mod_d_props (dXs : List (BitVec 64)) (maxLimbs : Nat)
    (hDWf : sbnSlotWf dXs 0 maxLimbs)
    (hdneg0 : dXs.getD 0 0#64 = 0#64) (hdnPos : 0 < (dXs.getD 1 0#64).toNat) :
    (dXs.drop 2)[(dXs.getD 1 0#64).toNat - 1]! ≠ 0#64 ∧
    0 < limbsVal ((dXs.drop 2).take (dXs.getD 1 0#64).toNat) ∧
    decodeSbnAt dXs 0 = Int.ofNat (limbsVal ((dXs.drop 2).take (dXs.getD 1 0#64).toNat)) := by
  have ⟨_, hdLenLe, hdBlen, _, hdNz, hdDec⟩ := decodeSbnAt_eq_of_wf dXs maxLimbs hDWf
  let dn := dXs.getD 1 0#64
  have hdLenLe' : dn.toNat ≤ maxLimbs := hdLenLe
  have hdnPos' : 0 < dn.toNat := hdnPos
  have hdMsbNz : (dXs.drop 2)[dn.toNat - 1]! ≠ 0#64 := by
    have hnz := hdNz hdnPos
    have hltD : 2 + dn.toNat - 1 < dXs.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltD, Option.getD_some] at hnz
    have hlt2 : dn.toNat - 1 < (dXs.drop 2).length := by simp; omega
    rw [getElem!_pos (dXs.drop 2) (dn.toNat - 1) hlt2, List.getElem_drop]
    simpa [show 2 + (dn.toNat - 1) = 2 + dn.toNat - 1 by omega] using hnz
  have hdValPos : 0 < limbsVal ((dXs.drop 2).take dn.toNat) := by
    have hne : (dXs.drop 2).take dn.toNat ≠ [] := by
      intro he; have := congrArg List.length he
      simp [List.length_take_of_le (show dn.toNat ≤ (dXs.drop 2).length by simp; omega)] at this
      omega
    have hlast : ((dXs.drop 2).take dn.toNat).getLast! ≠ 0#64 := by
      rw [list_getLast!_eq_getLast _ hne, List.getLast_eq_getElem hne]
      have hlt : dn.toNat ≤ (dXs.drop 2).length := by simp; omega
      simp only [List.length_take_of_le hlt, List.getElem_take]
      simpa [getElem!_pos (dXs.drop 2) (dn.toNat - 1) (by omega)] using hdMsbNz
    have hlen := limbLenNat_eq_length_of_trimmed hne hlast
    have hlt : dn.toNat ≤ (dXs.drop 2).length := by simp; omega
    rw [List.length_take_of_le hlt] at hlen
    exact limbLenNat_pos_iff.mp (by omega)
  have hdDecPos : decodeSbnAt dXs 0 = Int.ofNat (limbsVal ((dXs.drop 2).take dn.toNat)) := by
    rw [hdDec]
    have h0 : (dXs.getD 0 0#64).toNat = 0 := by rw [hdneg0]; rfl
    simp only [h0, ↓reduceIte, dn]
  exact ⟨hdMsbNz, hdValPos, hdDecPos⟩

private theorem sbn_finish_mod_out_wf (oBody' : List (BitVec 64)) (dn : BitVec 64)
    (maxLimbs : Nat) (hmlLe : maxLimbs ≤ 64) (hdnLe : dn.toNat ≤ maxLimbs)
    (hoBodyLen : maxLimbs ≤ oBody'.length) :
    let rlen := trimLenLoop oBody' dn.toNat
    sbnSlotWf (0#64 :: BitVec.ofNat 64 rlen :: oBody') 0 maxLimbs := by
  intro rlen
  have hrlenLe : rlen ≤ dn.toNat := trimLenLoop_le oBody' dn.toNat
  have hrlenNat : (BitVec.ofNat 64 rlen).toNat = rlen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by simp; omega, Or.inl rfl, by simp [hrlenNat]; omega, fun _ => rfl, fun hpos => ?_⟩
  simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, hrlenNat] at hpos ⊢
  have hnz : oBody'[rlen - 1]! ≠ 0#64 := trimLenLoop_nonzero oBody' dn.toNat hpos
  rw [show 2 + rlen - 1 = rlen - 1 + 2 by omega]
  simp only [List.getElem?_cons_succ]
  have hlt : rlen - 1 < oBody'.length := by omega
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  rw [getElem!_pos oBody' (rlen - 1) hlt] at hnz
  exact hnz

private theorem sbn_finish_mod_rejoin4 {acc dSlot out tmp0 tmp1 : BitVec 64}
    {accXs dXs oXs t0Xs'' t1Xs' oBody' : List (BitVec 64)} {R : Mem 64 → Prop} {m4 : Mem 64}
    {fnVal : Nat} (hdLen : 2 ≤ dXs.length) (hoLen : 2 ≤ oXs.length)
    (hfnNat : (BitVec.ofNat 64 (limbLenNat fnVal)).toNat = limbLenNat fnVal)
    (hm4 : (array64 (out + (2 : BitVec 64) * (8 : BitVec 64))
        (t0Xs''.take (BitVec.ofNat 64 (limbLenNat fnVal)).toNat ++
          oBody'.drop (BitVec.ofNat 64 (limbLenNat fnVal)).toNat) ⋆
      array64 tmp0 t0Xs'' ⋆
      (array64 (dSlot + (2 : BitVec 64) * (8 : BitVec 64)) (dXs.drop 2) ⋆
        array64 dSlot (dXs.take 2) ⋆ array64 out (oXs.take 2) ⋆
        array64 tmp1 t1Xs' ⋆ array64 acc accXs ⋆ R)) m4) :
    let body2 := t0Xs''.take (limbLenNat fnVal) ++ oBody'.drop (limbLenNat fnVal)
    (array64 acc accXs ⋆ array64 dSlot dXs ⋆ array64 out (oXs.take 2 ++ body2) ⋆
      array64 tmp0 t0Xs'' ⋆ array64 tmp1 t1Xs' ⋆ R) m4 := by
  intro body2
  have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
  have h1 : ((array64 dSlot (dXs.take 2) ⋆ array64 (dSlot + 16#64) (dXs.drop 2)) ⋆
      (array64 out (oXs.take 2) ⋆ array64 (out + 16#64) body2) ⋆
      (array64 acc accXs ⋆ array64 tmp0 t0Xs'' ⋆ array64 tmp1 t1Xs' ⋆ R)) m4 := by
    rw [h16, hfnNat] at hm4; framecalc
  have hoApp : array64 out (oXs.take 2 ++ body2) =
      (array64 out (oXs.take 2) ⋆ array64 (out + 16#64) body2) := by
    rw [array64_append, List.length_take_of_le hoLen]
  rw [← sbnSlot_split2 dSlot dXs hdLen, ← hoApp] at h1
  clear hm4; framecalc

private theorem sbn_finish_mod_set01_eq (oXs body2 : List (BitVec 64)) (v : BitVec 64)
    (h2 : 2 ≤ oXs.length) :
    ((oXs.take 2 ++ body2).set 0 0#64).set 1 v = 0#64 :: v :: body2 := by
  cases oXs with
  | nil => simp at h2
  | cons a r => cases r with | nil => simp at h2 | cons b t => rfl

private theorem sbn_finish_mod_fn_le_max (dXs : List (BitVec 64)) (dn : BitVec 64)
    (maxLimbs fnVal : Nat) (hdBlen : 2 + maxLimbs ≤ dXs.length) (hdLenLe : dn.toNat ≤ maxLimbs)
    (hle : fnVal ≤ limbsVal ((dXs.drop 2).take dn.toNat)) :
    limbLenNat fnVal ≤ maxLimbs := by
  have h2 : limbLenNat (limbsVal ((dXs.drop 2).take dn.toNat)) ≤ dn.toNat := by
    have := limbsVal_lt_pow ((dXs.drop 2).take dn.toNat)
    rw [List.length_take_of_le (show dn.toNat ≤ (dXs.drop 2).length by simp; omega)] at this
    exact limbLenNat_le_of_lt_pow_lia this
  exact Nat.le_trans (limbLenNat_mono hle) (Nat.le_trans h2 hdLenLe)

private theorem sbn_sub_diff_le_cap (body : List (BitVec 64)) (len cap other : Nat)
    (hbl : body.length = cap) (hle : len ≤ cap) :
    limbLenNat (limbsVal (body.take len) - other) ≤ cap := by
  have h2 := limbsVal_lt_pow (body.take len)
  rw [List.length_take_of_le (by rw [hbl]; exact hle)] at h2
  have h3 : 2 ^ (64 * len) ≤ 2 ^ (64 * cap) := Nat.pow_le_pow_right (by decide) (by omega)
  exact limbLenNat_le_of_lt_pow_lia (by omega)

private theorem sbn_finish_mod_rejoin_acc {acc dSlot out tmp0 tmp1 cap : BitVec 64}
    {accXs dXs oXs t0Xs' t1Xs : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hAccLen : 0 + 2 * (cap.toNat + 1) ≤ accXs.length)
    (hm1 : (array64 (acc + 8#64) ((accXs.drop 1).take cap.toNat) ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2)))
        ((accXs.drop (cap.toNat + 2)).take cap.toNat) ⋆
      array64 tmp0 t0Xs' ⋆
      (cell64 acc (accXs[0]'(by omega)) ⋆
        cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) (accXs[cap.toNat + 1]'(by omega)) ⋆
        array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1))))
          (accXs.drop (2 * (cap.toNat + 1))) ⋆
        array64 dSlot dXs ⋆ array64 out oXs ⋆ array64 tmp1 t1Xs ⋆ R)) m1) :
    (array64 acc accXs ⋆ array64 dSlot dXs ⋆ array64 out oXs ⋆
      array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs ⋆ R) m1 := by
  have h1 : ((cell64 acc (accXs[0]'(by omega)) ⋆
      array64 (acc + 8#64) ((accXs.drop 1).take cap.toNat) ⋆
      cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) (accXs[cap.toNat + 1]'(by omega)) ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2)))
        ((accXs.drop (cap.toNat + 2)).take cap.toNat) ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1))))
        (accXs.drop (2 * (cap.toNat + 1)))) ⋆
      (array64 dSlot dXs ⋆ array64 out oXs ⋆ array64 tmp0 t0Xs' ⋆
        array64 tmp1 t1Xs ⋆ R)) m1 := by framecalc
  rw [← accBn_split acc accXs cap.toNat (by omega)] at h1; clear hm1; framecalc

/-- WP soundness of `sbn_finish_mod(acc_slot, d_slot, out_slot, tmp0, tmp1, cap)`. -/
public theorem sbn_finish_mod_wp (Γ : Env)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec) :
    ∀ xs m Q X, sbnFinishModSpec xs m Q X → Func.wp Γ sbn_finish_mod_body xs m Q X := by
  rintro ⟨acc, dSlot, out, tmp0, tmp1, cap, ⟨⟩⟩ m Q X
    ⟨accXs, dXs, oXs, t0Xs, t1Xs, maxLimbs, R, hmlPos, hmlLe, hcapEq,
      hAccWf, hDWf, hosLen, ht0Len, ht1Len, haccLt, hdLt, hoLt, ht0Lt, ht1Lt, hm, hQ⟩
  have ⟨_, hdLenLe, hdBlen, _, _, _⟩ := decodeSbnAt_eq_of_wf dXs maxLimbs hDWf
  rcases hAccWf with ⟨hAccLen, hpnLe, hnnLe⟩
  let dneg := dXs.getD 0 0#64
  let dn := dXs.getD 1 0#64
  let dVal := limbsVal ((dXs.drop 2).take dn.toNat)
  let pLen := accXs[0]'(by omega)
  let pBody := (accXs.drop 1).take cap.toNat
  let nLen := accXs[cap.toNat + 1]'(by omega)
  let nBody := (accXs.drop (cap.toNat + 2)).take cap.toNat
  let tail := accXs.drop (2 * (cap.toNat + 1))
  let pVal := limbsVal (pBody.take pLen.toNat)
  let nVal := limbsVal (nBody.take nLen.toNat)
  have hdLenLe' : dn.toNat ≤ maxLimbs := hdLenLe
  have hd0 : dXs[0]'(by omega) = dneg := by simp [dneg, List.getD_eq_getElem?_getD,
    show 0 < dXs.length by omega]
  have hd1 : dXs[8 / 8]'(by omega) = dn := by simp [dn, List.getD_eq_getElem?_getD,
    show 1 < dXs.length by omega]
  have hpBLen : pBody.length = cap.toNat := by simp [pBody]; omega
  have hnBLen : nBody.length = cap.toNat := by simp [nBody]; omega
  have hpLenLe : pLen.toNat ≤ cap.toNat := by
    simpa [pLen, List.getD_eq_getElem?_getD, show 0 < accXs.length by omega] using hpnLe
  have hnLenLe : nLen.toNat ≤ cap.toNat := by
    simpa [nLen, List.getD_eq_getElem?_getD, show cap.toNat + 1 < accXs.length by omega] using hnnLe
  have hAccVal0 : accBnVal accXs 0 cap.toNat = Int.ofNat pVal - Int.ofNat nVal :=
    sbn_finish_mod_acc_val0 accXs cap hAccLen hpLenLe hnLenLe
  have haddrN2 : acc + (cap + (1 : BitVec 64)) * (8 : BitVec 64) + (1 : BitVec 64) *
    (8 : BitVec 64) =
      acc + BitVec.ofNat 64 (8 * (cap.toNat + 2)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
  have hnIdx : ((cap + 1#64) * 8#64).toNat / 8 = cap.toNat + 1 := by bv_omega
  have hFail0 : ∀ (o' t0' t1' : List (BitVec 64)) (m' : Mem 64),
      o'.length = oXs.length → t0'.length = t0Xs.length → t1'.length = t1Xs.length →
      (array64 acc accXs ⋆ array64 dSlot dXs ⋆ array64 out o' ⋆
        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ R) m' → Q (0#64, ()) m' :=
    fun o' t0' t1' m' hol ht0l ht1l hm' =>
      hQ 0#64 o' t0' t1' m' (Or.inl rfl) hol ht0l ht1l hm' (fun h => absurd h (by decide))
  unfold Func.wp sbn_finish_mod_body
  sym =>
    fsteps_nogrp
    · tactic => exact hFail0 oXs t0Xs t1Xs m rfl rfl rfl hm
    · tactic => exact hFail0 oXs t0Xs t1Xs m rfl rfl rfl hm
    · tactic =>
        have hdnPos : 0 < dn.toNat := by
          have hne : dn ≠ 0#64 := by rw [← hd1]; assumption
          bv_omega
        have hdneg0 : dneg = 0#64 := by rw [← hd0]; assumption
        have ⟨hdMsbNz, hdValPos, hdDecPos⟩ :=
          sbn_finish_mod_d_props dXs maxLimbs hDWf hdneg0 hdnPos
        have hAccSplit : (array64 (acc + 8#64) pBody ⋆
            array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2))) nBody ⋆
            (cell64 acc pLen ⋆ cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen ⋆
              array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail ⋆
              array64 dSlot dXs ⋆ array64 out oXs ⋆ array64 tmp0 t0Xs ⋆ array64 tmp1 t1Xs ⋆ R)) m :=
                by
          have h1 : (array64 acc accXs ⋆ (array64 dSlot dXs ⋆ array64 out oXs ⋆
              array64 tmp0 t0Xs ⋆ array64 tmp1 t1Xs ⋆ R)) m := by framecalc
          rw [accBn_split acc accXs cap.toNat (by omega)] at h1; clear hm; framecalc
        apply wp_call_of_spec; apply hCmp
        dsimp only [bnCmpSpec, vals, Tup.map, Arg.val]
        rw [haddrN2]
        have hp0 : accXs[0 / 8]'(by omega) = pLen := rfl
        have hnEq : accXs[((cap + 1#64) * 8#64).toNat / 8]'(by rw [hnIdx]; omega) = nLen := by
          simp only [hnIdx]; rfl
        rw [hp0, hnEq]
        refine ⟨pBody, nBody,
          cell64 acc pLen ⋆ cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen ⋆
            array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail ⋆
            array64 dSlot dXs ⋆ array64 out oXs ⋆ array64 tmp0 t0Xs ⋆ array64 tmp1 t1Xs ⋆ R,
          by rw [hpBLen]; exact hpLenLe,
          by rw [hnBLen]; exact hnLenLe,
          by simpa only [show (1 : BitVec 64) * (8 : BitVec 64) = 8#64 from rfl] using hAccSplit,
            ?_⟩
        clear hm
        sym =>
          fsteps_nogrp
          · tactic =>
              rename_i m1 o1 o1Eq ho1 hm1 m2 o2 o2Eq ho2 hm2
              have heq : pVal = nVal := (cmpResult64_eq0_eq pVal nVal).mp (by assumption)
              have ho2Eq : o2 = (oXs.set 0 0#64).set 1 0#64 := by rw [o2Eq, o1Eq]
              have hm2Re : (array64 acc accXs ⋆ array64 dSlot dXs ⋆ array64 out o2 ⋆
                  array64 tmp0 t0Xs ⋆ array64 tmp1 t1Xs ⋆ R) m2 := by
                have h1 : ((cell64 acc pLen ⋆ array64 (acc + 8#64) pBody ⋆
                    cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen ⋆
                    array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2))) nBody ⋆
                    array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail) ⋆
                    (array64 dSlot dXs ⋆ array64 out o2 ⋆ array64 tmp0 t0Xs ⋆
                      array64 tmp1 t1Xs ⋆ R)) m2 := by framecalc
                rw [← accBn_split acc accXs cap.toNat (by omega)] at h1; clear hm2; framecalc
              have ⟨hwf, hdec⟩ := sbnSlotWf_zero_write oXs maxLimbs (by omega)
              refine hQ 1#64 o2 t0Xs t1Xs m2 (Or.inr rfl) (by omega) rfl rfl hm2Re
                (fun _ => ⟨by rw [hdDecPos]; exact Int.ofNat_lt.mpr hdValPos,
                  by rw [ho2Eq]; exact hwf, ?_⟩)
              rw [ho2Eq, hdec, hAccVal0, heq, hdDecPos, Int.sub_self]; rfl
          · tactic =>
              -- Join after `if (cmp > 0) { is_neg=0; rn=bn_sub(pos,neg,tmp0) } else { is_neg=1;
              -- rn=bn_sub(neg,pos,tmp0) }`
              refine wp_join_tup _ _ (fun ⟨isNeg, rn, ()⟩ m1 =>
                ∃ t0Xs' : List (BitVec 64),
                  t0Xs'.length = t0Xs.length ∧
                  (array64 acc accXs ⋆ array64 dSlot dXs ⋆ array64 out oXs ⋆
                    array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs ⋆ R) m1 ∧
                  (isNeg = 0#64 ∨ isNeg = 1#64) ∧
                  rn.toNat ≤ cap.toNat ∧
                  rn.toNat ≤ t0Xs'.length ∧
                  (isNeg = 0#64 → accBnVal accXs 0 cap.toNat =
                    Int.ofNat (limbsVal (t0Xs'.take rn.toNat))) ∧
                  (isNeg = 1#64 → accBnVal accXs 0 cap.toNat =
                    -Int.ofNat (limbsVal (t0Xs'.take rn.toNat)))) ?_ ?_
              · rintro ⟨isNeg, rn, ⟨⟩⟩ m1 ⟨t0Xs', ht0'Len, hm1, his01, hrnCap, hrnT0, hPosV, hNegV⟩
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      -- `rn == 0`
                      rename_i m2 o1 o1Eq ho1 hm2 m3 o2 o2Eq ho2 hm3
                      have hrn0 : rn = 0#64 := by assumption
                      have hacc0 : accBnVal accXs 0 cap.toNat = 0 := by
                        rcases his01 with rfl | rfl
                        · rw [hPosV rfl, hrn0]; rfl
                        · rw [hNegV rfl, hrn0]; rfl
                      have ho2Eq : o2 = (oXs.set 0 0#64).set 1 0#64 := by rw [o2Eq, o1Eq]
                      have ⟨hwf, hdec⟩ := sbnSlotWf_zero_write oXs maxLimbs (by omega)
                      refine hQ 1#64 o2 t0Xs' t1Xs m3 (Or.inr rfl) (by omega) ht0'Len rfl (by
                        framecalc)
                        (fun _ => ⟨by rw [hdDecPos]; exact Int.ofNat_lt.mpr hdValPos,
                          by rw [ho2Eq]; exact hwf, ?_⟩)
                      rw [ho2Eq, hdec, hacc0, hdDecPos]; rfl
                  · tactic =>
                      -- `rn > 0`: `bn_divmod(tmp0, rn, d+2, dn, tmp1, out+2)` then `rlen =
                      -- bn_trim(out+2, dn)`
                      have hrnPos : 0 < rn.toNat := by
                        have hne : rn ≠ 0#64 := by assumption
                        exact Nat.pos_of_ne_zero (fun h => hne (BitVec.eq_of_toNat_eq h))
                      have hmDiv : (array64 tmp0 t0Xs' ⋆
                          array64 (dSlot + (2 : BitVec 64) * (8 : BitVec 64)) (dXs.drop 2) ⋆
                          array64 tmp1 t1Xs ⋆
                          array64 (out + (2 : BitVec 64) * (8 : BitVec 64)) (oXs.drop 2) ⋆
                          (array64 dSlot (dXs.take 2) ⋆ array64 out (oXs.take 2) ⋆
                            array64 acc accXs ⋆ R)) m1 := by
                        have h1 : (array64 dSlot dXs ⋆ array64 out oXs ⋆
                            (array64 acc accXs ⋆ array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs ⋆ R)) m1 :=
                              by
                          framecalc
                        rw [sbnSlot_split2 dSlot dXs (by omega), sbnSlot_split2 out oXs (by
                          omega)] at h1
                        have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
                        rw [h16]; clear hm1; framecalc
                      apply wp_call_of_spec; apply hDivMod
                      dsimp only [bnDivModSpec, vals, Tup.map, Arg.val]
                      refine ⟨t0Xs', dXs.drop 2, t1Xs, oXs.drop 2,
                        array64 dSlot (dXs.take 2) ⋆ array64 out (oXs.take 2) ⋆ array64 acc accXs ⋆
                          R,
                        hrnPos, by rw [hd1]; exact hdnPos, hrnT0, by simp [hd1]; omega,
                        by omega, by simp [hd1]; omega, by rw [hd1]; exact hdMsbNz, hmDiv, ?_⟩
                      intro t1Xs' oBody' m2 ht1'Len hoBodyLen _ hremVal hm2
                      have hremVal' : limbsVal (oBody'.take dn.toNat) =
                          limbsVal (t0Xs'.take rn.toNat) % dVal := by
                        simpa [hd1, dVal] using hremVal
                      sym =>
                        fsteps
                        · tactic =>
                            apply wp_call_of_spec; apply hTrim
                            dsimp only [bnTrimSpec, vals, Tup.map, Arg.val]
                            refine ⟨oBody', array64 tmp0 t0Xs' ⋆
                              array64 (dSlot + (2 : BitVec 64) * (8 : BitVec 64)) (dXs.drop 2) ⋆
                              array64 tmp1 t1Xs' ⋆ array64 dSlot (dXs.take 2) ⋆
                              array64 out (oXs.take 2) ⋆ array64 acc accXs ⋆ R,
                              by rw [hoBodyLen, hd1]; simp; omega, by framecalc, ?_⟩
                            let rlen := trimLenLoop oBody' dn.toNat
                            have hrlenEq : trimLenLoop oBody' (dXs[8 / 8]'(by
                              omega)).toNat = rlen := by
                              rw [hd1]
                            rw [hrlenEq]
                            have hrlenLe : rlen ≤ dn.toNat := trimLenLoop_le oBody' dn.toNat
                            have hrlenVal : limbsVal (oBody'.take rlen) =
                                limbsVal (t0Xs'.take rn.toNat) % dVal := by
                              rw [← hremVal']; exact limbsVal_trimLenLoop oBody' dn.toNat (by
                                rw [hoBodyLen]; simp; omega)
                            have hrlenTrim : limbLenNat (limbsVal (oBody'.take rlen)) = rlen := by
                              rw [limbsVal_trimLenLoop oBody' dn.toNat (by
                                rw [hoBodyLen]; simp; omega)]
                              exact limbLenNat_trimLenLoop (by rw [hoBodyLen]; simp; omega)
                            have hrlenNat : (BitVec.ofNat 64 rlen).toNat = rlen := by
                              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                            refine wp_join_tup _ _ (fun ⟨⟩ mJ =>
                              mJ = m2 ∧ (isNeg = 0#64 ∨ rlen = 0)) ?_ ?_
                            · rintro ⟨⟩ mJ ⟨hmJ, hOr⟩
                              subst hmJ
                              sym =>
                                fsteps
                                · tactic =>
                                    rename_i m3 o1 o1Eq ho1 hm3 m4 o2 o2Eq ho2 hm4
                                    have ho2Eq : o2 = [0#64, BitVec.ofNat 64 rlen] := by
                                      have h2 : 2 ≤ oXs.length := by omega
                                      have h1 : ((oXs.take 2).set 0 0#64).set 1
                                        (BitVec.ofNat 64 rlen) =
                                          [0#64, BitVec.ofNat 64 rlen] := by
                                        cases oXs with
                                        | nil => simp at h2
                                        | cons a r => cases r with | nil => simp at h2 | cons b t =>
                                          rfl
                                      rw [o2Eq, o1Eq]; exact h1
                                    let outFin := 0#64 :: BitVec.ofNat 64 rlen :: oBody'
                                    have hm4Re : (array64 acc accXs ⋆ array64 dSlot dXs ⋆
                                        array64 out outFin ⋆ array64 tmp0 t0Xs' ⋆
                                        array64 tmp1 t1Xs' ⋆ R) m4 := by
                                      have h1 : ((array64 dSlot (dXs.take 2) ⋆
                                        array64 (dSlot + 16#64) (dXs.drop 2)) ⋆
                                          (array64 out [0#64,
                                            BitVec.ofNat 64 rlen] ⋆ array64 (out + 16#64) oBody') ⋆
                                          (array64 acc accXs ⋆ array64 tmp0 t0Xs' ⋆
                                            array64 tmp1 t1Xs' ⋆ R)) m4 := by
                                        have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
                                        rw [h16, ho2Eq] at hm4; framecalc
                                      rw [← sbnSlot_split2 dSlot dXs (by
                                        omega), sbnSlot_join2 out 0#64 _ oBody'] at h1
                                      clear hm4; framecalc
                                    refine hQ 1#64 outFin t0Xs' t1Xs' m4 (Or.inr rfl)
                                      (by simp [outFin, hoBodyLen]; omega) ht0'Len ht1'Len hm4Re
                                      (fun _ => ⟨by rw [hdDecPos]; exact Int.ofNat_lt.mpr hdValPos,
                                        sbn_finish_mod_out_wf oBody' dn maxLimbs hmlLe hdLenLe
                                          (by rw [hoBodyLen]; simp; omega), ?_⟩)
                                    dsimp only [outFin]
                                    rw [decodeSbnAt_cons2, hrlenNat, hrlenVal, hdDecPos]
                                    simp only [BitVec.toNat_ofNat, ↓reduceIte]
                                    rcases hOr with his0 | hrl0
                                    · rw [hPosV his0]; rfl
                                    · have hrem0 : limbsVal (t0Xs'.take rn.toNat) % dVal = 0 := by
                                        rw [← hrlenVal, hrl0]; rfl
                                      rw [hrem0]
                                      rcases his01 with his0 | his1
                                      · rw [hPosV his0]
                                        change Int.ofNat 0 =
                                          Int.ofNat (limbsVal (t0Xs'.take rn.toNat) % dVal)
                                        rw [hrem0]
                                      · rw [hNegV his1, neg_emod_eq _ dVal hdValPos, hrem0]; rfl
                            · intro Jz hJz
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    have his0 : isNeg = 0#64 := by assumption
                                    exact hJz () m2 ⟨rfl, Or.inl his0⟩
                                · tactic =>
                                    have hr0 : BitVec.ofNat 64 rlen = 0#64 := by assumption
                                    have hrl0 : rlen = 0 := by
                                      have := congrArg BitVec.toNat hr0; simpa [hrlenNat] using this
                                    exact hJz () m2 ⟨rfl, Or.inr hrl0⟩
                                · tactic =>
                                    -- `is_neg == 1` and `rlen > 0`: `fn = bn_sub(d+2, dn, out+2,
                                    -- rlen, tmp0)`, copy to `out+2`
                                    have his1 : isNeg = 1#64 := by
                                      have hne : isNeg ≠ 0#64 := by assumption
                                      rcases his01 with h | h
                                      · exact absurd h hne
                                      · exact h
                                    have hrlPos : 0 < rlen := by
                                      have hne : BitVec.ofNat 64 rlen ≠ 0#64 := by assumption
                                      have hne0 : rlen ≠ 0 := fun h0 => hne (by simp [h0])
                                      omega
                                    have hremLtD : limbsVal (oBody'.take rlen) < dVal := by
                                      rw [hrlenVal]; exact Nat.mod_lt _ hdValPos
                                    have hremNe0 : limbsVal (t0Xs'.take rn.toNat) % dVal ≠ 0 := by
                                      rw [← hrlenVal]; intro h0; rw [h0,
                                        limbLenNat_zero] at hrlenTrim; omega
                                    apply wp_call_of_spec; apply hSub
                                    dsimp only [bnSubSpec, vals, Tup.map, Arg.val]
                                    refine ⟨dXs.drop 2, oBody', t0Xs',
                                      array64 dSlot (dXs.take 2) ⋆ array64 out (oXs.take 2) ⋆
                                        array64 tmp1 t1Xs' ⋆ array64 acc accXs ⋆ R,
                                      by simp [hd1]; omega, by
                                        rw [hoBodyLen, hrlenNat]; simp; omega,
                                      by rw [hd1]; omega,
                                      by rw [hd1, hrlenNat]; exact Nat.le_of_lt hremLtD,
                                      by framecalc, ?_⟩
                                    intro t0Xs'' m3 ht0''Len hfnLeT0 hfnVal hm3
                                    let fnVal := dVal - limbsVal (t0Xs'.take rn.toNat) % dVal
                                    have hfnEq : limbsVal ((dXs.drop 2).take (dXs[8 / 8]'(by
                                      omega)).toNat) -
                                        limbsVal (oBody'.take (BitVec.ofNat 64 rlen).toNat) =
                                          fnVal := by
                                      rw [hd1, hrlenNat, hrlenVal]
                                    rw [hfnEq] at hfnLeT0 hfnVal ⊢
                                    have hfnLeT0' : limbLenNat fnVal ≤ t0Xs''.length := by
                                      rw [ht0''Len]; exact hfnLeT0
                                    have hfnLeMax : limbLenNat fnVal ≤ maxLimbs :=
                                      sbn_finish_mod_fn_le_max dXs dn maxLimbs fnVal hdBlen hdLenLe
                                        (Nat.sub_le _ _)
                                    have hfnNat : (BitVec.ofNat 64 (limbLenNat fnVal)).toNat =
                                      limbLenNat fnVal := by
                                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                    sym =>
                                      fsteps
                                      · tactic =>
                                          apply wp_call_of_spec; apply hCopy
                                          dsimp only [bnCopySpec, vals, Tup.map, Arg.val]
                                          refine ⟨oBody', t0Xs'',
                                            array64 (dSlot + (2 : BitVec 64) *
                                              (8 : BitVec 64)) (dXs.drop 2) ⋆
                                              array64 dSlot (dXs.take 2) ⋆
                                                array64 out (oXs.take 2) ⋆
                                              array64 tmp1 t1Xs' ⋆ array64 acc accXs ⋆ R,
                                            by rw [hoBodyLen, hfnNat]; simp; omega, by
                                              rw [hfnNat]; exact hfnLeT0',
                                            by framecalc, ?_⟩
                                          intro m4 hm4
                                          let body2 :=
                                            t0Xs''.take (limbLenNat fnVal) ++
                                              oBody'.drop (limbLenNat fnVal)
                                          have hm4Re : (array64 acc accXs ⋆ array64 dSlot dXs ⋆
                                              array64 out (oXs.take 2 ++ body2) ⋆
                                              array64 tmp0 t0Xs'' ⋆ array64 tmp1 t1Xs' ⋆ R) m4 :=
                                            sbn_finish_mod_rejoin4 (by omega) (by omega) hfnNat hm4
                                          clear hm4
                                          sym =>
                                            fsteps
                                            · tactic =>
                                                rename_i m5 o1 o1Eq ho1 hm5 m6 o2 o2Eq ho2 hm6
                                                have ho2Eq : o2 =
                                                  0#64 :: BitVec.ofNat 64
                                                    (limbLenNat fnVal) :: body2 := by
                                                  rw [o2Eq, o1Eq]
                                                  exact sbn_finish_mod_set01_eq oXs body2 _
                                                    (by omega)
                                                have ⟨hwf, hdec⟩ :=
                                                  sbnSlotWf_of_trimmed_copy 0#64 t0Xs'' oBody'
                                                  maxLimbs (limbLenNat fnVal) hmlLe hfnLeMax
                                                    hfnLeT0'
                                                  (by rw [hoBodyLen]; simp; omega)
                                                  (Or.inl rfl) (fun _ => rfl) (by rw [hfnVal])
                                                refine hQ 1#64 o2 t0Xs'' t1Xs' m6 (Or.inr rfl)
                                                  (by rw [ho2Eq]; simp [body2, hoBodyLen]; omega)
                                                  (by omega) ht1'Len (by framecalc)
                                                  (fun _ => ⟨by
                                                    rw [hdDecPos]; exact Int.ofNat_lt.mpr hdValPos,
                                                    by rw [ho2Eq]; exact hwf, ?_⟩)
                                                rw [ho2Eq, hdec, hfnVal, hNegV his1, hdDecPos,
                                                  neg_emod_eq _ dVal hdValPos]
                                                simp only [hremNe0, ↓reduceIte]
                                                rfl
              · intro Jsub hJsub
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      -- `cmp > 0`: `bn_sub(pos, neg, tmp0)`
                      have hgt : nVal < pVal := (cmpResult64_gt0_iff pVal nVal).mp (by assumption)
                      apply wp_call_of_spec; apply hSub
                      dsimp only [bnSubSpec, vals, Tup.map, Arg.val]
                      rw [haddrN2]
                      refine ⟨pBody, nBody, t0Xs,
                        cell64 acc pLen ⋆ cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat +
                          1))) nLen ⋆
                          array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail ⋆
                          array64 dSlot dXs ⋆ array64 out oXs ⋆ array64 tmp1 t1Xs ⋆ R,
                        by rw [hpBLen]; exact hpLenLe,
                        by rw [hnBLen]; exact hnLenLe,
                        by omega,
                        Nat.le_of_lt hgt,
                        by simpa only [show (1 : BitVec 64) * (8 : BitVec 64) = 8#64 from rfl] using
                          (by framecalc : (array64 (acc + 8#64) pBody ⋆
                            array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2))) nBody ⋆
                            array64 tmp0 t0Xs ⋆
                            (cell64 acc pLen ⋆ cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat +
                              1))) nLen ⋆
                              array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail ⋆
                              array64 dSlot dXs ⋆ array64 out oXs ⋆ array64 tmp1 t1Xs ⋆ R)) m), ?_⟩
                      intro t0Xs' m1 ht0'Len htnLe hdiffVal hm1
                      have hm1Re := sbn_finish_mod_rejoin_acc hAccLen
                        (by simpa only [show (1 : BitVec 64) * (8 : BitVec 64) = 8#64 from rfl]
                              using hm1)
                      have hrnCap : limbLenNat (pVal - nVal) ≤ cap.toNat :=
                        sbn_sub_diff_le_cap pBody pLen.toNat cap.toNat nVal hpBLen hpLenLe
                      have hrnNat : (BitVec.ofNat 64 (limbLenNat (pVal - nVal))).toNat =
                          limbLenNat (pVal - nVal) := by
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      refine hJsub (0#64, BitVec.ofNat 64 (limbLenNat (pVal - nVal)), ()) m1
                        ⟨t0Xs', ht0'Len, hm1Re, Or.inl rfl, by rw [hrnNat]; exact hrnCap,
                          by rw [hrnNat, ht0'Len]; exact htnLe, fun _ => ?_,
                          fun h => absurd h (by decide)⟩
                      rw [hrnNat, hdiffVal, hAccVal0]; simp only [Int.ofNat_eq_natCast]; omega
                  · tactic =>
                      -- `cmp < 0`: `bn_sub(neg, pos, tmp0)`
                      have hlt : pVal < nVal := by
                        have hne : cmpResult64 pVal nVal ≠ 0#64 := by assumption
                        have hng : (0#64 : BitVec 64).slt (cmpResult64 pVal nVal) = false := by
                          assumption
                        have h1 : pVal ≠ nVal := fun he =>
                          hne ((cmpResult64_eq0_eq pVal nVal).mpr he)
                        have h2 : ¬ nVal < pVal := fun hg => by
                          have ht := (cmpResult64_gt0_iff pVal nVal).mpr hg
                          rw [hng] at ht; exact Bool.false_ne_true ht
                        omega
                      apply wp_call_of_spec; apply hSub
                      dsimp only [bnSubSpec, vals, Tup.map, Arg.val]
                      rw [haddrN2]
                      refine ⟨nBody, pBody, t0Xs,
                        cell64 acc pLen ⋆ cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat +
                          1))) nLen ⋆
                          array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail ⋆
                          array64 dSlot dXs ⋆ array64 out oXs ⋆ array64 tmp1 t1Xs ⋆ R,
                        by rw [hnBLen]; exact hnLenLe,
                        by rw [hpBLen]; exact hpLenLe,
                        by omega,
                        Nat.le_of_lt hlt,
                        by simpa only [show (1 : BitVec 64) * (8 : BitVec 64) = 8#64 from rfl] using
                          (by framecalc : (array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat +
                            2))) nBody ⋆
                            array64 (acc + 8#64) pBody ⋆
                            array64 tmp0 t0Xs ⋆
                            (cell64 acc pLen ⋆ cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat +
                              1))) nLen ⋆
                              array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail ⋆
                              array64 dSlot dXs ⋆ array64 out oXs ⋆ array64 tmp1 t1Xs ⋆ R)) m), ?_⟩
                      intro t0Xs' m1 ht0'Len htnLe hdiffVal hm1
                      have hm1Re : (array64 acc accXs ⋆ array64 dSlot dXs ⋆ array64 out oXs ⋆
                          array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs ⋆ R) m1 :=
                        sbn_finish_mod_rejoin_acc hAccLen
                          (by have h8 : (1 : BitVec 64) * (8 : BitVec 64) = 8#64 := rfl
                              rw [h8] at hm1; framecalc)
                      have hrnCap : limbLenNat (nVal - pVal) ≤ cap.toNat :=
                        sbn_sub_diff_le_cap nBody nLen.toNat cap.toNat pVal hnBLen hnLenLe
                      have hrnNat : (BitVec.ofNat 64 (limbLenNat (nVal - pVal))).toNat =
                          limbLenNat (nVal - pVal) := by
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      refine hJsub (1#64, BitVec.ofNat 64 (limbLenNat (nVal - pVal)), ()) m1
                        ⟨t0Xs', ht0'Len, hm1Re, Or.inr rfl, by rw [hrnNat]; exact hrnCap,
                          by rw [hrnNat, ht0'Len]; exact htnLe,
                          fun h => absurd h (by decide), fun _ => ?_⟩
                      rw [hrnNat, hdiffVal, hAccVal0]; simp only [Int.ofNat_eq_natCast]; omega

end LeanQbe.T.Examples.GrindCheckers.Cutsat
