/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
public import LeanQbe.T.Logic.SepTree

/-!
# Dynamic `K6Layout`, Compact `K6Sub`, & `K6State` Serialization (`Kissat.Proof.Kitten.Layout`)

Zero legacy `Full*` imports; zero `@[expose]` on theorems/lemmas.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Kitten

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Proof.Spec

/-! ## 1. Dynamic `K6Layout`, Active Sub-Layout `K6Sub`, & Pure Helpers -/

@[expose] def k6PhtHead : Nat := 256
@[expose] def k6PhtSz : Nat := 1024
@[expose] def k6PhtNext : Nat := 1280
@[expose] def k6MinScr : Nat := 24576
@[expose] def k6MaxVCap : Nat := 8192

@[expose] def k6MaxV (cap : Nat) : Nat :=
  if cap < k6MinScr then 0
  else if 524288 ≤ cap then k6MaxVCap
  else
    let raw := ((cap - 1312) / 45) / 64 * 64
    max 512 (min k6MaxVCap raw)

theorem k6MaxV_eq_zero {cap : Nat} (h : cap < k6MinScr) : k6MaxV cap = 0 := by
  simp [k6MaxV, h]

theorem k6MaxV_bounds {cap : Nat} (hge : k6MinScr ≤ cap) :
    512 ≤ k6MaxV cap ∧ k6MaxV cap ≤ 8192 ∧
    1280 + 2 * k6MaxV cap + 32 + 38 * k6MaxV cap + 2560 ≤ cap ∧
    2560 ≤ cap - (1280 + 2 * k6MaxV cap + 32 + 38 * k6MaxV cap) := by
  have h1 : ¬ cap < k6MinScr := Nat.not_lt.mpr hge
  unfold k6MaxV k6MaxVCap; simp only [h1, ↓reduceIte]; split
  · next h2 =>
    refine ⟨by decide, by decide, ?_, ?_⟩ <;> (unfold k6MinScr at hge; omega)
  · next h2 =>
    unfold k6MinScr at hge
    have hdiv : ((cap - 1312) / 45) / 64 * 64 ≤ (cap - 1312) / 45 :=
      Nat.div_mul_le_self ((cap - 1312) / 45) 64
    have h45 : (cap - 1312) / 45 * 45 ≤ cap - 1312 := Nat.div_mul_le_self (cap - 1312) 45
    omega

theorem k6MaxV_even {cap : Nat} (hge : k6MinScr ≤ cap) : k6MaxV cap % 2 = 0 := by
  have h1 : ¬ cap < k6MinScr := Nat.not_lt.mpr hge
  unfold k6MaxV k6MaxVCap; simp only [h1, ↓reduceIte]; split
  · decide
  · omega

theorem k6MaxV_512 : k6MaxV 24576 = 512 := by decide

private theorem bv64_and_not63 (x : BitVec 64) :
    (x &&& 0xFFFFFFFFFFFFFFC0#64).toNat = x.toNat / 64 * 64 := by
  have heq : x &&& 0xFFFFFFFFFFFFFFC0#64 = (x >>> (6 : Nat)) <<< (6 : Nat) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi,
      decide_true, Bool.true_and]
    by_cases h6 : i < 6
    · have hf : (0xFFFFFFFFFFFFFFC0#64).getLsbD i = false := by revert i hi h6; decide
      simp [h6, hf]
    · have ht : (0xFFFFFFFFFFFFFFC0#64).getLsbD i = true := by
        have hge : 6 ≤ i := by omega
        revert i hi h6 hge; decide
      simp [h6, ht]; rw [Nat.add_sub_cancel' (by omega)]
  rw [heq]; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  have := x.isLt; rw [Nat.mod_eq_of_lt (by omega)]

theorem k6MaxV_bv64_eq {cap : Nat} (hlt : cap < 2 ^ 64) :
    let cap64 := BitVec.ofNat 64 cap
    let r64 : BitVec 64 :=
      if cap64 < 24576#64 then 0#64
      else if 524288#64 ≤ cap64 then 8192#64
      else
        let raw := ((cap64 - 1312#64) / 45#64) &&& 0xFFFFFFFFFFFFFFC0#64
        if raw < 512#64 then 512#64 else if 8192#64 < raw then 8192#64 else raw
    r64 = BitVec.ofNat 64 (k6MaxV cap) := by
  dsimp only; unfold k6MaxV k6MinScr k6MaxVCap
  by_cases h1 : cap < 24576
  · have hb1 : BitVec.ofNat 64 cap < 24576#64 := by
      change (BitVec.ofNat 64 cap).toNat < (24576#64).toNat; bv_omega
    simp [h1, hb1]
  · have hb1 : ¬ BitVec.ofNat 64 cap < 24576#64 := by
      change ¬ (BitVec.ofNat 64 cap).toNat < (24576#64).toNat; bv_omega
    simp only [h1, hb1, ↓reduceIte]
    by_cases h2 : 524288 ≤ cap
    · have hb2 : 524288#64 ≤ BitVec.ofNat 64 cap := by
        change (524288#64).toNat ≤ (BitVec.ofNat 64 cap).toNat; bv_omega
      simp [h2, hb2]
    · have hb2 : ¬ 524288#64 ≤ BitVec.ofNat 64 cap := by
        change ¬ (524288#64).toNat ≤ (BitVec.ofNat 64 cap).toNat; bv_omega
      simp only [h2, hb2, ↓reduceIte]
      have hsub : (BitVec.ofNat 64 cap - 1312#64).toNat = cap - 1312 := by bv_omega
      have hdiv : ((BitVec.ofNat 64 cap - 1312#64) / 45#64).toNat = (cap - 1312) / 45 := by
        rw [BitVec.toNat_udiv, hsub]; rfl
      have hraw :
          (((BitVec.ofNat 64 cap - 1312#64) / 45#64) &&& 0xFFFFFFFFFFFFFFC0#64).toNat =
            ((cap - 1312) / 45) / 64 * 64 := by
        rw [bv64_and_not63, hdiv]
      apply BitVec.eq_of_toNat_eq
      by_cases hr1 : ((cap - 1312) / 45) / 64 * 64 < 512
      · have hb :
            (((BitVec.ofNat 64 cap - 1312#64) / 45#64) &&& 0xFFFFFFFFFFFFFFC0#64) < 512#64 := by
          change
            (((BitVec.ofNat 64 cap - 1312#64) / 45#64) &&& 0xFFFFFFFFFFFFFFC0#64).toNat < 512
          rw [hraw]; exact hr1
        simp only [hb, ↓reduceIte]
        rw [show max 512 (min 8192 (((cap - 1312) / 45) / 64 * 64)) = 512 by omega]
      · have hb :
            ¬ (((BitVec.ofNat 64 cap - 1312#64) / 45#64) &&& 0xFFFFFFFFFFFFFFC0#64) < 512#64 := by
          change
            ¬ (((BitVec.ofNat 64 cap - 1312#64) / 45#64) &&& 0xFFFFFFFFFFFFFFC0#64).toNat < 512
          rw [hraw]; exact hr1
        simp only [hb, ↓reduceIte]
        by_cases hr2 : 8192 < ((cap - 1312) / 45) / 64 * 64
        · have hb2 : (8192#64 : BitVec 64) <
              (((BitVec.ofNat 64 cap - 1312#64) / 45#64) &&& 0xFFFFFFFFFFFFFFC0#64) := by
            change 8192 < (((BitVec.ofNat 64 cap - 1312#64) / 45#64) &&&
              0xFFFFFFFFFFFFFFC0#64).toNat
            rw [hraw]; exact hr2
          simp only [hb2, ↓reduceIte]
          rw [show max 512 (min 8192 (((cap - 1312) / 45) / 64 * 64)) = 8192 by omega]
        · have hb2 : ¬ (8192#64 : BitVec 64) <
              (((BitVec.ofNat 64 cap - 1312#64) / 45#64) &&& 0xFFFFFFFFFFFFFFC0#64) := by
            change ¬ 8192 < (((BitVec.ofNat 64 cap - 1312#64) / 45#64) &&&
              0xFFFFFFFFFFFFFFC0#64).toNat
            rw [hraw]; exact hr2
          simp only [hb2, ↓reduceIte, hraw, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega)]; omega

structure K6Layout where
  maxV : Nat
  acap : Nat
  hmaxV : 512 ≤ maxV ∧ maxV ≤ 8192
  hacap : 2560 ≤ acap ∧ acap < dimacsBound
  hmaxV_even : maxV % 2 = 0
  hscr : 1280 + 2 * maxV + 32 + 38 * maxV + acap < dimacsBound

@[expose] def K6Layout.maxOrig (L : K6Layout) : Nat := 3 * L.maxV
@[expose] def K6Layout.maxCl (L : K6Layout) : Nat := 4 * L.maxV
@[expose] def K6Layout.phtMerged (L : K6Layout) : Nat := 1280 + L.maxV
@[expose] def K6Layout.k6Base (L : K6Layout) : Nat := 1280 + 2 * L.maxV
@[expose] def K6Layout.k6Fixed (L : K6Layout) : Nat := 32 + 38 * L.maxV
@[expose] def K6Layout.slabLen (L : K6Layout) : Nat := L.k6Fixed + L.acap
@[expose] def K6Layout.scrLen (L : K6Layout) : Nat := L.k6Base + L.k6Fixed + L.acap
@[expose] def K6Layout.mv32 (L : K6Layout) : BitVec 32 := BitVec.ofNat 32 L.maxV
@[expose] def K6Layout.kPtr (L : K6Layout) (pScr : BitVec 64) : BitVec 64 :=
  pScr + BitVec.ofNat 64 (4 * L.k6Base)

@[expose]
def k6LayoutOfCap (cap : Nat) (hge : k6MinScr ≤ cap) (hlt : cap < dimacsBound) : K6Layout :=
  let mv := k6MaxV cap
  { maxV := mv
    acap := cap - (1280 + 2 * mv + 32 + 38 * mv)
    hmaxV := ⟨(k6MaxV_bounds hge).1, (k6MaxV_bounds hge).2.1⟩
    hacap := ⟨(k6MaxV_bounds hge).2.2.2, by
      have := (k6MaxV_bounds hge).2.2.1; unfold dimacsBound at *; omega⟩
    hmaxV_even := k6MaxV_even hge
    hscr := by have := (k6MaxV_bounds hge).2.2.1; omega }

theorem k6LayoutOfCap_scrLen {cap : Nat} (hge : k6MinScr ≤ cap) (hlt : cap < dimacsBound) :
    (k6LayoutOfCap cap hge hlt).scrLen = cap := by
  unfold K6Layout.scrLen K6Layout.k6Base K6Layout.k6Fixed k6LayoutOfCap
  have := (k6MaxV_bounds hge).2.2.1; dsimp only; omega

theorem K6Layout.eq_of_scrLen_maxV {L1 L2 : K6Layout} (hlen : L1.scrLen = L2.scrLen)
    (hmv : L1.maxV = L2.maxV) : L1 = L2 := by
  cases L1; cases L2
  dsimp only [K6Layout.scrLen, K6Layout.k6Base, K6Layout.k6Fixed] at hlen hmv
  subst hmv; congr 1; omega

theorem k6LayoutOfCap_eq {L : K6Layout} {cap : Nat} (hlen : L.scrLen = cap)
    (hmv : L.maxV = k6MaxV cap) (hge : k6MinScr ≤ cap) (hlt : cap < dimacsBound) :
    k6LayoutOfCap cap hge hlt = L :=
  K6Layout.eq_of_scrLen_maxV ((k6LayoutOfCap_scrLen hge hlt).trans hlen.symm) hmv.symm

/-- Active compact Kitten sub-layout inside a `K6Layout` scratch slab, parameterized by the
dynamic variable stride `effV` (`256 ≤ effV ≤ cap.maxV`, `effV % 2 = 0`). -/
structure K6Sub where
  cap : K6Layout
  effV : Nat
  heffV : 256 ≤ effV ∧ effV ≤ cap.maxV ∧ effV % 2 = 0

theorem K6Sub.ext {E1 E2 : K6Sub} (hc : E1.cap = E2.cap) (hv : E1.effV = E2.effV) : E1 = E2 := by
  cases E1; cases E2; simp only [K6Sub.mk.injEq]; exact ⟨hc, hv⟩

@[expose] def K6Sub.maxV (E : K6Sub) : Nat := E.effV
@[expose] def K6Sub.maxOrig (E : K6Sub) : Nat := E.cap.maxOrig
@[expose] def K6Sub.maxCl (E : K6Sub) : Nat := min (4 * E.cap.maxV) (8 * E.effV)
@[expose] def K6Sub.effFixed (E : K6Sub) : Nat :=
  32 + 12 * E.effV + E.effV / 2 + 6 * E.maxCl
@[expose] def K6Sub.acap (E : K6Sub) : Nat := E.cap.slabLen - E.effFixed
@[expose] def K6Sub.oLvl (_E : K6Sub) : Nat := 32
@[expose] def K6Sub.oRsn (E : K6Sub) : Nat := 32 + E.effV
@[expose] def K6Sub.oQPrev (E : K6Sub) : Nat := 32 + 2 * E.effV
@[expose] def K6Sub.oQNext (E : K6Sub) : Nat := 32 + 3 * E.effV
@[expose] def K6Sub.oQStamp (E : K6Sub) : Nat := 32 + 4 * E.effV
@[expose] def K6Sub.oTrl (E : K6Sub) : Nat := 32 + 5 * E.effV
@[expose] def K6Sub.oFlags (E : K6Sub) : Nat := 32 + 6 * E.effV
@[expose] def K6Sub.oAna (E : K6Sub) : Nat := 32 + 7 * E.effV
@[expose] def K6Sub.oKl (E : K6Sub) : Nat := 32 + 8 * E.effV
@[expose] def K6Sub.oAssump (E : K6Sub) : Nat := 32 + 9 * E.effV
@[expose] def K6Sub.oVals (E : K6Sub) : Nat := 32 + 10 * E.effV
@[expose] def K6Sub.oWHead (E : K6Sub) : Nat := 32 + 10 * E.effV + E.effV / 2
@[expose] def K6Sub.oWLink (E : K6Sub) : Nat := 32 + 12 * E.effV + E.effV / 2
@[expose] def K6Sub.oClOff (E : K6Sub) : Nat := E.oWLink + 4 * E.maxCl
@[expose] def K6Sub.oClSz (E : K6Sub) : Nat := E.oClOff + E.maxCl
@[expose] def K6Sub.oArena (E : K6Sub) : Nat := E.oClSz + E.maxCl
@[expose] def K6Sub.mv32 (E : K6Sub) : BitVec 32 := BitVec.ofNat 32 E.effV
@[expose] def K6Sub.mc32 (E : K6Sub) : BitVec 32 := BitVec.ofNat 32 E.maxCl

theorem K6Sub.oArena_eq_effFixed (E : K6Sub) : E.oArena = E.effFixed := by
  unfold K6Sub.oArena K6Sub.oClSz K6Sub.oClOff K6Sub.oWLink K6Sub.effFixed; omega

theorem K6Sub.effFixed_lt_k6Fixed (E : K6Sub) : E.effFixed < E.cap.k6Fixed := by
  have hm := E.cap.hmaxV; have he := E.heffV
  unfold K6Sub.effFixed K6Sub.maxCl K6Layout.k6Fixed; omega

theorem K6Sub.maxCl_bounds (E : K6Sub) : 2048 ≤ E.maxCl ∧ E.maxCl ≤ 32768 := by
  have hm := E.cap.hmaxV; have he := E.heffV
  unfold K6Sub.maxCl; omega

theorem K6Sub.effV_bounds (E : K6Sub) : 256 ≤ E.effV ∧ E.effV ≤ 8192 ∧ E.effV % 2 = 0 := by
  have hm := E.cap.hmaxV; have he := E.heffV; omega

theorem K6Sub.slabLen_eq (E : K6Sub) : E.effFixed + E.acap = E.cap.slabLen := by
  have hlt := E.effFixed_lt_k6Fixed
  unfold K6Sub.acap K6Layout.slabLen; omega

theorem K6Sub.hacap (E : K6Sub) : 2560 ≤ E.acap ∧ E.acap < dimacsBound := by
  have hlt := E.effFixed_lt_k6Fixed; have ha := E.cap.hacap; have hs := E.cap.hscr
  unfold K6Sub.acap K6Layout.slabLen K6Layout.k6Fixed at *
  omega

@[expose] def k6ValidEffV (capMaxV mv : Nat) : Prop :=
  256 ≤ mv ∧ mv ≤ capMaxV ∧ mv % 2 = 0

@[expose] def k6SubOf (L : K6Layout) (mv : Nat) : K6Sub :=
  if h : 256 ≤ mv ∧ mv ≤ L.maxV ∧ mv % 2 = 0 then ⟨L, mv, h⟩
  else ⟨L, L.maxV, by have := L.hmaxV; have := L.hmaxV_even; omega⟩

theorem k6SubOf_eq (E : K6Sub) : k6SubOf E.cap E.effV = E := by
  unfold k6SubOf; rw [dite_eq_left E.heffV]

theorem k6SubOf_cap (L : K6Layout) (mv : Nat) : (k6SubOf L mv).cap = L := by
  unfold k6SubOf; split <;> rfl

theorem k6SubOf_effV {L : K6Layout} {mv : Nat} (h : 256 ≤ mv ∧ mv ≤ L.maxV ∧ mv % 2 = 0) :
    (k6SubOf L mv).effV = mv := by
  unfold k6SubOf; rw [dite_eq_left h]

@[expose] def k6SubOfSlab (L : K6Layout) (xs : List (BitVec 32)) : K6Sub :=
  k6SubOf L (xs[21]?.getD 0#32).toNat

theorem k6_bv32_div2_lt {nv : Nat} {l : BitVec 32} (hl : l.toNat < 2 * nv) :
    (l >>> (1 : Nat)).toNat = l.toNat / 2 ∧ (l >>> (1 : Nat)).toNat < nv := by
  have hd : (l >>> (1 : Nat)).toNat = l.toNat / 2 := bv32_lshr_1 l
  exact ⟨hd, by omega⟩

theorem k6_bv32_xor1_lt {nv : Nat} {l : BitVec 32} (hl : l.toNat < 2 * nv) :
    (l ^^^ 1#32).toNat = litNeg l.toNat ∧ (l ^^^ 1#32).toNat < 2 * nv := by
  have hx : (l ^^^ 1#32).toNat = litNeg l.toNat := bv32_xor_1 l
  have hlt : litNeg l.toNat < 2 * nv := by
    have h := litNeg_eq l.toNat; split at h <;> omega
  exact ⟨hx, by rw [hx]; exact hlt⟩

theorem k6_bv32_cid_w0 {nc : Nat} {cid : BitVec 32} (hc : cid.toNat < nc) (_hnc : nc ≤ 32768) :
    (cid <<< 1).toNat = 2 * cid.toNat ∧ (cid <<< 1).toNat < 2 * nc := by
  have h1 : (cid <<< 1).toNat = 2 * cid.toNat := by bv_omega
  exact ⟨h1, by omega⟩

theorem k6_bv32_cid_w1 {nc : Nat} {cid : BitVec 32} (hc : cid.toNat < nc) (_hnc : nc ≤ 32768) :
    ((cid <<< 1) ||| 1#32).toNat = 2 * cid.toNat + 1 ∧ ((cid <<< 1) ||| 1#32).toNat < 2 * nc := by
  have h0 : (cid <<< 1).toNat = 2 * cid.toNat := by bv_omega
  have h1 : ((cid <<< 1) ||| 1#32).toNat = 2 * cid.toNat + 1 := by
    rw [BitVec.toNat_or, show (1#32 : BitVec 32).toNat = 1 from rfl, h0]
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ j =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      simp [show (2 * cid.toNat + 1) / 2 = cid.toNat by omega]
  exact ⟨h1, by omega⟩

theorem k6_ptr_nat_mul4 (p : BitVec 64) (idx : Nat) (_h : idx < 2 ^ 28) :
    p + BitVec.ofNat 64 idx * 4 = p + BitVec.ofNat 64 (4 * idx) := by
  congr 1; bv_omega

theorem k6_ptr_base_k6Base (L : K6Layout) (pScr : BitVec 64) :
    pScr + BitVec.ofNat 64 (4 * L.k6Base) = L.kPtr pScr := rfl

theorem k6_ptr_add_off (base : BitVec 64) (k1 k2 : Nat) :
    (base + BitVec.ofNat 64 (4 * k1)) + BitVec.ofNat 64 (4 * k2) =
      base + BitVec.ofNat 64 (4 * (k1 + k2)) := by
  rw [ptr_add_ofNat]; congr 1; apply BitVec.eq_of_toNat_eq; bv_omega

theorem k6_ptr_add_1 (E : K6Sub) (kPtr : BitVec 64) :
    kPtr + BitVec.ofNat 64 (4 * (32 + E.effV)) =
      kPtr + BitVec.ofNat 64 (4 * E.oRsn) := rfl

theorem k6_ptr_lvl (E : K6Sub) (kPtr : BitVec 64) :
    kPtr + BitVec.ofNat 64 (4 * 32) = kPtr + BitVec.ofNat 64 (4 * E.oLvl) := rfl

/-! ## 2. Pure `u8`↔`u32` Packing & `wlink` Interleaving Helpers -/

@[expose] def k6PackWord (b0 b1 b2 b3 : BitVec 8) : BitVec 32 :=
  BitVec.ofNat 32 (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat)

@[expose] def k6UnpackWord (w : BitVec 32) : List (BitVec 8) :=
  [w.setWidth 8, (w >>> 8).setWidth 8, (w >>> 16).setWidth 8, (w >>> 24).setWidth 8]

@[expose] def k6PackU8x4 : List (BitVec 8) → List (BitVec 32)
  | b0 :: b1 :: b2 :: b3 :: rest => k6PackWord b0 b1 b2 b3 :: k6PackU8x4 rest
  | _ => []

@[expose] def k6UnpackU8x4 : List (BitVec 32) → List (BitVec 8)
  | [] => []
  | w :: ws => k6UnpackWord w ++ k6UnpackU8x4 ws

theorem k6PackWord_toNat (b0 b1 b2 b3 : BitVec 8) :
    (k6PackWord b0 b1 b2 b3).toNat =
      b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat := by
  have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
  unfold k6PackWord; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem k6PackWord_unpack (w : BitVec 32) :
    k6PackWord (w.setWidth 8) ((w >>> 8).setWidth 8) ((w >>> 16).setWidth 8)
      ((w >>> 24).setWidth 8) = w := by
  apply BitVec.eq_of_toNat_eq; rw [k6PackWord_toNat]
  have hw := w.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem k6UnpackWord_pack (b0 b1 b2 b3 : BitVec 8) :
    k6UnpackWord (k6PackWord b0 b1 b2 b3) = [b0, b1, b2, b3] := by
  have hp := k6PackWord_toNat b0 b1 b2 b3
  have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
  unfold k6UnpackWord
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_toNat_eq
     simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hp]
     omega)

theorem k6PackU8x4_length : ∀ (bs : List (BitVec 8)), (k6PackU8x4 bs).length = bs.length / 4
  | [] => rfl
  | [_] => by simp [k6PackU8x4]
  | [_, _] => by simp [k6PackU8x4]
  | [_, _, _] => by simp [k6PackU8x4]
  | _ :: _ :: _ :: _ :: rest => by
    simp only [k6PackU8x4, List.length_cons, k6PackU8x4_length rest]; omega

theorem k6UnpackU8x4_length : ∀ (ws : List (BitVec 32)), (k6UnpackU8x4 ws).length = 4 * ws.length
  | [] => rfl
  | w :: ws => by
    simp only [k6UnpackU8x4, k6UnpackWord, List.length_append, List.length_cons, List.length_nil,
      k6UnpackU8x4_length ws]; omega

theorem k6PackU8x4_unpack : ∀ (ws : List (BitVec 32)), k6PackU8x4 (k6UnpackU8x4 ws) = ws
  | [] => rfl
  | w :: ws => by
    simp only [k6UnpackU8x4, k6UnpackWord, List.cons_append, List.nil_append, k6PackU8x4,
      k6PackWord_unpack, k6PackU8x4_unpack ws]

theorem k6UnpackU8x4_pack : ∀ (bs : List (BitVec 8)),
    bs.length % 4 = 0 → k6UnpackU8x4 (k6PackU8x4 bs) = bs
  | [], _ => rfl
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h
  | b0 :: b1 :: b2 :: b3 :: rest, h => by
    simp only [k6PackU8x4, k6UnpackU8x4, k6UnpackWord_pack, List.cons_append, List.nil_append]
    rw [k6UnpackU8x4_pack rest (by simp at h; omega)]

@[expose] def k6Interleave : List (BitVec 32) → List (BitVec 32) → List (BitVec 32)
  | a :: as, b :: bs => a :: b :: k6Interleave as bs
  | _, _ => []

@[expose] def k6DeinterleaveEven : List (BitVec 32) → List (BitVec 32)
  | a :: _ :: rest => a :: k6DeinterleaveEven rest
  | _ => []

@[expose] def k6DeinterleaveOdd : List (BitVec 32) → List (BitVec 32)
  | _ :: b :: rest => b :: k6DeinterleaveOdd rest
  | _ => []

theorem k6Interleave_length : ∀ {as bs : List (BitVec 32)},
    as.length = bs.length → (k6Interleave as bs).length = 2 * as.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
    simp only [k6Interleave, List.length_cons] at h ⊢
    rw [k6Interleave_length (by omega)]; omega

theorem k6DeinterleaveEven_length : ∀ (xs : List (BitVec 32)),
    (k6DeinterleaveEven xs).length = xs.length / 2
  | [] => rfl
  | [_] => by simp [k6DeinterleaveEven]
  | _ :: _ :: rest => by
    simp only [k6DeinterleaveEven, List.length_cons, k6DeinterleaveEven_length rest]; omega

theorem k6DeinterleaveOdd_length : ∀ (xs : List (BitVec 32)),
    (k6DeinterleaveOdd xs).length = xs.length / 2
  | [] => rfl
  | [_] => by simp [k6DeinterleaveOdd]
  | _ :: _ :: rest => by
    simp only [k6DeinterleaveOdd, List.length_cons, k6DeinterleaveOdd_length rest]; omega

theorem k6DeinterleaveEven_interleave : ∀ {as bs : List (BitVec 32)},
    as.length = bs.length → k6DeinterleaveEven (k6Interleave as bs) = as
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [k6Interleave, k6DeinterleaveEven]
    rw [k6DeinterleaveEven_interleave (by simp at h; omega)]

theorem k6DeinterleaveOdd_interleave : ∀ {as bs : List (BitVec 32)},
    as.length = bs.length → k6DeinterleaveOdd (k6Interleave as bs) = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [k6Interleave, k6DeinterleaveOdd]
    rw [k6DeinterleaveOdd_interleave (by simp at h; omega)]

theorem k6Interleave_deinterleave : ∀ (xs : List (BitVec 32)),
    xs.length % 2 = 0 → k6Interleave (k6DeinterleaveEven xs) (k6DeinterleaveOdd xs) = xs
  | [], _ => rfl
  | [_], h => by simp at h
  | a :: b :: rest, h => by
    simp only [k6DeinterleaveEven, k6DeinterleaveOdd, k6Interleave]
    rw [k6Interleave_deinterleave rest (by simp at h; omega)]

theorem k6Interleave_getElem_even : ∀ {as bs : List (BitVec 32)} {i : Nat}
    (hl : as.length = bs.length) (hi : i < as.length),
    (k6Interleave as bs)[2 * i]'(by rw [k6Interleave_length hl]; omega) = as[i]'hi
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: as, _ :: bs, i + 1, hl, hi => by
    simp only [k6Interleave, show 2 * (i + 1) = (2 * i + 1) + 1 by omega, List.getElem_cons_succ]
    exact k6Interleave_getElem_even (by simp at hl; omega) (by simp at hi; omega)

theorem k6Interleave_getElem_odd : ∀ {as bs : List (BitVec 32)} {i : Nat}
    (hl : as.length = bs.length) (hi : i < as.length),
    (k6Interleave as bs)[2 * i + 1]'(by rw [k6Interleave_length hl]; omega) = bs[i]'(by omega)
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: as, _ :: bs, i + 1, hl, hi => by
    simp only [k6Interleave, show 2 * (i + 1) + 1 = (2 * i + 1 + 1) + 1 by omega,
      List.getElem_cons_succ]
    exact k6Interleave_getElem_odd (by simp at hl; omega) (by simp at hi; omega)

theorem k6Interleave_set_even : ∀ {as bs : List (BitVec 32)} {i : Nat} (v : BitVec 32),
    as.length = bs.length → i < as.length →
    (k6Interleave as bs).set (2 * i) v = k6Interleave (as.set i v) bs
  | _ :: _, _ :: _, 0, _, _, _ => rfl
  | _ :: as, _ :: bs, i + 1, v, hl, hi => by
    simp only [k6Interleave, show 2 * (i + 1) = (2 * i + 1) + 1 by omega, List.set_cons_succ]
    rw [k6Interleave_set_even v (by simp at hl; omega) (by simp at hi; omega)]

theorem k6Interleave_set_odd : ∀ {as bs : List (BitVec 32)} {i : Nat} (v : BitVec 32),
    as.length = bs.length → i < as.length →
    (k6Interleave as bs).set (2 * i + 1) v = k6Interleave as (bs.set i v)
  | _ :: _, _ :: _, 0, _, _, _ => rfl
  | _ :: as, _ :: bs, i + 1, v, hl, hi => by
    simp only [k6Interleave, show 2 * (i + 1) + 1 = (2 * i + 1 + 1) + 1 by omega,
      List.set_cons_succ]
    rw [k6Interleave_set_odd v (by simp at hl; omega) (by simp at hi; omega)]

/-! ## 3. `K6State`, `ShapesOk`, and Slab Serialization -/

structure K6State where
  nv : BitVec 32
  nc : BitVec 32
  lvl : BitVec 32
  prop : BitVec 32
  trl_end : BitVec 32
  unass : BitVec 32
  incons : BitVec 32
  qfirst : BitVec 32
  qlast : BitVec 32
  qsearch : BitVec 32
  qstamp : BitVec 32
  ticks : BitVec 32
  tick_lim : BitVec 32
  alen : BitVec 32
  acap : BitVec 32
  nassump : BitVec 32
  nkl : BitVec 32
  nana : BitVec 32
  status : BitVec 32
  phase : BitVec 32
  openCnt : BitVec 32
  max_v : BitVec 32
  max_orig : BitVec 32
  max_cl : BitVec 32
  neq : BitVec 32
  hdrTail : List (BitVec 32)
  lvlArr : List (BitVec 32)
  rsn : List (BitVec 32)
  qprev : List (BitVec 32)
  qnext : List (BitVec 32)
  qstampArr : List (BitVec 32)
  trl : List (BitVec 32)
  flags : List (BitVec 32)
  ana : List (BitVec 32)
  kl : List (BitVec 32)
  assump : List (BitVec 32)
  vals : List (BitVec 8)
  whead : List (BitVec 32)
  wnext : List (BitVec 32)
  wblit : List (BitVec 32)
  clOff : List (BitVec 32)
  clSz : List (BitVec 32)
  arena : List (BitVec 32)

@[expose] def k6HdrWords (ks : K6State) : List (BitVec 32) :=
  [ks.nv, ks.nc, ks.lvl, ks.prop, ks.trl_end, ks.unass, ks.incons, ks.qfirst, ks.qlast,
   ks.qsearch, ks.qstamp, ks.ticks, ks.tick_lim, ks.alen, ks.acap, ks.nassump, ks.nkl,
   ks.nana, ks.status, ks.phase, ks.openCnt, ks.max_v, ks.max_orig, ks.max_cl, ks.neq] ++
  ks.hdrTail

structure K6State.ShapesOk (E : K6Sub) (ks : K6State) : Prop where
  hdrTail_len : ks.hdrTail.length = 7
  lvlArr_len : ks.lvlArr.length = E.effV
  rsn_len : ks.rsn.length = E.effV
  qprev_len : ks.qprev.length = E.effV
  qnext_len : ks.qnext.length = E.effV
  qstampArr_len : ks.qstampArr.length = E.effV
  trl_len : ks.trl.length = E.effV
  flags_len : ks.flags.length = E.effV
  ana_len : ks.ana.length = E.effV
  kl_len : ks.kl.length = E.effV
  assump_len : ks.assump.length = E.effV
  vals_len : ks.vals.length = 2 * E.effV
  whead_len : ks.whead.length = 2 * E.effV
  wnext_len : ks.wnext.length = 2 * E.maxCl
  wblit_len : ks.wblit.length = 2 * E.maxCl
  clOff_len : ks.clOff.length = E.maxCl
  clSz_len : ks.clSz.length = E.maxCl
  arena_len : ks.arena.length = E.acap

theorem k6HdrWords_length {E : K6Sub} {ks : K6State} (h : ks.ShapesOk E) :
    (k6HdrWords ks).length = 32 := by
  simp [k6HdrWords, h.hdrTail_len]

@[expose] def K6State.toSlab (ks : K6State) : List (BitVec 32) :=
  k6HdrWords ks ++ (ks.lvlArr ++ (ks.rsn ++ (ks.qprev ++ (ks.qnext ++ (ks.qstampArr ++
  (ks.trl ++ (ks.flags ++ (ks.ana ++ (ks.kl ++ (ks.assump ++ (k6PackU8x4 ks.vals ++ (ks.whead ++
  (k6Interleave ks.wnext ks.wblit ++ (ks.clOff ++ (ks.clSz ++ ks.arena)))))))))))))))

private theorem k6_toSlab_len_arith (v mc a : Nat) (hv : v % 2 = 0) :
    32 + (v + (v + (v + (v + (v + (v + (v + (v + (v + (v + (2 * v / 4 + (2 * v +
      (2 * (2 * mc) + (mc + (mc + a))))))))))))))) =
    (32 + 12 * v + v / 2 + 6 * mc) + a := by omega

theorem K6State.toSlab_length {E : K6Sub} {ks : K6State} (h : ks.ShapesOk E) :
    ks.toSlab.length = E.cap.slabLen := by
  have hh := k6HdrWords_length h
  have hev := E.heffV.2.2
  have hwl : (k6Interleave ks.wnext ks.wblit).length = 2 * (2 * E.maxCl) := by
    rw [k6Interleave_length (h.wnext_len.trans h.wblit_len.symm), h.wnext_len]
  rcases h with ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, _, h15, h16, h17⟩
  dsimp only [K6State.toSlab]
  simp only [List.length_append, k6PackU8x4_length, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, hwl, h15, h16, h17]
  rw [k6_toSlab_len_arith E.effV E.maxCl E.acap hev]
  exact E.slabLen_eq

@[expose] def K6State.ofSlabAt (E : K6Sub) (xs : List (BitVec 32)) : K6State where
  nv := xs[0]?.getD 0#32
  nc := xs[1]?.getD 0#32
  lvl := xs[2]?.getD 0#32
  prop := xs[3]?.getD 0#32
  trl_end := xs[4]?.getD 0#32
  unass := xs[5]?.getD 0#32
  incons := xs[6]?.getD 0#32
  qfirst := xs[7]?.getD 0#32
  qlast := xs[8]?.getD 0#32
  qsearch := xs[9]?.getD 0#32
  qstamp := xs[10]?.getD 0#32
  ticks := xs[11]?.getD 0#32
  tick_lim := xs[12]?.getD 0#32
  alen := xs[13]?.getD 0#32
  acap := xs[14]?.getD 0#32
  nassump := xs[15]?.getD 0#32
  nkl := xs[16]?.getD 0#32
  nana := xs[17]?.getD 0#32
  status := xs[18]?.getD 0#32
  phase := xs[19]?.getD 0#32
  openCnt := xs[20]?.getD 0#32
  max_v := xs[21]?.getD 0#32
  max_orig := xs[22]?.getD 0#32
  max_cl := xs[23]?.getD 0#32
  neq := xs[24]?.getD 0#32
  hdrTail := (xs.drop 25).take 7
  lvlArr := (xs.drop E.oLvl).take E.effV
  rsn := (xs.drop E.oRsn).take E.effV
  qprev := (xs.drop E.oQPrev).take E.effV
  qnext := (xs.drop E.oQNext).take E.effV
  qstampArr := (xs.drop E.oQStamp).take E.effV
  trl := (xs.drop E.oTrl).take E.effV
  flags := (xs.drop E.oFlags).take E.effV
  ana := (xs.drop E.oAna).take E.effV
  kl := (xs.drop E.oKl).take E.effV
  assump := (xs.drop E.oAssump).take E.effV
  vals := k6UnpackU8x4 ((xs.drop E.oVals).take (E.effV / 2))
  whead := (xs.drop E.oWHead).take (2 * E.effV)
  wnext := k6DeinterleaveEven ((xs.drop E.oWLink).take (4 * E.maxCl))
  wblit := k6DeinterleaveOdd ((xs.drop E.oWLink).take (4 * E.maxCl))
  clOff := (xs.drop E.oClOff).take E.maxCl
  clSz := (xs.drop E.oClSz).take E.maxCl
  arena := xs.drop E.oArena

@[expose] def K6State.ofSlab (L : K6Layout) (xs : List (BitVec 32)) : K6State :=
  K6State.ofSlabAt (k6SubOfSlab L xs) xs

theorem K6State.shapesOk_ofSlabAt_eq {E : K6Sub} {xs : List (BitVec 32)}
    (h : xs.length = E.cap.slabLen) :
    (K6State.ofSlabAt E xs).ShapesOk E := by
  have hev := E.heffV.2.2
  have hsl := E.slabLen_eq
  rw [← hsl] at h
  unfold K6Sub.effFixed at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [K6State.ofSlabAt, k6UnpackU8x4_length, k6DeinterleaveEven_length,
    k6DeinterleaveOdd_length, List.length_take, List.length_drop,
    K6Sub.oLvl, K6Sub.oRsn, K6Sub.oQPrev, K6Sub.oQNext, K6Sub.oQStamp,
    K6Sub.oTrl, K6Sub.oFlags, K6Sub.oAna, K6Sub.oKl, K6Sub.oAssump,
    K6Sub.oVals, K6Sub.oWHead, K6Sub.oWLink, K6Sub.oClOff, K6Sub.oClSz, K6Sub.oArena]
  all_goals omega

private theorem k6_slice_append {α : Type _} (xs : List α) (a b : Nat) :
    (xs.drop a).take b ++ xs.drop (a + b) = xs.drop a := by
  rw [← @List.drop_drop _ b a xs, List.take_append_drop]

private theorem k6_drop_exact {α : Type _} (p s : List α) {k : Nat} (hk : p.length = k) :
    (p ++ s).drop k = s := by
  rw [List.drop_append_of_le_length (by omega), ← hk, List.drop_length, List.nil_append]

private theorem k6_drop_step {α : Type _} {xs p rest : List α} {k0 : Nat} (k1 : Nat) {n : Nat}
    (hd : xs.drop k0 = p ++ rest) (hp : p.length = n) (hsum : k1 = k0 + n) :
    xs.drop k1 = rest := by
  rw [hsum, ← List.drop_drop, hd]; exact k6_drop_exact p rest hp

private theorem k6_take_prefix {α : Type _} {xs p rest : List α} {k n : Nat}
    (hd : xs.drop k = p ++ rest) (hp : p.length = n) :
    (xs.drop k).take n = p := by
  rw [hd, List.take_append_of_le_length (by omega), ← hp, List.take_length]

private theorem k6_slice_append_eq {α : Type _} (xs : List α) {a b c : Nat}
    (h : c = a + b) : (xs.drop a).take b ++ xs.drop c = xs.drop a := by
  subst h; exact k6_slice_append xs a b

theorem K6State.toSlab_ofSlabAt {E : K6Sub} {xs : List (BitVec 32)}
    (h : E.effFixed ≤ xs.length) :
    (K6State.ofSlabAt E xs).toSlab = xs := by
  have hev := E.heffV.2.2
  have hxs : 32 ≤ xs.length := by unfold K6Sub.effFixed at h; omega
  have hht : (K6State.ofSlabAt E xs).hdrTail.length = 7 := by
    simp only [K6State.ofSlabAt, List.length_take, List.length_drop]; omega
  have hkh : (k6HdrWords (K6State.ofSlabAt E xs)).length = 32 := by
    simp [k6HdrWords, hht]
  have h0 : k6HdrWords (K6State.ofSlabAt E xs) = xs.take 32 := by
    apply List.ext_getElem
    · rw [hkh, List.length_take_of_le hxs]
    · intro i hi1 _hi2
      have hi32 : i < 32 := by rw [hkh] at hi1; exact hi1
      simp only [k6HdrWords, K6State.ofSlabAt]
      by_cases h25 : i < 25
      · have hix : i < xs.length := by omega
        rw [List.getElem_take]
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
          i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨
          i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [List.getElem?_eq_getElem hix]
      · rw [List.getElem_take, List.getElem_append_right (by simp; omega)]
        simp [List.getElem_take, List.getElem_drop, show 25 + (i - 25) = i by omega]
  have hwl_len : ((xs.drop E.oWLink).take (4 * E.maxCl)).length = 4 * E.maxCl := by
    rw [List.length_take, List.length_drop]
    unfold K6Sub.oWLink K6Sub.effFixed at *; omega
  have hwl_rt : k6Interleave (k6DeinterleaveEven ((xs.drop E.oWLink).take (4 * E.maxCl)))
      (k6DeinterleaveOdd ((xs.drop E.oWLink).take (4 * E.maxCl))) =
      (xs.drop E.oWLink).take (4 * E.maxCl) :=
    k6Interleave_deinterleave _ (by rw [hwl_len]; omega)
  have t15 := k6_slice_append_eq xs (a := E.oClSz) (b := E.maxCl) (c := E.oArena)
    (by unfold K6Sub.oArena K6Sub.oClSz; omega)
  have t14 := k6_slice_append_eq xs (a := E.oClOff) (b := E.maxCl) (c := E.oClSz)
    (by unfold K6Sub.oClSz K6Sub.oClOff; omega)
  have t13 := k6_slice_append_eq xs (a := E.oWLink) (b := 4 * E.maxCl) (c := E.oClOff)
    (by unfold K6Sub.oClOff K6Sub.oWLink; omega)
  have t12 := k6_slice_append_eq xs (a := E.oWHead) (b := 2 * E.effV) (c := E.oWLink)
    (by unfold K6Sub.oWLink K6Sub.oWHead; omega)
  have t11 := k6_slice_append_eq xs (a := E.oVals) (b := E.effV / 2) (c := E.oWHead)
    (by unfold K6Sub.oWHead K6Sub.oVals; omega)
  have t10 := k6_slice_append_eq xs (a := E.oAssump) (b := E.effV) (c := E.oVals)
    (by unfold K6Sub.oVals K6Sub.oAssump; omega)
  have t9 := k6_slice_append_eq xs (a := E.oKl) (b := E.effV) (c := E.oAssump)
    (by unfold K6Sub.oAssump K6Sub.oKl; omega)
  have t8 := k6_slice_append_eq xs (a := E.oAna) (b := E.effV) (c := E.oKl)
    (by unfold K6Sub.oKl K6Sub.oAna; omega)
  have t7 := k6_slice_append_eq xs (a := E.oFlags) (b := E.effV) (c := E.oAna)
    (by unfold K6Sub.oAna K6Sub.oFlags; omega)
  have t6 := k6_slice_append_eq xs (a := E.oTrl) (b := E.effV) (c := E.oFlags)
    (by unfold K6Sub.oFlags K6Sub.oTrl; omega)
  have t5 := k6_slice_append_eq xs (a := E.oQStamp) (b := E.effV) (c := E.oTrl)
    (by unfold K6Sub.oTrl K6Sub.oQStamp; omega)
  have t4 := k6_slice_append_eq xs (a := E.oQNext) (b := E.effV) (c := E.oQStamp)
    (by unfold K6Sub.oQStamp K6Sub.oQNext; omega)
  have t3 := k6_slice_append_eq xs (a := E.oQPrev) (b := E.effV) (c := E.oQNext)
    (by unfold K6Sub.oQNext K6Sub.oQPrev; omega)
  have t2 := k6_slice_append_eq xs (a := E.oRsn) (b := E.effV) (c := E.oQPrev)
    (by unfold K6Sub.oQPrev K6Sub.oRsn; omega)
  have t1 := k6_slice_append_eq xs (a := E.oLvl) (b := E.effV) (c := E.oRsn)
    (by unfold K6Sub.oRsn K6Sub.oLvl; omega)
  unfold K6State.toSlab
  conv =>
    lhs; rhs
    simp only [K6State.ofSlabAt, k6PackU8x4_unpack]
  rw [h0, hwl_rt, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1]
  unfold K6Sub.oLvl
  exact List.take_append_drop 32 xs

theorem K6State.toSlab_ofSlab {L : K6Layout} {xs : List (BitVec 32)}
    (h : L.k6Fixed ≤ xs.length) :
    (K6State.ofSlab L xs).toSlab = xs := by
  have hlt := (k6SubOfSlab L xs).effFixed_lt_k6Fixed
  rw [show (k6SubOfSlab L xs).cap = L from k6SubOf_cap L _] at hlt
  exact K6State.toSlab_ofSlabAt (Nat.le_trans (Nat.le_of_lt hlt) h)

theorem K6State.ofSlabAt_toSlab {E : K6Sub} {ks : K6State} (h : ks.ShapesOk E) :
    K6State.ofSlabAt E ks.toSlab = ks := by
  have hkh : (k6HdrWords ks).length = 32 := k6HdrWords_length h
  have hev := E.heffV.2.2
  have hvp : (k6PackU8x4 ks.vals).length = E.effV / 2 := by
    rw [k6PackU8x4_length, h.vals_len]; omega
  have hwl_eq : ks.wnext.length = ks.wblit.length := h.wnext_len.trans h.wblit_len.symm
  have hwl : (k6Interleave ks.wnext ks.wblit).length = 4 * E.maxCl := by
    rw [k6Interleave_length hwl_eq, h.wnext_len]; omega
  rcases h with ⟨hht, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, _, h15, h16, _⟩
  let xs := ks.toSlab
  have hd0 : xs.drop 0 = k6HdrWords ks ++ (ks.lvlArr ++ (ks.rsn ++ (ks.qprev ++ (ks.qnext ++
    (ks.qstampArr ++ (ks.trl ++ (ks.flags ++ (ks.ana ++ (ks.kl ++ (ks.assump ++
    (k6PackU8x4 ks.vals ++ (ks.whead ++ (k6Interleave ks.wnext ks.wblit ++
    (ks.clOff ++ (ks.clSz ++ ks.arena))))))))))))))) := rfl
  have hd1 := k6_drop_step E.oLvl hd0 hkh rfl
  have hd2 := k6_drop_step E.oRsn hd1 h1 (by unfold K6Sub.oRsn K6Sub.oLvl; omega)
  have hd3 := k6_drop_step E.oQPrev hd2 h2 (by unfold K6Sub.oQPrev K6Sub.oRsn; omega)
  have hd4 := k6_drop_step E.oQNext hd3 h3 (by unfold K6Sub.oQNext K6Sub.oQPrev; omega)
  have hd5 := k6_drop_step E.oQStamp hd4 h4 (by unfold K6Sub.oQStamp K6Sub.oQNext; omega)
  have hd6 := k6_drop_step E.oTrl hd5 h5 (by unfold K6Sub.oTrl K6Sub.oQStamp; omega)
  have hd7 := k6_drop_step E.oFlags hd6 h6 (by unfold K6Sub.oFlags K6Sub.oTrl; omega)
  have hd8 := k6_drop_step E.oAna hd7 h7 (by unfold K6Sub.oAna K6Sub.oFlags; omega)
  have hd9 := k6_drop_step E.oKl hd8 h8 (by unfold K6Sub.oKl K6Sub.oAna; omega)
  have hd10 := k6_drop_step E.oAssump hd9 h9 (by unfold K6Sub.oAssump K6Sub.oKl; omega)
  have hd11 := k6_drop_step E.oVals hd10 h10 (by unfold K6Sub.oVals K6Sub.oAssump; omega)
  have hd12 := k6_drop_step E.oWHead hd11 hvp (by unfold K6Sub.oWHead K6Sub.oVals; omega)
  have hd13 := k6_drop_step E.oWLink hd12 h12 (by unfold K6Sub.oWLink K6Sub.oWHead; omega)
  have hd14 := k6_drop_step E.oClOff hd13 hwl (by unfold K6Sub.oClOff K6Sub.oWLink; omega)
  have hd15 := k6_drop_step E.oClSz hd14 h15 (by unfold K6Sub.oClSz K6Sub.oClOff; omega)
  have hd16 := k6_drop_step E.oArena hd15 h16 (by unfold K6Sub.oArena K6Sub.oClSz; omega)
  have hpfx : (xs.drop 0).take 32 = k6HdrWords ks := k6_take_prefix hd0 hkh
  have hht' : (xs.drop 25).take 7 = ks.hdrTail := by
    have htk : xs.take 32 = k6HdrWords ks := by simpa using hpfx
    rw [List.take_drop, show 25 + 7 = 32 from rfl, htk, k6HdrWords,
      List.drop_append_of_le_length (by simp)]
    simp
  have hvals' : k6UnpackU8x4 ((xs.drop E.oVals).take (E.effV / 2)) = ks.vals := by
    rw [k6_take_prefix hd11 hvp, k6UnpackU8x4_pack _ (by omega)]
  have hwnext' : k6DeinterleaveEven ((xs.drop E.oWLink).take (4 * E.maxCl)) = ks.wnext := by
    rw [k6_take_prefix hd13 hwl, k6DeinterleaveEven_interleave hwl_eq]
  have hwblit' : k6DeinterleaveOdd ((xs.drop E.oWLink).take (4 * E.maxCl)) = ks.wblit := by
    rw [k6_take_prefix hd13 hwl, k6DeinterleaveOdd_interleave hwl_eq]
  cases ks; unfold K6State.ofSlabAt; congr 1
  all_goals first
    | exact hht'
    | exact k6_take_prefix hd1 h1
    | exact k6_take_prefix hd2 h2
    | exact k6_take_prefix hd3 h3
    | exact k6_take_prefix hd4 h4
    | exact k6_take_prefix hd5 h5
    | exact k6_take_prefix hd6 h6
    | exact k6_take_prefix hd7 h7
    | exact k6_take_prefix hd8 h8
    | exact k6_take_prefix hd9 h9
    | exact k6_take_prefix hd10 h10
    | exact hvals'
    | exact k6_take_prefix hd12 h12
    | exact hwnext'
    | exact hwblit'
    | exact k6_take_prefix hd14 h15
    | exact k6_take_prefix hd15 h16
    | exact hd16
    | (dsimp only [xs, K6State.toSlab, k6HdrWords]
       simp only [List.append_assoc, List.cons_append, List.nil_append]
       simp)

theorem k6SubOfSlab_toSlab {E : K6Sub} {ks : K6State} (hmv : ks.max_v = E.mv32) :
    k6SubOfSlab E.cap ks.toSlab = E := by
  have hev := E.effV_bounds
  have h21 : ks.toSlab[21]?.getD 0#32 = ks.max_v := by
    unfold K6State.toSlab k6HdrWords
    simp only [List.cons_append, List.nil_append]; rfl
  unfold k6SubOfSlab; rw [h21, hmv]
  have htn : E.mv32.toNat = E.effV := by
    unfold K6Sub.mv32; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [htn]; exact k6SubOf_eq E

theorem K6State.ofSlab_toSlab {E : K6Sub} {ks : K6State} (h : ks.ShapesOk E)
    (hmv : ks.max_v = E.mv32) :
    K6State.ofSlab E.cap ks.toSlab = ks := by
  unfold K6State.ofSlab; rw [k6SubOfSlab_toSlab hmv]; exact K6State.ofSlabAt_toSlab h

end LeanQbe.T.Examples.Kissat.Proof.Kitten

end
