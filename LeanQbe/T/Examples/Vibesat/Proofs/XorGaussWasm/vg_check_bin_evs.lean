/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_check_bin_evs
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd32
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd16
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd8
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_popcnt32
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_has_binary
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.BytesUnaligned

/-!
# WP Soundness Proof for `vg_check_bin_evs` (`Vibesat.Proofs.XorGaussWasm.vg_check_bin_evs`)

Verifies `Part1.vg_check_bin_evs_body` against `Spec.XorGaussWasm.vgCheckBinEvsSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
open Kraken.Bedrock2.Test

private theorem rdU8_congr_bin {w1 w2 : List UInt8} {off : Nat} (h : w1[off]? = w2[off]?) :
    rdU8 w1 off = rdU8 w2 off := by
  unfold rdU8; rw [h]

private theorem rdU32At_congr_bin {w1 w2 : List UInt8} {off : Nat}
    (h : ∀ k < 4, w1[off + k]? = w2[off + k]?) :
    rdU32At w1 off = rdU32At w2 off := by
  have h0 := h 0 (by decide); simp only [Nat.add_zero] at h0
  unfold rdU32At rdU8
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

private theorem nat_lor_mul_pow2_bin (a b : Nat) :
    ∀ n : Nat, a < 2 ^ n → a ||| (b * 2 ^ n) = a + b * 2 ^ n
  | 0, ha => by
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | n + 1, ha => by
    apply Nat.eq_of_testBit_eq
    intro k
    have hpow : b * 2 ^ (n + 1) = (b * 2 ^ n) * 2 := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    cases k with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, hpow]
      simp [Nat.mul_mod_left, Nat.add_mod]
    | succ k =>
      have ha' : a / 2 < 2 ^ n := by rw [Nat.pow_succ] at ha; omega
      have ih := nat_lor_mul_pow2_bin (a / 2) b n ha'
      have hm1 : b * 2 ^ (n + 1) / 2 = b * 2 ^ n := by rw [hpow]; omega
      have hae : (a + b * 2 ^ (n + 1)) / 2 = a / 2 + b * 2 ^ n := by rw [hpow]; omega
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hm1, hae,
        ← Nat.testBit_or, ih]

private theorem bitvec_shl1_or_bit (v b : BitVec 32) (hv : v.toNat < 2 ^ 31)
    (hb01 : b = 0#32 ∨ b = 1#32) :
    ((v <<< 1) ||| b).toNat = 2 * v.toNat + b.toNat := by
  rcases hb01 with rfl | rfl
  · simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  · rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : v.toNat * 2 < 2 ^ 32),
      Nat.or_comm, nat_lor_mul_pow2_bin 1 v.toNat 1 (by decide)]; omega

private theorem xorMaskClause_k2 {v0 v1 mask : Nat} (hmask : mask < 4) :
    xorMaskClause [v0, v1] mask = [2 * v0 + mask % 2, 2 * v1 + (mask / 2) % 2] := by
  have hr : List.range ([v0, v1] : List Nat).length = [0, 1] := rfl
  simp only [xorMaskClause, hr, List.map_cons, List.map_nil, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, mkLit]
  rcases (by omega : mask = 0 ∨ mask = 1 ∨ mask = 2 ∨ mask = 3) with rfl | rfl | rfl | rfl <;>
    simp

private def wrU32Bin (wmem : List UInt8) (off : Nat) (v : BitVec 32) : List UInt8 :=
  wmem.take off ++
    [UInt8.ofBitVec (v.setWidth 8), UInt8.ofBitVec ((v >>> 8).setWidth 8),
     UInt8.ofBitVec ((v >>> 16).setWidth 8), UInt8.ofBitVec ((v >>> 24).setWidth 8)] ++
    wmem.drop (off + 4)

private theorem wrU32Bin_length {wmem : List UInt8} {off : Nat} {v : BitVec 32}
    (hoff : off + 4 ≤ wmem.length) :
    (wrU32Bin wmem off v).length = wmem.length := by
  refine list_splice_length ?_
  simpa using hoff

private theorem wrU32Bin_getElem?_ne {wmem : List UInt8} {off : Nat} {v : BitVec 32}
    (hoff : off + 4 ≤ wmem.length) {i : Nat} (hi : i < off ∨ off + 4 ≤ i) :
    (wrU32Bin wmem off v)[i]? = wmem[i]? := by
  by_cases hil : i < wmem.length
  · exact list_splice_getElem?_outside (by simpa using hoff) hil hi
  · have hge : wmem.length ≤ i := by omega
    have hlen : (wrU32Bin wmem off v).length = wmem.length := wrU32Bin_length hoff
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none hge]

private theorem rdU32At_wrU32Bin_self {wmem : List UInt8} {off : Nat} {v : BitVec 32}
    (hoff : off + 4 ≤ wmem.length) :
    rdU32At (wrU32Bin wmem off v) off = v := by
  let ys : List UInt8 :=
    [UInt8.ofBitVec (v.setWidth 8), UInt8.ofBitVec ((v >>> 8).setWidth 8),
     UInt8.ofBitVec ((v >>> 16).setWidth 8), UInt8.ofBitVec ((v >>> 24).setWidth 8)]
  have hys : ys.length = 4 := rfl
  have hoff' : off + ys.length ≤ wmem.length := by rw [hys]; exact hoff
  have hg (j : Nat) (hj : j < 4) : (wrU32Bin wmem off v)[off + j]? = ys[j]? :=
    list_splice_getElem? hoff' (by rw [hys]; exact hj)
  have h0 := hg 0 (by decide); simp only [Nat.add_zero] at h0
  have h1 := hg 1 (by decide)
  have h2 := hg 2 (by decide)
  have h3 := hg 3 (by decide)
  have hv : v.toNat < 2 ^ 32 := v.isLt
  apply BitVec.eq_of_toNat_eq
  unfold rdU32At rdU8
  rw [h0, h1, h2, h3]
  simp only [ys, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    UInt8.toNat_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  rw [show (2 ^ 8 : Nat) = 256 from rfl, show (2 ^ 16 : Nat) = 65536 from rfl,
    show (2 ^ 24 : Nat) = 16777216 from rfl, show (2 ^ 32 : Nat) = 4294967296 from rfl]
  omega

private theorem rdU32At_wrU32Bin_disjoint {wmem : List UInt8} {off j : Nat} {v : BitVec 32}
    (hoff : off + 4 ≤ wmem.length) (hdisj : j + 4 ≤ off ∨ off + 4 ≤ j) :
    rdU32At (wrU32Bin wmem off v) j = rdU32At wmem j :=
  rdU32At_congr_bin fun k hk => wrU32Bin_getElem?_ne hoff (by omega)

private theorem got_mask_sound_set {wmem : List UInt8} {baseOff gmOff nBase b0 mask : Nat}
    {F_cur : List (List Nat)}
    (hb0 : b0 < nBase) (hBaseBnd : baseOff + 32 * nBase ≤ gmOff)
    (hGmBnd : gmOff + 4 * nBase ≤ wmem.length)
    (hkLe5 : ∀ b < nBase, baseRecKind wmem baseOff b = 2 ∨ baseRecKind wmem baseOff b = 3 →
      baseRecK wmem baseOff b ≤ 5)
    (hSound : GotMaskSound wmem baseOff gmOff nBase F_cur)
    (hKnd : baseRecKind wmem baseOff b0 = 2 ∨ baseRecKind wmem baseOff b0 = 3)
    (hMaskLt : mask < 2 ^ baseRecK wmem baseOff b0)
    (hPop : (swarPopcnt32 (BitVec.ofNat 32 mask) &&& 1#32).toNat =
      (baseRecRhs wmem baseOff b0).toNat ^^^ 1)
    (hEnt : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (xorMaskClause (baseRecVars wmem baseOff b0) mask))) :
    GotMaskSound
      (wrU32Bin wmem (gmOff + 4 * b0)
        (rdU32At wmem (gmOff + 4 * b0) ||| (1#32 <<< BitVec.ofNat 32 mask)))
      baseOff gmOff nBase F_cur := by
  let w' := wrU32Bin wmem (gmOff + 4 * b0)
    (rdU32At wmem (gmOff + 4 * b0) ||| (1#32 <<< BitVec.ofNat 32 mask))
  have hoff : gmOff + 4 * b0 + 4 ≤ wmem.length := by omega
  have hpre : ∀ i < gmOff, w'[i]? = wmem[i]? := fun i hi =>
    wrU32Bin_getElem?_ne hoff (Or.inl (by omega))
  have hbaseRecEq : ∀ b < nBase, baseRecKind w' baseOff b = baseRecKind wmem baseOff b ∧
      baseRecK w' baseOff b = baseRecK wmem baseOff b ∧
      baseRecRhs w' baseOff b = baseRecRhs wmem baseOff b := by
    intro b hb
    have hrecBnd : baseOff + 32 * b + 3 ≤ gmOff := by
      have : 32 * b + 32 ≤ 32 * nBase := by omega
      omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [baseRecKind]; rw [rdU8_congr_bin (hpre _ (by omega))]
    · simp only [baseRecK]; rw [rdU8_congr_bin (hpre _ (by omega))]
    · simp only [baseRecRhs]; rw [rdU8_congr_bin (hpre _ (by omega))]
  have hvarsEq : ∀ b < nBase, baseRecKind wmem baseOff b = 2 ∨ baseRecKind wmem baseOff b = 3 →
      baseRecVars w' baseOff b = baseRecVars wmem baseOff b := by
    intro b hb hkb
    have hk5 := hkLe5 b hb hkb
    have hkeq := (hbaseRecEq b hb).2.1
    dsimp only [baseRecVars]
    have hkeq' : (rdU8 w' (baseOff + 32 * b + 1)).toNat =
        (rdU8 wmem (baseOff + 32 * b + 1)).toNat := hkeq
    rw [hkeq']
    apply List.map_congr_left
    intro t ht
    rw [List.mem_range] at ht
    have htl : t < baseRecK wmem baseOff b := ht
    have h32b : baseOff + 32 * b + 32 ≤ gmOff := by
      have : 32 * b + 32 ≤ 32 * nBase := by omega
      omega
    exact congrArg BitVec.toNat (rdU32At_congr_bin fun k hk => hpre _ (by omega))
  dsimp only [GotMaskSound]
  intro b hb hkb' midx hmidx hbit
  obtain ⟨hkndE, hkE, hrhsE⟩ := hbaseRecEq b hb
  have hkb : baseRecKind wmem baseOff b = 2 ∨ baseRecKind wmem baseOff b = 3 := by
    change baseRecKind w' baseOff b = 2 ∨ baseRecKind w' baseOff b = 3 at hkb'
    rwa [hkndE] at hkb'
  have hvars := hvarsEq b hb hkb
  have hkE' : baseRecK w' baseOff b = baseRecK wmem baseOff b := hkE
  have hrhsE' : baseRecRhs w' baseOff b = baseRecRhs wmem baseOff b := hrhsE
  rw [hkE'] at hmidx
  rw [hrhsE', hvars]
  by_cases hbe : b = b0
  · subst hbe
    rw [rdU32At_wrU32Bin_self hoff] at hbit
    have hk5 : baseRecK wmem baseOff b ≤ 5 := hkLe5 b hb hkb
    have hpow : 2 ^ baseRecK wmem baseOff b ≤ 32 := Nat.pow_le_pow_right (by decide) hk5
    have hmask32 : mask < 32 := Nat.lt_of_lt_of_le hMaskLt hpow
    have hshl : (1#32 <<< BitVec.ofNat 32 mask).getLsbD midx = decide (midx = mask) := by
      have hmidx32 : midx < 32 := Nat.lt_of_lt_of_le hmidx hpow
      have hdec : ∀ m0 k0 : Fin 32,
          (1#32 <<< BitVec.ofNat 32 m0.1).getLsbD k0.1 = decide (k0.1 = m0.1) := by decide
      exact hdec ⟨mask, hmask32⟩ ⟨midx, hmidx32⟩
    rw [BitVec.getLsbD_or, hshl] at hbit
    cases hme : decide (midx = mask)
    · rw [hme, Bool.or_false] at hbit
      exact hSound b hb hkb midx hmidx hbit
    · have hmeq : midx = mask := of_decide_eq_true hme
      subst hmeq
      exact ⟨hPop, hEnt⟩
  · rw [rdU32At_wrU32Bin_disjoint hoff (by omega)] at hbit
    exact hSound b hb hkb midx hmidx hbit

private theorem vg_bin_ev_sound {curVars : Nat} {vals : List (BitVec 8)}
    {F_cur : List (List Nat)} {wmem0 wmem : List UInt8}
    {baseOff gmOff nBase b0 mask : Nat} {l0 l1 : BitVec 32}
    (hBaseBnd : baseOff + 32 * nBase ≤ gmOff) (hGmBnd : gmOff + 4 * nBase ≤ wmem.length)
    (hpre : ∀ i < gmOff, wmem[i]? = wmem0[i]?)
    (hWf : ∀ b < nBase, BaseRecWf wmem0 baseOff curVars vals b)
    (hSound : GotMaskSound wmem baseOff gmOff nBase F_cur)
    (hb0 : b0 < nBase) (hmask : mask < 4) (hknd2 : baseRecKind wmem baseOff b0 = 2)
    (hpop : (swarPopcnt32 (BitVec.ofNat 32 mask) &&& 1#32).toNat =
      (baseRecRhs wmem baseOff b0).toNat ^^^ 1)
    (hl0 : l0 = (rdU32At wmem (baseOff + 32 * b0 + 12) <<< 1) |||
      (BitVec.ofNat 32 mask &&& 1#32))
    (hl1 : l1 = (rdU32At wmem (baseOff + 32 * b0 + 16) <<< 1) |||
      ((BitVec.ofNat 32 mask >>> 1) &&& 1#32))
    (hCurVars : curVars < 2 ^ 30)
    (hEnt : (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat])) :
    GotMaskSound
      (wrU32Bin wmem (gmOff + 4 * b0)
        (rdU32At wmem (gmOff + 4 * b0) ||| (1#32 <<< BitVec.ofNat 32 mask)))
      baseOff gmOff nBase F_cur := by
  have hkLe5 : ∀ b < nBase, baseRecKind wmem baseOff b = 2 ∨ baseRecKind wmem baseOff b = 3 →
      baseRecK wmem baseOff b ≤ 5 := by
    intro b hb hkb
    have h32 : 32 * b + 32 ≤ 32 * nBase := by omega
    have hwb := hWf b hb
    have hkeq : baseRecKind wmem0 baseOff b = baseRecKind wmem baseOff b := by
      simp only [baseRecKind]; exact congrArg UInt8.toNat (rdU8_congr_bin (hpre _ (by omega))).symm
    have hke : baseRecK wmem baseOff b = baseRecK wmem0 baseOff b := by
      simp only [baseRecK]; exact congrArg UInt8.toNat (rdU8_congr_bin (hpre _ (by omega)))
    dsimp only [BaseRecWf] at hwb; rw [hkeq] at hwb
    rcases hkb with hk2 | hk3
    · rw [hk2] at hwb; simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hwb
      rcases hwb.2.1 with ⟨_, h2⟩ | ⟨h23, _⟩ <;> omega
    · rw [hk3] at hwb; simp only [show (3 : Nat) ≠ 1 by decide, ↓reduceIte] at hwb
      rcases hwb.2.1 with ⟨h32', _⟩ | ⟨_, _, h5⟩ <;> omega
  have h32b : 32 * b0 + 32 ≤ 32 * nBase := by omega
  have hkeq0 : baseRecKind wmem0 baseOff b0 = 2 := by
    rw [← hknd2]; simp only [baseRecKind]
    exact congrArg UInt8.toNat (rdU8_congr_bin (hpre _ (by omega))).symm
  have hk2 : baseRecK wmem baseOff b0 = 2 := by
    have hwb := hWf b0 hb0
    have hke : baseRecK wmem baseOff b0 = baseRecK wmem0 baseOff b0 := by
      simp only [baseRecK]; exact congrArg UInt8.toNat (rdU8_congr_bin (hpre _ (by omega)))
    dsimp only [BaseRecWf] at hwb; rw [hkeq0] at hwb
    simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hwb
    rcases hwb.2.1 with ⟨_, h2⟩ | ⟨h23, _⟩ <;> omega
  let v0 := rdU32At wmem (baseOff + 32 * b0 + 12)
  let v1 := rdU32At wmem (baseOff + 32 * b0 + 16)
  have hvars : baseRecVars wmem baseOff b0 = [v0.toNat, v1.toNat] := by
    dsimp only [baseRecVars]
    have hk' : (rdU8 wmem (baseOff + 32 * b0 + 1)).toNat = 2 := hk2
    rw [hk']; have hr2 : List.range 2 = [0, 1] := rfl; simp [hr2, v0, v1]
  have hvarsLt : ∀ v ∈ baseRecVars wmem baseOff b0, v < curVars := by
    intro v hv
    have hwb := hWf b0 hb0
    have hveq : baseRecVars wmem baseOff b0 = baseRecVars wmem0 baseOff b0 := by
      dsimp only [baseRecVars]
      have hke : (rdU8 wmem (baseOff + 32 * b0 + 1)).toNat =
          (rdU8 wmem0 (baseOff + 32 * b0 + 1)).toNat :=
        congrArg UInt8.toNat (rdU8_congr_bin (hpre _ (by omega)))
      rw [hke]; apply List.map_congr_left; intro t ht; rw [List.mem_range] at ht
      have hk3 : baseRecK wmem0 baseOff b0 = 2 := by
        rw [← hk2]; simp only [baseRecK]
        exact congrArg UInt8.toNat (rdU8_congr_bin (hpre _ (by omega))).symm
      have htk : t < 2 := by rw [← hk3]; exact ht
      exact congrArg BitVec.toNat (rdU32At_congr_bin fun k hk => hpre _ (by omega))
    dsimp only [BaseRecWf] at hwb; rw [hkeq0] at hwb
    simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hwb
    rw [hveq] at hv; exact (hwb.2.2.2 v hv).1
  have hv0Lt : v0.toNat < 2 ^ 31 := by
    have h0 := hvarsLt v0.toNat (by rw [hvars]; simp); omega
  have hv1Lt : v1.toNat < 2 ^ 31 := by
    have h1 := hvarsLt v1.toNat (by rw [hvars]; simp); omega
  have hl0n : l0.toNat = 2 * v0.toNat + mask % 2 := by
    rw [hl0]
    rcases (by omega : mask = 0 ∨ mask = 1 ∨ mask = 2 ∨ mask = 3) with rfl | rfl | rfl | rfl
    · simpa [v0] using bitvec_shl1_or_bit v0 0#32 hv0Lt (Or.inl rfl)
    · simpa [v0] using bitvec_shl1_or_bit v0 1#32 hv0Lt (Or.inr rfl)
    · simpa [v0] using bitvec_shl1_or_bit v0 0#32 hv0Lt (Or.inl rfl)
    · simpa [v0] using bitvec_shl1_or_bit v0 1#32 hv0Lt (Or.inr rfl)
  have hl1n : l1.toNat = 2 * v1.toNat + (mask / 2) % 2 := by
    rw [hl1]
    rcases (by omega : mask = 0 ∨ mask = 1 ∨ mask = 2 ∨ mask = 3) with rfl | rfl | rfl | rfl
    · simpa [v1] using bitvec_shl1_or_bit v1 0#32 hv1Lt (Or.inl rfl)
    · simpa [v1] using bitvec_shl1_or_bit v1 0#32 hv1Lt (Or.inl rfl)
    · simpa [v1] using bitvec_shl1_or_bit v1 1#32 hv1Lt (Or.inr rfl)
    · simpa [v1] using bitvec_shl1_or_bit v1 1#32 hv1Lt (Or.inr rfl)
  have hEnt' : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (xorMaskClause (baseRecVars wmem baseOff b0) mask)) := by
    rw [hvars, xorMaskClause_k2 hmask, ← hl0n, ← hl1n]; exact hEnt
  exact got_mask_sound_set hb0 hBaseBnd hGmBnd hkLe5 hSound (Or.inl hknd2)
    (by rw [hk2]; omega) hpop hEnt'

private theorem prep_rd32_call {Γ : Env} (hRd : Γ.Has "vg_rd32" vgRd32Spec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} (_hx : XgHdrInv F0 F_cur hp h ext vs)
    {memBase off : BitVec 64} {wmem : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off.toNat + 4 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m) :
    Γ "vg_rd32" [i64, i64] [i32] (memBase, off, ()) m
      (fun r m' => r = (rdU32At wmem off.toNat, ()) ∧ m' = m)
      (fun _ _ _ _ => False) := by
  refine hRd (memBase, off, ()) m _ _ ⟨wmem, SearchPrepMem hp h ext vs ⋆ R,
    hoff, hw64, sep_cast hm (by ac_rfl), ⟨rfl, rfl⟩⟩

private theorem prep_rd16_call {Γ : Env} (hRd : Γ.Has "vg_rd16" vgRd16Spec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} (_hx : XgHdrInv F0 F_cur hp h ext vs)
    {memBase off : BitVec 64} {wmem : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off.toNat + 2 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m) :
    Γ "vg_rd16" [i64, i64] [i32] (memBase, off, ()) m
      (fun r m' => r = (rdU16At wmem off.toNat, ()) ∧ m' = m)
      (fun _ _ _ _ => False) := by
  refine hRd (memBase, off, ()) m _ _ ⟨wmem, SearchPrepMem hp h ext vs ⋆ R,
    hoff, hw64, sep_cast hm (by ac_rfl), ⟨rfl, rfl⟩⟩

private theorem prep_rd8_call {Γ : Env} (hRd : Γ.Has "vg_rd8" vgRd8Spec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} (_hx : XgHdrInv F0 F_cur hp h ext vs)
    {memBase off : BitVec 64} {wmem : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off.toNat + 1 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m) :
    Γ "vg_rd8" [i64, i64] [i32] (memBase, off, ()) m
      (fun r m' => r = (BitVec.ofNat 32 (rdU8 wmem off.toNat).toNat, ()) ∧ m' = m)
      (fun _ _ _ _ => False) := by
  refine hRd (memBase, off, ()) m _ _ ⟨wmem, SearchPrepMem hp h ext vs ⋆ R,
    hoff, hw64, sep_cast hm (by ac_rfl), ⟨rfl, rfl⟩⟩

private theorem prep_popcnt32_call {Γ : Env} (hPop : Γ.Has "vg_popcnt32" vgPopcnt32Spec)
    (x : BitVec 32) (m : Mem 64) :
    Γ "vg_popcnt32" [i32] [i32] (x, ()) m
      (fun r m' => r = (swarPopcnt32 x, ()) ∧ m' = m)
      (fun _ _ _ _ => False) :=
  hPop (x, ()) m _ _ ⟨rfl, rfl⟩

private theorem bv64_add_nat (x : BitVec 64) (k : Nat) (hk : x.toNat + k < 2 ^ 64) :
    (x + BitVec.ofNat 64 k).toNat = x.toNat + k := by
  have hk2 : k < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2, Nat.mod_eq_of_lt hk]

private theorem bv64_ofNat_add (n k : Nat) :
    BitVec.ofNat 64 n + (BitVec.ofNat 64 k : BitVec 64) = BitVec.ofNat 64 (n + k) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private theorem bv64_ofNat_add4 (n : Nat) :
    BitVec.ofNat 64 n + 4 = BitVec.ofNat 64 (n + 4) := bv64_ofNat_add n 4

private theorem bv64_ofNat_add8 (n : Nat) :
    BitVec.ofNat 64 n + 8 = BitVec.ofNat 64 (n + 8) := bv64_ofNat_add n 8

private theorem bv64_ofNat_add12 (n : Nat) :
    BitVec.ofNat 64 n + 12 = BitVec.ofNat 64 (n + 12) := bv64_ofNat_add n 12

private theorem bv64_ofNat_add2 (n : Nat) :
    BitVec.ofNat 64 n + 2 = BitVec.ofNat 64 (n + 2) := bv64_ofNat_add n 2

private theorem bv64_ofNat_add16 (n : Nat) :
    BitVec.ofNat 64 n + 16 = BitVec.ofNat 64 (n + 16) := bv64_ofNat_add n 16

private theorem bv64_ofNat_add1 (n : Nat) :
    BitVec.ofNat 64 n + 1 = BitVec.ofNat 64 (n + 1) := bv64_ofNat_add n 1

private theorem bv64_ofNat_add_toNat (n k : Nat) (hk : n + k < 2 ^ 64) :
    (BitVec.ofNat 64 n + BitVec.ofNat 64 k).toNat = n + k := by
  rw [bv64_ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

private theorem bv64_recAddr_eq (outOff : BitVec 64) (b : BitVec 32)
    (_hb : outOff.toNat + 32 + 32 * b.toNat < 2 ^ 64) :
    outOff + 32 + BitVec.setWidth 64 b * 32 =
      BitVec.ofNat 64 (outOff.toNat + 32 + 32 * b.toNat) := by
  have hb64 : b.toNat < 2 ^ 64 := Nat.lt_trans b.isLt (by decide)
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb64]
  omega

private theorem bv64_gmAddr_eq (memBase : BitVec 64) (b : BitVec 32) (gmOff : Nat) :
    memBase + BitVec.ofNat 64 gmOff + BitVec.setWidth 64 b * 4 =
      memBase + BitVec.ofNat 64 (gmOff + 4 * b.toNat) := by
  have hb64 : b.toNat < 2 ^ 64 := Nat.lt_trans b.isLt (by decide)
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb64]
  omega

private theorem vg_bin_bev_addrs (outOff : BitVec 64) (nBase nCev : BitVec 32)
    (e gmOff wlen : Nat)
    (hBevBnd : outOff.toNat + 32 + 32 * nBase.toNat + 12 * nCev.toNat + 16 * (e + 1) ≤ gmOff)
    (hGmLen : gmOff ≤ wlen) (hw64 : wlen < 2 ^ 64) :
    let bevOffN := outOff.toNat + 32 + 32 * nBase.toNat + 12 * nCev.toNat + 16 * e
    let bevAddr :=
      ((outOff + 32 + BitVec.setWidth 64 nBase * 32) + BitVec.setWidth 64 nCev * 12) +
        BitVec.ofNat 64 e * 16
    bevOffN + 16 ≤ gmOff ∧
    bevOffN + 16 ≤ wlen ∧
    bevOffN + 16 < 2 ^ 64 ∧
    bevAddr = BitVec.ofNat 64 bevOffN ∧
    bevAddr.toNat + 4 ≤ wlen ∧
    (bevAddr + 4).toNat + 2 ≤ wlen ∧
    (bevAddr + 8).toNat + 4 ≤ wlen ∧
    (bevAddr + 12).toNat + 4 ≤ wlen ∧
    (BitVec.ofNat 64 bevOffN).toNat = bevOffN ∧
    (BitVec.ofNat 64 (bevOffN + 4)).toNat = bevOffN + 4 ∧
    (BitVec.ofNat 64 (bevOffN + 8)).toNat = bevOffN + 8 ∧
    (BitVec.ofNat 64 (bevOffN + 12)).toNat = bevOffN + 12 := by
  intro bevOffN bevAddr
  have h1 : bevOffN + 16 ≤ gmOff := by dsimp only [bevOffN]; omega
  have h2 : bevOffN + 16 ≤ wlen := by omega
  have h3 : bevOffN + 16 < 2 ^ 64 := by omega
  have he64 : e < 2 ^ 64 := by dsimp only [bevOffN] at h3; omega
  have hbn64 : nBase.toNat < 2 ^ 64 := Nat.lt_trans nBase.isLt (by decide)
  have hcn64 : nCev.toNat < 2 ^ 64 := Nat.lt_trans nCev.isLt (by decide)
  have heq : bevAddr = BitVec.ofNat 64 bevOffN := by
    dsimp only [bevAddr, bevOffN]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt he64]
    omega
  have hn0 : (BitVec.ofNat 64 bevOffN).toNat = bevOffN := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn4 : (BitVec.ofNat 64 (bevOffN + 4)).toNat = bevOffN + 4 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn8 : (BitVec.ofNat 64 (bevOffN + 8)).toNat = bevOffN + 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn12 : (BitVec.ofNat 64 (bevOffN + 12)).toNat = bevOffN + 12 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨h1, h2, h3, heq, ?_, ?_, ?_, ?_, hn0, hn4, hn8, hn12⟩
  · rw [heq, hn0]; omega
  · rw [heq, bv64_ofNat_add4 bevOffN, hn4]; omega
  · rw [heq, bv64_ofNat_add8 bevOffN, hn8]; omega
  · rw [heq, bv64_ofNat_add12 bevOffN, hn12]; omega

private theorem vg_bin_rec_addrs (outOff : BitVec 64) (bBv nBaseBv : BitVec 32)
    (gmOff wlen : Nat) (hb : bBv.toNat < nBaseBv.toNat)
    (hBaseBnd : outOff.toNat + 32 + 32 * nBaseBv.toNat ≤ gmOff)
    (hGmBnd : gmOff + 4 * nBaseBv.toNat ≤ wlen) (hw64 : wlen < 2 ^ 64) :
    let recOffN := outOff.toNat + 32 + 32 * bBv.toNat
    let recAddr := outOff + 32 + BitVec.setWidth 64 bBv * 32
    recOffN + 32 ≤ gmOff ∧
    gmOff + 4 * bBv.toNat + 4 ≤ wlen ∧
    recOffN + 32 ≤ wlen ∧
    recOffN + 32 < 2 ^ 64 ∧
    recAddr = BitVec.ofNat 64 recOffN ∧
    recOffN + 1 ≤ wlen ∧
    recOffN + 2 + 1 ≤ wlen ∧
    recOffN + 12 + 4 ≤ wlen ∧
    recOffN + 16 + 4 ≤ wlen ∧
    (BitVec.ofNat 64 recOffN).toNat = recOffN ∧
    (BitVec.ofNat 64 recOffN + 2).toNat = recOffN + 2 ∧
    (BitVec.ofNat 64 recOffN + 12).toNat = recOffN + 12 ∧
    (BitVec.ofNat 64 recOffN + 16).toNat = recOffN + 16 := by
  intro recOffN recAddr
  have h1 : recOffN + 32 ≤ gmOff := by dsimp only [recOffN]; omega
  have h2 : gmOff + 4 * bBv.toNat + 4 ≤ wlen := by omega
  have h3 : recOffN + 32 ≤ wlen := by omega
  have h4 : recOffN + 32 < 2 ^ 64 := by omega
  have heq : recAddr = BitVec.ofNat 64 recOffN := bv64_recAddr_eq outOff bBv (by omega)
  have hn0 : (BitVec.ofNat 64 recOffN).toNat = recOffN := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn2 : (BitVec.ofNat 64 recOffN + 2).toNat = recOffN + 2 := by
    rw [bv64_ofNat_add2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn12 : (BitVec.ofNat 64 recOffN + 12).toNat = recOffN + 12 := by
    rw [bv64_ofNat_add12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn16 : (BitVec.ofNat 64 recOffN + 16).toNat = recOffN + 16 := by
    rw [bv64_ofNat_add16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨h1, h2, h3, h4, heq, by omega, by omega, by omega, by omega, hn0, hn2, hn12, hn16⟩

private theorem vg_bin_step_frame {wmem wmem0 : List UInt8}
    {gmOff nBase memCap b0 : Nat} {val : BitVec 32}
    (hb : b0 < nBase) (hwlen : wmem.length = wmem0.length)
    (hGmBnd : gmOff + 4 * nBase ≤ wmem.length)
    (hpre : ∀ i < gmOff, wmem[i]? = wmem0[i]?)
    (hpostR : ∀ i, gmOff + 4 * nBase ≤ i → i < memCap → wmem[i]? = wmem0[i]?) :
    let wmem' := wrU32Bin wmem (gmOff + 4 * b0) val
    wmem'.length = wmem0.length ∧
    (∀ i < gmOff, wmem'[i]? = wmem0[i]?) ∧
    (∀ i, gmOff + 4 * nBase ≤ i → i < memCap → wmem'[i]? = wmem0[i]?) := by
  have h1 : gmOff + 4 * b0 + 4 ≤ wmem.length := by omega
  refine ⟨by rw [wrU32Bin_length h1, hwlen], ?_, ?_⟩
  · intro i hi
    rw [wrU32Bin_getElem?_ne h1 (Or.inl (by omega))]
    exact hpre i hi
  · intro i hi1 hi2
    rw [wrU32Bin_getElem?_ne h1 (Or.inr (by omega))]
    exact hpostR i hi1 hi2

local macro "mkOp" code:term "," args:term : term =>
  `({ sig := _, code := $code, args := $args })

private def vgBinEvRecExpr
    (hp memBase gotMaskAddr recAddr : Val i64)
    (bBv maskBv l0 l1 : Val i32)
    (afterStore : Expr Val Cont [Ty.bool]) :
    Expr Val Cont [Ty.bool] :=
  .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
    (.var memBase, .var recAddr, ()) fun p =>
  .let_ (mkOp (.cmp .ne i32 .bool rfl), (.var p.fst, .imm 2#32, ())) fun p =>
  .jnz (.var p.fst) (.ret (.imm false, ()))
  (.let_ (mkOp (.add i64), (.var recAddr, .imm 2#64, ())) fun p =>
   .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
     (.var memBase, .var p.fst, ()) fun p =>
   .call (as := [i32]) (bs := [i32]) "vg_popcnt32" (.var maskBv, ()) fun p_1 =>
   .let_ (mkOp (.and i32), (.var p_1.fst, .imm 1#32, ())) fun p_2 =>
   .let_ (mkOp (.xor i32), (.var p.fst, .imm 1#32, ())) fun p =>
   .let_ (mkOp (.cmp .ne i32 .bool rfl), (.var p_2.fst, .var p.fst, ())) fun p =>
   .jnz (.var p.fst) (.ret (.imm false, ()))
   (.let_ (mkOp (.shl i32), (.imm 1#32, .var maskBv, ())) fun p =>
    .let_ (mkOp (.zext 32 64), (.var bBv, ())) fun p_3 =>
    .let_ (mkOp (.mul i64), (.var p_3.fst, .imm 4#64, ())) fun p_4 =>
    .let_ (mkOp (.add i64), (.var gotMaskAddr, .var p_4.fst, ())) fun p_5 =>
    .load i32 (.var p_5.fst) fun ld =>
    .let_ (mkOp (.and i32), (.var ld, .var p.fst, ())) fun p_6 =>
    .let_ (mkOp (.cmp .ne i32 .bool rfl), (.var p_6.fst, .imm 0#32, ())) fun p_7 =>
    .jnz (.var p_7.fst) (.ret (.imm false, ()))
    (.let_ (mkOp (.add i64), (.var recAddr, .imm 12#64, ())) fun p_8 =>
     .call (as := [i64, i64]) (bs := [i32]) "vg_rd32"
       (.var memBase, .var p_8.fst, ()) fun p_9 =>
     .let_ (mkOp (.add i64), (.var recAddr, .imm 16#64, ())) fun p_10 =>
     .call (as := [i64, i64]) (bs := [i32]) "vg_rd32"
       (.var memBase, .var p_10.fst, ()) fun p_11 =>
     .let_ (mkOp (.shl i32), (.var p_9.fst, .imm 1#32, ())) fun p_12 =>
     .let_ (mkOp (.and i32), (.var maskBv, .imm 1#32, ())) fun p_13 =>
     .let_ (mkOp (.or i32), (.var p_12.fst, .var p_13.fst, ())) fun p_14 =>
     .let_ (mkOp (.cmp .ne i32 .bool rfl), (.var l0, .var p_14.fst, ())) fun p_15 =>
     .jnz (.var p_15.fst) (.ret (.imm false, ()))
     (.let_ (mkOp (.shl i32), (.var p_11.fst, .imm 1#32, ())) fun p_16 =>
      .let_ (mkOp (.lshr i32), (.var maskBv, .imm 1#32, ())) fun p_17 =>
      .let_ (mkOp (.and i32), (.var p_17.fst, .imm 1#32, ())) fun p_18 =>
      .let_ (mkOp (.or i32), (.var p_16.fst, .var p_18.fst, ())) fun p_19 =>
      .let_ (mkOp (.cmp .ne i32 .bool rfl), (.var l1, .var p_19.fst, ())) fun p_20 =>
      .jnz (.var p_20.fst) (.ret (.imm false, ()))
      (.call (as := [i64, i32, i32]) (bs := [Ty.bool]) "kissat_has_binary"
        (.var hp, .var l0, .var l1, ()) fun p_21 =>
       .jnz (.var p_21.fst)
         (.let_ (mkOp (.zext 32 64), (.var bBv, ())) fun p_22 =>
          .let_ (mkOp (.mul i64), (.var p_22.fst, .imm 4#64, ())) fun p_23 =>
          .let_ (mkOp (.add i64), (.var gotMaskAddr, .var p_23.fst, ())) fun p_lhs =>
          .let_ (mkOp (.zext 32 64), (.var bBv, ())) fun p_24 =>
          .let_ (mkOp (.mul i64), (.var p_24.fst, .imm 4#64, ())) fun p_25 =>
          .let_ (mkOp (.add i64), (.var gotMaskAddr, .var p_25.fst, ())) fun p_rhs =>
          .load i32 (.var p_rhs.fst) fun ld2 =>
          .let_ (mkOp (.or i32), (.var ld2, .var p.fst, ())) fun p_26 =>
          .store (t := i32) (.var p_26.fst) (.var p_lhs.fst) afterStore)
         (.ret (.imm false, ())))))))

private theorem vg_bin_ev_rec_wp {Γ : Env}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hPop : Γ.Has "vg_popcnt32" vgPopcnt32Spec)
    (hBin : Γ.Has "kissat_has_binary" hasBinarySpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp memBase outOff gotMaskAddr : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem0 wmem : List UInt8} {gmOff nBase : Nat}
    {R : Mem 64 → Prop} {ml : Mem 64}
    {bBv maskBv l0 l1 : BitVec 32}
    {afterStore : Expr Val Cont [Ty.bool]} {Q : Post [Ty.bool]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hcurVars_lt : h.cur_vars.toNat < 2 ^ 30)
    (hwlen' : wmem.length = wmem0.length) (hw64' : wmem.length < 2 ^ 64)
    (hGm : gotMaskAddr = memBase + BitVec.ofNat 64 gmOff)
    (hBaseBnd : outOff.toNat + 32 + 32 * nBase ≤ gmOff)
    (hGmBndW : gmOff + 4 * nBase ≤ wmem.length)
    (hpre : ∀ i < gmOff, wmem[i]? = wmem0[i]?)
    (hWf : ∀ b < nBase, BaseRecWf wmem0 (outOff.toNat + 32) h.cur_vars.toNat vs.values b)
    (hSound' : GotMaskSound wmem (outOff.toNat + 32) gmOff nBase F_cur)
    (hb : bBv.toNat < nBase) (hmask4 : maskBv.toNat < 4)
    (hm' : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) ml)
    (hFail : Q (false, ()) ml)
    (hAfter :
      let wmem' := wrU32Bin wmem (gmOff + 4 * bBv.toNat)
        (rdU32At wmem (gmOff + 4 * bBv.toNat) |||
          (1#32 <<< BitVec.ofNat 32 maskBv.toNat))
      ∀ (m' : Mem 64),
        wmem'.length = wmem0.length →
        (∀ i < gmOff, wmem'[i]? = wmem0[i]?) →
        GotMaskSound wmem' (outOff.toNat + 32) gmOff nBase F_cur →
        (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
        wp Γ Q X afterStore m') :
    wp Γ Q X
      (vgBinEvRecExpr hp memBase gotMaskAddr
        (BitVec.ofNat 64 (outOff.toNat + 32 + 32 * bBv.toNat)) bBv maskBv l0 l1 afterStore)
      ml := by
  have hnB : bBv.toNat < nBase := hb
  let recOffN := outOff.toNat + 32 + 32 * bBv.toNat
  have hrecBnd : recOffN + 32 ≤ gmOff := by dsimp only [recOffN]; omega
  have hgm4W : gmOff + 4 * bBv.toNat + 4 ≤ wmem.length := by omega
  have hrec32_lt64 : recOffN + 32 < 2 ^ 64 := by omega
  have hrec_nat : (BitVec.ofNat 64 recOffN).toNat = recOffN := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrec2 : (BitVec.ofNat 64 recOffN + 2#64).toNat = recOffN + 2 := by
    rw [bv64_ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrec12 : (BitVec.ofNat 64 recOffN + 12#64).toNat = recOffN + 12 := by
    rw [bv64_ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrec16 : (BitVec.ofNat 64 recOffN + 16#64).toNat = recOffN + 16 := by
    rw [bv64_ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm_unfold : (Eq (h.toBytes.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h preprocessArrs vs ⋆ swpSchedRegion h ⋆ wasmMemBytes memBase wmem ⋆ R) ml := by
    unfold SearchPrepMem at hm'; exact sep_cast hm' (by ac_rfl)
  unfold vgBinEvRecExpr
  c0_hcall hRd8
  refine ⟨wmem, SearchPrepMem hp h ext vs ⋆ R, by rw [hrec_nat]; omega, hw64',
    sep_cast hm' (by ac_rfl), ?_⟩
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [Nat.mod_eq_of_lt (by omega : outOff.toNat + 32 + 32 * bBv.toNat < 2 ^ 64)] at hc
      have hknd2 : baseRecKind wmem (outOff.toNat + 32) bBv.toNat = 2 := by
        have hm1 : BitVec.ofNat 32 (rdU8 wmem recOffN).toNat = 2#32 := hc
        simpa [baseRecKind, recOffN] using congrArg BitVec.toNat hm1
      c0_hcall hRd8
      refine ⟨wmem, SearchPrepMem hp h ext vs ⋆ R, by rw [hrec2]; omega, hw64',
        by unfold SearchPrepMem; exact sep_cast hm_unfold (by ac_rfl), ?_⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          c0_hcall hPop
          dsimp only [vgPopcnt32Spec]
          sym =>
            fsteps_nogrp
            ftactic =>
              have hpopEq : (swarPopcnt32 (BitVec.ofNat 32 maskBv.toNat) &&& 1#32).toNat =
                  (baseRecRhs wmem (outOff.toNat + 32) bBv.toNat).toNat ^^^ 1 := by
                have hmb : BitVec.ofNat 32 maskBv.toNat = maskBv := by simp
                rw [hmb]
                have h1lt : (rdU8 wmem (recOffN + 2)).toNat < 2 ^ 32 :=
                  Nat.lt_trans (rdU8 _ _).toBitVec.isLt (by decide)
                have hm1 : swarPopcnt32 maskBv &&& 1#32 =
                    BitVec.ofNat 32 (rdU8 wmem ((recOffN + 2) % 2 ^ 64)).toNat ^^^ 1#32 := by
                  assumption
                rw [Nat.mod_eq_of_lt (by omega : recOffN + 2 < 2 ^ 64)] at hm1
                simpa [baseRecRhs, recOffN, BitVec.toNat_xor, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt h1lt] using congrArg BitVec.toNat hm1
              have hgmAddr : gotMaskAddr + BitVec.setWidth 64 bBv * 4 =
                  memBase + BitVec.ofNat 64 (gmOff + 4 * bBv.toNat) := by
                rw [hGm]; exact bv64_gmAddr_eq memBase bBv gmOff
              have hldGm : loadVal ml i32 (gotMaskAddr + BitVec.setWidth 64 bBv * 4) =
                  some (rdU32At wmem (gmOff + 4 * bBv.toNat)) := by
                rw [hgmAddr]
                exact load_wmem_u32_at (R := SearchPrepMem hp h ext vs ⋆ R)
                  hgm4W hw64' rfl (by unfold SearchPrepMem; exact sep_cast hm_unfold (by ac_rfl))
              rw [wp_load]
              refine ⟨rdU32At wmem (gmOff + 4 * bBv.toNat), hldGm, ?_⟩
              sym =>
                fsteps_nogrp
                ftactic =>
                  c0_hcall hRd32
                  refine ⟨wmem, SearchPrepMem hp h ext vs ⋆ R, by rw [hrec12]; omega, hw64',
                    by unfold SearchPrepMem; exact sep_cast hm_unfold (by ac_rfl), ?_⟩
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      c0_hcall hRd32
                      refine ⟨wmem, SearchPrepMem hp h ext vs ⋆ R,
                        by rw [hrec16]; omega, hw64',
                        by unfold SearchPrepMem; exact sep_cast hm_unfold (by ac_rfl), ?_⟩
                      rw [hrec12, hrec16]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          have hl0Eq : l0 =
                              (rdU32At wmem (outOff.toNat + 32 + 32 * bBv.toNat + 12) <<<
                                1) ||| (BitVec.ofNat 32 maskBv.toNat &&& 1#32) := by
                            simpa [recOffN] using (by assumption : l0 = _)
                          have hl1Eq : l1 =
                              (rdU32At wmem (outOff.toNat + 32 + 32 * bBv.toNat + 16) <<<
                                1) ||| ((BitVec.ofNat 32 maskBv.toNat >>> 1) &&& 1#32) := by
                            simpa [recOffN] using (by assumption : l1 = _)
                          have hm_prep : (SearchPrepMem hp h ext vs ⋆
                              (wasmMemBytes memBase wmem ⋆ R)) ml :=
                            by unfold SearchPrepMem; exact sep_cast hm_unfold (by ac_rfl)
                          refine ⟨_, _,
                            prep_hasBinary_call hBin hx (a := l0) (b := l1) hm_prep,
                            ?_, fun _ _ _ _ hf => False.elim hf⟩
                          rintro ⟨ok_bin, ⟨⟩⟩ _ ⟨hbin, rfl⟩
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              have ⟨_, _, _, _, hent⟩ := hbin (by assumption)
                              have hSound'' := vg_bin_ev_sound
                                (baseOff := outOff.toNat + 32) (gmOff := gmOff)
                                (nBase := nBase) (b0 := bBv.toNat) (mask := maskBv.toNat)
                                (l0 := l0) (l1 := l1)
                                hBaseBnd hGmBndW hpre hWf hSound' hnB hmask4
                                hknd2 hpopEq hl0Eq hl1Eq hcurVars_lt hent
                              rw [wp_load]
                              refine ⟨rdU32At wmem (gmOff + 4 * bBv.toNat), hldGm, ?_⟩
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rw [wp_store]
                                  have hst := store_bytes_u32
                                    (base := memBase) (bs := wmem)
                                    (off := gmOff + 4 * bBv.toNat)
                                    (rdU32At wmem (gmOff + 4 * bBv.toNat) |||
                                      (1#32 <<< maskBv))
                                    (R := SearchPrepMem hp h ext vs ⋆ R)
                                    hgm4W (Nat.le_of_lt hw64')
                                    (by unfold SearchPrepMem FullHdr.At
                                        unfold wasmMemBytes at hm_unfold
                                        exact sep_cast hm_unfold (by ac_rfl))
                                  rw [← hgmAddr] at hst
                                  refine ⟨hst.1, ?_⟩
                                  have hshlEq : (1#32 <<< maskBv) =
                                      (1#32 <<< BitVec.ofNat 32 maskBv.toNat) := by simp
                                  let valW := rdU32At wmem (gmOff + 4 * bBv.toNat) |||
                                    (1#32 <<< BitVec.ofNat 32 maskBv.toNat)
                                  let wmem' := wrU32Bin wmem (gmOff + 4 * bBv.toNat) valW
                                  have hlen' : wmem'.length = wmem0.length := by
                                    rw [wrU32Bin_length hgm4W, hwlen']
                                  have hpre' : ∀ i < gmOff, wmem'[i]? = wmem0[i]? := by
                                    intro i hi
                                    rw [wrU32Bin_getElem?_ne hgm4W (Or.inl (by omega))]
                                    exact hpre i hi
                                  exact hAfter _ hlen' hpre' hSound'' (by
                                    dsimp only [wmem', valW, wrU32Bin, wasmMemBytes]
                                    rw [Nat.mod_eq_of_lt (by omega : maskBv.toNat < 32)]
                                    have h2 := hst.2
                                    unfold SearchPrepMem at h2
                                    simp only [List.append_assoc, ← hshlEq] at h2 ⊢
                                    exact sep_cast h2 (by ac_rfl))

/-- WP soundness proof for `vg_check_bin_evs` against `vgCheckBinEvsSpec`. -/
public theorem vg_check_bin_evs_wp (Γ : Env)
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hRd16 : Γ.Has "vg_rd16" vgRd16Spec)
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hPop : Γ.Has "vg_popcnt32" vgPopcnt32Spec)
    (hBin : Γ.Has "kissat_has_binary" hasBinarySpec) :
    ∀ a m Q X, vgCheckBinEvsSpec a m Q X → Func.wp Γ Part1.vg_check_bin_evs_body a m Q X := by
  rintro ⟨hp, memBase, outOff, gotMaskAddr, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, ext, vs, wmem0, memCap, gmOff, R,
      hx, hwlen, hcap, hGm, hBevBnd, hGmBnd, hWf, hSound, hMem, hPost⟩
  dsimp only [vxgNBase, vxgNCev, vxgNBev, vxgBaseOff, vxgCevOff, vxgBevOff]
    at hBevBnd hGmBnd hWf hSound
  have hw64 : wmem0.length < 2 ^ 64 := by omega
  have hcurVars_lt : h.cur_vars.toNat < 2 ^ 30 := by
    have h1 := hx.bounds.dense.cur_vars_le
    have h2 := hx.bounds.dense.max_vars_lt
    unfold dimacsBound at h2
    omega
  let nBaseBv := rdU32At wmem0 (outOff.toNat + 8)
  let nCevBv := rdU32At wmem0 (outOff.toNat + 12)
  let nBevBv := rdU32At wmem0 (outOff.toNat + 16)
  have hGmBnd' : gmOff + 4 * nBaseBv.toNat ≤ wmem0.length := by
    dsimp only [nBaseBv]; omega
  have hBaseBnd' : outOff.toNat + 32 + 32 * nBaseBv.toNat ≤ gmOff := by
    dsimp only [nBaseBv]; omega
  have hBevBnd' : outOff.toNat + 32 + 32 * nBaseBv.toNat + 12 * nCevBv.toNat +
      16 * nBevBv.toNat ≤ gmOff := by
    dsimp only [nBaseBv, nCevBv, nBevBv]; omega
  have hGmLen : gmOff ≤ wmem0.length := by omega
  have hnBev64Lt : nBevBv.toNat < 2 ^ 64 := Nat.lt_trans nBevBv.isLt (by decide)
  have ho8 : (outOff + 8).toNat = outOff.toNat + 8 := bv64_add_nat outOff 8 (by omega)
  have ho12 : (outOff + 12).toNat = outOff.toNat + 12 := bv64_add_nat outOff 12 (by omega)
  have ho16 : (outOff + 16).toNat = outOff.toNat + 16 := bv64_add_nat outOff 16 (by omega)
  unfold Func.wp Part1.vg_check_bin_evs_body
  sym =>
    fsteps_nogrp
    ftactic =>
      c0_hcall hRd32
      refine ⟨wmem0, SearchPrepMem hp h ext vs ⋆ R, by rw [ho8]; omega, hw64,
        by unfold SearchPrepMem; exact sep_cast hMem (by ac_rfl), ?_⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          c0_hcall hRd32
          refine ⟨wmem0, SearchPrepMem hp h ext vs ⋆ R, by rw [ho12]; omega, hw64,
            by unfold SearchPrepMem; exact sep_cast hMem (by ac_rfl), ?_⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              c0_hcall hRd32
              refine ⟨wmem0, SearchPrepMem hp h ext vs ⋆ R, by rw [ho16]; omega, hw64,
                by unfold SearchPrepMem; exact sep_cast hMem (by ac_rfl), ?_⟩
              rw [ho8, ho12, ho16]
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_while_state1 (α := Nat × List UInt8)
                    (fun st => BitVec.ofNat 64 st.1)
                    (fun st => nBevBv.toNat - st.1)
                    (fun st ml =>
                      st.1 ≤ nBevBv.toNat ∧
                      st.2.length = wmem0.length ∧
                      (∀ i < gmOff, st.2[i]? = wmem0[i]?) ∧
                      (∀ i, gmOff + 4 * nBaseBv.toNat ≤ i → i < memCap → st.2[i]? = wmem0[i]?) ∧
                      GotMaskSound st.2 (outOff.toNat + 32) gmOff nBaseBv.toNat F_cur ∧
                      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase st.2 ⋆ R) ml)
                    ?_ ?_
                  · intro J hJ
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact hJ (0, wmem0) m
                          ⟨Nat.zero_le _, rfl, fun _ _ => rfl, fun _ _ _ => rfl, hSound, hMem⟩
                  · intro J ⟨e, wmem⟩ ml ⟨he_le, hwlen', hpre, hpostR, hSound', hm'⟩ hrec
                    rw [Blocks.get_here]; dsimp only
                    dsimp only at he_le hwlen' hpre hpostR hSound' hm' hrec
                    have hw64' : wmem.length < 2 ^ 64 := hwlen' ▸ hw64
                    have he_lt64 : e < 2 ^ 64 := by
                      have := nBevBv.isLt; omega
                    have he64 : (BitVec.ofNat 64 e).toNat = e := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt he_lt64]
                    have hnBev64 : (BitVec.setWidth 64 nBevBv).toNat = nBevBv.toNat := by
                      rw [BitVec.toNat_setWidth,
                        Nat.mod_eq_of_lt (Nat.lt_trans nBevBv.isLt (by decide))]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have he : e < nBevBv.toNat := by
                            dsimp only [nBevBv] at hnBev64Lt ⊢
                            have h1 := hc
                            rw [Nat.mod_eq_of_lt he_lt64, Nat.mod_eq_of_lt hnBev64Lt] at h1
                            exact h1
                          have hbevE : outOff.toNat + 32 + 32 * nBaseBv.toNat + 12 * nCevBv.toNat +
                              16 * (e + 1) ≤ gmOff := by
                            exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 16 he) _)
                              hBevBnd'
                          have hGmLen' : gmOff ≤ wmem.length := hwlen'.symm ▸ hGmLen
                          have hGmBndW : gmOff + 4 * nBaseBv.toNat ≤ wmem.length :=
                            hwlen'.symm ▸ hGmBnd'
                          have ⟨hbevBnd', hbevW, _, hbev_eq, hbev4W, hbev4_2W, hbev8W, hbev12W,
                              hbev_nat, hbev4_nat, hbev8_nat, hbev12_nat⟩ :=
                            vg_bin_bev_addrs outOff nBaseBv nCevBv e gmOff wmem.length
                              hbevE hGmLen' hw64'
                          let bevOffN := outOff.toNat + 32 + 32 * nBaseBv.toNat +
                            12 * nCevBv.toNat + 16 * e
                          c0_hcall hRd32
                          refine ⟨wmem, SearchPrepMem hp h ext vs ⋆ R, hbev4W, hw64',
                            by unfold SearchPrepMem; exact sep_cast hm' (by ac_rfl), ?_⟩
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              c0_hcall hRd16
                              refine ⟨wmem, SearchPrepMem hp h ext vs ⋆ R, hbev4_2W, hw64',
                                by unfold SearchPrepMem; exact sep_cast hm' (by ac_rfl), ?_⟩
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  c0_hcall hRd32
                                  refine ⟨wmem, SearchPrepMem hp h ext vs ⋆ R, hbev8W, hw64',
                                    by unfold SearchPrepMem; exact sep_cast hm' (by ac_rfl), ?_⟩
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      c0_hcall hRd32
                                      refine ⟨wmem, SearchPrepMem hp h ext vs ⋆ R, hbev12W, hw64',
                                        by unfold SearchPrepMem
                                           exact sep_cast hm' (by ac_rfl), ?_⟩
                                      rw [show ((outOff + 32 + BitVec.setWidth 64 nBaseBv * 32) +
                                          BitVec.setWidth 64 nCevBv * 12) +
                                            BitVec.ofNat 64 e * 16 =
                                          BitVec.ofNat 64 bevOffN from hbev_eq]
                                      have hbev4_eq : BitVec.ofNat 64 bevOffN + 4 =
                                          BitVec.ofNat 64 (bevOffN + 4) :=
                                        bv64_ofNat_add bevOffN 4
                                      have hbev8_eq : BitVec.ofNat 64 bevOffN + 8 =
                                          BitVec.ofNat 64 (bevOffN + 8) :=
                                        bv64_ofNat_add bevOffN 8
                                      have hbev12_eq : BitVec.ofNat 64 bevOffN + 12 =
                                          BitVec.ofNat 64 (bevOffN + 12) :=
                                        bv64_ofNat_add bevOffN 12
                                      rw [hbev4_eq, hbev8_eq, hbev12_eq]
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            exact hPost false wmem ml hwlen' hpre hpostR
                                              (fun h => by cases h) hm'
                                        · ftactic =>
                                            exact hPost false wmem ml hwlen' hpre hpostR
                                              (fun h => by cases h) hm'
                                        · ftactic =>
                                            have hbev_lt64 : bevOffN < 2 ^ 64 := by omega
                                            have hbev4_lt64 : bevOffN + 4 < 2 ^ 64 := by omega
                                            rw [Nat.mod_eq_of_lt hbev4_lt64] at hc
                                            let bBv := rdU32At wmem bevOffN
                                            let maskBv := rdU16At wmem (bevOffN + 4)
                                            have hb : bBv.toNat < nBaseBv.toNat := by
                                              have hc1 : ¬ (rdU32At wmem0
                                                  (outOff.toNat + 8)).toNat % 2 ^ 64 ≤
                                                  (rdU32At wmem (bevOffN % 2 ^ 64)).toNat %
                                                    2 ^ 64 := by
                                                rename_i hc1; exact hc1
                                              rw [Nat.mod_eq_of_lt hbev_lt64,
                                                Nat.mod_eq_of_lt
                                                  (Nat.lt_trans (rdU32At wmem0 _).isLt
                                                    (by decide)),
                                                Nat.mod_eq_of_lt
                                                  (Nat.lt_trans (rdU32At wmem _).isLt
                                                    (by decide))]
                                                at hc1
                                              exact Nat.lt_of_not_ge hc1
                                            have hmask4 : maskBv.toNat < 4 := by
                                              change ¬ (4#32 : BitVec 32).toNat ≤ maskBv.toNat
                                                at hc
                                              rw [show (4#32 : BitVec 32).toNat = 4 from rfl] at hc
                                              exact Nat.lt_of_not_ge hc
                                            let recOffN := outOff.toNat + 32 + 32 * bBv.toNat
                                            have ⟨_, hgm4W, _, _, hrecOff_eq, _, _, _, _,
                                                _, _, _, _⟩ :=
                                              vg_bin_rec_addrs outOff bBv nBaseBv gmOff wmem.length
                                                hb hBaseBnd' hGmBndW hw64'
                                            rw [hbev_nat, hbev4_nat, hbev8_nat, hbev12_nat]
                                            rw [show outOff + 32 +
                                                BitVec.setWidth 64 (rdU32At wmem bevOffN) * 32 =
                                                BitVec.ofNat 64 recOffN from hrecOff_eq]
                                            refine vg_bin_ev_rec_wp hRd32 hRd8 hPop hBin
                                              hx hcurVars_lt hwlen' hw64' hGm hBaseBnd' hGmBndW
                                              hpre hWf hSound' hb hmask4 hm'
                                              (hPost false wmem ml hwlen' hpre hpostR
                                                (fun h => by cases h) hm')
                                              ?_
                                            dsimp only
                                            intro m'' hlen'' hpre' hSound'' hm''
                                            have hpostR' : ∀ i, gmOff + 4 * nBaseBv.toNat ≤ i →
                                                i < memCap →
                                                (wrU32Bin wmem (gmOff + 4 * bBv.toNat)
                                                  (rdU32At wmem (gmOff + 4 * bBv.toNat) |||
                                                    (1#32 <<< BitVec.ofNat 32 maskBv.toNat)))[i]? =
                                                  wmem0[i]? := by
                                              intro i hi1 hi2
                                              rw [wrU32Bin_getElem?_ne hgm4W (Or.inr (by omega))]
                                              exact hpostR i hi1 hi2
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                rw [bv64_ofNat_add1 e]
                                                exact hrec (e + 1, _) _
                                                  (Nat.sub_lt_sub_left he (Nat.lt_succ_self e))
                                                  ⟨he, hlen'', hpre', hpostR', hSound'', hm''⟩
                      · ftactic =>
                          exact hPost true wmem ml hwlen' hpre hpostR (fun _ => hSound') hm'

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
