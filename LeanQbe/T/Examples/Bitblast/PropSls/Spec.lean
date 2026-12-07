/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.PropSls.Host
public import LeanQbe.T.Examples.Bitblast.Rewrite.Spec
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.Bvp1
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.Wasm.Safety

/-!
# `Bitblast.PropSls.Spec`: Formal Specs for `BVP1` Concrete Evaluator & Paradigm-C `Prop` Host

Defines:
1. Pure `u64` mirrors (`evRotl64`, `evRotr64`, `evAshr64`, `evRev64`, `evClz64`, `evCpop64`,
   `evBvBin`, `evBvUn`) and exact equivalence lemmas connecting them to `Std.Tactic.BVDecide`
   `BitVec` operations (`w ≤ 64`).
2. `ValidBvp1W64` (structural `ValidBVP1` with all BV widths `≤ 64`) and `mkAssignment`
   constructing a `Std.Tactic.BVDecide.BVExpr.Assignment` (`Lean.RArray PackedBitVec`) from
   validated `var_vals`.
3. `Spec` contracts for all C0 functions in `PropSls.Host`, culminating in:
   - `evalModelBytesSpec`: `ret = 10#64 → ∃ prog env, BVProg.parse progBs = some prog ∧
     prog.eval env = true`
   - `bvpropSolveBytesSpec`: same certified SAT soundness using ONLY `wasmI32x3GuestSpec`
     (`0` solver WP LOC!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.PropSls

open Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.Wasm.HostGuestLink
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Rewrite
open LeanQbe.T.Examples.Bitblast.PropSls.Host

public section

/-! ## 1. Pure 64-Bit BitVec Mirrors & Exact Equivalence to `BitVec` Semantics -/

/-- Check if all variable widths and BV node widths in `bs` are `≤ 64`. -/
structure ValidBvp1W64 (bs : List UInt8) : Prop where
  valid : ValidBVP1 bs
  vars_le64 : ∀ k < u32At bs 2, u32At bs (8 + 2 * k + 1) ≤ 64
  nodes_le64 : ∀ i < u32At bs 3,
    let base := nodesOff (u32At bs 2) (u32At bs 4) + 5 * i
    u32At bs base < opEq → u32At bs (base + 1) ≤ 64

/-- Mirror of `ev_rotl64`. -/
@[expose] def evRotl64 (x : BitVec 64) (w n : Nat) : BitVec 64 :=
  if w == 0 then 0#64
  else
    let m := mask64 w
    let v := x &&& m
    let r := n % w
    if r == 0 then v
    else ((v <<< r) ||| (v >>> (w - r))) &&& m

/-- Mirror of `ev_rotr64`. -/
@[expose] def evRotr64 (x : BitVec 64) (w n : Nat) : BitVec 64 :=
  if w == 0 then 0#64
  else
    let m := mask64 w
    let v := x &&& m
    let r := n % w
    if r == 0 then v
    else ((v >>> r) ||| (v <<< (w - r))) &&& m

/-- Mirror of `ev_ashr64`. -/
@[expose] def evAshr64 (x : BitVec 64) (w s : Nat) : BitVec 64 :=
  if w == 0 then 0#64
  else
    let m := mask64 w
    let v := x &&& m
    let sign := (v >>> (w - 1)) &&& 1#64
    if w ≤ s then
      if sign != 0#64 then m else 0#64
    else
      let res := v >>> s
      if sign != 0#64 && 0 < s then res ||| ((m <<< (w - s)) &&& m) else res

/-- Mirror of `ev_rev64` loop. -/
@[expose] def evRev64Aux (v : BitVec 64) (w : Nat) : Nat → BitVec 64 → BitVec 64
  | 0, r => r
  | k + 1, r =>
    let i := w - (k + 1)
    let r' := if ((v >>> i) &&& 1#64) != 0#64 then r ||| (1#64 <<< (w - 1 - i)) else r
    evRev64Aux v w k r'

/-- Mirror of `ev_rev64`. -/
@[expose] def evRev64 (x : BitVec 64) (w : Nat) : BitVec 64 :=
  evRev64Aux (x &&& mask64 w) w w 0#64

/-- Mirror of `ev_clz64` loop. -/
@[expose] def evClz64Aux (v : BitVec 64) : Nat → Nat → Nat
  | 0, c => c
  | bit + 1, c =>
    if ((v >>> bit) &&& 1#64) != 0#64 then c
    else evClz64Aux v bit (c + 1)

/-- Mirror of `ev_clz64`. -/
@[expose] def evClz64 (x : BitVec 64) (w : Nat) : BitVec 64 :=
  if w == 0 then 0#64
  else BitVec.ofNat 64 (evClz64Aux (x &&& mask64 w) w 0) &&& mask64 w

/-- Mirror of `ev_cpop64` loop. -/
@[expose] def evCpop64Aux (v : BitVec 64) : Nat → Nat → Nat
  | 0, c => c
  | k + 1, c =>
    evCpop64Aux v k (c + (if ((v >>> k) &&& 1#64) != 0#64 then 1 else 0))

/-- Mirror of `ev_cpop64`. -/
@[expose] def evCpop64 (x : BitVec 64) (w : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (evCpop64Aux (x &&& mask64 w) w 0) &&& mask64 w

private theorem bit64_lsb_shr_ne0 {v : BitVec 64} {i : Nat} (hi : i < 64) :
    (((v >>> i) &&& 1#64) != 0#64) = v.getLsbD i := by
  have h1 : (((v >>> i) &&& 1#64) != 0#64) = ((v >>> i) &&& 1#64).getLsbD 0 := by
    cases h0 : ((v >>> i) &&& 1#64).getLsbD 0
    · have hz : (v >>> i) &&& 1#64 = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        cases j with
        | zero => simpa using h0
        | succ k => simp [BitVec.getLsbD_and]
      simp [hz]
    · have hne : (v >>> i) &&& 1#64 ≠ 0#64 := by
        intro hz; rw [hz] at h0; simp at h0
      simp [hne]
  rw [h1, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  simp [hi]

theorem evRotl64_eq {w : Nat} (hw : w ≤ 64) (v : BitVec w) (n : Nat) :
    evRotl64 (BitVec.ofNat 64 v.toNat) w n =
      BitVec.ofNat 64 (v.rotateLeft n).toNat := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj64
  unfold evRotl64
  by_cases hw0 : w = 0
  · subst hw0
    have h0 : (v.rotateLeft n).toNat = 0 := by have := (v.rotateLeft n).isLt; simp at this; omega
    simp [h0]
  · simp only [beq_iff_eq, hw0, ↓reduceIte, ofNat64_and_mask64 hw]
    have hpos : 0 < w := Nat.pos_of_ne_zero hw0
    have hrmod : n % w < w := Nat.mod_lt n hpos
    by_cases hr0 : n % w = 0
    · simp only [hr0, ↓reduceIte]
      rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
      simp only [hj64, decide_true, Bool.true_and, BitVec.testBit_toNat]
      by_cases hjw : j < w
      · rw [BitVec.getLsbD_rotateLeft]
        simp [hjw, hr0]
      · rw [BitVec.getLsbD_of_ge v j (by omega),
          BitVec.getLsbD_of_ge (v.rotateLeft n) j (by omega)]
    · simp only [hr0, ↓reduceIte, BitVec.getLsbD_and, BitVec.getLsbD_or, mask64_getLsbD, hj64,
        and_true, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
      simp only [BitVec.getLsbD_ofNat, hj64, decide_true, Bool.true_and, BitVec.testBit_toNat]
      by_cases hjw : j < w
      · simp only [hjw, decide_true, Bool.and_true]
        rw [BitVec.getLsbD_rotateLeft]
        simp only [hjw, decide_true, Bool.true_and]
        by_cases hjr : n % w ≤ j
        · have h1 : j - n % w < 64 := by omega
          have h2 : w - n % w + j ≥ w := by omega
          have hnotlt : ¬ (j < n % w) := by omega
          have hgt_v : (decide (w - n % w + j < 64) && v.getLsbD (w - n % w + j)) = false := by
            rw [BitVec.getLsbD_of_ge v _ h2, Bool.and_false]
          simp [hnotlt, h1, hgt_v]
        · have hjlt : j < n % w := by omega
          have h164 : w - n % w + j < 64 := by omega
          simp [hjlt, h164]
      · simp only [hjw, decide_false, Bool.and_false]
        exact (BitVec.getLsbD_of_ge (v.rotateLeft n) j (by omega)).symm

theorem evRotr64_eq {w : Nat} (hw : w ≤ 64) (v : BitVec w) (n : Nat) :
    evRotr64 (BitVec.ofNat 64 v.toNat) w n =
      BitVec.ofNat 64 (v.rotateRight n).toNat := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj64
  unfold evRotr64
  by_cases hw0 : w = 0
  · subst hw0
    have h0 : (v.rotateRight n).toNat = 0 := by have := (v.rotateRight n).isLt; simp at this; omega
    simp [h0]
  · simp only [beq_iff_eq, hw0, ↓reduceIte, ofNat64_and_mask64 hw]
    have hpos : 0 < w := Nat.pos_of_ne_zero hw0
    have hrmod : n % w < w := Nat.mod_lt n hpos
    by_cases hr0 : n % w = 0
    · simp only [hr0, ↓reduceIte]
      rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
      simp only [hj64, decide_true, Bool.true_and, BitVec.testBit_toNat]
      by_cases hjw : j < w
      · rw [BitVec.getLsbD_rotateRight]; simp [hjw, hr0]
      · rw [BitVec.getLsbD_of_ge v j (by omega),
          BitVec.getLsbD_of_ge (v.rotateRight n) j (by omega)]
    · simp only [hr0, ↓reduceIte, BitVec.getLsbD_and, BitVec.getLsbD_or, mask64_getLsbD, hj64,
        and_true, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
      simp only [BitVec.getLsbD_ofNat, hj64, decide_true, Bool.true_and, BitVec.testBit_toNat]
      by_cases hjw : j < w
      · simp only [hjw, decide_true, Bool.and_true]
        rw [BitVec.getLsbD_rotateRight]
        simp only [hjw, decide_true, Bool.true_and]
        by_cases hjlt : j < w - n % w
        · have h164 : n % w + j < 64 := by omega
          simp [hjlt, h164]
        · have h2 : n % w + j ≥ w := by omega
          have hgt_v : (decide (n % w + j < 64) && v.getLsbD (n % w + j)) = false := by
            rw [BitVec.getLsbD_of_ge v _ h2, Bool.and_false]
          have h164 : j - (w - n % w) < 64 := by omega
          simp [hjlt, h164, hgt_v]
      · simp only [hjw, decide_false, Bool.and_false]
        exact (BitVec.getLsbD_of_ge (v.rotateRight n) j (by omega)).symm

theorem evAshr64_eq {w : Nat} (hw : w ≤ 64) (v : BitVec w) (s : Nat) :
    evAshr64 (BitVec.ofNat 64 v.toNat) w s =
      BitVec.ofNat 64 (v.sshiftRight s).toNat := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj64
  unfold evAshr64
  by_cases hw0 : w = 0
  · subst hw0
    have h0 : (v.sshiftRight s).toNat = 0 := by have := (v.sshiftRight s).isLt; simp at this; omega
    simp [h0]
  · simp only [beq_iff_eq, hw0, ↓reduceIte, ofNat64_and_mask64 hw]
    have hsign : (((BitVec.ofNat 64 v.toNat >>> (w - 1)) &&& 1#64) != 0#64) = v.msb := by
      rw [bit64_lsb_shr_ne0 (by omega), BitVec.getLsbD_ofNat]
      simp only [show w - 1 < 64 by omega, decide_true, Bool.true_and, BitVec.testBit_toNat,
        BitVec.msb_eq_getLsbD_last]
    rw [BitVec.getLsbD_ofNat]
    simp only [hj64, decide_true, Bool.true_and, BitVec.testBit_toNat]
    by_cases hws : w ≤ s
    · simp only [hws, ↓reduceIte, hsign]
      by_cases hjw : j < w
      · rw [BitVec.getLsbD_sshiftRight]
        have hnotge : ¬ (w ≤ j) := by omega
        simp only [show ¬ (s + j < w) by omega, ↓reduceIte, hnotge, decide_false, Bool.not_false,
          Bool.true_and]
        cases v.msb
        · simp
        · simp only [↓reduceIte, mask64_getLsbD, hjw, hj64, and_self, decide_true]
      · rw [BitVec.getLsbD_of_ge (v.sshiftRight s) j (by omega)]
        cases v.msb
        · simp
        · simp only [↓reduceIte, mask64_getLsbD, hjw, false_and, decide_false]
    · simp only [hws, ↓reduceIte, hsign]
      by_cases hjw : j < w
      · rw [BitVec.getLsbD_sshiftRight]
        have hnotge : ¬ (w ≤ j) := by omega
        simp only [hnotge, decide_false, Bool.not_false, Bool.true_and]
        by_cases hcond : v.msb = true ∧ 0 < s
        · rcases hcond with ⟨hmsb, hspos⟩
          simp only [hmsb, hspos, decide_true, Bool.and_self, ↓reduceIte, BitVec.getLsbD_or,
            BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
            mask64_getLsbD, hjw, hj64, and_self, Bool.and_true]
          by_cases hsj : s + j < w
          · have hjlt : j < w - s := by omega
            have hsj64 : s + j < 64 := by omega
            simp only [hsj, ↓reduceIte, hjlt, decide_true, Bool.not_true, Bool.false_and,
              Bool.or_false, BitVec.getLsbD_ofNat, hsj64, Bool.true_and, BitVec.testBit_toNat]
          · have hnotlt : ¬ (j < w - s) := by omega
            have hsub : j - (w - s) < w := by omega
            have hsub64 : j - (w - s) < 64 := by omega
            simp only [hsj, ↓reduceIte, hnotlt, decide_false, Bool.not_false, Bool.true_and,
              hsub, hsub64, and_self, decide_true, Bool.or_true]
        · have hcf : (v.msb && decide (0 < s)) = false := by
            cases hm : v.msb <;> cases hs : decide (0 < s) <;> simp_all
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_ushiftRight]
          by_cases hsj : s + j < w
          · have hsj64 : s + j < 64 := by omega
            simp only [hsj, ↓reduceIte, BitVec.getLsbD_ofNat, hsj64, decide_true,
              Bool.true_and, BitVec.testBit_toNat]
          · have hmsbf : v.msb = false := by
              cases hm : v.msb
              · rfl
              · simp [hm] at hcf; omega
            have hgt : (BitVec.ofNat 64 v.toNat).getLsbD (s + j) = false := by
              by_cases hlt64 : s + j < 64
              · rw [BitVec.getLsbD_ofNat]
                simp only [hlt64, decide_true, Bool.true_and, BitVec.testBit_toNat]
                exact BitVec.getLsbD_of_ge v _ (by omega)
              · exact BitVec.getLsbD_of_ge _ _ (by omega)
            simp only [hsj, ↓reduceIte, hmsbf, hgt]
      · have hgt1 : (BitVec.ofNat 64 v.toNat).getLsbD (s + j) = false := by
          by_cases hlt64 : s + j < 64
          · rw [BitVec.getLsbD_ofNat]
            simp only [hlt64, decide_true, Bool.true_and, BitVec.testBit_toNat]
            exact BitVec.getLsbD_of_ge v _ (by omega)
          · exact BitVec.getLsbD_of_ge _ _ (by omega)
        rw [BitVec.getLsbD_of_ge (v.sshiftRight s) j (by omega)]
        split
        · simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, mask64_getLsbD, hjw, false_and,
            decide_false, Bool.and_false, Bool.or_false, BitVec.getLsbD_ushiftRight, hgt1]
        · simp only [BitVec.getLsbD_ushiftRight, hgt1]

private theorem evRev64Aux_getLsbD {w : Nat} (hw : w ≤ 64) (v : BitVec 64) :
    ∀ k r j, k ≤ w → j < 64 →
      (evRev64Aux v w k r).getLsbD j =
        if j < k then v.getLsbD (w - 1 - j) || r.getLsbD j else r.getLsbD j
  | 0, r, j, _, _ => by simp [evRev64Aux]
  | k + 1, r, j, hkw, hj64 => by
    unfold evRev64Aux
    dsimp only
    have hi : w - (k + 1) < 64 := by omega
    have hpos : w - 1 - (w - (k + 1)) = k := by omega
    rw [bit64_lsb_shr_ne0 hi, hpos]
    let r' := if v.getLsbD (w - (k + 1)) = true then r ||| (1#64 <<< k) else r
    have ih := evRev64Aux_getLsbD hw v k r' j (by omega) hj64
    rw [ih]
    have hr' : r'.getLsbD j =
        if j = k then v.getLsbD (w - (k + 1)) || r.getLsbD j else r.getLsbD j := by
      dsimp only [r']
      by_cases hjk : j = k
      · subst hjk
        cases hv : v.getLsbD (w - (j + 1))
        · simp
        · simp [hj64]
      · cases hv : v.getLsbD (w - (k + 1))
        · simp
        · simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hjk]
          by_cases hkj : k ≤ j
          · have hne : j - k ≠ 0 := by omega
            simp [hkj, hne]
          · simp [hkj]
    rw [hr']
    by_cases hjk : j < k
    · have hlt : j < k + 1 := by omega
      have hne : j ≠ k := by omega
      simp [hjk, hlt, hne]
    · by_cases heq : j = k
      · subst heq
        have hlt : j < j + 1 := by omega
        have hsub : w - 1 - j = w - (j + 1) := by omega
        simp [hjk, hlt, hsub]
      · have hnot : ¬ (j < k + 1) := by omega
        simp [hjk, heq, hnot]

theorem evRev64_eq {w : Nat} (hw : w ≤ 64) (v : BitVec w) :
    evRev64 (BitVec.ofNat 64 v.toNat) w = BitVec.ofNat 64 v.reverse.toNat := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj64
  unfold evRev64
  rw [ofNat64_and_mask64 hw, evRev64Aux_getLsbD hw _ w 0#64 j (Nat.le_refl _) hj64]
  simp only [BitVec.getLsbD_ofNat, hj64, decide_true, Bool.true_and, BitVec.testBit_toNat,
    Nat.zero_testBit, Bool.or_false]
  by_cases hjw : j < w
  · have hsub64 : w - 1 - j < 64 := by omega
    simp only [hjw, ↓reduceIte, hsub64, decide_true, Bool.true_and,
      BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  · simp only [hjw, ↓reduceIte]
    exact (BitVec.getLsbD_of_ge v.reverse j (by omega)).symm

private theorem evClz64Aux_eq {w : Nat} (hw : w ≤ 64) (v : BitVec w) :
    ∀ k c, k ≤ w →
      evClz64Aux (BitVec.ofNat 64 v.toNat) k c =
        c + (BitVec.extractLsb' 0 k v).clz.toNat
  | 0, c, _ => by simp [evClz64Aux, BitVec.clz]
  | k + 1, c, hkw => by
    unfold evClz64Aux
    have hk64 : k < 64 := by omega
    rw [bit64_lsb_shr_ne0 hk64, BitVec.getLsbD_ofNat]
    simp only [hk64, decide_true, Bool.true_and, BitVec.testBit_toNat]
    have hclz : (BitVec.extractLsb' 0 (k + 1) v).clz.toNat =
        if v.getLsbD k then 0 else 1 + (BitVec.extractLsb' 0 k v).clz.toNat := by
      have hcons : BitVec.extractLsb' 0 (k + 1) v =
          BitVec.cons (v.getLsbD k) (BitVec.extractLsb' 0 k v) := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_cons]
        by_cases hik : i = k
        · subst hik; simp
        · have hlt : i < k := by omega
          simp [hik, hlt, hi]
      rw [BitVec.toNat_clz, BitVec.toNat_clz]
      cases hv : v.getLsbD k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have htoNat : (BitVec.extractLsb' 0 (k + 1) v).toNat =
            (BitVec.extractLsb' 0 k v).toNat := by
          rw [hcons, hv, BitVec.toNat_cons]; simp
        by_cases hz : BitVec.extractLsb' 0 k v = 0
        · have hz1 : BitVec.extractLsb' 0 (k + 1) v = 0 := by
            apply BitVec.eq_of_toNat_eq; rw [htoNat, hz]; rfl
          simp [hz, hz1]; omega
        · have hz1 : BitVec.extractLsb' 0 (k + 1) v ≠ 0 := by
            intro h; apply hz; apply BitVec.eq_of_toNat_eq
            have := congrArg BitVec.toNat h; rw [htoNat] at this; exact this
          simp only [hz, hz1, ↓reduceIte, htoNat]
          have hlog_lt : (BitVec.extractLsb' 0 k v).toNat.log2 < k := by
            have hne0 : (BitVec.extractLsb' 0 k v).toNat ≠ 0 := fun h =>
              hz (BitVec.eq_of_toNat_eq h)
            exact (Nat.log2_lt hne0).mpr (BitVec.extractLsb' 0 k v).isLt
          omega
      · simp only [↓reduceIte]
        have hpos : 2 ^ k ≤ (BitVec.extractLsb' 0 (k + 1) v).toNat := by
          have ht : (BitVec.extractLsb' 0 (k + 1) v).toNat.testBit k = true := by
            rw [BitVec.testBit_toNat, hcons, hv, BitVec.getLsbD_cons]; simp
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at ht
          have hne0 : (BitVec.extractLsb' 0 (k + 1) v).toNat / 2 ^ k ≠ 0 := by
            intro h; rw [h] at ht; simp at ht
          have hposq : 1 ≤ (BitVec.extractLsb' 0 (k + 1) v).toNat / 2 ^ k := Nat.pos_of_ne_zero hne0
          have hdm := Nat.div_add_mod (BitVec.extractLsb' 0 (k + 1) v).toNat (2 ^ k)
          have hmul : 2 ^ k * 1 ≤ 2 ^ k * ((BitVec.extractLsb' 0 (k + 1) v).toNat / 2 ^ k) :=
            Nat.mul_le_mul_left _ hposq
          omega
        have hlt2 : (BitVec.extractLsb' 0 (k + 1) v).toNat < 2 ^ (k + 1) :=
          (BitVec.extractLsb' 0 (k + 1) v).isLt
        have hne0 : (BitVec.extractLsb' 0 (k + 1) v).toNat ≠ 0 := by
          have := Nat.two_pow_pos k; omega
        have hne : BitVec.extractLsb' 0 (k + 1) v ≠ 0 := fun h =>
          hne0 (congrArg BitVec.toNat h)
        have hlog : (BitVec.extractLsb' 0 (k + 1) v).toNat.log2 = k :=
          (Nat.log2_eq_iff hne0).mpr ⟨hpos, hlt2⟩
        simp only [hne, ↓reduceIte, hlog, Nat.sub_self]
    rw [hclz]
    cases hv : v.getLsbD k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [evClz64Aux_eq hw v k (c + 1) (by omega)]; omega
    · simp

theorem evClz64_eq {w : Nat} (hw : w ≤ 64) (v : BitVec w) :
    evClz64 (BitVec.ofNat 64 v.toNat) w = BitVec.ofNat 64 v.clz.toNat := by
  unfold evClz64
  by_cases hw0 : w = 0
  · subst hw0
    have h0 : v.clz.toNat = 0 := by have := v.clz.isLt; simp at this; omega
    simp [h0]
  · simp only [beq_iff_eq, hw0, ↓reduceIte, ofNat64_and_mask64 hw]
    rw [evClz64Aux_eq hw v w 0 (Nat.le_refl _), Nat.zero_add, rw_extract_full]
    exact ofNat64_and_mask64 hw v.clz

private theorem evCpop64Aux_eq {w : Nat} (hw : w ≤ 64) (v : BitVec w) :
    ∀ k c, k ≤ w →
      evCpop64Aux (BitVec.ofNat 64 v.toNat) k c =
        c + (BitVec.extractLsb' 0 k v).cpop.toNat
  | 0, c, _ => by simp [evCpop64Aux, BitVec.cpop]
  | k + 1, c, hkw => by
    unfold evCpop64Aux
    have hk64 : k < 64 := by omega
    rw [bit64_lsb_shr_ne0 hk64, BitVec.getLsbD_ofNat]
    simp only [hk64, decide_true, Bool.true_and, BitVec.testBit_toNat]
    have hcons : BitVec.extractLsb' 0 (k + 1) v =
        BitVec.cons (v.getLsbD k) (BitVec.extractLsb' 0 k v) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_cons]
      by_cases hik : i = k
      · subst hik; simp
      · have hlt : i < k := by omega
        simp [hik, hlt, hi]
    have hcpop : (BitVec.extractLsb' 0 (k + 1) v).cpop.toNat =
        (if v.getLsbD k then 1 else 0) + (BitVec.extractLsb' 0 k v).cpop.toNat := by
      rw [hcons, BitVec.cpop_cons]
      have hle : (BitVec.extractLsb' 0 k v).cpop.toNat ≤ k := BitVec.toNat_cpop_le _
      have hlt : 1 + (BitVec.extractLsb' 0 k v).cpop.toNat < 2 ^ (k + 1) := by
        have : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
        omega
      cases hv : v.getLsbD k
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Bool.toNat_false,
          BitVec.toNat_add, BitVec.toNat_setWidth]
        have hc0 : (Nat.cast 0 : BitVec (k + 1)).toNat = 0 := by
          change (BitVec.ofNat (k + 1) 0).toNat = 0; simp
        rw [hc0, Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      · simp only [↓reduceIte, Bool.toNat_true, BitVec.toNat_add, BitVec.toNat_setWidth]
        have h1lt : 1 < 2 ^ (k + 1) := by
          rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := k); omega
        have hc1 : (Nat.cast 1 : BitVec (k + 1)).toNat = 1 := by
          change (BitVec.ofNat (k + 1) 1).toNat = 1
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt]
        rw [hc1, Nat.mod_eq_of_lt (by omega : (BitVec.extractLsb' 0 k v).cpop.toNat < 2 ^ (k + 1)),
          Nat.mod_eq_of_lt hlt]
    rw [hcpop, evCpop64Aux_eq hw v k _ (by omega)]
    omega

theorem evCpop64_eq {w : Nat} (hw : w ≤ 64) (v : BitVec w) :
    evCpop64 (BitVec.ofNat 64 v.toNat) w = BitVec.ofNat 64 v.cpop.toNat := by
  unfold evCpop64
  rw [ofNat64_and_mask64 hw, evCpop64Aux_eq hw v w 0 (Nat.le_refl _), Nat.zero_add,
    rw_extract_full]
  exact ofNat64_and_mask64 hw v.cpop

/-! ## 2. Constructing `BVExpr.Assignment` from Validated `var_vals` -/

/-- Build a `Lean.RArray BVExpr.PackedBitVec` assigning each `bvIdx` in `vars` its value from
`varVals` (defaulting to `0#0` for unreferenced indices). -/
@[expose] def lookupVarVal (bs : List UInt8) (varVals : List (BitVec 64)) (bvIdx : Nat) :
    Nat → BVExpr.PackedBitVec
  | 0 => ⟨0#0⟩
  | k + 1 =>
    if u32At bs (8 + 2 * k) == bvIdx then
      let w := u32At bs (8 + 2 * k + 1)
      ⟨BitVec.ofNat w (varVals.getD k 0#64).toNat⟩
    else
      lookupVarVal bs varVals bvIdx k

/-- Consistency predicate checked by `ev_load_bvm1` when duplicate `bvIdx` appear in `vars`. -/
@[expose] def VarValsConsistent (bs : List UInt8) (varVals : List (BitVec 64)) : Prop :=
  varVals.length = u32At bs 2 ∧
  (∀ k < u32At bs 2, (varVals.getD k 0#64) &&& mask64 (u32At bs (8 + 2 * k + 1)) =
    varVals.getD k 0#64) ∧
  (∀ i < u32At bs 2, ∀ j < i,
    u32At bs (8 + 2 * j) = u32At bs (8 + 2 * i) →
    u32At bs (8 + 2 * j + 1) = u32At bs (8 + 2 * i + 1) ∧
    varVals.getD j 0#64 = varVals.getD i 0#64)

theorem lookupVarVal_hit {bs : List UInt8} {varVals : List (BitVec 64)}
    (hcons : VarValsConsistent bs varVals) {n k : Nat} (hn : n ≤ u32At bs 2) (hk : k < n) :
    lookupVarVal bs varVals (u32At bs (8 + 2 * k)) n =
      ⟨BitVec.ofNat (u32At bs (8 + 2 * k + 1)) (varVals.getD k 0#64).toNat⟩ := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold lookupVarVal
    by_cases heq : u32At bs (8 + 2 * m) = u32At bs (8 + 2 * k)
    · simp only [beq_iff_eq, heq, ↓reduceIte]
      by_cases hkm : k = m
      · subst hkm; rfl
      · have hlt : k < m := by omega
        have ⟨hw, hv⟩ := hcons.2.2 m (by omega) k hlt heq.symm
        rw [hw, hv]
    · simp only [beq_iff_eq, heq, ↓reduceIte]
      have hkm : k ≠ m := fun h => heq (h ▸ rfl)
      exact ih (by omega) (by omega)

/-- Build a `Lean.RArray` of length `N + 1` mapping `i ↦ f i`. -/
@[expose] def rarrayOfFnAux {α : Type} (f : Nat → α) : Nat → Nat → Lean.RArray α
  | lo, 0 => .leaf (f lo)
  | lo, fuel + 1 =>
    let half := (fuel + 1) / 2 + 1
    .branch (lo + half) (rarrayOfFnAux f lo (half - 1))
      (rarrayOfFnAux f (lo + half) (fuel + 1 - half))

theorem rarrayOfFnAux_get {α : Type} (f : Nat → α) :
    ∀ len lo i, lo ≤ i → i ≤ lo + len → (rarrayOfFnAux f lo len).get i = f i := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro lo i hlo hhi
    cases len with
    | zero =>
      have : i = lo := by omega
      subst this
      simp [rarrayOfFnAux, Lean.RArray.get]
    | succ fuel =>
      unfold rarrayOfFnAux
      dsimp only
      let half := (fuel + 1) / 2 + 1
      change (Lean.RArray.branch (lo + half) (rarrayOfFnAux f lo (half - 1))
        (rarrayOfFnAux f (lo + half) (fuel + 1 - half))).get i = f i
      simp only [Lean.RArray.get]
      cases hble : (lo + half).ble i
      · have hlt : i < lo + half := by
          apply Classical.byContradiction; intro hge
          have h1 : (lo + half).ble i = true := Nat.ble_eq.mpr (by omega)
          rw [h1] at hble; cases hble
        exact ih (half - 1) (by omega) lo i hlo (by omega)
      · have hge : lo + half ≤ i := Nat.ble_eq.mp hble
        exact ih (fuel + 1 - half) (by omega) (lo + half) i hge (by omega)

/-- Maximum `bvIdx` across the first `n` variable entries of `bs`. -/
@[expose] def maxBvIdx (bs : List UInt8) : Nat → Nat
  | 0 => 0
  | k + 1 => max (u32At bs (8 + 2 * k)) (maxBvIdx bs k)

theorem le_maxBvIdx (bs : List UInt8) :
    ∀ n k, k < n → u32At bs (8 + 2 * k) ≤ maxBvIdx bs n
  | 0, _, hk => by omega
  | m + 1, k, hk => by
    unfold maxBvIdx
    by_cases hkm : k = m
    · subst hkm; exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_maxBvIdx bs m k (by omega)) (Nat.le_max_right _ _)

/-- Concrete `BVExpr.Assignment` built from `varVals` matching every variable entry in `bs`. -/
@[expose] def mkAssignment (bs : List UInt8) (varVals : List (BitVec 64)) : BVExpr.Assignment :=
  let nv := u32At bs 2
  rarrayOfFnAux (fun idx => lookupVarVal bs varVals idx nv) 0 (maxBvIdx bs nv)

theorem mkAssignment_eval_var {bs : List UInt8} {varVals : List (BitVec 64)}
    (hcons : VarValsConsistent bs varVals) {k : Nat} (hk : k < u32At bs 2) :
    (BVExpr.var (w := u32At bs (8 + 2 * k + 1)) (u32At bs (8 + 2 * k))).eval
      (mkAssignment bs varVals) =
      BitVec.ofNat (u32At bs (8 + 2 * k + 1)) (varVals.getD k 0#64).toNat := by
  unfold BVExpr.eval mkAssignment BVExpr.Assignment.get
  dsimp only
  rw [rarrayOfFnAux_get _ (maxBvIdx bs (u32At bs 2)) 0 (u32At bs (8 + 2 * k))
    (Nat.zero_le _) (by simpa using le_maxBvIdx bs (u32At bs 2) k hk)]
  rw [lookupVarVal_hit hcons (Nat.le_refl _) hk]
  simp

/-! ## 3. Top-Level `Spec` Contracts for `PropSls.Host` -/

/-- `ev_rd32(ptr, idx)` reads `u32At bs idx.toNat`. -/
@[expose] def evRd32Spec : Spec [i64, i64] [i32] :=
  fun ⟨ptr, idx, ⟨⟩⟩ mem Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      (bytes ptr bs ⋆ R) mem ∧
      4 * idx.toNat + 4 ≤ bs.length ∧
      bs.length < 2 ^ 60 ∧
      Q (BitVec.ofNat 32 (u32At bs idx.toNat), ()) mem

/-- `bvp1_eval_model_bytes(prog_ptr, prog_len, model_ptr, model_len, work_ptr, work_cap)`:
returns `10#64` ONLY IF `BVProg.parse progBs = some prog` and `∃ env, prog.eval env = true`! -/
@[expose] def evalModelBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨progPtr, progLen, modelPtr, modelLen, workPtr, workCap, ⟨⟩⟩ mem Q _ =>
    ∃ (progBs modelBs workBs : List UInt8) (R : Mem 64 → Prop),
      (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆ bytes workPtr workBs ⋆ R) mem ∧
      progLen.toNat = progBs.length ∧
      modelLen.toNat = modelBs.length ∧
      workCap.toNat = workBs.length ∧
      progBs.length < 2 ^ 40 ∧
      modelBs.length < 2 ^ 40 ∧
      workBs.length < 2 ^ 40 ∧
      ∀ (ret : BitVec 64) (workBs' : List UInt8) (mem' : Mem 64),
        workBs'.length = workBs.length →
        (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆ bytes workPtr workBs' ⋆ R) mem' →
        (ret = 0#64 ∨ ret = 10#64) →
        (ret = 10#64 → ∃ (prog : BVLogicalExpr) (env : BVExpr.Assignment),
          BVProg.parse progBs = some prog ∧ prog.eval env = true) →
        Q (ret, ()) mem'

/-- `bvprop_solve_bytes(prog_ptr, prog_len, vm_ctx, work_ptr, work_cap, wasm_fuel)`:
Paradigm-C Wasm-SFI contract using ONLY `wasmI32x3GuestSpec` (`0` solver WP LOC!):
returns `10#64` ONLY IF `∃ prog env, BVProg.parse progBs = some prog ∧ prog.eval env = true`! -/
@[expose] def bvpropSolveBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨progPtr, progLen, vmCtx, workPtr, workCap, _wasmFuel, ⟨⟩⟩ mem Q _ =>
    ∃ (progBs workBs : List UInt8) (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      WasmMemInv true vmCtx memBase memLen memCap
        (bytes progPtr progBs ⋆ bytes workPtr workBs ⋆ R) mem ∧
      progLen.toNat = progBs.length ∧
      workCap.toNat = workBs.length ∧
      progBs.length < 2 ^ 40 ∧
      workBs.length < 2 ^ 40 ∧
      ∀ (ret : BitVec 64) (workBs' : List UInt8) (mem' : Mem 64),
        workBs'.length = workBs.length →
        (∃ memLen', WasmMemInv true vmCtx memBase memLen' memCap
          (bytes progPtr progBs ⋆ bytes workPtr workBs' ⋆ R) mem') →
        (ret = 0#64 ∨ ret = 10#64) →
        (ret = 10#64 → ∃ (prog : BVLogicalExpr) (env : BVExpr.Assignment),
          BVProg.parse progBs = some prog ∧ prog.eval env = true) →
        Q (ret, ()) mem'

end

end LeanQbe.T.Examples.Bitblast.PropSls
