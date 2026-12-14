/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckSpecs
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Cells
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.8 WPs for `SLVS1` Wire Sizing & Validation (`KrawczykCheckValWp.lean`)

`Γ`-parametric FrameCalc V2.8 (`<= std3`, `0 sorry`, zero `bv_omega`, zero `sep_ac`) WP proofs for:
1. `slvs1_expected_bytes_wp` (fn 18)
2. `slvs1_scratch_bytes_wp` (fn 19)
3. `slvs1_validate_dag_wp` (fn 20)
4. `slvs1_validate_vars_wp` (fn 21)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.ValWp

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.NumOpt.Slvs.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Src.KrawczykCheck
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Specs
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Helpers
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. BitVec, Alignment, `array64` U32/U64 Load, & `f64` Predicate Helpers -/

private theorem bv64_align8_eq {x : BitVec 64} (hx : x.toNat + 7 < 2 ^ 64) :
    (x + 7#64) &&& ~~~7#64 = BitVec.ofNat 64 (slvs1Align8 x.toNat) := by
  have h1 := bv64_align8_toNat x (by unfold align8; omega)
  apply BitVec.eq_of_toNat_eq
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold slvs1Align8; omega)]
  rfl

private theorem bv64_and_not3_eq_zero_iff (flags : BitVec 64) :
    (flags &&& ~~~3#64 = 0#64) ↔ flags.toNat < 4 := by
  have hsh : (flags &&& ~~~3#64) = (flags >>> (2 : Nat)) <<< (2 : Nat) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, hi]
    by_cases h2 : i < 2
    · have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · simp [BitVec.getLsbD]
      · simp [BitVec.getLsbD, show Nat.testBit 3 1 = true by decide]
    · have h3 : (3#64 : BitVec 64).getLsbD i = false := by
        have hlt : 3 < 2 ^ i := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 2 ≤ i by omega); omega
        simp [BitVec.getLsbD, show (3#64 : BitVec 64).toNat = 3 from rfl,
          Nat.testBit_lt_two_pow hlt]
      simp only [h3, h2, decide_false, decide_true, Bool.not_false, Bool.and_true, Bool.true_and]
      congr 1; omega
  have htn : (flags &&& ~~~3#64).toNat = (flags.toNat / 4) * 4 := by
    rw [hsh, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 2 = 4 from rfl,
      Nat.mod_eq_of_lt (by have := flags.isLt; omega)]
  constructor
  · intro h; have := congrArg BitVec.toNat h; rw [htn] at this
    change (flags.toNat / 4) * 4 = 0 at this; omega
  · intro h; apply BitVec.eq_of_toNat_eq; rw [htn]
    change (flags.toNat / 4) * 4 = 0; omega

private theorem bv64_and1_ne_zero_iff (flags : BitVec 64) :
    (flags &&& 1#64 ≠ 0#64) ↔ flags.toNat % 2 = 1 := by
  have h1 : (flags &&& 1#64).toNat = flags.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro hne
    have : (flags &&& 1#64).toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
    omega
  · intro hmod heq
    have := congrArg BitVec.toNat heq
    change (flags &&& 1#64).toNat = 0 at this; omega

private theorem bv64_and2_ne_zero_iff (flags : BitVec 64) :
    (flags &&& 2#64 ≠ 0#64) ↔ (flags.toNat / 2) % 2 = 1 := by
  have h2 : (flags &&& 2#64).toNat = ((flags.toNat / 2) % 2) * 2 := by
    have htest : (flags &&& 2#64) = ((flags >>> (1 : Nat)) &&& 1#64) <<< (1 : Nat) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
      cases i with
      | zero => simp [BitVec.getLsbD]
      | succ j =>
        cases j with
        | zero => simp [BitVec.getLsbD, show Nat.testBit 2 1 = true by decide]
        | succ k =>
          have hlt2 : 2 < 2 ^ (k + 2) := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 2 ≤ k + 2 by omega); omega
          have hlt1 : 1 < 2 ^ (k + 1) := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ k + 1 by omega); omega
          simp [BitVec.getLsbD, show (2#64 : BitVec 64).toNat = 2 from rfl,
            show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.testBit_lt_two_pow hlt2, Nat.testBit_lt_two_pow hlt1]
    rw [htest, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
    have hlt : (flags.toNat / 2 ^ 1) % 2 ^ 1 * 2 ^ 1 < 2 ^ 64 := by
      have : (flags.toNat / 2 ^ 1) % 2 ^ 1 < 2 := Nat.mod_lt _ (by decide)
      omega
    rw [Nat.mod_eq_of_lt hlt]
  constructor
  · intro hne
    have : (flags &&& 2#64).toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
    omega
  · intro hmod heq
    have := congrArg BitVec.toNat heq
    change (flags &&& 2#64).toNat = 0 at this; omega

/-! ## 2. `slvs1_expected_bytes_wp` (`18`) & `slvs1_scratch_bytes_wp` (`19`) -/

public theorem slvs1_expected_bytes_wp (Γ : Env) :
    ∀ xs m Q X, slvs1ExpectedBytesSpec xs m Q X →
      Func.wp Γ slvs1_expected_bytes.body xs m Q X := by
  dsimp [slvs1_expected_bytes]
  rintro ⟨flags, nVars, mEqs, nNodes, nConsts, nGuards, ⟨⟩⟩ m Q X hQ
  unfold slvs1ExpectedBytesSpec at hQ
  unfold Func.wp slvs1_expected_bytes_body
  sym =>
    fsteps
    all_goals ftactic =>
      first
      | (have hbad : slvs1ValidDims flags.toNat nVars.toNat mEqs.toNat
            nNodes.toNat nConsts.toNat nGuards.toNat = false := by
           unfold slvs1ValidDims
           have h0 := bv64_and_not3_eq_zero_iff flags
           have h1 := bv64_and1_ne_zero_iff flags
           have h2 := bv64_and2_ne_zero_iff flags
           c0_grind
         unfold slvs1ExpectedBytes at hQ
         simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hQ
         exact hQ)
      | (have h0 := bv64_and_not3_eq_zero_iff flags
         have h1 := bv64_and1_ne_zero_iff flags
         have h2 := bv64_and2_ne_zero_iff flags
         have hlt4 : flags.toNat < 4 := by c0_grind
         have hv1 : 1 ≤ nVars.toNat ∧ nVars.toNat ≤ 2048 := by c0_grind
         have hm1 : 1 ≤ mEqs.toNat ∧ mEqs.toNat ≤ 2048 ∧ mEqs.toNat ≤ nVars.toNat := by c0_grind
         have hn1 : 1 ≤ nNodes.toNat ∧ nNodes.toNat ≤ 65536 := by c0_grind
         have hc1 : nConsts.toNat ≤ 65536 := by c0_grind
         have halM : (4#64 * mEqs + 7#64) &&& ~~~7#64 =
             BitVec.ofNat 64 (((4 * mEqs.toNat + 7) / 8) * 8) := by
           have hm4 : (4#64 * mEqs).toNat = 4 * mEqs.toNat := by
             rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
               Nat.mod_eq_of_lt (by omega)]
           have h := bv64_align8_eq (x := 4#64 * mEqs) (by omega)
           rwa [hm4] at h
         have halG : nGuards.toNat ≤ 2048 →
             (4#64 * nGuards + 7#64) &&& ~~~7#64 =
               BitVec.ofNat 64 (((4 * nGuards.toNat + 7) / 8) * 8) := fun hg => by
           have hg4 : (4#64 * nGuards).toNat = 4 * nGuards.toNat := by
             rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
               Nat.mod_eq_of_lt (by omega)]
           have h := bv64_align8_eq (x := 4#64 * nGuards) (by omega)
           rwa [hg4] at h
         try rw [halM]
         try rw [halG (by c0_grind)]
         refine Eq.mpr (congrArg (fun v => Q (v, ()) m) ?_) hQ
         unfold slvs1ExpectedBytes slvs1ValidDims slvs1PayloadBytesRaw slvs1Align8
         apply BitVec.eq_of_toNat_eq
         c0_grind)

public theorem slvs1_scratch_bytes_wp (Γ : Env) :
    ∀ xs m Q X, slvs1ScratchBytesSpec xs m Q X →
      Func.wp Γ slvs1_scratch_bytes.body xs m Q X := by
  dsimp [slvs1_scratch_bytes]
  rintro ⟨flags, nVars, mEqs, nNodes, ⟨⟩⟩ m Q X ⟨hV, hM, hN, hQ⟩
  unfold Func.wp slvs1_scratch_bytes_body
  sym =>
    fsteps
    all_goals ftactic =>
      have h1 := bv64_and1_ne_zero_iff flags
      have halV : (4#64 * nVars + 7#64) &&& ~~~7#64 =
          BitVec.ofNat 64 (((4 * nVars.toNat + 7) / 8) * 8) := by
        have hv4 : (4#64 * nVars).toNat = 4 * nVars.toNat := by
          rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have h := bv64_align8_eq (x := 4#64 * nVars) (by omega)
        rwa [hv4] at h
      try rw [halV]
      refine Eq.mpr (congrArg (fun v => Q (v, ()) m) ?_) hQ
      unfold slvs1ScratchBytes slvs1Align8
      apply BitVec.eq_of_toNat_eq
      c0_grind

#assert_std3 slvs1_expected_bytes_wp
#assert_std3 slvs1_scratch_bytes_wp

/-! ## 3. Header Bounds, `f64` BitVec Bridges, & FrameCalc U32 Sub-Word Helpers -/

private theorem checkHeader_bounds {ws : List (BitVec 64)} (hhdr : slvs1CheckHeader ws = true) :
    let flags := slvs1GetU32 ws 0 2
    let nVars := slvs1GetU32 ws 0 3
    let mEqs := slvs1GetU32 ws 0 4
    let nNodes := slvs1GetU32 ws 0 5
    let nConsts := slvs1GetU32 ws 0 6
    let nGuards := slvs1GetU32 ws 0 7
    let boxGdt := (flags / 2) % 2 == 1
    flags < 4 ∧
    (1 ≤ nVars ∧ nVars ≤ 2048) ∧
    (1 ≤ mEqs ∧ mEqs ≤ 2048 ∧ mEqs ≤ nVars) ∧
    (1 ≤ nNodes ∧ nNodes ≤ 65536) ∧
    nConsts ≤ 65536 ∧
    ((boxGdt = true → nGuards ≤ 2048) ∧ (boxGdt = false → nGuards = 0)) ∧
    ws.length * 8 = slvs1ExpectedBytes flags nVars mEqs nNodes nConsts nGuards ∧
    ws.length * 8 = slvs1PayloadBytesRaw flags nVars mEqs nNodes nConsts nGuards ∧
    ws.length < 2 ^ 56 := by
  have hH := slvs1CheckHeader_sound hhdr
  have hlenEq : ws.length * 8 = slvs1ExpectedBytes (slvs1GetU32 ws 0 2) (slvs1GetU32 ws 0 3)
      (slvs1GetU32 ws 0 4) (slvs1GetU32 ws 0 5) (slvs1GetU32 ws 0 6) (slvs1GetU32 ws 0 7) := by
    unfold slvs1CheckHeader at hhdr
    by_cases h8 : ws.length < 8
    · rw [ite_eq_left h8] at hhdr; cases hhdr
    · rw [ite_eq_right h8] at hhdr
      simp only [Bool.and_eq_true] at hhdr
      exact (of_decide_eq_true hhdr.1.1.1.2).2.2
  have hValid : slvs1ValidDims (slvs1GetU32 ws 0 2) (slvs1GetU32 ws 0 3) (slvs1GetU32 ws 0 4)
      (slvs1GetU32 ws 0 5) (slvs1GetU32 ws 0 6) (slvs1GetU32 ws 0 7) = true := by
    unfold slvs1ValidDims
    have h1 := hH.1; have h2 := hH.2.1; have h3 := hH.2.2.1
    have h4 := hH.2.2.2.1; have h5 := hH.2.2.2.2.1; have h6 := hH.2.2.2.2.2.1
    unfold slvs1MaxVars slvs1MaxEqs slvs1MaxNodes slvs1MaxConsts slvs1MaxGuards at *
    by_cases hbg : ((slvs1GetU32 ws 0 2 / 2) % 2 == 1) = true
    · have := h6.1 hbg
      simp only [hbg, ↓reduceIte, Bool.not_eq_true', Bool.or_eq_false_iff,
        beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
    · have := h6.2 (Bool.eq_false_iff.mpr hbg)
      simp only [hbg, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', Bool.or_eq_false_iff,
        beq_eq_false_iff_ne, decide_eq_false_iff_not, bne_eq_false_iff_eq]; omega
  have hRaw : ws.length * 8 = slvs1PayloadBytesRaw (slvs1GetU32 ws 0 2) (slvs1GetU32 ws 0 3)
      (slvs1GetU32 ws 0 4) (slvs1GetU32 ws 0 5) (slvs1GetU32 ws 0 6) (slvs1GetU32 ws 0 7) := by
    rw [hlenEq]; unfold slvs1ExpectedBytes; simp only [hValid, ↓reduceIte]
  have hwsLt : ws.length < 2 ^ 56 := by
    have h1 := hH.2.1; have h2 := hH.2.2.1; have h3 := hH.2.2.2.1
    have h4 := hH.2.2.2.2.1; have h5 := hH.2.2.2.2.2.1
    unfold slvs1MaxVars slvs1MaxEqs slvs1MaxNodes slvs1MaxConsts slvs1MaxGuards at *
    have hngLe : slvs1GetU32 ws 0 7 ≤ 2048 := by
      by_cases hbg : (slvs1GetU32 ws 0 2 / 2 % 2 == 1) = true
      · exact h5.1 hbg
      · have := h5.2 (Bool.eq_false_iff.mpr hbg); omega
    have hm8 : 8 * slvs1GetU32 ws 0 4 * slvs1GetU32 ws 0 4 ≤ 8 * 2048 * 2048 :=
      Nat.mul_le_mul (by omega) h2.2.1
    unfold slvs1PayloadBytesRaw slvs1Align8 slvs1HdrBytes at hRaw
    dsimp only at hRaw
    split at hRaw <;> (try split at hRaw) <;> (try split at hRaw) <;> omega
  exact ⟨hH.1, hH.2.1, hH.2.2.1, hH.2.2.2.1, hH.2.2.2.2.1, hH.2.2.2.2.2.1, hlenEq, hRaw, hwsLt⟩

private theorem bv32_zext64_ofNat {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

private theorem slvs1GetU32_lt_2_32 (ws : List (BitVec 64)) (w0 j : Nat) :
    slvs1GetU32 ws w0 j < 2 ^ 32 := by
  unfold slvs1GetU32; dsimp only
  split
  · exact Nat.mod_lt _ (by decide)
  · have hlt := (ws.getD (w0 + j / 2) 0#64).isLt; omega

private theorem ofInt32_ofBytes_toBytes4 (x : Int) :
    BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x)) = BitVec.ofInt 32 x := by
  have hmod : Int.toBytes 4 x = Int.toBytes 4 (BitVec.ofInt 32 x).toInt := by
    have hbyte : ∀ (a b : Int), a % 256 = b % 256 → UInt8.ofInt a = UInt8.ofInt b := by
      intro a b h
      unfold UInt8.ofInt
      congr 1; omega
    have hdiv : (BitVec.ofInt 32 x).toInt % (2 ^ 32 : Int) = x % (2 ^ 32 : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt]
      have hlt : (x % ((2 ^ 32 : Nat) : Int)).toNat < 2 ^ 32 := by omega
      split <;> omega
    simp only [Int.toBytes, List.cons.injEq, and_true]
    refine ⟨hbyte _ _ (by omega), hbyte _ _ (by omega), hbyte _ _ (by omega), hbyte _ _ (by omega)⟩
  rw [hmod]
  simpa using BitVec.ofInt_ofBytes_toBytes 32 4 rfl (BitVec.ofInt 32 x)

private theorem ofInt_take4_toBytes8 (w : BitVec 64) :
    BitVec.ofInt 32 (Int.ofBytes (List.take 4 (Int.toBytes 8 w.toInt))) =
      BitVec.ofNat 32 (w.toNat % 2 ^ 32) := by
  have htk : List.take 4 (Int.toBytes 8 w.toInt) = Int.toBytes 4 w.toInt := rfl
  rw [htk, ofInt32_ofBytes_toBytes4]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toInt_eq_toNat_cond]
  have hlt := w.isLt
  split <;> omega

private theorem ofInt_drop4_toBytes8 (w : BitVec 64) :
    BitVec.ofInt 32 (Int.ofBytes (List.take 4 (List.drop 4 (Int.toBytes 8 w.toInt)))) =
      BitVec.ofNat 32 (w.toNat / 2 ^ 32) := by
  have hdr : List.take 4 (List.drop 4 (Int.toBytes 8 w.toInt)) =
      Int.toBytes 4 (w.toInt / 256 / 256 / 256 / 256) := rfl
  rw [hdr, ofInt32_ofBytes_toBytes4]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toInt_eq_toNat_cond]
  have hlt := w.isLt
  split <;> omega

private theorem slvs1GetU32_of_getElem_even {ws : List (BitVec 64)} {k : Nat} (hk : k < ws.length) :
    (ws[k]'hk).toNat % 2 ^ 32 = slvs1GetU32 ws 0 (2 * k) := by
  unfold slvs1GetU32
  have hget : ws.getD k 0#64 = ws[k]'hk := by simp [List.getD, hk]
  simp only [Nat.zero_add, show (2 * k) / 2 = k by omega, show (2 * k) % 2 = 0 by omega,
    beq_self_eq_true, ↓reduceIte, hget]

private theorem slvs1GetU32_of_getElem_odd {ws : List (BitVec 64)} {k : Nat} (hk : k < ws.length) :
    (ws[k]'hk).toNat / 2 ^ 32 = slvs1GetU32 ws 0 (2 * k + 1) := by
  unfold slvs1GetU32
  have hget : ws.getD k 0#64 = ws[k]'hk := by simp [List.getD, hk]
  simp only [Nat.zero_add, show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega,
    show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, hget]

/-- Unified reduction of FrameCalc's automatic `i32` sub-word read from `array64 inPtr ws`
at byte offset `off = 8 * w0 + 4 * j` directly to `BitVec.ofNat 32 (slvs1GetU32 ws w0 j)`. -/
private theorem u32_load_at_eq {ws : List (BitVec 64)} {w0 j off : Nat}
    (hoff : off = 8 * w0 + 4 * j) (hw : 8 * (off / 8) / 8 < ws.length) :
    BitVec.ofInt 32 (Int.ofBytes (List.take 4 (List.drop (off - 8 * (off / 8))
      (Int.toBytes 8 (ws[8 * (off / 8) / 8]'hw).toInt)))) =
      BitVec.ofNat 32 (slvs1GetU32 ws w0 j) := by
  subst hoff
  have hdiv : (8 * w0 + 4 * j) / 8 = w0 + j / 2 := by omega
  have hidx : 8 * ((8 * w0 + 4 * j) / 8) / 8 = w0 + j / 2 := by omega
  have hw' : w0 + j / 2 < ws.length := by omega
  have hget : ws[8 * ((8 * w0 + 4 * j) / 8) / 8]'hw = ws[w0 + j / 2]'hw' := by
    congr 1
  rw [hget]
  rcases Nat.mod_two_eq_zero_or_one j with hev | hodd
  · have hrem : 8 * w0 + 4 * j - 8 * ((8 * w0 + 4 * j) / 8) = 0 := by omega
    rw [hrem, List.drop_zero, ofInt_take4_toBytes8, slvs1GetU32_of_getElem_even hw',
      show 2 * (w0 + j / 2) = 2 * w0 + j by omega, ← slvs1GetU32_add_word]
  · have hrem : 8 * w0 + 4 * j - 8 * ((8 * w0 + 4 * j) / 8) = 4 := by omega
    rw [hrem, ofInt_drop4_toBytes8, slvs1GetU32_of_getElem_odd hw',
      show 2 * (w0 + j / 2) + 1 = 2 * w0 + j by omega, ← slvs1GetU32_add_word]

private theorem f64BitsIsFinite_of_bv_lt {u : BitVec 64}
    (h : ((u >>> 52#64) &&& 2047#64).toNat < 2047) : f64BitsIsFinite u = true := by
  unfold f64BitsIsFinite f64ExpBits
  have hsh : (u >>> 52#64) = (u >>> (52 : Nat)) := rfl
  rw [hsh] at h
  change decide (((u >>> (52 : Nat)) &&& 0x7FF#64).toNat < 2047) = true
  exact decide_eq_true h

private theorem slvs1F64IsZero_of_bv {u : BitVec 64}
    (h : u &&& 0x7FFFFFFFFFFFFFFF#64 = 0#64) : slvs1F64IsZero u = true := by
  unfold slvs1F64IsZero; exact beq_iff_eq.mpr h

private theorem slvs1F64IsNonneg_of_bv {u : BitVec 64}
    (hf : ((u >>> 52#64) &&& 2047#64).toNat < 2047)
    (hnn : u &&& 0x7FFFFFFFFFFFFFFF#64 = 0#64 ∨ u >>> 63#64 = 0#64) :
    slvs1F64IsNonneg u = true := by
  unfold slvs1F64IsNonneg
  rw [Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨f64BitsIsFinite_of_bv_lt hf, ?_⟩
  rcases hnn with h0 | hs
  · exact Or.inl (beq_iff_eq.mpr h0)
  · exact Or.inr (beq_iff_eq.mpr hs)

private theorem slvs1F64IsPos_of_bv {u : BitVec 64}
    (hf : ((u >>> 52#64) &&& 2047#64).toNat < 2047)
    (hs : u >>> 63#64 = 0#64) (hne : u ≠ 0#64) :
    slvs1F64IsPos u = true := by
  unfold slvs1F64IsPos
  rw [Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨f64BitsIsFinite_of_bv_lt hf, beq_iff_eq.mpr hs⟩, bne_iff_ne.mpr hne⟩

private theorem wp_join1_pure {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t]] → Blocks Val Cont rs [[t]]}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (v : Val t)
    (hbody : ∀ J : Cont [t], wp Γ Q X (Blocks.get (bodies (J, ())) .here (v, ())) m)
    (hentry : ∀ J : Cont [t], J (v, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) bodies entry) m :=
  wp_join_state_pure (α := Unit) (proj := fun _ => (v, ())) (Inv := fun _ => True)
    (fun J _ _ => hbody J) (fun J hJ => hentry J (hJ () trivial))

private theorem allFin_of_forall {n : Nat} (p : Fin n → Bool)
    (h : ∀ i : Fin n, p i = true) : (List.finRange n).all p = true :=
  List.all_eq_true.mpr fun i _ => h i

/-! ## 4. Shared Validation Helpers & `slvs1_validate_dag_wp` (`20`) -/

private theorem bv64_step1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 := by
  change (x + 1#64).toNat = x.toNat + 1
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

private theorem checkHeader_wordLen {ws : List (BitVec 64)} (hhdr : slvs1CheckHeader ws = true) :
    let flags := slvs1GetU32 ws 0 2
    let nVars := slvs1GetU32 ws 0 3
    let mEqs := slvs1GetU32 ws 0 4
    let nNodes := slvs1GetU32 ws 0 5
    let nConsts := slvs1GetU32 ws 0 6
    let nGuards := slvs1GetU32 ws 0 7
    8 + 2 * nNodes + nConsts + 2 * (slvs1Align8 (4 * mEqs) / 8) + nVars + mEqs +
      (if flags % 2 == 1 then 0 else mEqs * mEqs) +
      (if (flags / 2) % 2 == 1 then
        nVars + (if nGuards > 0 then slvs1Align8 (4 * nGuards) / 8 else 0)
       else 0) = ws.length := by
  obtain ⟨_, _, _, _, _, _, _, hRaw, _⟩ := checkHeader_bounds hhdr
  have hAlignM := slvs1Align8_div8_mul8 (4 * slvs1GetU32 ws 0 4)
  have hAlignG := slvs1Align8_div8_mul8 (4 * slvs1GetU32 ws 0 7)
  unfold slvs1PayloadBytesRaw slvs1HdrBytes at hRaw; dsimp only at hRaw ⊢
  have h8m : 8 * slvs1GetU32 ws 0 4 * slvs1GetU32 ws 0 4 =
      8 * (slvs1GetU32 ws 0 4 * slvs1GetU32 ws 0 4) := Nat.mul_assoc 8 _ _
  rw [← hAlignM, ← hAlignG, h8m] at hRaw
  by_cases hro : (slvs1GetU32 ws 0 2 % 2 == 1) = true <;>
    by_cases hbg : (slvs1GetU32 ws 0 2 / 2 % 2 == 1) = true
  · simp only [hro, hbg, ↓reduceIte] at hRaw ⊢
    by_cases hg : slvs1GetU32 ws 0 7 > 0 <;> simp only [hg, ↓reduceIte] at hRaw ⊢ <;> omega
  · simp only [hro, hbg, Bool.false_eq_true, ↓reduceIte] at hRaw ⊢; omega
  · simp only [hro, hbg, Bool.false_eq_true, ↓reduceIte] at hRaw ⊢
    by_cases hg : slvs1GetU32 ws 0 7 > 0 <;> simp only [hg, ↓reduceIte] at hRaw ⊢ <;> omega
  · simp only [hro, hbg, Bool.false_eq_true, ↓reduceIte] at hRaw ⊢; omega

private theorem bv64_dag_off0 (nn nc al8 nv me : Nat) :
    (64 : BitVec 64) + 16 * BitVec.ofNat 64 nn + 8 * BitVec.ofNat 64 nc +
      2 * BitVec.ofNat 64 (al8 * 8) + 8 * BitVec.ofNat 64 nv + 8 * BitVec.ofNat 64 me =
      BitVec.ofNat 64 (8 * (8 + 2 * nn + nc + 2 * al8 + nv + me)) := by
  apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_dag_off1 (nn nc al8 nv me : Nat) :
    (64 : BitVec 64) + 16 * BitVec.ofNat 64 nn + 8 * BitVec.ofNat 64 nc +
      2 * BitVec.ofNat 64 (al8 * 8) + 8 * BitVec.ofNat 64 nv + 8 * BitVec.ofNat 64 me +
      8 * BitVec.ofNat 64 me * BitVec.ofNat 64 me =
      BitVec.ofNat 64 (8 * (8 + 2 * nn + nc + 2 * al8 + nv + me + me * me)) := by
  apply BitVec.eq_of_toNat_eq; c0_grind

private theorem validate_dag_offG_eq {nVars mEqs nNodes nConsts : Nat}
    (hMM : mEqs ≤ 2048) :
    let base : BitVec 64 :=
      64 + 16 * BitVec.ofNat 64 nNodes + 8 * BitVec.ofNat 64 nConsts +
      2 * ((4 * BitVec.ofNat 64 mEqs + 7) &&& ~~~7) +
      8 * BitVec.ofNat 64 nVars + 8 * BitVec.ofNat 64 mEqs
    let wBase : Nat := 8 + 2 * nNodes + nConsts + 2 * (slvs1Align8 (4 * mEqs) / 8) + nVars + mEqs
    base = BitVec.ofNat 64 (8 * wBase) ∧
    base + 8 * BitVec.ofNat 64 mEqs * BitVec.ofNat 64 mEqs =
      BitVec.ofNat 64 (8 * (wBase + mEqs * mEqs)) := by
  intro base wBase
  have halM : ((4 : BitVec 64) * BitVec.ofNat 64 mEqs + 7) &&& ~~~7 =
      BitVec.ofNat 64 ((slvs1Align8 (4 * mEqs) / 8) * 8) := by
    have hm4 : ((4 : BitVec 64) * BitVec.ofNat 64 mEqs).toNat = 4 * mEqs := by
      rw [BitVec.toNat_mul, show ((4 : BitVec 64)).toNat = 4 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have h := bv64_align8_eq (x := (4 : BitVec 64) * BitVec.ofNat 64 mEqs) (by omega)
    rw [hm4, ← slvs1Align8_div8_mul8 (4 * mEqs)] at h; exact h
  dsimp only [base, wBase]; rw [halM]
  exact ⟨bv64_dag_off0 nNodes nConsts (slvs1Align8 (4 * mEqs) / 8) nVars mEqs,
    bv64_dag_off1 nNodes nConsts (slvs1Align8 (4 * mEqs) / 8) nVars mEqs⟩

private theorem checkNodeWord_of_branches {ws : List (BitVec 64)} {nVars nConsts i : Nat}
    (hpad : slvs1GetU32 ws 8 (4 * i + 3) = 0)
    (hopLe : slvs1GetU32 ws 8 (4 * i) ≤ 8)
    (h0 : slvs1GetU32 ws 8 (4 * i) = 0 →
      slvs1GetU32 ws 8 (4 * i + 1) < nConsts ∧ slvs1GetU32 ws 8 (4 * i + 2) = 0)
    (h1 : slvs1GetU32 ws 8 (4 * i) = 1 →
      slvs1GetU32 ws 8 (4 * i + 1) < nVars ∧ slvs1GetU32 ws 8 (4 * i + 2) = 0)
    (h6 : 6 ≤ slvs1GetU32 ws 8 (4 * i) →
      slvs1GetU32 ws 8 (4 * i + 1) < i ∧ slvs1GetU32 ws 8 (4 * i + 2) = 0)
    (hbin : slvs1GetU32 ws 8 (4 * i) ≠ 0 → slvs1GetU32 ws 8 (4 * i) ≠ 1 →
      ¬ 6 ≤ slvs1GetU32 ws 8 (4 * i) →
      slvs1GetU32 ws 8 (4 * i + 1) < i ∧ slvs1GetU32 ws 8 (4 * i + 2) < i) :
    slvs1CheckNodeWord ws nVars nConsts i = true := by
  unfold slvs1CheckNodeWord; dsimp only; rw [hpad]
  have hbad : (0 != 0 || decide (slvs1GetU32 ws 8 (4 * i) > 8)) = false := by
    simp only [bne_self_eq_false, Bool.false_or, decide_eq_false_iff_not]; omega
  simp only [hbad, Bool.false_eq_true, ↓reduceIte]
  by_cases hc0 : slvs1GetU32 ws 8 (4 * i) = 0
  · simp only [hc0, beq_self_eq_true, ↓reduceIte]; exact decide_eq_true (h0 hc0)
  · simp only [beq_eq_false_iff_ne.mpr hc0, Bool.false_eq_true, ↓reduceIte]
    by_cases hc1 : slvs1GetU32 ws 8 (4 * i) = 1
    · simp only [hc1, beq_self_eq_true, ↓reduceIte]; exact decide_eq_true (h1 hc1)
    · simp only [beq_eq_false_iff_ne.mpr hc1, Bool.false_eq_true, ↓reduceIte]
      by_cases hc6 : 6 ≤ slvs1GetU32 ws 8 (4 * i)
      · rw [ite_eq_left hc6]; exact decide_eq_true (h6 hc6)
      · rw [ite_eq_right hc6]; exact decide_eq_true (hbin hc0 hc1 hc6)

private theorem bv32_ofNat_eq_zero {n : Nat} (hn : n < 2 ^ 32) (h : BitVec.ofNat 32 n = 0) :
    n = 0 := by
  have h2 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h2; exact h2

private theorem bv32_ofNat_eq_one {n : Nat} (hn : n < 2 ^ 32) (h : BitVec.ofNat 32 n = 1) :
    n = 1 := by
  have h2 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h2; exact h2

private theorem bv64_ofNat_eq_zero {n : Nat} (hn : n < 2 ^ 64) (h : BitVec.ofNat 64 n = 0) :
    n = 0 := by
  have h2 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h2; exact h2

private theorem checkNodeWord_op0 {ws : List (BitVec 64)} {nVars nConsts i : Nat}
    (hnc : nConsts < 2 ^ 64) (hPad : slvs1GetU32 ws 8 (4 * i + 3) = 0)
    (hLe : slvs1GetU32 ws 8 (4 * i) ≤ 8)
    (h0 : BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * i)) = 0)
    (ha : ¬ nConsts % 2 ^ 64 ≤ slvs1GetU32 ws 8 (4 * i + 1) % 2 ^ 64)
    (hb : BitVec.ofNat 64 (slvs1GetU32 ws 8 (4 * i + 2)) = 0) :
    slvs1CheckNodeWord ws nVars nConsts i = true := by
  have hop0 := bv32_ofNat_eq_zero (slvs1GetU32_lt_2_32 ws 8 (4 * i)) h0
  have haLt : slvs1GetU32 ws 8 (4 * i + 1) < nConsts := by
    have := slvs1GetU32_lt_2_32 ws 8 (4 * i + 1)
    rw [Nat.mod_eq_of_lt hnc, Nat.mod_eq_of_lt (by omega)] at ha; omega
  have hb0 := bv64_ofNat_eq_zero
    (Nat.lt_trans (slvs1GetU32_lt_2_32 ws 8 (4 * i + 2)) (by decide)) hb
  exact checkNodeWord_of_branches hPad hLe (fun _ => ⟨haLt, hb0⟩)
    (fun h => by omega) (fun h => by omega) (fun h => absurd hop0 h)

private theorem checkNodeWord_op1 {ws : List (BitVec 64)} {nVars nConsts i : Nat}
    (hnv : nVars < 2 ^ 64) (hPad : slvs1GetU32 ws 8 (4 * i + 3) = 0)
    (hLe : slvs1GetU32 ws 8 (4 * i) ≤ 8)
    (h1 : BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * i)) = 1)
    (ha : ¬ nVars % 2 ^ 64 ≤ slvs1GetU32 ws 8 (4 * i + 1) % 2 ^ 64)
    (hb : BitVec.ofNat 64 (slvs1GetU32 ws 8 (4 * i + 2)) = 0) :
    slvs1CheckNodeWord ws nVars nConsts i = true := by
  have hop1 := bv32_ofNat_eq_one (slvs1GetU32_lt_2_32 ws 8 (4 * i)) h1
  have haLt : slvs1GetU32 ws 8 (4 * i + 1) < nVars := by
    have := slvs1GetU32_lt_2_32 ws 8 (4 * i + 1)
    rw [Nat.mod_eq_of_lt hnv, Nat.mod_eq_of_lt (by omega)] at ha; omega
  have hb0 := bv64_ofNat_eq_zero
    (Nat.lt_trans (slvs1GetU32_lt_2_32 ws 8 (4 * i + 2)) (by decide)) hb
  exact checkNodeWord_of_branches hPad hLe (fun h => by omega)
    (fun _ => ⟨haLt, hb0⟩) (fun h => by omega) (fun _ h => absurd hop1 h)

private theorem checkNodeWord_op6 {ws : List (BitVec 64)} {nVars nConsts i : Nat}
    (hPad : slvs1GetU32 ws 8 (4 * i + 3) = 0)
    (hLe : slvs1GetU32 ws 8 (4 * i) ≤ 8)
    (h6 : BitVec.toNat (6 : BitVec 32) ≤ slvs1GetU32 ws 8 (4 * i) % 2 ^ 32)
    (ha : ¬ i ≤ slvs1GetU32 ws 8 (4 * i + 1) % 2 ^ 64)
    (hb : BitVec.ofNat 64 (slvs1GetU32 ws 8 (4 * i + 2)) = 0) :
    slvs1CheckNodeWord ws nVars nConsts i = true := by
  have hop6 : 6 ≤ slvs1GetU32 ws 8 (4 * i) := by
    rw [Nat.mod_eq_of_lt (slvs1GetU32_lt_2_32 ws 8 (4 * i))] at h6; exact h6
  have haLt : slvs1GetU32 ws 8 (4 * i + 1) < i := by
    have := slvs1GetU32_lt_2_32 ws 8 (4 * i + 1)
    rw [Nat.mod_eq_of_lt (by omega)] at ha; omega
  have hb0 := bv64_ofNat_eq_zero
    (Nat.lt_trans (slvs1GetU32_lt_2_32 ws 8 (4 * i + 2)) (by decide)) hb
  exact checkNodeWord_of_branches hPad hLe (fun h => by omega)
    (fun h => by omega) (fun _ => ⟨haLt, hb0⟩) (fun _ _ h => absurd hop6 h)

private theorem checkNodeWord_bin {ws : List (BitVec 64)} {nVars nConsts i : Nat}
    (hPad : slvs1GetU32 ws 8 (4 * i + 3) = 0)
    (hLe : slvs1GetU32 ws 8 (4 * i) ≤ 8)
    (hn0 : BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * i)) ≠ 0)
    (hn1 : BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * i)) ≠ 1)
    (hlt6 : ¬ BitVec.toNat (6 : BitVec 32) ≤ slvs1GetU32 ws 8 (4 * i) % 2 ^ 32)
    (ha : ¬ i ≤ slvs1GetU32 ws 8 (4 * i + 1) % 2 ^ 64)
    (hb : ¬ i ≤ slvs1GetU32 ws 8 (4 * i + 2) % 2 ^ 64) :
    slvs1CheckNodeWord ws nVars nConsts i = true := by
  have hOpLt := slvs1GetU32_lt_2_32 ws 8 (4 * i)
  have hALt := slvs1GetU32_lt_2_32 ws 8 (4 * i + 1)
  have hBLt := slvs1GetU32_lt_2_32 ws 8 (4 * i + 2)
  rw [Nat.mod_eq_of_lt hOpLt] at hlt6
  rw [Nat.mod_eq_of_lt (by omega)] at ha hb
  exact checkNodeWord_of_branches hPad hLe
    (fun h => absurd (by rw [h]; rfl) hn0)
    (fun h => absurd (by rw [h]; rfl) hn1)
    (fun h => absurd h hlt6)
    (fun _ _ _ => ⟨by omega, by omega⟩)

private theorem bv64_node_offs (i : BitVec 64) (hi : i.toNat < 65536) :
    (64#64 + 16#64 * i).toNat = 8 * 8 + 4 * (4 * i.toNat) ∧
    (64#64 + 16#64 * i + 4#64).toNat = 8 * 8 + 4 * (4 * i.toNat + 1) ∧
    (64#64 + 16#64 * i + 8#64).toNat = 8 * 8 + 4 * (4 * i.toNat + 2) ∧
    (64#64 + 16#64 * i + 12#64).toNat = 8 * 8 + 4 * (4 * i.toNat + 3) := by
  have h0 : (64#64 + 16#64 * i).toNat = 8 * 8 + 4 * (4 * i.toNat) := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, show (64#64 : BitVec 64).toNat = 64 from rfl,
      show (16#64 : BitVec 64).toNat = 16 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨h0, ?_, ?_, ?_⟩
  · rw [BitVec.toNat_add, h0, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  · rw [BitVec.toNat_add, h0, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  · rw [BitVec.toNat_add, h0, show (12#64 : BitVec 64).toNat = 12 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_const_idx_eq {nNodes : Nat} {k : BitVec 64}
    (hN : nNodes ≤ 65536) (hk : k.toNat < 65536) :
    (64 + 16 % 2 ^ 64 * (nNodes % 2 ^ 64) + 8 % 2 ^ 64 * k.toNat) % 2 ^ 64 / 8 =
      8 + 2 * nNodes + k.toNat := by
  rw [Nat.mod_eq_of_lt (by omega : 16 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : nNodes < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_eqRoot_off_eq {nNodes nConsts : Nat} {r : BitVec 64}
    (hN : nNodes ≤ 65536) (hC : nConsts ≤ 65536) (hr : r.toNat < 2048) :
    (64#64 + 16#64 * BitVec.ofNat 64 nNodes + 8#64 * BitVec.ofNat 64 nConsts + 4#64 * r).toNat =
      8 * (8 + 2 * nNodes + nConsts) + 4 * r.toNat := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    show (64#64 : BitVec 64).toNat = 64 from rfl, show (16#64 : BitVec 64).toNat = 16 from rfl,
    show (8#64 : BitVec 64).toNat = 8 from rfl, show (4#64 : BitVec 64).toNat = 4 from rfl]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv64_guard_ptr_eq (inPtr : BitVec 64) {wG nVars : Nat} {g : BitVec 64}
    (hnv : nVars ≤ wG) (hwG : wG < 2 ^ 56) (hg : g.toNat < 2048) :
    inPtr + (BitVec.ofNat 64 (8 * (wG - nVars)) + 8#64 * BitVec.ofNat 64 nVars + 4#64 * g) +
      0#64 * 4#64 = inPtr + BitVec.ofNat 64 (8 * wG + 4 * g.toNat) := by
  rw [show (0#64 : BitVec 64) * 4#64 = 0#64 by decide, BitVec.add_zero]
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    show (8#64 : BitVec 64).toNat = 8 from rfl, show (4#64 : BitVec 64).toNat = 4 from rfl]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem flags_resOnly_one {flags : Nat} (hf : flags < 4)
    (hne : BitVec.ofNat 64 flags &&& 1#64 ≠ 0#64) :
    (1#64 : BitVec 64) = (if flags % 2 == 1 then 1#64 else 0#64) := by
  rcases (show flags = 0 ∨ flags = 1 ∨ flags = 2 ∨ flags = 3 by omega) with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · rfl
  · exact absurd rfl hne
  · rfl

private theorem flags_resOnly_zero {flags : Nat} (hf : flags < 4)
    (heq : BitVec.ofNat 64 flags &&& 1#64 = 0#64) :
    (0#64 : BitVec 64) = (if flags % 2 == 1 then 1#64 else 0#64) := by
  rcases (show flags = 0 ∨ flags = 1 ∨ flags = 2 ∨ flags = 3 by omega) with rfl | rfl | rfl | rfl
  · rfl
  · exact absurd heq (by decide)
  · rfl
  · exact absurd heq (by decide)

private theorem flags_boxGdt_one {flags : Nat} (hf : flags < 4)
    (hne : BitVec.ofNat 64 flags &&& 2#64 ≠ 0#64) :
    (1#64 : BitVec 64) = (if (flags / 2) % 2 == 1 then 1#64 else 0#64) := by
  rcases (show flags = 0 ∨ flags = 1 ∨ flags = 2 ∨ flags = 3 by omega) with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · exact absurd rfl hne
  · rfl
  · rfl

private theorem flags_boxGdt_zero {flags : Nat} (hf : flags < 4)
    (heq : BitVec.ofNat 64 flags &&& 2#64 = 0#64) :
    (0#64 : BitVec 64) = (if (flags / 2) % 2 == 1 then 1#64 else 0#64) := by
  rcases (show flags = 0 ∨ flags = 1 ∨ flags = 2 ∨ flags = 3 by omega) with rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · exact absurd heq (by decide)
  · exact absurd heq (by decide)

public theorem slvs1_validate_dag_wp (Γ : Env) :
    ∀ xs m Q X, slvs1ValidateDagSpec xs m Q X →
      Func.wp Γ slvs1_validate_dag.body xs m Q X := by
  dsimp [slvs1_validate_dag]
  rintro ⟨inPtr, ⟨⟩⟩ m Q X ⟨ws, R, hm, hhdr, hQ⟩
  have hQ3 : Q (3#64, ()) m :=
    hQ 3#64 (by decide) (by decide) (fun h => absurd h (by decide))
  have hQ0 := fun h => hQ 0#64 (by decide) (by decide) (fun _ => h)
  clear hQ
  obtain ⟨hFl, ⟨hV1, hVM⟩, ⟨hM1, hMM, hMV⟩, ⟨hN1, hNM⟩, hCM, ⟨hG1, hG0⟩,
    _, _, hwsLt⟩ := checkHeader_bounds hhdr
  have hLenGe := checkHeader_wordLen hhdr
  dsimp only at hLenGe
  let flags := slvs1GetU32 ws 0 2
  let nVars := slvs1GetU32 ws 0 3
  let mEqs := slvs1GetU32 ws 0 4
  let nNodes := slvs1GetU32 ws 0 5
  let nConsts := slvs1GetU32 ws 0 6
  let nGuards := slvs1GetU32 ws 0 7
  have hAlignM := slvs1Align8_div8_mul8 (4 * mEqs)
  have hngLe : nGuards ≤ 2048 := by
    by_cases hbg : ((flags / 2) % 2 == 1) = true
    · exact hG1 hbg
    · have := hG0 (Bool.eq_false_iff.mpr hbg); omega
  let resOnlyBV : BitVec 64 := if flags % 2 == 1 then 1#64 else 0#64
  let boxGdtBV : BitVec 64 := if (flags / 2) % 2 == 1 then 1#64 else 0#64
  unfold Func.wp slvs1_validate_dag_body
  sym =>
    fsteps_nogrp
    tactic =>
      rename_i ld2 ld3 ld4 ld5 ld6 ld7
      dsimp only [ld2, ld3, ld4, ld5, ld6, ld7]
      simp only [ofInt_take4_toBytes8, ofInt_drop4_toBytes8,
        show (8 : Nat) / 8 = 1 by decide, show (16 : Nat) / 8 = 2 by decide,
        show (24 : Nat) / 8 = 3 by decide,
        slvs1GetU32_of_getElem_even (ws := ws) (k := 1) (by omega),
        slvs1GetU32_of_getElem_odd (ws := ws) (k := 1) (by omega),
        slvs1GetU32_of_getElem_even (ws := ws) (k := 2) (by omega),
        slvs1GetU32_of_getElem_odd (ws := ws) (k := 2) (by omega),
        slvs1GetU32_of_getElem_even (ws := ws) (k := 3) (by omega),
        slvs1GetU32_of_getElem_odd (ws := ws) (k := 3) (by omega),
        show 2 * 1 = 2 from rfl, show 2 * 1 + 1 = 3 from rfl,
        show 2 * 2 = 4 from rfl, show 2 * 2 + 1 = 5 from rfl,
        show 2 * 3 = 6 from rfl, show 2 * 3 + 1 = 7 from rfl]
      clear ld2 ld3 ld4 ld5 ld6 ld7
      rw [bv32_zext64_ofNat (slvs1GetU32_lt_2_32 ws 0 2),
        bv32_zext64_ofNat (slvs1GetU32_lt_2_32 ws 0 3),
        bv32_zext64_ofNat (slvs1GetU32_lt_2_32 ws 0 4),
        bv32_zext64_ofNat (slvs1GetU32_lt_2_32 ws 0 5),
        bv32_zext64_ofNat (slvs1GetU32_lt_2_32 ws 0 6),
        bv32_zext64_ofNat (slvs1GetU32_lt_2_32 ws 0 7)]
      apply wp_join1_pure resOnlyBV; rotate_left
      · intro J hJ
        sym =>
          fsteps_nogrp
          · tactic => change J (1#64, ()) m; rwa [flags_resOnly_one hFl (by assumption)]
          · tactic => change J (0#64, ()) m; rwa [flags_resOnly_zero hFl (by assumption)]
      intro _
      sym => fsteps_nogrp; tactic =>
      apply wp_join1_pure boxGdtBV; rotate_left
      · intro J hJ
        sym =>
          fsteps_nogrp
          · tactic => change J (1#64, ()) m; rwa [flags_boxGdt_one hFl (by assumption)]
          · tactic => change J (0#64, ()) m; rwa [flags_boxGdt_zero hFl (by assumption)]
      intro _
      sym => fsteps_nogrp; tactic =>
      -- Loop 1: validate nodes[0..nNodes-1]
      floop_inv
        (inv := fun (i, ()) ml =>
          ml = m ∧ i.toNat ≤ nNodes ∧
          ∀ j : Fin nNodes, j.val < i.toNat →
            slvs1CheckNodeWord ws nVars nConsts j.val = true)
        (μ := fun (i, ()) => nNodes - i.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _, fun j hj => by change j.val < 0 at hj; omega⟩
      rename_i ih hiLe hNodesOk
      sym =>
        fsteps_nogrp
        all_goals try (ftactic => exact hQ3)
        · tactic =>
            rename_i hcLt ldOp ldA ldB ldPad hcPad
            have hiLt : i.toNat < nNodes := by rw [Nat.mod_eq_of_lt (by omega)] at hcLt; exact hcLt
            obtain ⟨h0, h1, h2, h3⟩ := bv64_node_offs i (by omega)
            have hOpEq : ldOp = BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * i.toNat)) := by
              dsimp only [ldOp]
              rw [ofInt_take4_toBytes8, slvs1GetU32_of_getElem_even (by omega),
                show 2 * ((64#64 + 16#64 * i).toNat / 8) = 2 * 8 + 4 * i.toNat by omega,
                ← slvs1GetU32_add_word]
            have hAEq : ldA = BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * i.toNat + 1)) :=
              u32_load_at_eq h1 (by omega)
            have hBEq : ldB = BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * i.toNat + 2)) := by
              dsimp only [ldB]
              rw [ofInt_take4_toBytes8, slvs1GetU32_of_getElem_even (by omega),
                show 2 * ((64#64 + 16#64 * i + 8#64).toNat / 8) =
                  2 * 8 + (4 * i.toNat + 2) by omega, ← slvs1GetU32_add_word]
            have hPEq : ldPad = BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * i.toNat + 3)) :=
              u32_load_at_eq h3 (by omega)
            have hcOp : ¬ BitVec.toNat (8 : BitVec 32) < ldOp.toNat := by assumption
            rw [hPEq] at hcPad; rw [hOpEq] at hcOp
            have hPad0 := bv32_ofNat_eq_zero (slvs1GetU32_lt_2_32 ws 8 (4 * i.toNat + 3)) hcPad
            have hOpLe8 : slvs1GetU32 ws 8 (4 * i.toNat) ≤ 8 := by
              rw [BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (slvs1GetU32_lt_2_32 ws 8 (4 * i.toNat))] at hcOp
              change ¬ 8 < slvs1GetU32 ws 8 (4 * i.toNat) at hcOp; omega
            apply wp_join_state_pure (α := Unit) (proj := fun _ => ())
              (Inv := fun _ => slvs1CheckNodeWord ws nVars nConsts i.toNat = true)
            · intro _ _ hCheck
              have hi1 := bv64_step1_toNat (x := i) (by omega)
              sym =>
                fsteps_nogrp
                · tactic => rw [hi1]; omega
                · tactic =>
                    refine ⟨rfl, by rw [hi1]; omega, fun j hj => ?_⟩
                    rw [hi1] at hj
                    by_cases hjeq : j.val = i.toNat
                    · rw [hjeq]; exact hCheck
                    · exact hNodesOk j (by omega)
            · intro J1 hJ1
              rw [hOpEq, hAEq, hBEq,
                bv32_zext64_ofNat (slvs1GetU32_lt_2_32 ws 8 (4 * i.toNat + 1)),
                bv32_zext64_ofNat (slvs1GetU32_lt_2_32 ws 8 (4 * i.toNat + 2))]
              sym =>
                fsteps
                all_goals try (ftactic => exact hQ3)
                · tactic =>
                    exact hJ1 () (checkNodeWord_op0 (by omega) hPad0 hOpLe8
                      (by assumption) (by assumption) (by assumption))
                · tactic =>
                    exact hJ1 () (checkNodeWord_op1 (by omega) hPad0 hOpLe8
                      (by assumption) (by assumption) (by assumption))
                · tactic =>
                    exact hJ1 () (checkNodeWord_op6 hPad0 hOpLe8
                      (by assumption) (by assumption) (by assumption))
                · tactic =>
                    exact hJ1 () (checkNodeWord_bin hPad0 hOpLe8
                      (by assumption) (by assumption) (by assumption)
                      (by assumption) (by assumption))
        tactic =>
          have hiEq : i.toNat = nNodes := by rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
          have hAllNodes : (List.finRange nNodes).all
              (fun j => slvs1CheckNodeWord ws nVars nConsts j.val) = true :=
            allFin_of_forall _ fun j => hNodesOk j (by omega)
          clear hc hiEq ih hiLe hNodesOk i
          -- Loop 2: validate consts[0..nConsts-1]
          floop_inv
            (inv := fun (k, ()) ml2 =>
              ml2 = m ∧ k.toNat ≤ nConsts ∧
              ∀ j : Fin nConsts, j.val < k.toNat →
                f64BitsIsFinite (ws.getD (8 + 2 * nNodes + j.val) 0#64) = true)
            (μ := fun (k, ()) => nConsts - k.toNat)
          · fjump
            exact ⟨rfl, Nat.zero_le _, fun j hj => by change j.val < 0 at hj; omega⟩
          rename_i ih2 hkLe hConstsOk
          sym =>
            fsteps_nogrp
            all_goals try (ftactic => exact hQ3)
            · tactic =>
                have hkLt : k.toNat < nConsts := by
                  have hlt : k.toNat < slvs1GetU32 ws 0 6 % 2 ^ 64 := by assumption
                  rw [Nat.mod_eq_of_lt (by omega)] at hlt; exact hlt
                rw [bv64_step1_toNat (x := k) (by omega)]; omega
            · tactic =>
                have hkLt : k.toNat < nConsts := by
                  have hlt : k.toNat < slvs1GetU32 ws 0 6 % 2 ^ 64 := by assumption
                  rw [Nat.mod_eq_of_lt (by omega)] at hlt; exact hlt
                have hk1 := bv64_step1_toNat (x := k) (by omega)
                have hIdx := bv64_const_idx_eq hNM (by omega : k.toNat < 65536)
                have hFin : f64BitsIsFinite (ws.getD (8 + 2 * nNodes + k.toNat) 0#64) = true := by
                  have hget : ws.getD (8 + 2 * nNodes + k.toNat) 0#64 =
                      ws[8 + 2 * nNodes + k.toNat]'(by omega) := by
                    simp [List.getD, show 8 + 2 * nNodes + k.toNat < ws.length by omega]
                  rw [hget]; apply f64BitsIsFinite_of_bv_lt
                  have hlt : (((ws[(64 + 16 % 2 ^ 64 * (nNodes % 2 ^ 64) +
                      8 % 2 ^ 64 * k.toNat) % 2 ^ 64 / 8]'(by omega)) >>> 52#64) &&&
                      2047#64).toNat < 2047 := by assumption
                  have hwsEq : ws[(64 + 16 % 2 ^ 64 * (nNodes % 2 ^ 64) +
                      8 % 2 ^ 64 * k.toNat) % 2 ^ 64 / 8]'(by omega) =
                      ws[8 + 2 * nNodes + k.toNat]'(by omega) := by congr 1
                  rwa [hwsEq] at hlt
                refine ⟨rfl, by rw [hk1]; omega, fun j hj => ?_⟩
                rw [hk1] at hj
                by_cases hjeq : j.val = k.toNat
                · rw [hjeq]; exact hFin
                · exact hConstsOk j (by omega)
            tactic =>
              have hkEq : k.toNat = nConsts := by rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
              have hAllConsts : (List.finRange nConsts).all
                  (fun j => f64BitsIsFinite (ws.getD (8 + 2 * nNodes + j.val) 0#64)) = true :=
                allFin_of_forall _ fun j => hConstsOk j (by omega)
              clear hc hkEq ih2 hkLe hConstsOk k
              -- Loop 3: validate eq_roots[0..mEqs-1]
              floop_inv
                (inv := fun (r, ()) ml3 =>
                  ml3 = m ∧ r.toNat ≤ mEqs ∧
                  ∀ j : Fin mEqs, j.val < r.toNat →
                    slvs1GetU32 ws (8 + 2 * nNodes + nConsts) j.val < nNodes)
                (μ := fun (r, ()) => mEqs - r.toNat)
              · fjump
                exact ⟨rfl, Nat.zero_le _, fun j hj => by change j.val < 0 at hj; omega⟩
              rename_i ih3 hrLe hEqOk
              sym =>
                fsteps_nogrp
                all_goals try (ftactic => exact hQ3)
                · tactic =>
                    have hrLt : r.toNat < mEqs := by
                      have hlt : r.toNat < slvs1GetU32 ws 0 4 % 2 ^ 64 := by assumption
                      rw [Nat.mod_eq_of_lt (by omega)] at hlt; exact hlt
                    rw [bv64_step1_toNat (x := r) (by omega)]; omega
                · tactic =>
                    have hrLt : r.toNat < mEqs := by
                      have hlt : r.toNat < slvs1GetU32 ws 0 4 % 2 ^ 64 := by assumption
                      rw [Nat.mod_eq_of_lt (by omega)] at hlt; exact hlt
                    have hr1 := bv64_step1_toNat (x := r) (by omega)
                    have hRootLt : slvs1GetU32 ws (8 + 2 * nNodes + nConsts) r.toNat < nNodes := by
                      rename_i ldR
                      have hOff := bv64_eqRoot_off_eq hNM hCM (by omega : r.toNat < 2048)
                      have hREq : ldR = BitVec.ofNat 32
                          (slvs1GetU32 ws (8 + 2 * nNodes + nConsts) r.toNat) :=
                        u32_load_at_eq hOff (by unfold slvs1Align8 at hAlignM; omega)
                      have hRLt := slvs1GetU32_lt_2_32 ws (8 + 2 * nNodes + nConsts) r.toNat
                      have hlt : ¬ slvs1GetU32 ws 0 5 % 2 ^ 64 ≤ ldR.toNat % 2 ^ 64 := by assumption
                      rw [hREq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRLt,
                        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hlt
                      omega
                    refine ⟨rfl, by rw [hr1]; omega, fun j hj => ?_⟩
                    rw [hr1] at hj
                    by_cases hjeq : j.val = r.toNat
                    · rw [hjeq]; exact hRootLt
                    · exact hEqOk j (by omega)
                tactic =>
                  have hrEq : r.toNat = mEqs := by rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
                  have hAllEq : (List.finRange mEqs).all
                      (fun j => decide (slvs1GetU32 ws
                        (8 + 2 * nNodes + nConsts) j.val < nNodes)) = true :=
                    allFin_of_forall _ fun j => decide_eq_true (hEqOk j (by omega))
                  clear hc hrEq ih3 hrLe hEqOk r
                  -- Conditional Loop 4: guard_roots
                  let wG : Nat := 8 + 2 * nNodes + nConsts + 2 * (slvs1Align8 (4 * mEqs) / 8) +
                    nVars + mEqs + (if flags % 2 == 1 then 0 else mEqs * mEqs) + nVars
                  apply wp_join_state_pure (α := Unit) (proj := fun _ => ())
                    (Inv := fun _ =>
                      ((flags / 2) % 2 == 1) = true →
                        (List.finRange nGuards).all
                          (fun j => decide (slvs1GetU32 ws wG j.val < nNodes)) = true)
                  · intro _ _ hGAll
                    sym =>
                      fsteps_nogrp
                      tactic => exact hQ0 ⟨hAllNodes, hAllConsts, hAllEq, hGAll⟩
                  intro J hJ
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hbgT : ((flags / 2) % 2 == 1) = true := by
                          have hne : ¬ boxGdtBV = 0 := by assumption
                          dsimp only [boxGdtBV] at hne
                          cases h : ((flags / 2) % 2 == 1)
                          · simp [h] at hne
                          · rfl
                        have hgPos : 0 < nGuards := by
                          have hlt : BitVec.toNat (0 : BitVec 64) <
                              slvs1GetU32 ws 0 7 % 2 ^ 64 := by assumption
                          rw [Nat.mod_eq_of_lt (by omega)] at hlt; exact hlt
                        have hOffG := validate_dag_offG_eq (nVars := nVars)
                          (nNodes := nNodes) (nConsts := nConsts) hMM
                        dsimp only at hOffG
                        apply wp_join1_pure (BitVec.ofNat 64 (8 * (wG - nVars))); rotate_left
                        · intro J2 hJ2
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                have hroF : (flags % 2 == 1) = false := by
                                  have h0 : resOnlyBV = 0 := by assumption
                                  dsimp only [resOnlyBV] at h0
                                  cases h : (flags % 2 == 1)
                                  · rfl
                                  · simp [h] at h0
                                have hEq : wG - nVars = 8 + 2 * nNodes + nConsts +
                                    2 * (slvs1Align8 (4 * mEqs) / 8) + nVars + mEqs +
                                    mEqs * mEqs := by
                                  dsimp only [wG]
                                  simp only [hroF, Bool.false_eq_true, ↓reduceIte]; omega
                                rw [hEq] at hJ2
                                dsimp only [nNodes, nConsts, mEqs, nVars] at hOffG hJ2
                                rw [hOffG.2]; exact hJ2
                            · tactic =>
                                have hroT : (flags % 2 == 1) = true := by
                                  have hne : ¬ resOnlyBV = 0 := by assumption
                                  dsimp only [resOnlyBV] at hne
                                  cases h : (flags % 2 == 1)
                                  · simp [h] at hne
                                  · rfl
                                have hEq : wG - nVars = 8 + 2 * nNodes + nConsts +
                                    2 * (slvs1Align8 (4 * mEqs) / 8) + nVars + mEqs := by
                                  dsimp only [wG]; simp only [hroT, ↓reduceIte]; omega
                                rw [hEq] at hJ2
                                dsimp only [nNodes, nConsts, mEqs, nVars] at hOffG hJ2
                                rw [hOffG.1]; exact hJ2
                        intro _
                        sym => fsteps_nogrp; tactic =>
                        floop_inv
                          (inv := fun (g, ()) ml4 =>
                            ml4 = m ∧ g.toNat ≤ nGuards ∧
                            ∀ j : Fin nGuards, j.val < g.toNat →
                              slvs1GetU32 ws wG j.val < nNodes)
                          (μ := fun (g, ()) => nGuards - g.toNat)
                        · fjump
                          exact ⟨rfl, Nat.zero_le _, fun j hj => by change j.val < 0 at hj; omega⟩
                        rename_i ih4 hgLe hGOk
                        sym =>
                          fsteps_nogrp
                          · tactic =>
                              have hgLt : g.toNat < nGuards := by
                                have hlt : g.toNat < slvs1GetU32 ws 0 7 % 2 ^ 64 := by assumption
                                rw [Nat.mod_eq_of_lt (by omega)] at hlt; exact hlt
                              have hbgT' : (slvs1GetU32 ws 0 2 / 2 % 2 == 1) = true := hbgT
                              have hgPos' : 0 < slvs1GetU32 ws 0 7 := hgPos
                              have hLenG : wG + slvs1Align8 (4 * nGuards) / 8 = ws.length := by
                                dsimp only [wG, flags, nVars, mEqs, nNodes, nConsts, nGuards]
                                rw [ite_eq_left hbgT', ite_eq_left hgPos'] at hLenGe; omega
                              have hPG := bv64_guard_ptr_eq inPtr (wG := wG) (nVars := nVars)
                                (by dsimp only [wG]; omega) (by omega) (by omega : g.toNat < 2048)
                              have hLG := inBuf_load_u32_at (w0 := wG) (j := g.toNat)
                                (by have h1 : nGuards ≤ 2 * (slvs1Align8 (4 * nGuards) / 8) := by
                                      unfold slvs1Align8; omega
                                    omega) hm
                              rw [← hPG] at hLG; clear hPG hLenG hOffG
                              have hGLt := slvs1GetU32_lt_2_32 ws wG g.toNat
                              have hg1 := bv64_step1_toNat (x := g) (by omega)
                              generalize hgRoot : slvs1GetU32 ws wG g.toNat = gRoot at hLG hGLt
                              refine ⟨_, hLG, ?_⟩; clear hLG
                              sym =>
                                fsteps_nogrp
                                · tactic => exact hQ3
                                · tactic => rw [hg1]; omega
                                · tactic =>
                                    have hGRLt : gRoot < nNodes := by
                                      have hlt : ¬ slvs1GetU32 ws 0 5 % 2 ^ 64 ≤
                                          (BitVec.ofNat 32 gRoot).toNat % 2 ^ 64 := by assumption
                                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hGLt,
                                        Nat.mod_eq_of_lt (by omega),
                                        Nat.mod_eq_of_lt (by omega)] at hlt
                                      omega
                                    refine ⟨rfl, by rw [hg1]; omega, fun j hj => ?_⟩
                                    rw [hg1] at hj
                                    by_cases hjeq : j.val = g.toNat
                                    · rw [hjeq, hgRoot]; exact hGRLt
                                    · exact hGOk j (by omega)
                          · tactic =>
                              have hgEq : g.toNat = nGuards := by
                                have hge : ¬ g.toNat < slvs1GetU32 ws 0 7 % 2 ^ 64 := by assumption
                                rw [Nat.mod_eq_of_lt (by omega)] at hge; omega
                              exact hJ () fun _ => allFin_of_forall _ fun j =>
                                decide_eq_true (hGOk j (by omega))
                    · tactic =>
                        refine hJ () fun _ => allFin_of_forall _ fun g => ?_
                        have hg0 : nGuards = 0 := by
                          have hng : ¬ BitVec.toNat (0 : BitVec 64) <
                              slvs1GetU32 ws 0 7 % 2 ^ 64 := by assumption
                          rw [Nat.mod_eq_of_lt (by omega)] at hng
                          change ¬ 0 < nGuards at hng; omega
                        exact False.elim (Nat.not_lt_zero g.val (hg0 ▸ g.isLt))
                    · tactic =>
                        refine hJ () fun hbg => ?_
                        have h0 : boxGdtBV = 0 := by assumption
                        dsimp only [boxGdtBV] at h0; rw [ite_eq_left hbg] at h0
                        exact absurd h0 (by decide)

#assert_std3 slvs1_validate_dag_wp

/-! ## 5. `slvs1_validate_vars_wp` (`21`) -/

private theorem wp_join0_mem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m m' : Mem 64} {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs}
    (hbody : ∀ J : Cont [], wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m')
    (hentry : ∀ J : Cont [], J () m' → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) bodies entry) m :=
  wp_join_state0 (α := Unit) (Inv := fun _ ml => ml = m')
    (fun J _ _ h => h ▸ hbody J) (fun J hJ => hentry J (hJ () m' rfl))

private theorem ite_bv_eq_zero {b : Bool} (h : (if b then 1#64 else 0#64) = 0#64) :
    b = false := by
  cases b
  · rfl
  · exact absurd h (by decide)

private theorem ite_bv_ne_zero {b : Bool} (h : ¬ (if b then 1#64 else 0#64) = 0#64) :
    b = true := by
  cases b
  · exact absurd rfl h
  · rfl

private theorem v2f_ptr_eq (scrPtr : BitVec 64) {v : BitVec 64} :
    scrPtr + (160 + 4 * v) + 0 * 4 =
      (scrPtr + 160#64) + BitVec.ofNat 64 (4 * v.toNat) := by
  rw [show (0 : BitVec 64) * 4 = 0#64 by decide, BitVec.add_zero, ← BitVec.add_assoc]
  apply congrArg ((scrPtr + 160#64) + ·)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (4 : BitVec 64).toNat = 4 from rfl]

private theorem inBuf_u64_load_step {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {v2f : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {w0 : Nat} {k : BitVec 64}
    (h1 : w0 + k.toNat < ws.length) (h2 : ws.length < 2 ^ 56)
    (hm : (array64 inPtr ws ⋆ array (t := i32) (scrPtr + 160#64) v2f ⋆ R) m) :
    loadVal m i64 (inPtr + (BitVec.ofNat 64 (8 * w0) + 8 * k) + 0 * 8) =
      some (ws.getD (w0 + k.toNat) 0#64) := by
  have hp : inPtr + (BitVec.ofNat 64 (8 * w0) + 8 * k) + 0 * 8 =
      inPtr + BitVec.ofNat 64 (8 * (w0 + k.toNat)) := by
    rw [show (0 : BitVec 64) * 8 = 0#64 by decide, BitVec.add_zero]
    apply congrArg (inPtr + ·); apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      show (8 : BitVec 64).toNat = 8 from rfl]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [hp]
  exact inBuf_load_u64 h1 (by fperm hm : (array64 inPtr ws ⋆ _) m)

private theorem inBuf_u32_load_step {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {v2f : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {w0 : Nat} {k : BitVec 64}
    (h1 : 2 * w0 + k.toNat < 2 * ws.length) (h2 : ws.length < 2 ^ 56)
    (hm : (array64 inPtr ws ⋆ array (t := i32) (scrPtr + 160#64) v2f ⋆ R) m) :
    loadVal m i32 (inPtr + (BitVec.ofNat 64 (8 * w0) + 4 * k) + 0 * 4) =
      some (BitVec.ofNat 32 (slvs1GetU32 ws w0 k.toNat)) := by
  have hp : inPtr + (BitVec.ofNat 64 (8 * w0) + 4 * k) + 0 * 4 =
      inPtr + BitVec.ofNat 64 (8 * w0 + 4 * k.toNat) := by
    rw [show (0 : BitVec 64) * 4 = 0#64 by decide, BitVec.add_zero]
    apply congrArg (inPtr + ·); apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      show (4 : BitVec 64).toNat = 4 from rfl]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hp]
  exact inBuf_load_u32_at h1 (by fperm hm : (array64 inPtr ws ⋆ _) m)

private theorem v2f_load_step {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {v2f : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64}
    (hk : k.toNat < v2f.length)
    (hm : (array64 inPtr ws ⋆ array (t := i32) (scrPtr + 160#64) v2f ⋆ R) m) :
    loadVal m i32 (scrPtr + (160 + 4 * k) + 0 * 4) = some (v2f.getD k.toNat 0#32) := by
  rw [v2f_ptr_eq scrPtr (v := k)]
  have hld := loadVal_array (t := i32) (by decide) hk
    (by fperm hm : (array (t := i32) (scrPtr + 160#64) v2f ⋆ _) m)
  simpa [List.getD, hk, Ty.bytes, Ty.size, i32] using hld

private theorem v2f_store_step {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {v2f : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat} (hi : i < v2f.length)
    (val : BitVec 32) (hm : (array64 inPtr ws ⋆ array (t := i32) (scrPtr + 160#64) v2f ⋆ R) m) :
    storeOk m i32 ((scrPtr + 160#64) + BitVec.ofNat 64 (4 * i)) ∧
    (array64 inPtr ws ⋆ array (t := i32) (scrPtr + 160#64) (v2f.set i val) ⋆ R)
      (storeMem m i32 ((scrPtr + 160#64) + BitVec.ofNat 64 (4 * i)) val) := by
  have hm1 : (array (t := i32) (scrPtr + 160#64) v2f ⋆ (array64 inPtr ws ⋆ R)) m := by fperm hm
  obtain ⟨hok, hm'⟩ := store_array (t := i32) val (by decide) hi hm1
  exact ⟨hok, by fperm hm'⟩

private theorem getD_set_self {α : Type} {xs : List α} {i : Nat} {v d : α} (hi : i < xs.length) :
    (xs.set i v).getD i d = v := by
  simp [List.getD, hi]

private theorem getD_set_ne {α : Type} {xs : List α} {i j : Nat} {v d : α} (hne : j ≠ i) :
    (xs.set i v).getD j d = xs.getD j d := by
  by_cases hj : j < xs.length
  · simp [List.getD, hj, List.getElem_set_ne (Ne.symm hne)]
  · simp [List.getD, hj]

private theorem bv32_ofNat_ne_max {c : Nat} (hc : c < 2048) :
    BitVec.ofNat 32 c ≠ 0xFFFFFFFF#32 := by
  intro h; have h2 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2
  change c = 4294967295 at h2; omega

private theorem bv64_setWidth32_eq (c : BitVec 64) :
    BitVec.setWidth 32 c = BitVec.ofNat 32 c.toNat := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem bv64_mul8_mm (m : Nat) :
    (8#64 * BitVec.ofNat 64 m) * BitVec.ofNat 64 m = BitVec.ofNat 64 (8 * (m * m)) := by
  apply BitVec.eq_of_toNat_eq; c0_grind

private theorem validate_vars_wordBounds {ws : List (BitVec 64)}
    (hhdr : slvs1CheckHeader ws = true) :
    let flags := slvs1GetU32 ws 0 2
    let nVars := slvs1GetU32 ws 0 3
    let mEqs := slvs1GetU32 ws 0 4
    let nNodes := slvs1GetU32 ws 0 5
    let nConsts := slvs1GetU32 ws 0 6
    let resOnly := flags % 2 == 1
    let boxGdt := (flags / 2) % 2 == 1
    let mU32 := slvs1Align8 (4 * mEqs) / 8
    let wFree := 8 + 2 * nNodes + nConsts + mU32
    let wXStar := wFree + mU32
    let wBRad := wXStar + nVars
    let wRMat := wBRad + mEqs
    let wXRad := wRMat + (if resOnly then 0 else mEqs * mEqs)
    mEqs ≤ 2 * mU32 ∧ wXStar + nVars ≤ ws.length ∧ wBRad + mEqs ≤ ws.length ∧
      (resOnly = false → wRMat + mEqs * mEqs ≤ ws.length) ∧
      (boxGdt = true → wXRad + nVars ≤ ws.length) := by
  have hLenGe := checkHeader_wordLen hhdr; dsimp only at hLenGe
  refine ⟨by unfold slvs1Align8; omega, by omega, by omega, fun hro => ?_, fun hbg => ?_⟩
  · simp only [hro, Bool.false_eq_true, ↓reduceIte] at hLenGe; omega
  · simp only [hbg, ↓reduceIte] at hLenGe; omega

private theorem bv64_vars_al_eq {mEqs : Nat} (hMM : mEqs ≤ 2048) :
    ((4 * BitVec.ofNat 64 mEqs + 7) &&& ~~~7) =
      BitVec.ofNat 64 ((slvs1Align8 (4 * mEqs) / 8) * 8) := by
  have hm4 : ((4 : BitVec 64) * BitVec.ofNat 64 mEqs).toNat = 4 * mEqs := by
    rw [BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h := bv64_align8_eq (x := (4 : BitVec 64) * BitVec.ofNat 64 mEqs) (by omega)
  rw [hm4, ← slvs1Align8_div8_mul8 (4 * mEqs)] at h; exact h

private theorem bv64_vars_offs (nn nc al8 nv me : Nat) (resOnly : Bool) :
    let wFree := 8 + 2 * nn + nc + al8
    let wXStar := wFree + al8
    let wBRad := wXStar + nv
    let wRMat := wBRad + me
    let wXRad := wRMat + (if resOnly then 0 else me * me)
    let oFree : BitVec 64 :=
      64 + 16 * BitVec.ofNat 64 nn + 8 * BitVec.ofNat 64 nc + BitVec.ofNat 64 (al8 * 8)
    let dXRad : BitVec 64 := if resOnly then 0#64 else BitVec.ofNat 64 (8 * (me * me))
    oFree = BitVec.ofNat 64 (8 * wFree) ∧
    BitVec.ofNat 64 (8 * wFree) + BitVec.ofNat 64 (al8 * 8) = BitVec.ofNat 64 (8 * wXStar) ∧
    BitVec.ofNat 64 (8 * wXStar) + 8 * BitVec.ofNat 64 nv = BitVec.ofNat 64 (8 * wBRad) ∧
    BitVec.ofNat 64 (8 * wBRad) + 8 * BitVec.ofNat 64 me = BitVec.ofNat 64 (8 * wRMat) ∧
    BitVec.ofNat 64 (8 * wRMat) + dXRad = BitVec.ofNat 64 (8 * wXRad) := by
  refine ⟨by apply BitVec.eq_of_toNat_eq; c0_grind,
    by apply BitVec.eq_of_toNat_eq; c0_grind,
    by apply BitVec.eq_of_toNat_eq; c0_grind,
    by apply BitVec.eq_of_toNat_eq; c0_grind, ?_⟩
  cases resOnly <;> (apply BitVec.eq_of_toNat_eq; c0_grind)

private theorem validate_vars_baseVecs_of_parts {ws : List (BitVec 64)}
    {resOnly : Bool} {nVars mEqs wXStar : Nat}
    (hx : (List.finRange nVars).all (fun v => f64BitsIsFinite (ws.getD (wXStar + v.val) 0#64)) =
      true)
    (hb : (List.finRange mEqs).all (fun c =>
        let rb := ws.getD (wXStar + nVars + c.val) 0#64
        if resOnly then slvs1F64IsNonneg rb else slvs1F64IsPos rb) = true)
    (hr : resOnly = false → (List.finRange (mEqs * mEqs)).all
        (fun p => f64BitsIsFinite (ws.getD (wXStar + nVars + mEqs + p.val) 0#64)) = true) :
    slvs1CheckPayloadBaseVecs ws resOnly nVars mEqs wXStar = true := by
  unfold slvs1CheckPayloadBaseVecs; dsimp only
  rw [hx, hb]; cases resOnly
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and]; exact hr rfl
  · simp only [↓reduceIte, Bool.true_and]

private theorem validate_vars_gdt_of_forall {ws : List (BitVec 64)} {v2f : List (BitVec 32)}
    {nVars mEqs wFree wXRad : Nat} (hMM : mEqs ≤ 2048)
    (hFreeLt : ∀ c : Fin mEqs, slvs1GetU32 ws wFree c.val < nVars)
    (hV2fFree : ∀ c : Fin mEqs,
      v2f.getD (slvs1GetU32 ws wFree c.val) 0#32 = BitVec.ofNat 32 c.val)
    (hAll : ∀ k : Fin nVars,
      slvs1F64IsNonneg (ws.getD (wXRad + k.val) 0#64) = true ∧
      (v2f.getD k.val 0#32 ≠ 0xFFFFFFFF#32 →
        slvs1F64IsZero (ws.getD (wXRad + k.val) 0#64) = true)) :
    (List.finRange nVars).all (fun k => slvs1F64IsNonneg (ws.getD (wXRad + k.val) 0#64)) = true ∧
    (List.finRange mEqs).all
      (fun c => slvs1F64IsZero (ws.getD (wXRad + slvs1GetU32 ws wFree c.val) 0#64)) = true := by
  refine ⟨allFin_of_forall _ fun k => (hAll k).1, allFin_of_forall _ fun c => ?_⟩
  have hlt := hFreeLt c
  apply (hAll ⟨slvs1GetU32 ws wFree c.val, hlt⟩).2
  rw [hV2fFree c]; exact bv32_ofNat_ne_max (by omega)

private theorem validate_vars_loop2_step {ws : List (BitVec 64)} {v2f2 : List (BitVec 32)}
    {resOnly : Bool} {nVars mEqs wFree wBRad : Nat} {c : BitVec 64}
    (hcLt : c.toNat < mEqs) (hc1 : (c + 1).toNat = c.toNat + 1)
    (hIdxLt : slvs1GetU32 ws wFree c.toNat < nVars)
    (hIdxV2f : slvs1GetU32 ws wFree c.toNat < v2f2.length)
    (hFresh : ∀ j : Fin mEqs, j.val < c.toNat →
      slvs1GetU32 ws wFree j.val ≠ slvs1GetU32 ws wFree c.toNat)
    (hRbOk : (if resOnly then slvs1F64IsNonneg (ws.getD (wBRad + c.toNat) 0#64)
              else slvs1F64IsPos (ws.getD (wBRad + c.toNat) 0#64)) = true)
    (hFLt : ∀ j : Fin mEqs, j.val < c.toNat → slvs1GetU32 ws wFree j.val < nVars)
    (hFInj : ∀ j1 j2 : Fin mEqs, j1.val < c.toNat → j2.val < c.toNat →
      slvs1GetU32 ws wFree j1.val = slvs1GetU32 ws wFree j2.val → j1 = j2)
    (hBRadOk : ∀ j : Fin mEqs, j.val < c.toNat →
      (if resOnly then slvs1F64IsNonneg (ws.getD (wBRad + j.val) 0#64)
       else slvs1F64IsPos (ws.getD (wBRad + j.val) 0#64)) = true)
    (hFix2 : ∀ k : Nat, k < nVars →
      (∀ j : Fin mEqs, j.val < c.toNat → slvs1GetU32 ws wFree j.val ≠ k) →
        v2f2.getD k 0#32 = 0xFFFFFFFF#32)
    (hFree2 : ∀ j : Fin mEqs, j.val < c.toNat →
      v2f2.getD (slvs1GetU32 ws wFree j.val) 0#32 = BitVec.ofNat 32 j.val) :
    let v2f2' := v2f2.set (slvs1GetU32 ws wFree c.toNat) (BitVec.setWidth 32 c)
    (c + 1).toNat ≤ mEqs ∧
    (∀ j : Fin mEqs, j.val < (c + 1).toNat → slvs1GetU32 ws wFree j.val < nVars) ∧
    (∀ j1 j2 : Fin mEqs, j1.val < (c + 1).toNat → j2.val < (c + 1).toNat →
      slvs1GetU32 ws wFree j1.val = slvs1GetU32 ws wFree j2.val → j1 = j2) ∧
    (∀ j : Fin mEqs, j.val < (c + 1).toNat →
      (if resOnly then slvs1F64IsNonneg (ws.getD (wBRad + j.val) 0#64)
       else slvs1F64IsPos (ws.getD (wBRad + j.val) 0#64)) = true) ∧
    (∀ k : Nat, k < nVars →
      (∀ j : Fin mEqs, j.val < (c + 1).toNat → slvs1GetU32 ws wFree j.val ≠ k) →
        v2f2'.getD k 0#32 = 0xFFFFFFFF#32) ∧
    (∀ j : Fin mEqs, j.val < (c + 1).toNat →
      v2f2'.getD (slvs1GetU32 ws wFree j.val) 0#32 = BitVec.ofNat 32 j.val) := by
  refine ⟨by omega, fun j hj => ?_, fun j1 j2 hj1 hj2 heq => ?_, fun j hj => ?_,
    fun k hk hne => ?_, fun j hj => ?_⟩
  · rw [hc1] at hj
    by_cases hjeq : j.val = c.toNat
    · rw [hjeq]; exact hIdxLt
    · exact hFLt j (by omega)
  · rw [hc1] at hj1 hj2
    by_cases h1 : j1.val = c.toNat <;> by_cases h2 : j2.val = c.toNat
    · exact Fin.ext (by omega)
    · rw [h1] at heq; exact absurd heq.symm (hFresh j2 (by omega))
    · rw [h2] at heq; exact absurd heq (hFresh j1 (by omega))
    · exact hFInj j1 j2 (by omega) (by omega) heq
  · rw [hc1] at hj
    by_cases hjeq : j.val = c.toNat
    · rw [hjeq]; exact hRbOk
    · exact hBRadOk j (by omega)
  · rw [hc1] at hne
    have hcIn : (⟨c.toNat, hcLt⟩ : Fin mEqs).val < c.toNat + 1 := Nat.lt_succ_self c.toNat
    rw [getD_set_ne (hne ⟨c.toNat, hcLt⟩ hcIn).symm]
    exact hFix2 k hk fun j hj => hne j (by omega)
  · rw [hc1] at hj
    by_cases hjeq : j.val = c.toNat
    · rw [hjeq, getD_set_self hIdxV2f, bv64_setWidth32_eq]
    · rw [getD_set_ne (hFresh j (by omega))]; exact hFree2 j (by omega)

private theorem validate_vars_loop1_step {ws : List (BitVec 64)} {v2f1 : List (BitVec 32)}
    {nVars wXStar : Nat} {v : BitVec 64}
    (hvLt : v.toNat < nVars) (hvV2f : v.toNat < v2f1.length) (hv1 : (v + 1).toNat = v.toNat + 1)
    (hFinX : f64BitsIsFinite (ws.getD (wXStar + v.toNat) 0#64) = true)
    (hvFixed : ∀ j : Nat, j < v.toNat → v2f1.getD j 0#32 = 0xFFFFFFFF#32)
    (hvXOk : ∀ j : Fin nVars, j.val < v.toNat →
      f64BitsIsFinite (ws.getD (wXStar + j.val) 0#64) = true) :
    (v + 1).toNat ≤ nVars ∧
    (∀ j : Nat, j < (v + 1).toNat →
      (v2f1.set v.toNat 0xFFFFFFFF#32).getD j 0#32 = 0xFFFFFFFF#32) ∧
    (∀ j : Fin nVars, j.val < (v + 1).toNat →
      f64BitsIsFinite (ws.getD (wXStar + j.val) 0#64) = true) := by
  refine ⟨by omega, fun j hj => ?_, fun j hj => ?_⟩
  · rw [hv1] at hj
    by_cases hjeq : j = v.toNat
    · rw [hjeq]; exact getD_set_self hvV2f
    · rw [getD_set_ne hjeq]; exact hvFixed j (by omega)
  · rw [hv1] at hj
    by_cases hjeq : j.val = v.toNat
    · rw [hjeq]; exact hFinX
    · exact hvXOk j (by omega)

private theorem validate_vars_loop2_finish {ws : List (BitVec 64)} {v2f2 : List (BitVec 32)}
    {resOnly : Bool} {nVars mEqs wFree wBRad cN : Nat} (hcEq : cN = mEqs)
    (hFLt : ∀ j : Fin mEqs, j.val < cN → slvs1GetU32 ws wFree j.val < nVars)
    (hFInj : ∀ j1 j2 : Fin mEqs, j1.val < cN → j2.val < cN →
      slvs1GetU32 ws wFree j1.val = slvs1GetU32 ws wFree j2.val → j1 = j2)
    (hBRadOk : ∀ j : Fin mEqs, j.val < cN →
      (if resOnly then slvs1F64IsNonneg (ws.getD (wBRad + j.val) 0#64)
       else slvs1F64IsPos (ws.getD (wBRad + j.val) 0#64)) = true)
    (hFix2 : ∀ k : Nat, k < nVars →
      (∀ j : Fin mEqs, j.val < cN → slvs1GetU32 ws wFree j.val ≠ k) →
        v2f2.getD k 0#32 = 0xFFFFFFFF#32)
    (hFree2 : ∀ j : Fin mEqs, j.val < cN →
      v2f2.getD (slvs1GetU32 ws wFree j.val) 0#32 = BitVec.ofNat 32 j.val) :
    (∀ j : Fin mEqs, slvs1GetU32 ws wFree j.val < nVars) ∧
    (List.finRange mEqs).all (fun j => decide (slvs1GetU32 ws wFree j.val < nVars)) = true ∧
    (List.finRange mEqs).all (fun c1 => (List.finRange mEqs).all (fun c2 =>
      decide (slvs1GetU32 ws wFree c1.val = slvs1GetU32 ws wFree c2.val → c1 = c2))) = true ∧
    (List.finRange mEqs).all (fun j =>
      let rb := ws.getD (wBRad + j.val) 0#64
      if resOnly then slvs1F64IsNonneg rb else slvs1F64IsPos rb) = true ∧
    (∀ k : Nat, k < nVars → (∀ j : Fin mEqs, slvs1GetU32 ws wFree j.val ≠ k) →
      v2f2.getD k 0#32 = 0xFFFFFFFF#32) ∧
    (∀ j : Fin mEqs, v2f2.getD (slvs1GetU32 ws wFree j.val) 0#32 = BitVec.ofNat 32 j.val) :=
  ⟨fun j => hFLt j (by omega), allFin_of_forall _ fun j => decide_eq_true (hFLt j (by omega)),
    allFin_of_forall _ fun c1 => allFin_of_forall _ fun c2 =>
      decide_eq_true (hFInj c1 c2 (by omega) (by omega)),
    allFin_of_forall _ fun j => hBRadOk j (by omega),
    fun k hk hne => hFix2 k hk fun j _ => hne j, fun j => hFree2 j (by omega)⟩

private theorem validate_vars_loop2_pre {ws : List (BitVec 64)} {v2f2 : List (BitVec 32)}
    {nVars mEqs wFree : Nat} {c : BitVec 64} {idx : Nat}
    (hnv : nVars < 2 ^ 64) (hIdx32 : idx < 2 ^ 32)
    (hcIdxLt : ¬ nVars % 2 ^ 64 ≤ idx % 2 ^ 32 % 2 ^ 64)
    (hV2fGe : nVars ≤ v2f2.length)
    (hPrevRaw : ∀ h, v2f2[idx % 2 ^ 32]'h = 4294967295#32)
    (hFree2 : ∀ j : Fin mEqs, j.val < c.toNat →
      v2f2.getD (slvs1GetU32 ws wFree j.val) 0#32 = BitVec.ofNat 32 j.val)
    (hMM : mEqs ≤ 2048) :
    idx < nVars ∧
    (∀ j : Fin mEqs, j.val < c.toNat → slvs1GetU32 ws wFree j.val ≠ idx) := by
  have hMod : idx % 2 ^ 32 = idx := Nat.mod_eq_of_lt hIdx32
  have hIdxLt : idx < nVars := by
    rw [hMod, Nat.mod_eq_of_lt hnv, Nat.mod_eq_of_lt (by omega)] at hcIdxLt; omega
  have hPrev : v2f2.getD idx 0#32 = 0xFFFFFFFF#32 := by
    have hget : v2f2.getD idx 0#32 = v2f2[idx]'(by omega) := by
      simp [List.getD, show idx < v2f2.length by omega]
    rw [hget]
    have h1 := hPrevRaw (by omega)
    simpa [hMod] using h1
  refine ⟨hIdxLt, fun j hj heq => ?_⟩
  have h1 := hFree2 j hj; rw [heq, hPrev] at h1
  exact bv32_ofNat_ne_max (by omega) h1.symm

public theorem slvs1_validate_vars_wp (Γ : Env) :
    ∀ xs m Q X, slvs1ValidateVarsSpec xs m Q X →
      Func.wp Γ slvs1_validate_vars.body xs m Q X := by
  dsimp [slvs1_validate_vars]
  rintro ⟨inPtr, scrPtr, ⟨⟩⟩ m Q X ⟨ws, v2fWs, R, hm, hhdr, hv2fL, hQ⟩
  have hQ3 : ∀ (v2f' : List (BitVec 32)) (m' : Mem 64),
      v2f'.length = v2fWs.length →
      (array64 inPtr ws ⋆ array (t := i32) (scrPtr + 160#64) v2f' ⋆ R) m' →
      Q (3#64, ()) m' :=
    fun v2f' m' hl hm' => hQ 3#64 v2f' m' (by decide) (by decide) hl hm'
      (fun h => absurd h (by decide))
  obtain ⟨hFl, ⟨hV1, hVM⟩, ⟨hM1, hMM, hMV⟩, ⟨hN1, hNM⟩, hCM, ⟨hG1, hG0⟩,
    _, _, hwsLt⟩ := checkHeader_bounds hhdr
  let flags := slvs1GetU32 ws 0 2
  let nVars := slvs1GetU32 ws 0 3
  let mEqs := slvs1GetU32 ws 0 4
  let nNodes := slvs1GetU32 ws 0 5
  let nConsts := slvs1GetU32 ws 0 6
  let resOnly := flags % 2 == 1
  let boxGdt := (flags / 2) % 2 == 1
  let mU32 := slvs1Align8 (4 * mEqs) / 8
  let wFree := 8 + 2 * nNodes + nConsts + mU32
  let wXStar := wFree + mU32
  let wBRad := wXStar + nVars
  let wRMat := wBRad + mEqs
  let wXRad := wRMat + (if resOnly then 0 else mEqs * mEqs)
  let resOnlyBV : BitVec 64 := if resOnly then 1#64 else 0#64
  let boxGdtBV : BitVec 64 := if boxGdt then 1#64 else 0#64
  let dXRadBV : BitVec 64 := if resOnly then 0#64 else BitVec.ofNat 64 (8 * (mEqs * mEqs))
  have hv2fGe : nVars ≤ v2fWs.length := by
    rw [hv2fL]; unfold slvs1Align8; dsimp only [nVars]; omega
  have hwsGe8 : 8 ≤ ws.length := by
    have h := (validate_vars_wordBounds hhdr).2.1; omega
  unfold Func.wp slvs1_validate_vars_body
  sym =>
    fsteps_nogrp
    tactic =>
      rename_i ld2 ld3 ld4 ld5 ld6
      dsimp only [ld2, ld3, ld4, ld5, ld6]
      simp only [ofInt_take4_toBytes8, ofInt_drop4_toBytes8,
        show (8 : Nat) / 8 = 1 by decide, show (16 : Nat) / 8 = 2 by decide,
        show (24 : Nat) / 8 = 3 by decide,
        slvs1GetU32_of_getElem_even (ws := ws) (k := 1) (by omega),
        slvs1GetU32_of_getElem_odd (ws := ws) (k := 1) (by omega),
        slvs1GetU32_of_getElem_even (ws := ws) (k := 2) (by omega),
        slvs1GetU32_of_getElem_odd (ws := ws) (k := 2) (by omega),
        slvs1GetU32_of_getElem_even (ws := ws) (k := 3) (by omega),
        show 2 * 1 = 2 from rfl, show 2 * 1 + 1 = 3 from rfl,
        show 2 * 2 = 4 from rfl, show 2 * 2 + 1 = 5 from rfl, show 2 * 3 = 6 from rfl]
      clear ld2 ld3 ld4 ld5 ld6
      rw [bv32_zext64_ofNat (slvs1GetU32_lt_2_32 ws 0 2),
        bv32_zext64_ofNat (slvs1GetU32_lt_2_32 ws 0 3),
        bv32_zext64_ofNat (slvs1GetU32_lt_2_32 ws 0 4),
        bv32_zext64_ofNat (slvs1GetU32_lt_2_32 ws 0 5),
        bv32_zext64_ofNat (slvs1GetU32_lt_2_32 ws 0 6)]
      apply wp_join1_pure resOnlyBV; rotate_left
      · intro J hJ; clear hQ hQ3 hm hv2fL hv2fGe
        sym =>
          fsteps_nogrp
          · tactic => change J (1#64, ()) m; rwa [flags_resOnly_one hFl (by assumption)]
          · tactic => change J (0#64, ()) m; rwa [flags_resOnly_zero hFl (by assumption)]
      intro _
      sym =>
        fsteps_nogrp
        tactic =>
      apply wp_join1_pure boxGdtBV; rotate_left
      · intro J hJ; clear hQ hQ3 hm hv2fL hv2fGe
        sym =>
          fsteps_nogrp
          · tactic => change J (1#64, ()) m; rwa [flags_boxGdt_one hFl (by assumption)]
          · tactic => change J (0#64, ()) m; rwa [flags_boxGdt_zero hFl (by assumption)]
      intro _
      sym =>
        fsteps_nogrp
        tactic =>
      apply wp_join1_pure dXRadBV; rotate_left
      · intro Jd hJd; clear hQ hQ3 hm hv2fL hv2fGe
        sym =>
          fsteps_nogrp
          · tactic =>
              have hroF : resOnly = false := ite_bv_eq_zero (by assumption)
              have hEq : (8#64 * BitVec.ofNat 64 mEqs) * BitVec.ofNat 64 mEqs = dXRadBV := by
                dsimp only [dXRadBV]; simp [hroF, bv64_mul8_mm]
              change Jd ((8#64 * BitVec.ofNat 64 mEqs) * BitVec.ofNat 64 mEqs, ()) m; rwa [hEq]
          · tactic =>
              have hroT : resOnly = true := ite_bv_ne_zero (by assumption)
              have hEq : (0#64 : BitVec 64) = dXRadBV := by dsimp only [dXRadBV]; simp [hroT]
              change Jd (0#64, ()) m; rwa [hEq]
      intro _
      sym =>
        fsteps_nogrp
        tactic =>
      have hOffs := bv64_vars_offs nNodes nConsts mU32 nVars mEqs resOnly
      have hAlEq := bv64_vars_al_eq hMM
      dsimp only [mU32, wFree, wXStar, wBRad, wRMat, wXRad, dXRadBV, resOnly,
        flags, nVars, mEqs, nNodes, nConsts] at hOffs hAlEq
      rw [hAlEq, hOffs.1, hOffs.2.1, hOffs.2.2.1, hOffs.2.2.2.1, hOffs.2.2.2.2]
      clear hOffs hAlEq
      -- Loop 1: init v2f[0..nVars-1] := 0xFFFFFFFF & check x_star[v] finite
      floop_inv
        (inv := fun (v, ()) ml1 =>
          ∃ v2f1 : List (BitVec 32),
            v2f1.length = v2fWs.length ∧
            (array64 inPtr ws ⋆ array (t := i32) (scrPtr + 160#64) v2f1 ⋆ R) ml1 ∧
            v.toNat ≤ nVars ∧
            (∀ j : Nat, j < v.toNat → v2f1.getD j 0#32 = 0xFFFFFFFF#32) ∧
            (∀ j : Fin nVars, j.val < v.toNat →
              f64BitsIsFinite (ws.getD (wXStar + j.val) 0#64) = true))
        (μ := fun (v, ()) => nVars - v.toNat)
      · fjump
        exact ⟨v2fWs, rfl, hm, Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _),
          fun j hj => by change j.val < 0 at hj; omega⟩
      rename_i ml1 ih1 v2f1 hv1L hm1 hvLe hvFixed hvXOk
      sym =>
        fsteps_nogrp
        · tactic =>
            have hvLt : v.toNat < nVars := by rw [Nat.mod_eq_of_lt (by omega)] at hc; exact hc
            have hSt := v2f_store_step (by omega : v.toNat < v2f1.length) 0xFFFFFFFF#32 hm1
            let v2f1' := v2f1.set v.toNat 0xFFFFFFFF#32
            let ml1' := storeMem ml1 i32
              ((scrPtr + 160#64) + BitVec.ofNat 64 (4 * v.toNat)) 0xFFFFFFFF#32
            have hv1'L : v2f1'.length = v2fWs.length := by simp [v2f1', hv1L]
            have hm1' : (array64 inPtr ws ⋆ array (t := i32) (scrPtr + 160#64) v2f1' ⋆ R) ml1' :=
              hSt.2
            apply wp_join0_mem (m' := ml1'); rotate_left
            · intro Jw hJw
              sym =>
                fsteps_nogrp
                tactic =>
                  have hPtrV := v2f_ptr_eq scrPtr (v := v)
                  refine ⟨hPtrV ▸ hSt.1, ?_⟩
                  dsimp only [Arg.val]; rw [hPtrV]
                  sym => fsteps_nogrp
            intro _
            sym =>
              fsteps_nogrp
              tactic =>
                have hXSBd := (validate_vars_wordBounds hhdr).2.1
                have hLdX := inBuf_u64_load_step (w0 := wXStar) (k := v)
                  (by dsimp only [wXStar, wFree, mU32, nNodes, nConsts, mEqs, nVars] at hXSBd ⊢
                      omega) hwsLt hm1'
                generalize hxb : ws.getD (wXStar + v.toNat) 0#64 = xb at hLdX
                refine ⟨_, hLdX, ?_⟩; clear hLdX
                have hv1 := bv64_step1_toNat (x := v) (by omega)
                sym =>
                  fsteps_nogrp
                  · tactic => rw [hv1]; omega
                  · tactic =>
                      have hFinX : f64BitsIsFinite (ws.getD (wXStar + v.toNat) 0#64) = true := by
                        rw [hxb]; exact f64BitsIsFinite_of_bv_lt (by assumption)
                      exact ⟨v2f1', hv1'L, hm1',
                        validate_vars_loop1_step hvLt (by omega) hv1 hFinX hvFixed hvXOk⟩
                  · tactic => exact hQ3 v2f1' ml1' hv1'L hm1'
        · tactic =>
            have hvEq : v.toNat = nVars := by rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
            have hAllXStar : (List.finRange nVars).all
                (fun j => f64BitsIsFinite (ws.getD (wXStar + j.val) 0#64)) = true :=
              allFin_of_forall _ fun j => hvXOk j (by omega)
            have hvAllFixed : ∀ j : Nat, j < nVars → v2f1.getD j 0#32 = 0xFFFFFFFF#32 :=
              fun j hj => hvFixed j (by omega)
            clear hc hvEq ih1 hvLe hvFixed hvXOk v
            -- Loop 2: validate free_idx distinctness, write v2f, check box_rad
            floop_inv
              (inv := fun (c, ()) ml2 =>
                ∃ v2f2 : List (BitVec 32),
                  v2f2.length = v2fWs.length ∧
                  (array64 inPtr ws ⋆ array (t := i32) (scrPtr + 160#64) v2f2 ⋆ R) ml2 ∧
                  c.toNat ≤ mEqs ∧
                  (∀ j : Fin mEqs, j.val < c.toNat → slvs1GetU32 ws wFree j.val < nVars) ∧
                  (∀ j1 j2 : Fin mEqs, j1.val < c.toNat → j2.val < c.toNat →
                    slvs1GetU32 ws wFree j1.val = slvs1GetU32 ws wFree j2.val → j1 = j2) ∧
                  (∀ j : Fin mEqs, j.val < c.toNat →
                    (if resOnly then slvs1F64IsNonneg (ws.getD (wBRad + j.val) 0#64)
                     else slvs1F64IsPos (ws.getD (wBRad + j.val) 0#64)) = true) ∧
                  (∀ k : Nat, k < nVars →
                    (∀ j : Fin mEqs, j.val < c.toNat → slvs1GetU32 ws wFree j.val ≠ k) →
                      v2f2.getD k 0#32 = 0xFFFFFFFF#32) ∧
                  (∀ j : Fin mEqs, j.val < c.toNat →
                    v2f2.getD (slvs1GetU32 ws wFree j.val) 0#32 = BitVec.ofNat 32 j.val))
              (μ := fun (c, ()) => mEqs - c.toNat)
            · fjump
              exact ⟨v2f1, hv1L, hm1, Nat.zero_le _,
                fun j hj => by change j.val < 0 at hj; omega,
                fun j1 _ hj => by change j1.val < 0 at hj; omega,
                fun j hj => by change j.val < 0 at hj; omega,
                fun k hk _ => hvAllFixed k hk,
                fun j hj => by change j.val < 0 at hj; omega⟩
            rename_i ml2 ih2 v2f2 hv2L hm2 hcLe hFLt hFInj hBRadOk hFix2 hFree2
            clear hm hm1 hv1L hvAllFixed v2f1 ml1
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hcLt' : c.toNat < mEqs := by rw [Nat.mod_eq_of_lt (by omega)] at hc; exact hc
                  have hLdF := inBuf_u32_load_step (w0 := wFree) (k := c)
                    (by obtain ⟨hm2U, hXSBd, _⟩ := validate_vars_wordBounds hhdr
                        dsimp only [wFree, mU32, nNodes, nConsts, mEqs, nVars] at hm2U hXSBd ⊢
                        omega) hwsLt hm2
                  have hIdx32 := slvs1GetU32_lt_2_32 ws wFree c.toNat
                  generalize hIdxEq : slvs1GetU32 ws wFree c.toNat = idx at hLdF hIdx32
                  refine ⟨_, hLdF, ?_⟩; clear hLdF
                  sym =>
                    fsteps_nogrp
                    · tactic => exact hQ3 v2f2 ml2 hv2L hm2
                    · tactic => exact hQ3 v2f2 ml2 hv2L hm2
                    · tactic =>
                        obtain ⟨hIdxLt, hFresh⟩ := validate_vars_loop2_pre (nVars := nVars)
                          (by omega) hIdx32 (by assumption) (by omega) (fun _ => by assumption)
                          hFree2 hMM
                        let v2f2' := v2f2.set idx (BitVec.setWidth 32 c)
                        have hv2'L : v2f2'.length = v2fWs.length := by simp [v2f2', hv2L]
                        apply wp_join_state0 (α := Unit) (Inv := fun _ ml2' =>
                          (array64 inPtr ws ⋆ array (t := i32) (scrPtr + 160#64) v2f2' ⋆ R) ml2')
                        rotate_left
                        · intro Jw hJw
                          sym =>
                            fsteps_nogrp
                            tactic =>
                              rename_i pk pk_h _ hm2'Raw
                              apply hJw ()
                              have hTN : (BitVec.ofNat 32 idx).toNat = idx := by
                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hIdx32]
                              rw [pk_h, hTN] at hm2'Raw
                              dsimp only [v2f2']; fperm hm2'Raw
                        intro _ _ ml2' hm2'
                        clear hm2
                        sym =>
                          fsteps_nogrp
                          tactic =>
                            have hLdB := inBuf_u64_load_step (w0 := wBRad) (k := c)
                              (by have hBR := (validate_vars_wordBounds hhdr).2.2.1
                                  dsimp only [wBRad, wXStar, wFree, mU32, nNodes, nConsts, mEqs,
                                    nVars] at hBR ⊢; omega)
                              hwsLt hm2'
                            generalize hrbEq : ws.getD (wBRad + c.toNat) 0#64 = rb at hLdB
                            refine ⟨_, hLdB, ?_⟩; clear hLdB
                            apply wp_join_state_pure (α := Unit) (proj := fun _ => ())
                              (Inv := fun _ =>
                                (if resOnly then slvs1F64IsNonneg rb
                                 else slvs1F64IsPos rb) = true); rotate_left
                            · intro Jb hJb
                              have hQ3' : Q (3#64, ()) ml2' := hQ3 v2f2' ml2' hv2'L hm2'
                              clear hQ hQ3 hm2' hv2'L ih2 hFLt hFInj hBRadOk
                                hFix2 hFree2 hFresh hAllXStar hrbEq hIdxEq
                              sym =>
                                fsteps
                                all_goals try (ftactic => exact hQ3')
                                · tactic =>
                                    have hroF : resOnly = false := ite_bv_eq_zero (by assumption)
                                    apply hJb (); simp only [hroF, Bool.false_eq_true, ↓reduceIte]
                                    exact slvs1F64IsPos_of_bv
                                      (by assumption) (by assumption) (by assumption)
                                · tactic =>
                                    have hroT : resOnly = true := ite_bv_ne_zero (by assumption)
                                    apply hJb (); simp only [hroT, ↓reduceIte]
                                    exact slvs1F64IsNonneg_of_bv (by assumption)
                                      (Or.inl (by assumption))
                                · tactic =>
                                    have hroT : resOnly = true := ite_bv_ne_zero (by assumption)
                                    apply hJb (); simp only [hroT, ↓reduceIte]
                                    exact slvs1F64IsNonneg_of_bv (by assumption)
                                      (Or.inr (by assumption))
                            intro _ _ hRbOk
                            rw [← hrbEq] at hRbOk
                            have hc1 := bv64_step1_toNat (x := c) (by omega)
                            sym =>
                              fsteps_nogrp
                              · tactic => rw [hc1]; omega
                              · tactic =>
                                  have hStep := validate_vars_loop2_step hcLt' hc1
                                    (hIdxEq ▸ hIdxLt) (by rw [hIdxEq]; omega) (hIdxEq ▸ hFresh)
                                    hRbOk hFLt hFInj hBRadOk hFix2 hFree2
                                  dsimp only [v2f2'] at hv2'L hm2'
                                  rw [← hIdxEq] at hv2'L hm2'
                                  exact ⟨_, hv2'L, hm2', hStep⟩
              · tactic =>
                  have hcEq : c.toNat = mEqs := by rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
                  obtain ⟨hFreeAllLt, hAllFree, hAllDist, hAllBRad, hV2fFixed, hV2fFree⟩ :=
                    validate_vars_loop2_finish hcEq hFLt hFInj hBRadOk hFix2 hFree2
                  clear hc hcEq ih2 hcLe hFLt hFInj hBRadOk hFix2 hFree2 c
                  -- Conditional Loop 3: if (res_only == 0) validate R_mat[0..m^2-1]
                  apply wp_join_state_pure (α := Unit) (proj := fun _ => ())
                    (Inv := fun _ => resOnly = false →
                      (List.finRange (mEqs * mEqs)).all
                        (fun p => f64BitsIsFinite (ws.getD (wRMat + p.val) 0#64)) = true)
                  rotate_left
                  · intro J3 hJ3
                    clear hQ hAllXStar hFreeAllLt hAllFree hAllDist hAllBRad hV2fFixed hV2fFree
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have hroF : resOnly = false := ite_bv_eq_zero (by assumption)
                          have hmmLt : mEqs * mEqs ≤ 2048 * 2048 := Nat.mul_le_mul hMM hMM
                          have hModMM : mEqs % 2 ^ 64 * (mEqs % 2 ^ 64) % 2 ^ 64 = mEqs * mEqs := by
                            simp only [Nat.mod_eq_of_lt (by omega : mEqs < 2 ^ 64),
                              Nat.mod_eq_of_lt (by omega : mEqs * mEqs < 2 ^ 64)]
                          floop_inv
                            (inv := fun (p, ()) ml3 =>
                              ml3 = ml2 ∧ p.toNat ≤ mEqs * mEqs ∧
                              ∀ j : Fin (mEqs * mEqs), j.val < p.toNat →
                                f64BitsIsFinite (ws.getD (wRMat + j.val) 0#64) = true)
                            (μ := fun (p, ()) => mEqs * mEqs - p.toNat)
                          · fjump
                            exact ⟨rfl, Nat.zero_le _,
                              fun j hj => by change j.val < 0 at hj; omega⟩
                          rename_i ih3 hpLe hRMatOk
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                have hpLt : p.toNat < mEqs * mEqs := by
                                  rw [hModMM] at hc; exact hc
                                have hLdR := inBuf_u64_load_step (w0 := wRMat) (k := p)
                                  (by have hRM := (validate_vars_wordBounds hhdr).2.2.2.1 hroF
                                      dsimp only [wRMat, wBRad, wXStar, wFree, mU32, nNodes,
                                        nConsts, mEqs, nVars] at hRM hpLt ⊢
                                      omega) hwsLt hm2
                                generalize hrvEq : ws.getD (wRMat + p.toNat) 0#64 = rv at hLdR
                                refine ⟨_, hLdR, ?_⟩; clear hLdR
                                have hp1 := bv64_step1_toNat (x := p) (by omega)
                                sym =>
                                  fsteps_nogrp
                                  · tactic => rw [hp1]; omega
                                  · tactic =>
                                      have hFinR : f64BitsIsFinite
                                          (ws.getD (wRMat + p.toNat) 0#64) = true := by
                                        rw [hrvEq]; exact f64BitsIsFinite_of_bv_lt (by assumption)
                                      refine ⟨rfl, by rw [hp1]; omega, fun j hj => ?_⟩
                                      rw [hp1] at hj
                                      by_cases hjeq : j.val = p.toNat
                                      · rw [hjeq]; exact hFinR
                                      · exact hRMatOk j (by omega)
                                  · tactic => exact hQ3 v2f2 ml2 hv2L hm2
                            · tactic =>
                                have hpEq : p.toNat = mEqs * mEqs := by
                                  rw [hModMM] at hc; omega
                                exact hJ3 () fun _ =>
                                  allFin_of_forall _ fun j => hRMatOk j (by omega)
                      · tactic =>
                          refine hJ3 () fun hroF => ?_
                          have hne : ¬ resOnlyBV = 0 := by assumption
                          dsimp only [resOnlyBV] at hne; simp [hroF] at hne
                  intro _ _ hAllRMat
                  have hBaseVecs := validate_vars_baseVecs_of_parts hAllXStar hAllBRad hAllRMat
                  -- Conditional Loop 4: if (box_gdt != 0) validate x_rad[0..nVars-1]
                  apply wp_join_state_pure (α := Unit) (proj := fun _ => ())
                    (Inv := fun _ => boxGdt = true →
                      (List.finRange nVars).all
                        (fun k => slvs1F64IsNonneg (ws.getD (wXRad + k.val) 0#64)) = true ∧
                      (List.finRange mEqs).all
                        (fun c => slvs1F64IsZero
                          (ws.getD (wXRad + slvs1GetU32 ws wFree c.val) 0#64)) = true); rotate_left
                  · intro J4 hJ4
                    clear hQ hAllXStar hAllFree hAllDist hAllBRad hAllRMat hBaseVecs hV2fFixed
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have hbgT : boxGdt = true := ite_bv_ne_zero (by assumption)
                          floop_inv
                            (inv := fun (k, ()) ml4 =>
                              ml4 = ml2 ∧ k.toNat ≤ nVars ∧
                              ∀ j : Fin nVars, j.val < k.toNat →
                                slvs1F64IsNonneg (ws.getD (wXRad + j.val) 0#64) = true ∧
                                (v2f2.getD j.val 0#32 ≠ 0xFFFFFFFF#32 →
                                  slvs1F64IsZero (ws.getD (wXRad + j.val) 0#64) = true))
                            (μ := fun (k, ()) => nVars - k.toNat)
                          · fjump
                            exact ⟨rfl, Nat.zero_le _,
                              fun j hj => by change j.val < 0 at hj; omega⟩
                          rename_i ih4 hkLe hXRadOk
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                have hkLt : k.toNat < nVars := by
                                  rw [Nat.mod_eq_of_lt (by omega)] at hc; exact hc
                                have hLdXR := inBuf_u64_load_step (w0 := wXRad) (k := k)
                                  (by have hXR := (validate_vars_wordBounds hhdr).2.2.2.2 hbgT
                                      dsimp only [wXRad, wRMat, wBRad, wXStar, wFree, mU32, resOnly,
                                        flags, nVars, mEqs, nNodes, nConsts] at hXR ⊢; omega)
                                  hwsLt hm2
                                generalize hxrEq : ws.getD (wXRad + k.toNat) 0#64 = xr at hLdXR
                                refine ⟨_, hLdXR, ?_⟩; clear hLdXR
                                apply wp_join_state_pure (α := Bool) (proj := fun b => (b, ()))
                                  (Inv := fun b => b = true → slvs1F64IsNonneg xr = true)
                                rotate_left
                                · intro Jnn hJnn
                                  clear hQ3 hm2 hv2L hv2fL hv2fGe ih4 hXRadOk hFreeAllLt hV2fFree
                                    hxrEq
                                  sym =>
                                    fsteps
                                    · tactic =>
                                        exact fun _ => slvs1F64IsNonneg_of_bv
                                          (by assumption) (Or.inl (by assumption))
                                    · tactic =>
                                        exact fun _ => slvs1F64IsNonneg_of_bv
                                          (by assumption) (Or.inr (by assumption))
                                    · tactic => exact fun h => absurd h (by decide)
                                    · tactic => exact fun h => absurd h (by decide)
                                intro _ b hNN
                                sym =>
                                  fsteps_nogrp
                                  · tactic =>
                                      have hXrNN : slvs1F64IsNonneg xr = true :=
                                        hNN (by assumption)
                                      refine ⟨_, v2f_load_step (by omega) hm2, ?_⟩
                                      apply wp_join_state_pure (α := Unit) (proj := fun _ => ())
                                        (Inv := fun _ =>
                                          v2f2.getD k.toNat 0#32 ≠ 0xFFFFFFFF#32 →
                                            slvs1F64IsZero xr = true)
                                      rotate_left
                                      · intro Jz hJz
                                        have hQ3' : Q (3#64, ()) ml2 := hQ3 v2f2 ml2 hv2L hm2
                                        clear hQ3 hm2 ih4 hXRadOk hFreeAllLt hV2fFree hxrEq hXrNN
                                        sym =>
                                          fsteps
                                          all_goals try (ftactic => exact hQ3')
                                          · tactic =>
                                              exact hJz () fun _ =>
                                                slvs1F64IsZero_of_bv (by assumption)
                                          · tactic =>
                                              exact hJz () fun hne => absurd (by assumption) hne
                                      intro _ _ hXrZ
                                      rw [← hxrEq] at hXrNN hXrZ
                                      have hk1 := bv64_step1_toNat (x := k) (by omega)
                                      sym =>
                                        fsteps_nogrp
                                        · tactic => rw [hk1]; omega
                                        · tactic =>
                                            refine ⟨rfl, by rw [hk1]; omega, fun j hj => ?_⟩
                                            rw [hk1] at hj
                                            by_cases hjeq : j.val = k.toNat
                                            · rw [hjeq]; exact ⟨hXrNN, hXrZ⟩
                                            · exact hXRadOk j (by omega)
                                  · tactic => exact hQ3 v2f2 ml2 hv2L hm2
                            · tactic =>
                                have hkEq : k.toNat = nVars := by
                                  rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
                                exact hJ4 () fun _ => validate_vars_gdt_of_forall hMM hFreeAllLt
                                  hV2fFree (fun j => hXRadOk j (by omega))
                      · tactic =>
                          refine hJ4 () fun hbg => ?_
                          have h0 : boxGdtBV = 0 := by assumption
                          dsimp only [boxGdtBV] at h0; rw [ite_eq_left hbg] at h0
                          exact absurd h0 (by decide)
                  intro _ _ hGdt
                  exact hQ 0#64 v2f2 ml2 (by decide) (by decide) hv2L hm2 fun _ =>
                    ⟨hAllFree, hAllDist, hBaseVecs, hGdt, hV2fFixed, hV2fFree⟩

#assert_std3 slvs1_validate_vars_wp

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.ValWp
