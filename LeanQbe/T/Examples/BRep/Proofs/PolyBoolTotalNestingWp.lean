/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.PolyBoolTotalGeomWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Arbitrary-Depth Shell Nesting & Parity-Depth Boolean WP Proofs
  (`BRep/Proofs/PolyBoolTotalNestingWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`) **TOTAL CORRECTNESS** WP proofs for:
1. `brep_pbt_validate_nesting_input_wp`: exact biconditional `rc = 1#64 ↔ PbtNestingInputValid`.
2. `brep_pbt_build_nesting_tree_wp`: exact biconditional `rc = 1#64 ↔ PbtNestingInputValid`,
   writing exact unique `pbtBuildNestingParent` & `pbtBuildNestingDepth` on `1#64` and `m' = m`
   on `6#64`.
3. `brep_pbt_eval_forest_parity_wp`: exact biconditional `rc ≠ 6#64 ↔ PbtNestForestViewValid`,
   returning exact `pbtForestParityMem ∈ {0, 1}`.
4. `brep_pbt_eval_nested_bool_mask_wp`: exact biconditional `rc = 1#64 ↔ (op ≤ 2 ∧ validA ∧
   validB)`, writing exact `pbtEvalNestedBoolOut`, `out_flags_A`, `out_flags_B` on `1#64` and
   `m' = m` on `6#64`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.PolyBoolTotal
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Read-Only Array Lifting & BitVec Arithmetic Helpers -/

private theorem pbtU64RoArrayAt_lift {P : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64}
    {xs : List Nat} (hm : (P ⋆ Eq mR) m) (h : PbtU64RoArrayAt p xs mR) :
    PbtU64RoArrayAt p xs m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hm
  refine ⟨h.1, fun i hi => ?_⟩
  have ⟨hbd, hld⟩ := h.2 i hi
  exact ⟨hbd, loadVal_frame hEq hld⟩

private theorem pbtI64RoArrayAt_lift {P : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64}
    {xs : List Int} (hm : (P ⋆ Eq mR) m) (h : PbtI64RoArrayAt p xs mR) :
    PbtI64RoArrayAt p xs m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hm
  refine ⟨h.1, fun i hi => ?_⟩
  have ⟨hlo, hhi, hld⟩ := h.2 i hi
  exact ⟨hlo, hhi, loadVal_frame hEq hld⟩

private theorem pbtNestForestViewRoAt_lift {P : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64}
    {n : Nat} {par dep inSh : List Nat}
    (hm : (P ⋆ Eq mR) m) (h : PbtNestForestViewRoAt p n par dep inSh mR) :
    PbtNestForestViewRoAt p n par dep inSh m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hm
  obtain ⟨pP, dP, iP, hlt, hpl, hdl, hil, l0, l1, l2, l3, rP, rD, rI⟩ := h
  exact ⟨pP, dP, iP, hlt, hpl, hdl, hil,
    loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3,
    pbtU64RoArrayAt_lift hm rP, pbtU64RoArrayAt_lift hm rD, pbtU64RoArrayAt_lift hm rI⟩

private theorem pbt_ro_u64_load {base i : BitVec 64} {xs : List Nat} {m : Mem 64}
    (hRo : PbtU64RoArrayAt base xs m) (hi : i.toNat < xs.length) :
    loadVal m i64 (base + i * (8 : BitVec 64)) = some (BitVec.ofNat 64 (xs[i.toNat]'hi)) ∧
    xs[i.toNat]'hi < 2 ^ 64 := by
  rw [bv64_mul8_pbt]; exact ⟨(hRo.2 i.toNat hi).2, (hRo.2 i.toNat hi).1⟩

private theorem pbt_ro_u64_mat_load {base nBv i j : BitVec 64} {xs : List Nat} {m : Mem 64}
    (hRo : PbtU64RoArrayAt base xs m) (hn : nBv.toNat ≤ pbtNestMaxShells)
    (hi : i.toNat < nBv.toNat) (hj : j.toNat < nBv.toNat)
    (hlen : xs.length = nBv.toNat * nBv.toNat) :
    have hIdx : i.toNat * nBv.toNat + j.toNat < xs.length := by
      rw [hlen]
      have h1 : (i.toNat + 1) * nBv.toNat ≤ nBv.toNat * nBv.toNat :=
        Nat.mul_le_mul_right nBv.toNat (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    loadVal m i64 (base + (i * nBv + j) * (8 : BitVec 64)) =
      some (BitVec.ofNat 64 (xs[i.toNat * nBv.toNat + j.toNat]'hIdx)) ∧
    xs[i.toNat * nBv.toNat + j.toNat]'hIdx < 2 ^ 64 ∧
    xs.getD (i.toNat * nBv.toNat + j.toNat) 0 = xs[i.toNat * nBv.toNat + j.toNat]'hIdx := by
  have hMaxV : pbtNestMaxShells = 1024 := rfl
  have hIdx : i.toNat * nBv.toNat + j.toNat < xs.length := by
    rw [hlen]
    have h1 : (i.toNat + 1) * nBv.toNat ≤ nBv.toNat * nBv.toNat :=
      Nat.mul_le_mul_right nBv.toNat (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hProdLt : i.toNat * nBv.toNat ≤ 1024 * 1024 :=
    Nat.mul_le_mul (by omega) (by omega)
  have hMulNat : (i * nBv + j).toNat = i.toNat * nBv.toNat + j.toNat := by
    have hm : (i * nBv).toNat = i.toNat * nBv.toNat := by
      rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hm, Nat.mod_eq_of_lt (by omega)]
  have hAddr : base + (i * nBv + j) * (8 : BitVec 64) =
      base + BitVec.ofNat 64 (8 * (i.toNat * nBv.toNat + j.toNat)) := by
    rw [bv64_mul8_pbt, hMulNat]
  have hLd := (hRo.2 (i.toNat * nBv.toNat + j.toNat) hIdx).2
  rw [hAddr]
  refine ⟨hLd, (hRo.2 _ hIdx).1, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdx, Option.getD_some]

private theorem pbt_ro_i64_load {base i : BitVec 64} {xs : List Int} {m : Mem 64}
    (hRo : PbtI64RoArrayAt base xs m) (hi : i.toNat < xs.length) :
    loadVal m i64 (base + i * (8 : BitVec 64)) = some (BitVec.ofInt 64 (xs[i.toNat]'hi)) ∧
    -(2 ^ 63 : Int) ≤ xs[i.toNat]'hi ∧ xs[i.toNat]'hi < 2 ^ 63 ∧
    xs.getD i.toNat 0 = xs[i.toNat]'hi := by
  rw [bv64_mul8_pbt]
  obtain ⟨hlo, hhi, hld⟩ := hRo.2 i.toNat hi
  exact ⟨hld, hlo, hhi, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]⟩

private theorem bv64_ofInt_eq_one_iff {z : Int} (hlo : -(2 ^ 63 : Int) ≤ z) (hhi : z < 2 ^ 63) :
    BitVec.ofInt 64 z = 1#64 ↔ z = 1 := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toInt h
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at h1
    exact h1
  · intro h; subst h; rfl

private theorem bv64_ofInt_eq_neg1_iff {z : Int} (hlo : -(2 ^ 63 : Int) ≤ z) (hhi : z < 2 ^ 63) :
    BitVec.ofInt 64 z = (0#64 - 1#64) ↔ z = -1 := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toInt h
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at h1
    exact h1
  · intro h; subst h; decide

private theorem foldl_anc_step {n k a : Nat} {contains : List Nat} :
    (List.range (a + 1)).foldl
      (fun acc t => if contains.getD (t * n + k) 0 == 1 then acc + 1 else acc) 0 =
    (List.range a).foldl
      (fun acc t => if contains.getD (t * n + k) 0 == 1 then acc + 1 else acc) 0 +
      (if contains.getD (a * n + k) 0 = 1 then 1 else 0) := by
  rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
  by_cases h : contains.getD (a * n + k) 0 = 1
  · simp only [h, beq_self_eq_true, ↓reduceIte]
  · simp only [h, beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem foldl_anc_le (n k a : Nat) (contains : List Nat) :
    (List.range a).foldl
      (fun acc t => if contains.getD (t * n + k) 0 == 1 then acc + 1 else acc) 0 ≤ a := by
  induction a with
  | zero => simp
  | succ t ih => rw [foldl_anc_step]; split <;> omega

private theorem foldl_par_step {n k a dk : Nat} {contains : List Nat} :
    (List.range (a + 1)).foldl
      (fun par t => if contains.getD (t * n + k) 0 == 1 &&
          pbtNestingAncestorCount n contains t + 1 == dk then t else par) pbtNoParent =
    if contains.getD (a * n + k) 0 = 1 ∧ pbtNestingAncestorCount n contains a + 1 = dk then a
    else (List.range a).foldl
      (fun par t => if contains.getD (t * n + k) 0 == 1 &&
          pbtNestingAncestorCount n contains t + 1 == dk then t else par) pbtNoParent := by
  rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
  by_cases h : contains.getD (a * n + k) 0 = 1 ∧ pbtNestingAncestorCount n contains a + 1 = dk
  · simp only [h.1, h.2, beq_self_eq_true, Bool.and_self, and_self, ↓reduceIte]
  · have hbf : ((contains.getD (a * n + k) 0 == 1) &&
        (pbtNestingAncestorCount n contains a + 1 == dk)) = false := by
      cases h1 : (contains.getD (a * n + k) 0 == 1)
      · rfl
      · cases h2 : (pbtNestingAncestorCount n contains a + 1 == dk)
        · rfl
        · exfalso; simp only [beq_iff_eq] at h1 h2; exact h ⟨h1, h2⟩
    simp only [h, hbf, Bool.false_eq_true, ↓reduceIte]

private theorem array64_six_eq_pbt (p w0 w1 w2 w3 w4 w5 : BitVec 64) :
    array64 p [w0, w1, w2, w3, w4, w5] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
       cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5) := by
  simp only [array64, sep_emp]; sep_perm!

private theorem pbtNestedBoolOutSlot_store {p : BitVec 64} (o : PbtNestedBoolOutModel)
    (h0 : o.inSolidA < 2 ^ 64) (h1 : o.inSolidB < 2 ^ 64) (h2 : o.inResult < 2 ^ 64)
    (h3 : o.surviveAAtCell < 2 ^ 64) (h4 : o.surviveBAtCell < 2 ^ 64) (h5 : o.flipBOp < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (PbtNestedBoolOutSlot p ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofNat 64 o.inSolidA)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofNat 64 o.inSolidB)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofNat 64 o.inResult)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofNat 64 o.surviveAAtCell)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 o.surviveBAtCell)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofNat 64 o.flipBOp)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    (PbtNestedBoolOutAt p o ⋆ R) m6 := by
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hws, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hws, harr with
  | [v0, v1, v2, v3, v4, v5], _, harr =>
    rw [array64_six_eq_pbt] at harr
    have hs0 : ((cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆
        cell64 (p + 24#64) v3 ⋆ cell64 (p + 32#64) v4 ⋆ cell64 (p + 40#64) v5) ⋆ R) m :=
      sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
    obtain ⟨ok0, hm1⟩ := store_cell64 (BitVec.ofNat 64 o.inSolidA)
      (fperm% hs0 : (cell64 p v0 ⋆ _) m)
    obtain ⟨ok1, hm2⟩ := store_cell64 (BitVec.ofNat 64 o.inSolidB)
      (fperm% hm1 : (cell64 (p + 8#64) v1 ⋆ _) _)
    obtain ⟨ok2, hm3⟩ := store_cell64 (BitVec.ofNat 64 o.inResult)
      (fperm% hm2 : (cell64 (p + 16#64) v2 ⋆ _) _)
    obtain ⟨ok3, hm4⟩ := store_cell64 (BitVec.ofNat 64 o.surviveAAtCell)
      (fperm% hm3 : (cell64 (p + 24#64) v3 ⋆ _) _)
    obtain ⟨ok4, hm5⟩ := store_cell64 (BitVec.ofNat 64 o.surviveBAtCell)
      (fperm% hm4 : (cell64 (p + 32#64) v4 ⋆ _) _)
    obtain ⟨ok5, hm6⟩ := store_cell64 (BitVec.ofNat 64 o.flipBOp)
      (fperm% hm5 : (cell64 (p + 40#64) v5 ⋆ _) _)
    have hmA : (array64 p [BitVec.ofNat 64 o.inSolidA, BitVec.ofNat 64 o.inSolidB,
        BitVec.ofNat 64 o.inResult, BitVec.ofNat 64 o.surviveAAtCell,
        BitVec.ofNat 64 o.surviveBAtCell, BitVec.ofNat 64 o.flipBOp] ⋆ R)
        (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m i64 p
          (BitVec.ofNat 64 o.inSolidA)) i64 (p + 8#64) (BitVec.ofNat 64 o.inSolidB))
          i64 (p + 16#64) (BitVec.ofNat 64 o.inResult))
          i64 (p + 24#64) (BitVec.ofNat 64 o.surviveAAtCell))
          i64 (p + 32#64) (BitVec.ofNat 64 o.surviveBAtCell))
          i64 (p + 40#64) (BitVec.ofNat 64 o.flipBOp)) := by
      rw [array64_six_eq_pbt]; exact fperm% hm6
    obtain ⟨mA, mB, hu6, hdj6, hA6, hB6⟩ := sep_iff.mp hmA
    exact ⟨ok0, ok1, ok2, ok3, ok4, ok5,
      sep_iff.mpr ⟨mA, mB, hu6, hdj6, ⟨h0, h1, h2, h3, h4, h5, hA6⟩, hB6⟩⟩

private theorem pbt_shell_flag_bv_eq {surv bit1 inSh : Nat}
    (hs : surv ≤ 1) (hb : bit1 ≤ 1) (hi : inSh ≤ 1) :
    ((BitVec.ofNat 64 surv ||| (BitVec.ofNat 64 bit1 <<< 1#64)) |||
      (BitVec.ofNat 64 inSh <<< 2#64)) =
    BitVec.ofNat 64 (surv + 2 * bit1 + 4 * inSh) := by
  have hs' : surv = 0 ∨ surv = 1 := by omega
  have hb' : bit1 = 0 ∨ bit1 = 1 := by omega
  have hi' : inSh = 0 ∨ inSh = 1 := by omega
  rcases hs' with rfl | rfl <;> rcases hb' with rfl | rfl <;> rcases hi' with rfl | rfl <;> decide

private theorem bv64_xor_and1_toNat (x y : BitVec 64) :
    ((x ^^^ y) &&& 1#64).toNat = (x.toNat % 2 + y.toNat % 2) % 2 := by
  have h1 : (x ^^^ y) &&& 1#64 = (x &&& 1#64) ^^^ (y &&& 1#64) := by
    apply BitVec.eq_of_getLsbD_eq; intro i _; simp
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases decide (i = 0) <;> rfl
  rw [h1]
  have hx : (x &&& 1#64).toNat = x.toNat % 2 := bv64_and1_toNat x
  have hy : (y &&& 1#64).toNat = y.toNat % 2 := bv64_and1_toNat y
  have hxe : x &&& 1#64 = BitVec.ofNat 64 (x.toNat % 2) :=
    BitVec.eq_of_toNat_eq (by rw [hx, bv64_ofNat_toNat_pbt (by omega)])
  have hye : y &&& 1#64 = BitVec.ofNat 64 (y.toNat % 2) :=
    BitVec.eq_of_toNat_eq (by rw [hy, bv64_ofNat_toNat_pbt (by omega)])
  rw [hxe, hye, bv64_xor01_toNat (by omega) (by omega)]
  rcases (by omega : x.toNat % 2 = 0 ∨ x.toNat % 2 = 1) with h0 | h0 <;>
  rcases (by omega : y.toNat % 2 = 0 ∨ y.toNat % 2 = 1) with h2 | h2 <;> simp [h0, h2]

/-! ## 2. `brep_pbt_validate_nesting_input_wp` (`17a`) -/

private theorem pbt_validate_pass2_step {n i j k : Nat} {contains : List Nat}
    (hBin : ∀ a b, a < n → b < n → contains.getD (a * n + b) 0 ≤ 1)
    (hi : i < n) (_hj : j < n) (hk : k < n)
    (hNotTr : ¬ (contains.getD (i * n + j) 0 = 1 ∧ contains.getD (j * n + k) 0 = 1 ∧
        contains.getD (i * n + k) 0 = 0)) :
    contains.getD (i * n + j) 0 = 1 → contains.getD (j * n + k) 0 = 1 →
    contains.getD (i * n + k) 0 = 1 := by
  intro h1 h2; have hle := hBin i k hi hk
  apply Classical.byContradiction; intro hne
  exact hNotTr ⟨h1, h2, by omega⟩

private theorem pbt_cont_ne1_absurd {v x : Nat} (hGet : v = x)
    (hne : BitVec.ofNat 64 x ≠ 1#64) (h1 : v = 1) : False :=
  hne (by rw [← hGet, h1])

private theorem pbt_val_tree_fail {n i j k v1 v2 v3 v4 : Nat}
    {volSign : List Int} {contains : List Nat}
    (hv : PbtNestingInputValid n volSign contains)
    (hi : i < n) (hj : j < n) (hk : k < n)
    (h1 : contains.getD (i * n + k) 0 = v1) (h1Lt : v1 < 2 ^ 64) (h1Eq : BitVec.ofNat 64 v1 = 1#64)
    (h2 : contains.getD (j * n + k) 0 = v2) (h2Lt : v2 < 2 ^ 64) (h2Eq : BitVec.ofNat 64 v2 = 1#64)
    (hne : i ≠ j)
    (h3 : contains.getD (i * n + j) 0 = v3) (h3Lt : v3 < 2 ^ 64) (h3Eq : BitVec.ofNat 64 v3 = 0#64)
    (h4 : contains.getD (j * n + i) 0 = v4) (h4Lt : v4 < 2 ^ 64)
    (h4Eq : BitVec.ofNat 64 v4 = 0#64) :
    False := by
  have hc1 : contains.getD (i * n + k) 0 = 1 := by rw [h1]; exact bv64_eq1_nat h1Lt h1Eq
  have hc2 : contains.getD (j * n + k) 0 = 1 := by rw [h2]; exact bv64_eq1_nat h2Lt h2Eq
  have htr := hv.2.2.2.2.2.2.2.2.1 i j k hi hj hk hc1 hc2 hne
  have h03 := bv64_eq0_nat h3Lt h3Eq; have h04 := bv64_eq0_nat h4Lt h4Eq
  rw [h3, h4] at htr; omega

private theorem pbt_val_trans_fail {n i j k v1 v2 v3 : Nat}
    {volSign : List Int} {contains : List Nat}
    (hv : PbtNestingInputValid n volSign contains)
    (hi : i < n) (hj : j < n) (hk : k < n)
    (h1 : contains.getD (i * n + j) 0 = v1) (h1Lt : v1 < 2 ^ 64) (h1Eq : BitVec.ofNat 64 v1 = 1#64)
    (h2 : contains.getD (j * n + k) 0 = v2) (h2Lt : v2 < 2 ^ 64) (h2Eq : BitVec.ofNat 64 v2 = 1#64)
    (h3 : contains.getD (i * n + k) 0 = v3) (h3Lt : v3 < 2 ^ 64)
    (h3Eq : BitVec.ofNat 64 v3 = 0#64) :
    False := by
  have hc1 : contains.getD (i * n + j) 0 = 1 := by rw [h1]; exact bv64_eq1_nat h1Lt h1Eq
  have hc2 : contains.getD (j * n + k) 0 = 1 := by rw [h2]; exact bv64_eq1_nat h2Lt h2Eq
  have htr := hv.2.2.2.2.2.2.2.1 i j k hi hj hk hc1 hc2
  have h03 := bv64_eq0_nat h3Lt h3Eq; rw [h3] at htr; omega

private theorem pbt_val_pass1_vs_fail {n i : Nat} {v : Int} {volSign : List Int}
    {contains : List Nat} (hv : PbtNestingInputValid n volSign contains) (hi : i < n)
    (hlo : -(2 ^ 63 : Int) ≤ v) (hhi : v < 2 ^ 63) (hGet : volSign.getD i 0 = v)
    (hne1 : BitVec.ofInt 64 v ≠ 1#64) (hnen1 : BitVec.ofInt 64 v ≠ 0#64 - 1#64) : False := by
  have h1 := hv.2.2.2.1 i hi; rw [hGet] at h1
  rcases h1 with rfl | rfl
  · exact hne1 ((bv64_ofInt_eq_one_iff hlo hhi).mpr rfl)
  · exact hnen1 ((bv64_ofInt_eq_neg1_iff hlo hhi).mpr rfl)

public theorem brep_pbt_validate_nesting_input_wp (Γ : Env) :
    ∀ xs m Q X, brepPbtValidateNestingInputSpec xs m Q X →
      Func.wp Γ brep_pbt_validate_nesting_input.body xs m Q X := by
  dsimp [brep_pbt_validate_nesting_input]
  rintro ⟨nBv, volPtr, contPtr, ⟨⟩⟩ m Q X ⟨volSign, contains, hnLt, hVLen, hCLen, hVRo, hCRo, hQ⟩
  let n := nBv.toNat
  have hMaxV : pbtNestMaxShells = 1024 := rfl
  have hFail : ¬ PbtNestingInputValid n volSign contains → Q (6#64, ()) m := fun hBad =>
    hQ 6#64 (Or.inr rfl) ⟨fun h => absurd h (by decide), fun hv => absurd hv hBad⟩
  unfold Func.wp brep_pbt_validate_nesting_input_body
  sym =>
    fsteps_nogrp
    · ftactic =>
      exact hFail fun hv => by
        have h1 : n ≤ 1024 := hv.1; have : (1024 : BitVec 64).toNat = 1024 := rfl; omega
    ftactic =>
    have hnLe : n ≤ pbtNestMaxShells := by have : (1024 : BitVec 64).toNat = 1024 := rfl; omega
    floop_inv
      (inv := fun (i, ()) ml => m = ml ∧ i.toNat ≤ n ∧
        (∀ a, a < i.toNat → volSign.getD a 0 = 1 ∨ volSign.getD a 0 = -1) ∧
        (∀ a b, a < i.toNat → b < n → contains.getD (a * n + b) 0 ≤ 1) ∧
        (∀ a, a < i.toNat → contains.getD (a * n + a) 0 = 0) ∧
        (∀ a b, a < i.toNat → b < n →
          contains.getD (a * n + b) 0 = 1 → contains.getD (b * n + a) 0 = 0))
      (μ := fun (i, ()) => n - i.toNat)
    · fjump; exact ⟨rfl, Nat.zero_le _, fun _ h => by simp at h, fun _ _ h => by simp at h,
        fun _ h => by simp at h, fun _ _ h => by simp at h⟩
    · rename_i ml1 ih1 hiLe hVs1 hBin1 hIrr1 hAsym1
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hiLt : i.toNat < n := by omega
          have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat_pbt (x := i) (by omega)
          obtain ⟨lVs, hloVs, hhiVs, hVsGet⟩ := pbt_ro_i64_load hVRo (by rw [hVLen]; exact hiLt)
          apply wp_load64_pbt lVs
          apply wp_join_group (ts := []) (P := fun () mlV => m = mlV ∧
            (volSign.getD i.toNat 0 = 1 ∨ volSign.getD i.toNat 0 = -1))
          · rintro _Jv ⟨⟩ _ ⟨rfl, hVsOk⟩
            sym => fsteps_nogrp; ftactic =>
            floop_inv
              (inv := fun (j, ()) mlJ => m = mlJ ∧ j.toNat ≤ n ∧
                (∀ b, b < j.toNat → contains.getD (i.toNat * n + b) 0 ≤ 1) ∧
                (i.toNat < j.toNat → contains.getD (i.toNat * n + i.toNat) 0 = 0) ∧
                (∀ b, b < j.toNat → contains.getD (i.toNat * n + b) 0 = 1 →
                  contains.getD (b * n + i.toNat) 0 = 0))
              (μ := fun (j, ()) => n - j.toNat)
            · fjump; exact ⟨rfl, Nat.zero_le _, fun _ h => by simp at h, fun h => by simp at h,
                fun _ h => by simp at h⟩
            · rename_i mlJ ihJ hjLe hBinJ hIrrJ hAsymJ
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have hjLt : j.toNat < n := by omega
                  have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat_pbt (x := j) (by omega)
                  obtain ⟨lCij, hCij64, hCijGet⟩ :=
                    pbt_ro_u64_mat_load hCRo hnLe hiLt hjLt hCLen
                  obtain ⟨lCji, hCji64, hCjiGet⟩ :=
                    pbt_ro_u64_mat_load hCRo hnLe hjLt hiLt hCLen
                  apply wp_load64_pbt lCij; sym =>
                    fsteps_nogrp
                    · ftactic =>
                      exact hFail fun hv => by
                        have h1 := hv.2.2.2.2.1 i.toNat j.toNat hiLt hjLt; rw [hCijGet] at h1
                        have h2 := bv64_ofNat_toNat_pbt hCij64
                        have : (1 : BitVec 64).toNat = 1 := rfl; omega
                    ftactic =>
                    have hCijLe1 : contains.getD (i.toNat * n + j.toNat) 0 ≤ 1 := by
                      rw [hCijGet]; have h2 := bv64_ofNat_toNat_pbt hCij64
                      have : (1 : BitVec 64).toNat = 1 := rfl; omega
                    apply wp_join_group (ts := []) (P := fun () mlR => m = mlR ∧
                      (i.toNat = j.toNat → contains.getD (i.toNat * n + j.toNat) 0 = 0))
                    · rintro _Jr ⟨⟩ _ ⟨rfl, hIrrStep⟩
                      apply wp_join_group (ts := []) (P := fun () mlA => m = mlA ∧
                        (contains.getD (i.toNat * n + j.toNat) 0 = 1 →
                          contains.getD (j.toNat * n + i.toNat) 0 = 0))
                      · rintro _Ja ⟨⟩ _ ⟨rfl, hAsymStep⟩
                        sym =>
                          fsteps_nogrp
                          · ftactic => rw [hj1]; omega
                          · ftactic =>
                            refine ⟨rfl, by rw [hj1]; omega, fun b hb => ?_, fun hgt => ?_,
                              fun b hb h1 => ?_⟩
                            · by_cases hbj : b = j.toNat
                              · subst hbj; exact hCijLe1
                              · exact hBinJ b (by rw [hj1] at hb; omega)
                            · by_cases hij : i.toNat = j.toNat
                              · have h := hIrrStep hij; rwa [← hij] at h
                              · exact hIrrJ (by rw [hj1] at hgt; omega)
                            · by_cases hbj : b = j.toNat
                              · subst hbj; exact hAsymStep h1
                              · exact hAsymJ b (by rw [hj1] at hb; omega) h1
                      · intro Ja hJa; sym =>
                          fsteps_nogrp
                          · ftactic =>
                            apply wp_load64_pbt lCji; sym =>
                              fsteps_nogrp
                              · ftactic =>
                                exact hFail fun hv => by
                                  have h1 : contains.getD (i.toNat * n + j.toNat) 0 = 1 := by
                                    rw [hCijGet]; exact bv64_eq1_nat hCij64 (by assumption)
                                  have h2 := hv.2.2.2.2.2.2.1 i.toNat j.toNat hiLt hjLt h1
                                  rw [hCjiGet] at h2
                                  exact (by assumption : BitVec.ofNat 64 _ ≠ 0#64) (by rw [h2])
                              · ftactic =>
                                refine ⟨rfl, fun _ => ?_⟩
                                rw [hCjiGet]; exact bv64_eq0_nat hCji64 (by assumption)
                          · ftactic =>
                            refine ⟨rfl, fun h1 => ?_⟩
                            exfalso; rw [hCijGet] at h1
                            exact (by assumption : BitVec.ofNat 64 _ ≠ 1#64) (by rw [h1])
                    · intro Jr hJr; sym =>
                        fsteps_nogrp
                        · ftactic =>
                          exact hFail fun hv => by
                            have hij : i.toNat = j.toNat := congrArg BitVec.toNat (by assumption)
                            have h1 : contains.getD (i.toNat * n + j.toNat) 0 = 0 := by
                              rw [← hij]; exact hv.2.2.2.2.2.1 i.toNat hiLt
                            rw [hCijGet] at h1
                            exact (by assumption : BitVec.ofNat 64 _ ≠ 0#64) (by rw [h1])
                        · ftactic =>
                          refine ⟨rfl, fun _ => ?_⟩
                          rw [hCijGet]; exact bv64_eq0_nat hCij64 (by assumption)
                        · ftactic =>
                          refine ⟨rfl, fun hij => ?_⟩
                          exact absurd (BitVec.eq_of_toNat_eq hij) (by assumption)
                · ftactic => rw [hi1]; omega
                · ftactic =>
                  have hjEq : j.toNat = n := by omega
                  refine ⟨rfl, by rw [hi1]; omega, fun a ha => ?_, fun a b ha hb => ?_,
                    fun a ha => ?_, fun a b ha hb h1 => ?_⟩
                  · by_cases hai : a = i.toNat
                    · subst hai; exact hVsOk
                    · exact hVs1 a (by rw [hi1] at ha; omega)
                  · by_cases hai : a = i.toNat
                    · subst hai; exact hBinJ b (by omega)
                    · exact hBin1 a b (by rw [hi1] at ha; omega) hb
                  · by_cases hai : a = i.toNat
                    · subst hai; exact hIrrJ (by omega)
                    · exact hIrr1 a (by rw [hi1] at ha; omega)
                  · by_cases hai : a = i.toNat
                    · subst hai; exact hAsymJ b (by omega) h1
                    · exact hAsym1 a b (by rw [hi1] at ha; omega) hb h1
          · intro Jv hJv; sym =>
              fsteps_nogrp
              · ftactic =>
                exact hFail fun hv => pbt_val_pass1_vs_fail hv hiLt hloVs hhiVs hVsGet
                  (by assumption) (by assumption)
              · ftactic =>
                refine ⟨rfl, Or.inr ?_⟩
                rw [hVsGet]; exact (bv64_ofInt_eq_neg1_iff hloVs hhiVs).mp (by assumption)
              · ftactic =>
                refine ⟨rfl, Or.inl ?_⟩
                rw [hVsGet]; exact (bv64_ofInt_eq_one_iff hloVs hhiVs).mp (by assumption)
        · ftactic =>
          have hiEq1 : i.toNat = n := by omega
          rw [hiEq1] at hVs1 hBin1 hIrr1 hAsym1
          clear ih1 hiLe hiEq1
          floop_inv
            (inv := fun (i2, ()) ml2 => m = ml2 ∧ i2.toNat ≤ n ∧
              (∀ a b c, a < i2.toNat → b < n → c < n →
                contains.getD (a * n + b) 0 = 1 → contains.getD (b * n + c) 0 = 1 →
                contains.getD (a * n + c) 0 = 1) ∧
              (∀ a b c, a < i2.toNat → b < n → c < n →
                contains.getD (a * n + c) 0 = 1 → contains.getD (b * n + c) 0 = 1 → a ≠ b →
                contains.getD (a * n + b) 0 = 1 ∨ contains.getD (b * n + a) 0 = 1))
            (μ := fun (i2, ()) => n - i2.toNat)
          · fjump; exact ⟨rfl, Nat.zero_le _, fun _ _ _ h => by simp at h,
              fun _ _ _ h => by simp at h⟩
          · rename_i ml2 ih2 hi2Le hTrans2 hTree2
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hi2Lt : i2.toNat < n := by omega
                have hi21 : (i2 + 1).toNat = i2.toNat + 1 :=
                  bv64_add1_toNat_pbt (x := i2) (by omega)
                floop_inv
                  (inv := fun (j2, ()) mlJ2 => m = mlJ2 ∧ j2.toNat ≤ n ∧
                    (∀ b c, b < j2.toNat → c < n →
                      contains.getD (i2.toNat * n + b) 0 = 1 →
                      contains.getD (b * n + c) 0 = 1 →
                      contains.getD (i2.toNat * n + c) 0 = 1) ∧
                    (∀ b c, b < j2.toNat → c < n →
                      contains.getD (i2.toNat * n + c) 0 = 1 →
                      contains.getD (b * n + c) 0 = 1 → i2.toNat ≠ b →
                      contains.getD (i2.toNat * n + b) 0 = 1 ∨
                      contains.getD (b * n + i2.toNat) 0 = 1))
                  (μ := fun (j2, ()) => n - j2.toNat)
                · fjump; exact ⟨rfl, Nat.zero_le _, fun _ _ h => by simp at h,
                    fun _ _ h => by simp at h⟩
                · rename_i mlJ2 ihJ2 hj2Le hTransJ2 hTreeJ2
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hj2Lt : j2.toNat < n := by omega
                      have hj21 : (j2 + 1).toNat = j2.toNat + 1 :=
                        bv64_add1_toNat_pbt (x := j2) (by omega)
                      floop_inv
                        (inv := fun (k2, ()) mlK2 => m = mlK2 ∧ k2.toNat ≤ n ∧
                          (∀ c, c < k2.toNat →
                            contains.getD (i2.toNat * n + j2.toNat) 0 = 1 →
                            contains.getD (j2.toNat * n + c) 0 = 1 →
                            contains.getD (i2.toNat * n + c) 0 = 1) ∧
                          (∀ c, c < k2.toNat →
                            contains.getD (i2.toNat * n + c) 0 = 1 →
                            contains.getD (j2.toNat * n + c) 0 = 1 → i2.toNat ≠ j2.toNat →
                            contains.getD (i2.toNat * n + j2.toNat) 0 = 1 ∨
                            contains.getD (j2.toNat * n + i2.toNat) 0 = 1))
                        (μ := fun (k2, ()) => n - k2.toNat)
                      · fjump; exact ⟨rfl, Nat.zero_le _, fun _ h => by simp at h,
                          fun _ h => by simp at h⟩
                      · rename_i mlK2 ihK2 hk2Le hTransK2 hTreeK2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            have hk2Lt : k2.toNat < n := by omega
                            have hk21 : (k2 + 1).toNat = k2.toNat + 1 :=
                              bv64_add1_toNat_pbt (x := k2) (by omega)
                            obtain ⟨lCij, hCij64, hCijGet⟩ :=
                              pbt_ro_u64_mat_load hCRo hnLe hi2Lt hj2Lt hCLen
                            obtain ⟨lCjk, hCjk64, hCjkGet⟩ :=
                              pbt_ro_u64_mat_load hCRo hnLe hj2Lt hk2Lt hCLen
                            obtain ⟨lCik, hCik64, hCikGet⟩ :=
                              pbt_ro_u64_mat_load hCRo hnLe hi2Lt hk2Lt hCLen
                            obtain ⟨lCji, hCji64, hCjiGet⟩ :=
                              pbt_ro_u64_mat_load hCRo hnLe hj2Lt hi2Lt hCLen
                            apply wp_load64_pbt lCij; sym => fsteps_nogrp; ftactic =>
                            apply wp_load64_pbt lCjk; sym => fsteps_nogrp; ftactic =>
                            apply wp_load64_pbt lCik
                            apply wp_join_group (ts := []) (P := fun () mlT => m = mlT ∧
                              (contains.getD (i2.toNat * n + j2.toNat) 0 = 1 →
                               contains.getD (j2.toNat * n + k2.toNat) 0 = 1 →
                               contains.getD (i2.toNat * n + k2.toNat) 0 = 1))
                            · rintro _Jt ⟨⟩ _ ⟨rfl, hTrOk⟩
                              apply wp_join_group (ts := []) (P := fun () mlN => m = mlN ∧
                                (contains.getD (i2.toNat * n + k2.toNat) 0 = 1 →
                                 contains.getD (j2.toNat * n + k2.toNat) 0 = 1 →
                                 i2.toNat ≠ j2.toNat →
                                 contains.getD (i2.toNat * n + j2.toNat) 0 = 1 ∨
                                 contains.getD (j2.toNat * n + i2.toNat) 0 = 1))
                              · rintro _Jk ⟨⟩ _ ⟨rfl, hTreeOk⟩
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hk21]; omega
                                  · ftactic =>
                                    refine ⟨rfl, by rw [hk21]; omega, fun c hc h1 h2 => ?_,
                                      fun c hc h1 h2 hne => ?_⟩
                                    · by_cases hck : c = k2.toNat
                                      · subst hck; exact hTrOk h1 h2
                                      · exact hTransK2 c (by rw [hk21] at hc; omega) h1 h2
                                    · by_cases hck : c = k2.toNat
                                      · subst hck; exact hTreeOk h1 h2 hne
                                      · exact hTreeK2 c (by rw [hk21] at hc; omega) h1 h2 hne
                              · intro Jk hJk; sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                    apply wp_load64_pbt lCji; sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                        exact hFail fun hv => pbt_val_tree_fail hv hi2Lt hj2Lt
                                          hk2Lt hCikGet hCik64 (by assumption) hCjkGet hCjk64
                                          (by assumption) (fun heq => (by assumption : i2 ≠ j2)
                                            (BitVec.eq_of_toNat_eq heq))
                                          hCijGet hCij64 (by assumption) hCjiGet hCji64
                                          (by assumption)
                                      · ftactic =>
                                        refine ⟨rfl, fun _ _ _ => ?_⟩
                                        have hleji := hBin1 j2.toNat i2.toNat hj2Lt hi2Lt
                                        have hne0 : contains.getD (j2.toNat * n + i2.toNat) 0 ≠ 0 :=
                                          fun h0 => (by assumption : BitVec.ofNat 64 _ ≠ 0#64)
                                            (by rw [← hCjiGet, h0])
                                        exact Or.inr (by omega)
                                  · ftactic =>
                                    refine ⟨rfl, fun _ _ _ => ?_⟩
                                    have hleij := hBin1 i2.toNat j2.toNat hi2Lt hj2Lt
                                    have hne0 : contains.getD (i2.toNat * n + j2.toNat) 0 ≠ 0 :=
                                      fun h0 => (by assumption : BitVec.ofNat 64 _ ≠ 0#64)
                                        (by rw [← hCijGet, h0])
                                    exact Or.inl (by omega)
                                  · ftactic =>
                                    refine ⟨rfl, fun _ _ hne =>
                                      absurd (congrArg BitVec.toNat (by assumption)) hne⟩
                                  · ftactic =>
                                    refine ⟨rfl, fun _ h2 _ =>
                                      (pbt_cont_ne1_absurd hCjkGet (by assumption) h2).elim⟩
                                  · ftactic =>
                                    refine ⟨rfl, fun h1 _ _ =>
                                      (pbt_cont_ne1_absurd hCikGet (by assumption) h1).elim⟩
                            · intro Jt hJt; sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  exact hFail fun hv => pbt_val_trans_fail hv hi2Lt hj2Lt hk2Lt
                                    hCijGet hCij64 (by assumption) hCjkGet hCjk64 (by assumption)
                                    hCikGet hCik64 (by assumption)
                                · ftactic =>
                                  refine ⟨rfl, fun _ _ => ?_⟩
                                  have hle := hBin1 i2.toNat k2.toNat hi2Lt hk2Lt
                                  have hne0 : contains.getD (i2.toNat * n + k2.toNat) 0 ≠ 0 :=
                                    fun h0 => (by assumption : BitVec.ofNat 64 _ ≠ 0#64)
                                      (by rw [← hCikGet, h0])
                                  omega
                                · ftactic =>
                                  refine ⟨rfl, fun _ h2 =>
                                    (pbt_cont_ne1_absurd hCjkGet (by assumption) h2).elim⟩
                                · ftactic =>
                                  refine ⟨rfl, fun h1 _ =>
                                    (pbt_cont_ne1_absurd hCijGet (by assumption) h1).elim⟩
                          · ftactic => rw [hj21]; omega
                          · ftactic =>
                            have hk2Eq : k2.toNat = n := by omega
                            refine ⟨rfl, by rw [hj21]; omega, fun b c hb hc h1 h2 => ?_,
                              fun b c hb hc h1 h2 hne => ?_⟩
                            · by_cases hbj : b = j2.toNat
                              · subst hbj; exact hTransK2 c (by omega) h1 h2
                              · exact hTransJ2 b c (by rw [hj21] at hb; omega) hc h1 h2
                            · by_cases hbj : b = j2.toNat
                              · subst hbj; exact hTreeK2 c (by omega) h1 h2 hne
                              · exact hTreeJ2 b c (by rw [hj21] at hb; omega) hc h1 h2 hne
                    · ftactic => rw [hi21]; omega
                    · ftactic =>
                      have hj2Eq : j2.toNat = n := by omega
                      refine ⟨rfl, by rw [hi21]; omega, fun a b c ha hb hc h1 h2 => ?_,
                        fun a b c ha hb hc h1 h2 hne => ?_⟩
                      · by_cases hai : a = i2.toNat
                        · subst hai; exact hTransJ2 b c (by omega) hc h1 h2
                        · exact hTrans2 a b c (by rw [hi21] at ha; omega) hb hc h1 h2
                      · by_cases hai : a = i2.toNat
                        · subst hai; exact hTreeJ2 b c (by omega) hc h1 h2 hne
                        · exact hTree2 a b c (by rw [hi21] at ha; omega) hb hc h1 h2 hne
              · ftactic =>
                have hi2Eq : i2.toNat = n := by omega
                rw [hi2Eq] at hTrans2 hTree2
                clear ih2 hi2Le hi2Eq
                floop_inv
                  (inv := fun (k3, ()) ml3 => m = ml3 ∧ k3.toNat ≤ n ∧
                    ∀ c, c < k3.toNat → volSign.getD c 0 =
                      if pbtNestingAncestorCount n contains c % 2 = 0 then 1 else -1)
                  (μ := fun (k3, ()) => n - k3.toNat)
                · fjump; exact ⟨rfl, Nat.zero_le _, fun _ h => by simp at h⟩
                · rename_i ml3 ih3 hk3Le hPar3
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hk3Lt : k3.toNat < n := by omega
                      have hk31 : (k3 + 1).toNat = k3.toNat + 1 :=
                        bv64_add1_toNat_pbt (x := k3) (by omega)
                      floop_inv
                        (inv := fun (d, a, ()) mlA => m = mlA ∧ a.toNat ≤ n ∧
                          d.toNat = (List.range a.toNat).foldl (fun acc t =>
                            if contains.getD (t * n + k3.toNat) 0 == 1 then acc + 1 else acc) 0)
                        (μ := fun (_, a, ()) => n - a.toNat)
                      · fjump; exact ⟨rfl, Nat.zero_le _, rfl⟩
                      · rename_i mlA ihA haLe hdEq
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            have haLt : a.toNat < n := by omega
                            have ha1 : (a + 1).toNat = a.toNat + 1 :=
                              bv64_add1_toNat_pbt (x := a) (by omega)
                            have hdLe : d.toNat ≤ a.toNat := by
                              rw [hdEq]; exact foldl_anc_le n k3.toNat a.toNat contains
                            have hd1 : (d + 1).toNat = d.toNat + 1 :=
                              bv64_add1_toNat_pbt (x := d) (by omega)
                            obtain ⟨lCak, hCak64, hCakGet⟩ :=
                              pbt_ro_u64_mat_load hCRo hnLe haLt hk3Lt hCLen
                            apply wp_join_group (ts := [i64]) (P := fun (d', ()) mlD => m = mlD ∧
                              d'.toNat = (List.range (a.toNat + 1)).foldl (fun acc t =>
                                if contains.getD (t * n + k3.toNat) 0 == 1 then acc + 1 else acc) 0)
                            · rintro _Jd ⟨d', ⟨⟩⟩ _ ⟨rfl, hd'Eq⟩
                              sym =>
                                fsteps_nogrp
                                · ftactic => rw [ha1]; omega
                                · ftactic =>
                                  refine ⟨rfl, by rw [ha1]; omega, by rw [ha1]; exact hd'Eq⟩
                            · intro Jd hJd; sym => fsteps_nogrp; ftactic =>
                                apply wp_load64_pbt lCak; sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                    have h1 : contains.getD (a.toNat * n + k3.toNat) 0 = 1 := by
                                      rw [hCakGet]; exact bv64_eq1_nat hCak64 (by assumption)
                                    refine ⟨rfl, ?_⟩
                                    rw [foldl_anc_step, hd1, hdEq]; simp only [h1, ↓reduceIte]
                                  · ftactic =>
                                    have hne1 : contains.getD (a.toNat * n + k3.toNat) 0 ≠ 1 :=
                                      fun h1 => (by assumption : BitVec.ofNat 64 _ ≠ 1#64)
                                        (by rw [← hCakGet, h1])
                                    refine ⟨rfl, ?_⟩; rw [foldl_anc_step, hdEq]
                                    simp only [hne1, ↓reduceIte, Nat.add_zero]
                          · ftactic =>
                            have haEq : a.toNat = n := by omega
                            let anc := pbtNestingAncestorCount n contains k3.toNat
                            have hdAnc : d.toNat = anc := by rw [hdEq, haEq]; rfl
                            have hDand1 : (d &&& 1#64).toNat = d.toNat % 2 := bv64_and1_toNat d
                            obtain ⟨lVs, hloVs, hhiVs, hVsGet⟩ :=
                              pbt_ro_i64_load hVRo (by rw [hVLen]; exact hk3Lt)
                            apply wp_join_group (ts := [i64]) (P := fun (expBv, ()) mlE =>
                              m = mlE ∧ expBv = BitVec.ofInt 64 (if anc % 2 = 0 then 1 else -1))
                            · rintro _Je ⟨expBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                              sym => fsteps_nogrp; ftactic =>
                              apply wp_load64_pbt lVs; sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  exact hFail fun hv => by
                                    have h1 := hv.2.2.2.2.2.2.2.2.2 k3.toNat hk3Lt
                                    rw [hVsGet] at h1
                                    exact (by assumption : BitVec.ofInt 64 _ ≠ BitVec.ofInt 64 _)
                                      (by rw [h1])
                                · ftactic => rw [hk31]; omega
                                · ftactic =>
                                  have hEqI : volSign.getD k3.toNat 0 =
                                      if anc % 2 = 0 then 1 else -1 := by
                                    rw [hVsGet]
                                    have hEqBv : BitVec.ofInt 64
                                        (volSign[k3.toNat]'(by rw [hVLen]; exact hk3Lt)) =
                                        BitVec.ofInt 64 (if anc % 2 = 0 then 1 else -1) :=
                                      by assumption
                                    by_cases hp : anc % 2 = 0
                                    · simp only [hp, ↓reduceIte] at hEqBv ⊢
                                      exact (bv64_ofInt_eq_one_iff hloVs hhiVs).mp hEqBv
                                    · simp only [hp, ↓reduceIte] at hEqBv ⊢
                                      exact (bv64_ofInt_eq_neg1_iff hloVs hhiVs).mp hEqBv
                                  refine ⟨rfl, by rw [hk31]; omega, fun c hc => ?_⟩
                                  by_cases hck : c = k3.toNat
                                  · subst hck; exact hEqI
                                  · exact hPar3 c (by rw [hk31] at hc; omega)
                            · intro Je hJe; sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  have hEv : anc % 2 = 0 := by
                                    have h0 : (d &&& 1#64).toNat = 0 :=
                                      congrArg BitVec.toNat (by assumption : d &&& 1#64 = 0#64)
                                    omega
                                  simp [hEv]
                                · ftactic =>
                                  have hOd : anc % 2 ≠ 0 := fun h0 =>
                                    (by assumption : d &&& 1#64 ≠ 0#64)
                                      (BitVec.eq_of_toNat_eq (by rw [hDand1, hdAnc, h0]; rfl))
                                  simp only [hOd, ↓reduceIte]; exact ⟨trivial, by decide⟩
                    · ftactic =>
                      have hk3Eq : k3.toNat = n := by omega
                      rw [hk3Eq] at hPar3
                      have hValid : PbtNestingInputValid n volSign contains :=
                        ⟨hnLe, hVLen, hCLen, hVs1, hBin1, hIrr1, hAsym1, hTrans2, hTree2, hPar3⟩
                      exact hQ 1#64 (Or.inl rfl) ⟨fun _ => hValid, fun _ => rfl⟩

/-! ## 3. `brep_pbt_build_nesting_tree_wp` (`17`) -/

public theorem brep_pbt_build_nesting_tree_wp (Γ : Env)
    (hVal : Γ.Has "brep_pbt_validate_nesting_input" brepPbtValidateNestingInputSpec) :
    ∀ xs m Q X, brepPbtBuildNestingTreeSpec xs m Q X →
      Func.wp Γ brep_pbt_build_nesting_tree.body xs m Q X := by
  dsimp [brep_pbt_build_nesting_tree]
  rintro ⟨nBv, volPtr, contPtr, parPtr, depPtr, ⟨⟩⟩ m Q X
    ⟨volSign, contains, R, hnLt, hVLen, hCLen, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((PbtU64Slots parPtr nBv.toNat ⋆ PbtU64Slots depPtr nBv.toNat) ⋆ R) m)
  have hmEq0 : (PbtU64Slots parPtr nBv.toNat ⋆ PbtU64Slots depPtr nBv.toNat ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hVRoR, hCRoR⟩ := hRoR mR hRm
  let n := nBv.toNat
  have hMaxV : pbtNestMaxShells = 1024 := rfl
  have hQ' : _ ∧ True := ⟨hQ, trivial⟩
  clear hQ
  unfold Func.wp brep_pbt_build_nesting_tree_body
  apply wp_call_of_spec; apply hVal
  dsimp only [vals, Arg.val, brepPbtValidateNestingInputSpec]
  refine ⟨volSign, contains, hnLt, hVLen, hCLen,
    pbtI64RoArrayAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hVRoR,
    pbtU64RoArrayAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hCRoR, ?_⟩
  intro rc hRc hRcIff
  by_cases hOk : rc = 1#64
  · rw [hOk] at hRcIff ⊢
    sym => fsteps_nogrp; ftactic =>
    have hValid : PbtNestingInputValid n volSign contains := hRcIff.mp rfl
    have hnLe : n ≤ pbtNestMaxShells := hValid.1
    obtain ⟨par0, hPar0Len, hm1⟩ := pbtU64Slots_to_array
      (fperm% hmEq0 : (PbtU64Slots parPtr n ⋆ _) m)
    obtain ⟨dep0, hDep0Len, hm2⟩ := pbtU64Slots_to_array
      (fperm% hm1 : (PbtU64Slots depPtr n ⋆ _) m)
    clear hm1 hmEq0 hm0
    floop_inv
      (inv := fun (k, ()) mlK => k.toNat ≤ n ∧
        ∃ depK : List Nat, depK.length = n ∧
          (∀ c, c < k.toNat → depK.getD c 0 = pbtNestingAncestorCount n contains c) ∧
          (PbtU64ArrayAt parPtr par0 ⋆ PbtU64ArrayAt depPtr depK ⋆ Eq mR) mlK)
      (μ := fun (k, ()) => n - k.toNat)
    · fjump; exact ⟨Nat.zero_le _, dep0, hDep0Len, fun _ h => by simp at h, fperm% hm2⟩
    · rename_i mlK ihK hkLe depK hDepKLen hDepPref hmK
      have hCRoK := pbtU64RoArrayAt_lift (fperm% hmK : (_ ⋆ Eq mR) mlK) hCRoR
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hkLt : k.toNat < n := by omega
          have hk1 : (k + 1).toNat = k.toNat + 1 := bv64_add1_toNat_pbt (x := k) (by omega)
          floop_inv
            (inv := fun (d, a, ()) mlA => mlK = mlA ∧ a.toNat ≤ n ∧
              d.toNat = (List.range a.toNat).foldl (fun acc t =>
                if contains.getD (t * n + k.toNat) 0 == 1 then acc + 1 else acc) 0)
            (μ := fun (_, a, ()) => n - a.toNat)
          · fjump; exact ⟨rfl, Nat.zero_le _, rfl⟩
          · rename_i mlA ihA haLe hdEq
            sym =>
              fsteps_nogrp
              · ftactic =>
                have haLt : a.toNat < n := by omega
                have ha1 : (a + 1).toNat = a.toNat + 1 := bv64_add1_toNat_pbt (x := a) (by omega)
                have hdLe : d.toNat ≤ a.toNat := by
                  rw [hdEq]; exact foldl_anc_le n k.toNat a.toNat contains
                have hd1 : (d + 1).toNat = d.toNat + 1 := bv64_add1_toNat_pbt (x := d) (by omega)
                obtain ⟨lCak, hCak64, hCakGet⟩ := pbt_ro_u64_mat_load hCRoK hnLe haLt hkLt hCLen
                apply wp_join_group (ts := [i64]) (P := fun (d', ()) mlD => mlK = mlD ∧
                  d'.toNat = (List.range (a.toNat + 1)).foldl (fun acc t =>
                    if contains.getD (t * n + k.toNat) 0 == 1 then acc + 1 else acc) 0)
                · rintro _Jd ⟨d', ⟨⟩⟩ _ ⟨rfl, hd'Eq⟩
                  sym =>
                    fsteps_nogrp
                    · ftactic => rw [ha1]; omega
                    · ftactic => refine ⟨rfl, by rw [ha1]; omega, by rw [ha1]; exact hd'Eq⟩
                · intro Jd hJd; sym => fsteps_nogrp; ftactic =>
                    apply wp_load64_pbt lCak; sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have h1 : contains.getD (a.toNat * n + k.toNat) 0 = 1 := by
                          rw [hCakGet]; exact bv64_eq1_nat hCak64 (by assumption)
                        refine ⟨rfl, ?_⟩; rw [foldl_anc_step, hd1, hdEq]; simp only [h1, ↓reduceIte]
                      · ftactic =>
                        have hne1 : contains.getD (a.toNat * n + k.toNat) 0 ≠ 1 := fun h1 =>
                          (by assumption : BitVec.ofNat 64 _ ≠ 1#64) (by rw [← hCakGet, h1])
                        refine ⟨rfl, ?_⟩
                        rw [foldl_anc_step, hdEq]; simp only [hne1, ↓reduceIte, Nat.add_zero]
              · ftactic =>
                have haEq : a.toNat = n := by omega
                have hdAnc : d.toNat = pbtNestingAncestorCount n contains k.toNat := by
                  rw [hdEq, haEq]; rfl
                have hdBv : d = BitVec.ofNat 64 (pbtNestingAncestorCount n contains k.toNat) :=
                  BitVec.eq_of_toNat_eq (by
                    rw [hdAnc, bv64_ofNat_toNat_pbt (by
                      have := pbtNestingAncestorCount_lt_n hValid hkLt; omega)])
                obtain ⟨okD, hmD⟩ := pbtU64ArrayAt_store
                  (pbtNestingAncestorCount n contains k.toNat)
                  (by have := pbtNestingAncestorCount_lt_n hValid hkLt; omega)
                  (i := k.toNat) (by omega) (fperm% hmK : (PbtU64ArrayAt depPtr depK ⋆ _) mlK)
                rw [← bv64_mul8_pbt] at okD hmD
                rw [hdBv]; apply wp_store64_pbt okD
                sym =>
                  fsteps_nogrp
                  · ftactic => rw [hk1]; omega
                  · ftactic =>
                    refine ⟨by rw [hk1]; omega, depK.set k.toNat
                      (pbtNestingAncestorCount n contains k.toNat), by simp [hDepKLen],
                      fun c hc => ?_, fperm% hmD⟩
                    rw [List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem (by simp [hDepKLen]; rw [hk1] at hc; omega),
                      Option.getD_some]
                    by_cases hck : c = k.toNat
                    · subst hck; rw [List.getElem_set_self]
                    · rw [List.getElem_set_ne (Ne.symm hck)]
                      have := hDepPref c (by rw [hk1] at hc; omega)
                      rwa [List.getD_eq_getElem?_getD,
                        List.getElem?_eq_getElem (by omega), Option.getD_some] at this
        · ftactic =>
          have hkEq : k.toNat = n := by omega
          have hDepExact : depK = pbtBuildNestingDepth n contains := by
            apply List.ext_getElem (by simp [pbtBuildNestingDepth, hDepKLen])
            intro c hc1 _
            have hcn : c < n := by omega
            have h1 := hDepPref c (by omega)
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc1, Option.getD_some] at h1
            simpa [pbtBuildNestingDepth] using h1
          rw [hDepExact] at hmK
          clear ihK hkLe hkEq depK hDepKLen hDepPref hDepExact hm2
          let depL := pbtBuildNestingDepth n contains
          have hDepLLen : depL.length = n := by simp [depL, pbtBuildNestingDepth]
          have hDepLGet : ∀ c (hc : c < n),
              depL[c]'(by rw [hDepLLen]; exact hc) = pbtNestingAncestorCount n contains c := by
            intro c hc; simp [depL, pbtBuildNestingDepth]
          floop_inv
            (inv := fun (k2, ()) mlP => k2.toNat ≤ n ∧
              ∃ parK : List Nat, parK.length = n ∧
                (∀ c, c < k2.toNat → parK.getD c 0 = pbtBuildNestingParentAt n contains c) ∧
                (PbtU64ArrayAt parPtr parK ⋆ PbtU64ArrayAt depPtr depL ⋆ Eq mR) mlP)
            (μ := fun (k2, ()) => n - k2.toNat)
          · fjump; exact ⟨Nat.zero_le _, par0, hPar0Len, fun _ h => by simp at h, hmK⟩
          · rename_i mlP ihP hk2Le parK hParKLen hParPref hmP
            have hCRoP := pbtU64RoArrayAt_lift (fperm% hmP : (_ ⋆ Eq mR) mlP) hCRoR
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hk2Lt : k2.toNat < n := by omega
                have hk21 : (k2 + 1).toNat = k2.toNat + 1 :=
                  bv64_add1_toNat_pbt (x := k2) (by omega)
                have hLdDk := pbtU64ArrayAt_load (i := k2.toNat) (by omega)
                  (fperm% hmP : (PbtU64ArrayAt depPtr depL ⋆ _) mlP)
                rw [← bv64_mul8_pbt, hDepLGet k2.toNat hk2Lt] at hLdDk
                have hDkLt : pbtNestingAncestorCount n contains k2.toNat < n :=
                  pbtNestingAncestorCount_lt_n hValid hk2Lt
                have hDk64 := bv64_ofNat_toNat_pbt
                  (n := pbtNestingAncestorCount n contains k2.toNat) (by omega)
                apply wp_load64_pbt hLdDk; sym => fsteps_nogrp; ftactic =>
                apply wp_join_group (ts := [i64]) (P := fun (parBv, ()) mlJ => mlP = mlJ ∧
                  parBv = BitVec.ofNat 64 (pbtBuildNestingParentAt n contains k2.toNat))
                · rintro _Jp ⟨parBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                  sym => fsteps_nogrp; ftactic =>
                  have hParBound : pbtBuildNestingParentAt n contains k2.toNat < 2 ^ 64 := by
                    have hWf := (pbt_nesting_tree_wf_acyclic_and_parity n volSign contains hValid).1
                    have h1 := (hWf.2.2.2 k2.toNat hk2Lt).2
                    have hget : (pbtBuildNestingParent n contains).getD k2.toNat 0 =
                        pbtBuildNestingParentAt n contains k2.toNat := by
                      rw [List.getD_eq_getElem?_getD,
                        List.getElem?_eq_getElem (by simp [pbtBuildNestingParent]; exact hk2Lt)]
                      simp [pbtBuildNestingParent]
                    rw [hget] at h1
                    rcases h1 with ⟨hno, _⟩ | ⟨hlt, _⟩
                    · rw [hno]; unfold pbtNoParent; omega
                    · omega
                  obtain ⟨okP, hmP'⟩ := pbtU64ArrayAt_store
                    (pbtBuildNestingParentAt n contains k2.toNat) hParBound
                    (i := k2.toNat) (by omega) (fperm% hmP : (PbtU64ArrayAt parPtr parK ⋆ _) mlP)
                  rw [← bv64_mul8_pbt] at okP hmP'
                  apply wp_store64_pbt okP
                  sym =>
                    fsteps_nogrp
                    · ftactic => rw [hk21]; omega
                    · ftactic =>
                      refine ⟨by rw [hk21]; omega, parK.set k2.toNat
                        (pbtBuildNestingParentAt n contains k2.toNat), by simp [hParKLen],
                        fun c hc => ?_, fperm% hmP'⟩
                      rw [List.getD_eq_getElem?_getD,
                        List.getElem?_eq_getElem (by simp [hParKLen]; rw [hk21] at hc; omega),
                        Option.getD_some]
                      by_cases hck : c = k2.toNat
                      · subst hck; rw [List.getElem_set_self]
                      · rw [List.getElem_set_ne (Ne.symm hck)]
                        have := hParPref c (by rw [hk21] at hc; omega)
                        rwa [List.getD_eq_getElem?_getD,
                          List.getElem?_eq_getElem (by omega), Option.getD_some] at this
                · intro Jp hJp; sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hDkPos : 0 < pbtNestingAncestorCount n contains k2.toNat := by
                        have : (0 : BitVec 64).toNat = 0 := rfl; omega
                      floop_inv
                        (inv := fun (par, a, ()) mlA => mlP = mlA ∧ a.toNat ≤ n ∧
                          par = BitVec.ofNat 64 ((List.range a.toNat).foldl (fun acc t =>
                            if contains.getD (t * n + k2.toNat) 0 == 1 &&
                               pbtNestingAncestorCount n contains t + 1 ==
                               pbtNestingAncestorCount n contains k2.toNat
                            then t else acc) pbtNoParent))
                        (μ := fun (_, a, ()) => n - a.toNat)
                      · fjump; exact ⟨rfl, Nat.zero_le _, rfl⟩
                      · rename_i mlA ihA haLe hParEq
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            have haLt : a.toNat < n := by omega
                            have ha1 : (a + 1).toNat = a.toNat + 1 :=
                              bv64_add1_toNat_pbt (x := a) (by omega)
                            obtain ⟨lCak, hCak64, hCakGet⟩ :=
                              pbt_ro_u64_mat_load hCRoP hnLe haLt hk2Lt hCLen
                            have hLdDa := pbtU64ArrayAt_load (i := a.toNat) (by omega)
                              (fperm% hmP : (PbtU64ArrayAt depPtr depL ⋆ _) mlP)
                            rw [← bv64_mul8_pbt, hDepLGet a.toNat haLt] at hLdDa
                            have hDaLt := pbtNestingAncestorCount_lt_n hValid haLt
                            have hDa1Bv :
                                BitVec.ofNat 64 (pbtNestingAncestorCount n contains a.toNat) + 1#64
                                = BitVec.ofNat 64
                                  (pbtNestingAncestorCount n contains a.toNat + 1) :=
                              BitVec.eq_of_toNat_eq (by
                                rw [bv64_add1_toNat_pbt (by
                                  rw [bv64_ofNat_toNat_pbt (by omega)]; omega),
                                  bv64_ofNat_toNat_pbt (by omega), bv64_ofNat_toNat_pbt (by omega)])
                            apply wp_join_group (ts := [i64]) (P := fun (par', ()) mlPa =>
                              mlP = mlPa ∧ par' = BitVec.ofNat 64 ((List.range (a.toNat + 1)).foldl
                                (fun acc t => if contains.getD (t * n + k2.toNat) 0 == 1 &&
                                   pbtNestingAncestorCount n contains t + 1 ==
                                   pbtNestingAncestorCount n contains k2.toNat
                                then t else acc) pbtNoParent))
                            · rintro _Jpa ⟨par', ⟨⟩⟩ _ ⟨rfl, hPar'Eq⟩
                              sym =>
                                fsteps_nogrp
                                · ftactic => rw [ha1]; omega
                                · ftactic =>
                                  refine ⟨rfl, by rw [ha1]; omega, by rw [ha1]; exact hPar'Eq⟩
                            · intro Jpa hJpa; sym => fsteps_nogrp; ftactic =>
                                apply wp_load64_pbt lCak; sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                    have h1 : contains.getD (a.toNat * n + k2.toNat) 0 = 1 := by
                                      rw [hCakGet]; exact bv64_eq1_nat hCak64 (by assumption)
                                    apply wp_load64_pbt hLdDa; sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                        have hD1 : pbtNestingAncestorCount n contains a.toNat + 1 =
                                            pbtNestingAncestorCount n contains k2.toNat := by
                                          have heq : BitVec.ofNat 64
                                              (pbtNestingAncestorCount n contains a.toNat) + 1#64 =
                                              BitVec.ofNat 64
                                                (pbtNestingAncestorCount n contains k2.toNat) :=
                                            by assumption
                                          rw [hDa1Bv] at heq
                                          have := congrArg BitVec.toNat heq
                                          rwa [bv64_ofNat_toNat_pbt (by omega), hDk64] at this
                                        refine ⟨rfl, ?_⟩
                                        rw [foldl_par_step]
                                        simp only [h1, hD1, and_self, ↓reduceIte]
                                        exact BitVec.eq_of_toNat_eq
                                          (bv64_ofNat_toNat_pbt (by omega)).symm
                                      · ftactic =>
                                        have hDne : pbtNestingAncestorCount n contains a.toNat + 1 ≠
                                            pbtNestingAncestorCount n contains k2.toNat := by
                                          intro heq
                                          exact (by assumption :
                                            BitVec.ofNat 64 _ + 1#64 ≠ BitVec.ofNat 64 _)
                                            (by rw [hDa1Bv, heq])
                                        refine ⟨rfl, ?_⟩
                                        rw [foldl_par_step]
                                        simp only [hDne, and_false, ↓reduceIte, hParEq]
                                  · ftactic =>
                                    have hne1 : contains.getD (a.toNat * n + k2.toNat) 0 ≠ 1 :=
                                      fun h1 => (by assumption : BitVec.ofNat 64 _ ≠ 1#64)
                                        (by rw [← hCakGet, h1])
                                    refine ⟨rfl, ?_⟩
                                    rw [foldl_par_step]
                                    simp only [hne1, false_and, ↓reduceIte, hParEq]
                          · ftactic =>
                            have haEq : a.toNat = n := by omega
                            refine ⟨rfl, ?_⟩
                            rw [hParEq, haEq]; congr 1
                            unfold pbtBuildNestingParentAt
                            simp only [Nat.ne_of_gt hDkPos, ↓reduceIte]
                    · ftactic =>
                      have hDk0 : pbtNestingAncestorCount n contains k2.toNat = 0 := by
                        have : (0 : BitVec 64).toNat = 0 := rfl; omega
                      refine ⟨rfl, ?_⟩
                      unfold pbtBuildNestingParentAt; simp only [hDk0, ↓reduceIte]; rfl
              · ftactic =>
                have hk2Eq : k2.toNat = n := by omega
                have hParExact : parK = pbtBuildNestingParent n contains := by
                  apply List.ext_getElem (by simp [pbtBuildNestingParent, hParKLen])
                  intro c hc1 _
                  have hcn : c < n := by omega
                  have h1 := hParPref c (by omega)
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc1,
                    Option.getD_some] at h1
                  simpa [pbtBuildNestingParent] using h1
                rw [hParExact] at hmP
                dsimp only [depL] at hmP
                exact hQ'.1 1#64 mlP (Or.inl rfl) ⟨fun _ => hValid, fun _ => rfl⟩
                  (fun _ => fperm% (sep_eq_to_pred_pbt hRm (fperm% hmP : (_ ⋆ Eq mR) mlP)))
                  (fun h => absurd h (by decide))
  · sym => fsteps_nogrp; ftactic =>
      have hBad : ¬ PbtNestingInputValid n volSign contains := fun hv =>
        hOk (hRcIff.mpr hv)
      exact hQ'.1 6#64 m (Or.inr rfl) ⟨fun h => absurd h (by decide), fun hv => absurd hv hBad⟩
        (fun h => absurd h (by decide)) (fun _ => rfl)

/-! ## 4. `brep_pbt_eval_forest_parity_wp` (`18a`) & `brep_pbt_eval_nested_bool_mask_wp` (`18`) -/

private theorem foldl_even_step {i : Nat} {dep inSh : List Nat} :
    (List.range (i + 1)).foldl (fun acc t =>
      if inSh.getD t 0 == 1 && dep.getD t 0 % 2 == 0 then acc + 1 else acc) 0 =
    (List.range i).foldl (fun acc t =>
      if inSh.getD t 0 == 1 && dep.getD t 0 % 2 == 0 then acc + 1 else acc) 0 +
      (if inSh.getD i 0 = 1 ∧ dep.getD i 0 % 2 = 0 then 1 else 0) := by
  rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
  by_cases h : inSh.getD i 0 = 1 ∧ dep.getD i 0 % 2 = 0
  · simp only [h.1, h.2, beq_self_eq_true, Bool.and_self, and_self, ↓reduceIte]
  · have hbf : ((inSh.getD i 0 == 1) && (dep.getD i 0 % 2 == 0)) = false := by
      cases h1 : (inSh.getD i 0 == 1)
      · rfl
      · cases h2 : (dep.getD i 0 % 2 == 0)
        · rfl
        · exfalso; simp only [beq_iff_eq] at h1 h2; exact h ⟨h1, h2⟩
    simp only [h, hbf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem foldl_odd_step {i : Nat} {dep inSh : List Nat} :
    (List.range (i + 1)).foldl (fun acc t =>
      if inSh.getD t 0 == 1 && dep.getD t 0 % 2 == 1 then acc + 1 else acc) 0 =
    (List.range i).foldl (fun acc t =>
      if inSh.getD t 0 == 1 && dep.getD t 0 % 2 == 1 then acc + 1 else acc) 0 +
      (if inSh.getD i 0 = 1 ∧ dep.getD i 0 % 2 = 1 then 1 else 0) := by
  rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
  by_cases h : inSh.getD i 0 = 1 ∧ dep.getD i 0 % 2 = 1
  · simp only [h.1, h.2, beq_self_eq_true, Bool.and_self, and_self, ↓reduceIte]
  · have hbf : ((inSh.getD i 0 == 1) && (dep.getD i 0 % 2 == 1)) = false := by
      cases h1 : (inSh.getD i 0 == 1)
      · rfl
      · cases h2 : (dep.getD i 0 % 2 == 1)
        · rfl
        · exfalso; simp only [beq_iff_eq] at h1 h2; exact h ⟨h1, h2⟩
    simp only [h, hbf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem foldl_even_le (i : Nat) (dep inSh : List Nat) :
    (List.range i).foldl (fun acc t =>
      if inSh.getD t 0 == 1 && dep.getD t 0 % 2 == 0 then acc + 1 else acc) 0 ≤ i := by
  induction i with
  | zero => simp
  | succ t ih => rw [foldl_even_step]; split <;> omega

private theorem foldl_odd_le (i : Nat) (dep inSh : List Nat) :
    (List.range i).foldl (fun acc t =>
      if inSh.getD t 0 == 1 && dep.getD t 0 % 2 == 1 then acc + 1 else acc) 0 ≤ i := by
  induction i with
  | zero => simp
  | succ t ih => rw [foldl_odd_step]; split <;> omega

private theorem pbt_forest_wf_of_pass1 {n : Nat} {par dep : List Nat}
    (hnLe : n ≤ pbtNestMaxShells) (hParLen : par.length = n) (hDepLen : dep.length = n)
    (hWf1 : ∀ a, a < n → dep.getD a 0 < n ∧
      ((par.getD a 0 = pbtNoParent ∧ dep.getD a 0 = 0) ∨
       (par.getD a 0 < n ∧ (dep.getD (par.getD a 0) 0 + 1) % 2 ^ 64 = dep.getD a 0))) :
    PbtNestingForestWf n par dep := by
  have hMaxV : pbtNestMaxShells = 1024 := rfl
  refine ⟨hnLe, hParLen, hDepLen, fun a ha => ?_⟩
  obtain ⟨hda, hnode⟩ := hWf1 a ha
  refine ⟨hda, ?_⟩
  rcases hnode with hroot | ⟨hpLt, hmod⟩
  · exact Or.inl hroot
  · have hdpLt := (hWf1 (par.getD a 0) hpLt).1
    rw [Nat.mod_eq_of_lt (by omega)] at hmod
    exact Or.inr ⟨hpLt, hmod⟩

private theorem pbt_parity_exit_counts {n : Nat} {dep inSh : List Nat} {ce co i3 : BitVec 64}
    (hi3Eq : i3.toNat = n)
    (hCeEq : ce.toNat = (List.range i3.toNat).foldl (fun acc t =>
      if inSh.getD t 0 == 1 && dep.getD t 0 % 2 == 0 then acc + 1 else acc) 0)
    (hCoEq : co.toNat = (List.range i3.toNat).foldl (fun acc t =>
      if inSh.getD t 0 == 1 && dep.getD t 0 % 2 == 1 then acc + 1 else acc) 0)
    (hOddLeEven : pbtForestCountOdd n dep inSh ≤ pbtForestCountEven n dep inSh)
    (hParLe1 : pbtForestParityMem n dep inSh ≤ 1) :
    ce.toNat = pbtForestCountEven n dep inSh ∧
    co.toNat = pbtForestCountOdd n dep inSh ∧
    (ce - co).toNat = pbtForestParityMem n dep inSh ∧
    ce - co = BitVec.ofNat 64 (pbtForestParityMem n dep inSh) := by
  have hCe : ce.toNat = pbtForestCountEven n dep inSh := by rw [hCeEq, hi3Eq]; rfl
  have hCo : co.toNat = pbtForestCountOdd n dep inSh := by rw [hCoEq, hi3Eq]; rfl
  have hDiffBv : (ce - co).toNat = pbtForestParityMem n dep inSh := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), hCe, hCo]; rfl
  exact ⟨hCe, hCo, hDiffBv,
    BitVec.eq_of_toNat_eq (by rw [hDiffBv, bv64_ofNat_toNat_pbt (by omega)])⟩

private theorem pbt_parity_step_update {i : Nat} {dep inSh : List Nat} {ce co ce' co' : BitVec 64}
    (hCeEq : ce.toNat = (List.range i).foldl (fun acc t =>
      if inSh.getD t 0 == 1 && dep.getD t 0 % 2 == 0 then acc + 1 else acc) 0)
    (hCoEq : co.toNat = (List.range i).foldl (fun acc t =>
      if inSh.getD t 0 == 1 && dep.getD t 0 % 2 == 1 then acc + 1 else acc) 0)
    (hEven : ce'.toNat = ce.toNat +
      (if inSh.getD i 0 = 1 ∧ dep.getD i 0 % 2 = 0 then 1 else 0))
    (hOdd : co'.toNat = co.toNat +
      (if inSh.getD i 0 = 1 ∧ dep.getD i 0 % 2 = 1 then 1 else 0)) :
    ce'.toNat = (List.range (i + 1)).foldl (fun acc t =>
      if inSh.getD t 0 == 1 && dep.getD t 0 % 2 == 0 then acc + 1 else acc) 0 ∧
    co'.toNat = (List.range (i + 1)).foldl (fun acc t =>
      if inSh.getD t 0 == 1 && dep.getD t 0 % 2 == 1 then acc + 1 else acc) 0 := by
  exact ⟨by rw [foldl_even_step, hEven, hCeEq], by rw [foldl_odd_step, hOdd, hCoEq]⟩

public theorem brep_pbt_eval_forest_parity_wp (Γ : Env) :
    ∀ xs m Q X, brepPbtEvalForestParitySpec xs m Q X →
      Func.wp Γ brep_pbt_eval_forest_parity.body xs m Q X := by
  dsimp [brep_pbt_eval_forest_parity]
  rintro ⟨fvPtr, ⟨⟩⟩ m Q X ⟨n, par, dep, inSh, hRo, hQ⟩
  obtain ⟨parPtr, depPtr, inPtr, hn60, hParLen, hDepLen, hInLen, l0, l1, l2, l3,
    hParRo, hDepRo, hInRo⟩ := hRo
  have hMaxV : pbtNestMaxShells = 1024 := rfl; have hNoP : pbtNoParent = 0xFFFFFFFFFFFFFFFF := rfl
  have hn64 := bv64_ofNat_toNat_pbt (n := n) (by omega)
  have hFail : ¬ PbtNestForestViewValid n par dep inSh → Q (6#64, ()) m := fun hBad =>
    hQ 6#64 (Or.inr (Or.inr rfl)) ⟨fun h => absurd rfl h, fun hv => absurd hv hBad⟩
      (fun hv => absurd hv hBad)
  unfold Func.wp brep_pbt_eval_forest_parity_body
  apply wp_load64_pbt l3; sym =>
    fsteps_nogrp
    · ftactic =>
      exact hFail fun hv => by
        have h1 : n ≤ 1024 := hv.1.1; have : (1024 : BitVec 64).toNat = 1024 := rfl; omega
    ftactic =>
    have hnLe : n ≤ pbtNestMaxShells := by have : (1024 : BitVec 64).toNat = 1024 := rfl; omega
    apply wp_load64_pbt l0; sym => fsteps_nogrp; ftactic =>
    apply wp_load64_pbt l1; sym => fsteps_nogrp; ftactic =>
    apply wp_load64_pbt l2; sym => fsteps_nogrp; ftactic =>
    floop_inv
      (inv := fun (i, ()) ml => m = ml ∧ i.toNat ≤ n ∧
        (∀ a, a < i.toNat → dep.getD a 0 < n ∧
          ((par.getD a 0 = pbtNoParent ∧ dep.getD a 0 = 0) ∨
           (par.getD a 0 < n ∧ (dep.getD (par.getD a 0) 0 + 1) % 2 ^ 64 = dep.getD a 0))) ∧
        (∀ a, a < i.toNat → inSh.getD a 0 ≤ 1) ∧
        (∀ a, a < i.toNat → par.getD a 0 < n → inSh.getD a 0 = 1 →
          inSh.getD (par.getD a 0) 0 = 1))
      (μ := fun (i, ()) => n - i.toNat)
    · fjump; exact ⟨rfl, Nat.zero_le _, fun _ h => by simp at h, fun _ h => by simp at h,
        fun _ h => by simp at h⟩
    · rename_i ml1 ih1 hiLe hWf1 hMem1 hUp1
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hiLt : i.toNat < n := by omega
          have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat_pbt (x := i) (by omega)
          obtain ⟨lP, hP64⟩ := pbt_ro_u64_load hParRo (by rw [hParLen]; exact hiLt)
          obtain ⟨lD, hD64⟩ := pbt_ro_u64_load hDepRo (by rw [hDepLen]; exact hiLt)
          obtain ⟨lM, hM64⟩ := pbt_ro_u64_load hInRo (by rw [hInLen]; exact hiLt)
          have hPGet : par.getD i.toNat 0 = par[i.toNat]'(by rw [hParLen]; exact hiLt) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hParLen]; exact hiLt),
              Option.getD_some]
          have hDGet : dep.getD i.toNat 0 = dep[i.toNat]'(by rw [hDepLen]; exact hiLt) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hDepLen]; exact hiLt),
              Option.getD_some]
          have hMGet : inSh.getD i.toNat 0 = inSh[i.toNat]'(by rw [hInLen]; exact hiLt) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hInLen]; exact hiLt),
              Option.getD_some]
          apply wp_load64_pbt lP; sym => fsteps_nogrp; ftactic =>
          apply wp_load64_pbt lD; sym => fsteps_nogrp; ftactic =>
          apply wp_load64_pbt lM; sym =>
            fsteps_nogrp
            · ftactic =>
              exact hFail fun hv => by
                have hd := (hv.1.2.2.2 i.toNat hiLt).1; rw [hDGet] at hd
                have := bv64_ofNat_toNat_pbt hD64; omega
            · ftactic =>
              exact hFail fun hv => by
                have hm := hv.2.2.1 i.toNat hiLt; rw [hMGet] at hm
                have := bv64_ofNat_toNat_pbt hM64
                have : (1 : BitVec 64).toNat = 1 := rfl; omega
            ftactic =>
            have hDLt : dep.getD i.toNat 0 < n := by
              rw [hDGet]; have := bv64_ofNat_toNat_pbt hD64; omega
            have hMLe1 : inSh.getD i.toNat 0 ≤ 1 := by
              rw [hMGet]; have := bv64_ofNat_toNat_pbt hM64
              have : (1 : BitVec 64).toNat = 1 := rfl; omega
            apply wp_join_group (ts := []) (P := fun () mlJ => m = mlJ ∧
              ((par.getD i.toNat 0 = pbtNoParent ∧ dep.getD i.toNat 0 = 0) ∨
               (par.getD i.toNat 0 < n ∧
                (dep.getD (par.getD i.toNat 0) 0 + 1) % 2 ^ 64 = dep.getD i.toNat 0)) ∧
              (par.getD i.toNat 0 < n → inSh.getD i.toNat 0 = 1 →
                inSh.getD (par.getD i.toNat 0) 0 = 1))
            · rintro _Ji ⟨⟩ _ ⟨rfl, hNodeOk, hUpOk⟩
              sym =>
                fsteps_nogrp
                · ftactic => rw [hi1]; omega
                · ftactic =>
                  refine ⟨rfl, by rw [hi1]; omega, fun a ha => ?_, fun a ha => ?_,
                    fun a ha hp ha1 => ?_⟩
                  · by_cases hai : a = i.toNat
                    · subst hai; exact ⟨hDLt, hNodeOk⟩
                    · exact hWf1 a (by rw [hi1] at ha; omega)
                  · by_cases hai : a = i.toNat
                    · subst hai; exact hMLe1
                    · exact hMem1 a (by rw [hi1] at ha; omega)
                  · by_cases hai : a = i.toNat
                    · subst hai; exact hUpOk hp ha1
                    · exact hUp1 a (by rw [hi1] at ha; omega) hp ha1
            · intro Ji hJi; sym =>
                fsteps_nogrp
                · ftactic =>
                  exact hFail fun hv => by
                    have hNoP : par.getD i.toNat 0 = pbtNoParent := by
                      rw [hPGet]
                      have h1 := congrArg BitVec.toNat (by assumption :
                        BitVec.ofNat 64 _ = 0xFFFFFFFFFFFFFFFF#64)
                      rwa [bv64_ofNat_toNat_pbt hP64] at h1
                    rcases (hv.1.2.2.2 i.toNat hiLt).2 with ⟨_, hd0⟩ | ⟨hlt, _⟩
                    · rw [hDGet] at hd0
                      exact (by assumption : BitVec.ofNat 64 _ ≠ 0#64) (by rw [hd0])
                    · omega
                · ftactic =>
                  have hNoP : par.getD i.toNat 0 = pbtNoParent := by
                    rw [hPGet]
                    have h1 := congrArg BitVec.toNat (by assumption :
                      BitVec.ofNat 64 _ = 0xFFFFFFFFFFFFFFFF#64)
                    rwa [bv64_ofNat_toNat_pbt hP64] at h1
                  have hD0 : dep.getD i.toNat 0 = 0 := by
                    rw [hDGet]; exact bv64_eq0_nat hD64 (by assumption)
                  exact ⟨rfl, Or.inl ⟨hNoP, hD0⟩, fun hlt => by omega⟩
                · ftactic =>
                  exact hFail fun hv => by
                    have hNeNo : par.getD i.toNat 0 ≠ pbtNoParent := fun heq =>
                      (by assumption : BitVec.ofNat 64 _ ≠ 0xFFFFFFFFFFFFFFFF#64)
                        (by rw [← hPGet, heq]; rfl)
                    rcases (hv.1.2.2.2 i.toNat hiLt).2 with ⟨hno, _⟩ | ⟨hlt, _⟩
                    · exact hNeNo hno
                    · rw [hPGet] at hlt; have := bv64_ofNat_toNat_pbt hP64; omega
                · ftactic =>
                  have hPLt : par.getD i.toNat 0 < n := by
                    rw [hPGet]; have := bv64_ofNat_toNat_pbt hP64; omega
                  let pIdx := par[i.toNat]'(by rw [hParLen]; exact hiLt)
                  have hpIdxLt : pIdx < n := by dsimp [pIdx]; rwa [← hPGet]
                  have hP64' : (BitVec.ofNat 64 pIdx).toNat = pIdx := bv64_ofNat_toNat_pbt hP64
                  have hLdDp : loadVal m i64 (depPtr + BitVec.ofNat 64 pIdx * (8 : BitVec 64)) =
                      some (BitVec.ofNat 64 (dep[pIdx]'(by rw [hDepLen]; exact hpIdxLt))) := by
                    rw [bv64_mul8_pbt, hP64']
                    exact (hDepRo.2 pIdx (by rw [hDepLen]; exact hpIdxLt)).2
                  have hDp64 : dep[pIdx]'(by rw [hDepLen]; exact hpIdxLt) < 2 ^ 64 :=
                    (hDepRo.2 pIdx (by rw [hDepLen]; exact hpIdxLt)).1
                  have hLdMp : loadVal m i64 (inPtr + BitVec.ofNat 64 pIdx * (8 : BitVec 64)) =
                      some (BitVec.ofNat 64 (inSh[pIdx]'(by rw [hInLen]; exact hpIdxLt))) := by
                    rw [bv64_mul8_pbt, hP64']
                    exact (hInRo.2 pIdx (by rw [hInLen]; exact hpIdxLt)).2
                  have hMp64 : inSh[pIdx]'(by rw [hInLen]; exact hpIdxLt) < 2 ^ 64 :=
                    (hInRo.2 pIdx (by rw [hInLen]; exact hpIdxLt)).1
                  have hDpGet : dep.getD (par.getD i.toNat 0) 0 =
                      dep[pIdx]'(by rw [hDepLen]; exact hpIdxLt) := by
                    rw [hPGet, List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem (by rw [hDepLen]; exact hpIdxLt), Option.getD_some]
                  have hMpGet : inSh.getD (par.getD i.toNat 0) 0 =
                      inSh[pIdx]'(by rw [hInLen]; exact hpIdxLt) := by
                    rw [hPGet, List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem (by rw [hInLen]; exact hpIdxLt), Option.getD_some]
                  apply wp_load64_pbt hLdDp; sym =>
                    fsteps_nogrp
                    · ftactic =>
                      exact hFail fun hv => by
                        rcases (hv.1.2.2.2 i.toNat hiLt).2 with ⟨hno, _⟩ | ⟨_, hinc⟩
                        · omega
                        · have hdPLt : dep.getD (par.getD i.toNat 0) 0 < n :=
                            (hv.1.2.2.2 (par.getD i.toNat 0) hPLt).1
                          rw [hDpGet] at hdPLt hinc; rw [hDGet] at hinc
                          have hAdd : BitVec.ofNat 64 (dep[pIdx]'(by rw [hDepLen]; exact hpIdxLt))
                              + 1#64 =
                              BitVec.ofNat 64 (dep[pIdx]'(by rw [hDepLen]; exact hpIdxLt) + 1) :=
                            BitVec.eq_of_toNat_eq (by
                              rw [bv64_add1_toNat_pbt (by rw [bv64_ofNat_toNat_pbt hDp64]; omega),
                                bv64_ofNat_toNat_pbt hDp64, bv64_ofNat_toNat_pbt (by omega)])
                          exact (by assumption : BitVec.ofNat 64 _ + 1#64 ≠ BitVec.ofNat 64 _)
                            (by rw [hAdd, hinc])
                    · ftactic =>
                      have hDpEq : (dep.getD (par.getD i.toNat 0) 0 + 1) % 2 ^ 64 =
                          dep.getD i.toNat 0 := by
                        have hEqBv : BitVec.ofNat 64 (dep[pIdx]'(by rw [hDepLen]; exact hpIdxLt)) +
                            1#64 = BitVec.ofNat 64 (dep[i.toNat]'(by rw [hDepLen]; exact hiLt)) :=
                          by assumption
                        have hToNat := congrArg BitVec.toNat hEqBv
                        rw [BitVec.toNat_add, bv64_ofNat_toNat_pbt hDp64,
                          show (1#64 : BitVec 64).toNat = 1 from rfl,
                          bv64_ofNat_toNat_pbt hD64] at hToNat
                        rw [hDpGet, hDGet]; exact hToNat
                      apply wp_load64_pbt hLdMp; sym =>
                        fsteps_nogrp
                        · ftactic =>
                          exact hFail fun hv => by
                            have h1 : inSh.getD i.toNat 0 = 1 := by
                              rw [hMGet]; exact bv64_eq1_nat hM64 (by assumption)
                            have h2 := hv.2.2.2.1 i.toNat hiLt hPLt h1
                            rw [hMpGet] at h2
                            exact (by assumption : BitVec.ofNat 64 _ ≠ 1#64) (by rw [h2])
                        · ftactic =>
                          refine ⟨rfl, Or.inr ⟨hPLt, hDpEq⟩, fun _ _ => ?_⟩
                          rw [hMpGet]; exact bv64_eq1_nat hMp64 (by assumption)
                    · ftactic =>
                      have hDpEq : (dep.getD (par.getD i.toNat 0) 0 + 1) % 2 ^ 64 =
                          dep.getD i.toNat 0 := by
                        have hEqBv : BitVec.ofNat 64 (dep[pIdx]'(by rw [hDepLen]; exact hpIdxLt)) +
                            1#64 = BitVec.ofNat 64 (dep[i.toNat]'(by rw [hDepLen]; exact hiLt)) :=
                          by assumption
                        have hToNat := congrArg BitVec.toNat hEqBv
                        rw [BitVec.toNat_add, bv64_ofNat_toNat_pbt hDp64,
                          show (1#64 : BitVec 64).toNat = 1 from rfl,
                          bv64_ofNat_toNat_pbt hD64] at hToNat
                        rw [hDpGet, hDGet]; exact hToNat
                      refine ⟨rfl, Or.inr ⟨hPLt, hDpEq⟩, fun _ h1 => ?_⟩
                      exfalso; rw [hMGet] at h1
                      exact (by assumption : BitVec.ofNat 64 _ ≠ 1#64) (by rw [h1])
        · ftactic =>
          have hiEq1 : i.toNat = n := by omega
          rw [hiEq1] at hWf1 hMem1 hUp1
          have hForestWf := pbt_forest_wf_of_pass1 hnLe hParLen hDepLen hWf1
          apply wp_loop_group (ts := [i64])
            (Inv := fun (k : Nat) (i2, ()) ml2 => k = n - i2.toNat ∧ m = ml2 ∧ i2.toNat ≤ n ∧
              ∀ a b, a < i2.toNat → b < n → a < b →
                inSh.getD a 0 = 1 → inSh.getD b 0 = 1 → dep.getD a 0 ≠ dep.getD b 0)
          · rintro _ k ⟨i2, ⟨⟩⟩ ml2 ih2 ⟨hkEq, rfl, hi2Le, hUniq2⟩
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hi2Lt : i2.toNat < n := by omega
                have hi21 : (i2 + 1).toNat = i2.toNat + 1 :=
                  bv64_add1_toNat_pbt (x := i2) (by omega)
                obtain ⟨lMi, hMi64⟩ := pbt_ro_u64_load hInRo (by rw [hInLen]; exact hi2Lt)
                have hMiGet : inSh.getD i2.toNat 0 = inSh[i2.toNat]'(by rw [hInLen]; exact hi2Lt) :=
                  by rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by rw [hInLen]; exact hi2Lt), Option.getD_some]
                apply wp_join_group (ts := []) (P := fun () mlU => m = mlU ∧
                  ∀ b, i2.toNat < b → b < n → inSh.getD i2.toNat 0 = 1 →
                    inSh.getD b 0 = 1 → dep.getD i2.toNat 0 ≠ dep.getD b 0)
                · rintro _Ju ⟨⟩ _ ⟨rfl, hUniqI⟩
                  sym => fsteps_nogrp; ftactic =>
                    apply ih2 (n - (i2 + 1).toNat) (i2 + 1, ()) m (by rw [hi21]; omega)
                    refine ⟨rfl, rfl, by rw [hi21]; omega, fun a b ha hb hab ha1 hb1 => ?_⟩
                    by_cases hai : a = i2.toNat
                    · subst hai; exact hUniqI b hab hb ha1 hb1
                    · exact hUniq2 a b (by rw [hi21] at ha; omega) hb hab ha1 hb1
                · intro Ju hJu; sym => fsteps_nogrp; ftactic =>
                    apply wp_load64_pbt lMi; sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have hMi1 : inSh.getD i2.toNat 0 = 1 := by
                          rw [hMiGet]; exact bv64_eq1_nat hMi64 (by assumption)
                        obtain ⟨lDi, hDi64⟩ := pbt_ro_u64_load hDepRo (by rw [hDepLen]; exact hi2Lt)
                        have hDiGet : dep.getD i2.toNat 0 =
                            dep[i2.toNat]'(by rw [hDepLen]; exact hi2Lt) := by
                          rw [List.getD_eq_getElem?_getD,
                            List.getElem?_eq_getElem (by rw [hDepLen]; exact hi2Lt),
                            Option.getD_some]
                        apply wp_load64_pbt lDi; sym => fsteps_nogrp; ftactic =>
                        floop_inv
                          (inv := fun (j, ()) mlJ => m = mlJ ∧ i2.toNat + 1 ≤ j.toNat ∧
                            j.toNat ≤ n ∧ ∀ b, i2.toNat < b → b < j.toNat →
                              inSh.getD b 0 = 1 → dep.getD i2.toNat 0 ≠ dep.getD b 0)
                          (μ := fun (j, ()) => n - j.toNat)
                        · fjump; exact ⟨rfl, by rw [hi21]; omega, by rw [hi21]; omega,
                            fun _ h1 h2 => by rw [hi21] at h2; omega⟩
                        · rename_i mlJ ihJ hjGe hjLe hUniqJ
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                              have hjLt : j.toNat < n := by omega
                              have hj1 : (j + 1).toNat = j.toNat + 1 :=
                                bv64_add1_toNat_pbt (x := j) (by omega)
                              obtain ⟨lMj, hMj64⟩ :=
                                pbt_ro_u64_load hInRo (by rw [hInLen]; exact hjLt)
                              obtain ⟨lDj, hDj64⟩ :=
                                pbt_ro_u64_load hDepRo (by rw [hDepLen]; exact hjLt)
                              have hMjGet : inSh.getD j.toNat 0 =
                                  inSh[j.toNat]'(by rw [hInLen]; exact hjLt) := by
                                rw [List.getD_eq_getElem?_getD,
                                  List.getElem?_eq_getElem (by rw [hInLen]; exact hjLt),
                                  Option.getD_some]
                              have hDjGet : dep.getD j.toNat 0 =
                                  dep[j.toNat]'(by rw [hDepLen]; exact hjLt) := by
                                rw [List.getD_eq_getElem?_getD,
                                  List.getElem?_eq_getElem (by rw [hDepLen]; exact hjLt),
                                  Option.getD_some]
                              apply wp_join_group (ts := []) (P := fun () mlUj => m = mlUj ∧
                                (inSh.getD j.toNat 0 = 1 →
                                  dep.getD i2.toNat 0 ≠ dep.getD j.toNat 0))
                              · rintro _Juj ⟨⟩ _ ⟨rfl, hNeJ⟩
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hj1]; omega
                                  · ftactic =>
                                    refine ⟨rfl, by rw [hj1]; omega, by rw [hj1]; omega,
                                      fun b hb1 hb2 hmb => ?_⟩
                                    by_cases hbj : b = j.toNat
                                    · subst hbj; exact hNeJ hmb
                                    · exact hUniqJ b hb1 (by rw [hj1] at hb2; omega) hmb
                              · intro Juj hJuj; sym => fsteps_nogrp; ftactic =>
                                  apply wp_load64_pbt lMj; sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                      have hMj1 : inSh.getD j.toNat 0 = 1 := by
                                        rw [hMjGet]; exact bv64_eq1_nat hMj64 (by assumption)
                                      apply wp_load64_pbt lDj; sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                          exact hFail fun hv => by
                                            have hEq : dep.getD i2.toNat 0 =
                                                dep.getD j.toNat 0 := by
                                              rw [hDiGet, hDjGet]
                                              have h1 := congrArg BitVec.toNat
                                                (by assumption : BitVec.ofNat 64
                                                  (dep[j.toNat]'(by rw [hDepLen]; exact hjLt)) =
                                                  BitVec.ofNat 64
                                                  (dep[i2.toNat]'(by rw [hDepLen]; exact hi2Lt)))
                                              rw [bv64_ofNat_toNat_pbt hDj64,
                                                bv64_ofNat_toNat_pbt hDi64] at h1
                                              exact h1.symm
                                            exact hv.2.2.2.2 i2.toNat j.toNat hi2Lt hjLt (by omega)
                                              hMi1 hMj1 hEq
                                        · ftactic =>
                                          refine ⟨rfl, fun _ hEq => ?_⟩
                                          rw [hDiGet, hDjGet] at hEq
                                          exact (by assumption :
                                            BitVec.ofNat 64 _ ≠ BitVec.ofNat 64 _) (by rw [hEq])
                                    · ftactic =>
                                      refine ⟨rfl, fun h1 => ?_⟩
                                      exfalso; rw [hMjGet] at h1
                                      exact (by assumption : BitVec.ofNat 64 _ ≠ 1#64) (by rw [h1])
                            · ftactic =>
                              have hjEq : j.toNat = n := by omega
                              exact ⟨rfl, fun b hb1 hb2 _ hmb => hUniqJ b hb1 (by omega) hmb⟩
                      · ftactic =>
                        refine ⟨rfl, fun _ _ _ h1 _ => ?_⟩
                        exfalso; rw [hMiGet] at h1
                        exact (by assumption : BitVec.ofNat 64 _ ≠ 1#64) (by rw [h1])
              · ftactic =>
                have hi2Eq : i2.toNat = n := by omega
                rw [hi2Eq] at hUniq2
                have hValid : PbtNestForestViewValid n par dep inSh :=
                  ⟨hForestWf, hInLen, hMem1, hUp1, hUniq2⟩
                have ⟨hOddLeEven, hParLe1, _⟩ := pbtForestParityMem_eq_deepest_even hValid
                clear ih2 hi2Le hi2Eq
                floop_inv
                  (inv := fun (i3, ce, co, ()) ml3 => m = ml3 ∧ i3.toNat ≤ n ∧
                    ce.toNat = (List.range i3.toNat).foldl (fun acc t =>
                      if inSh.getD t 0 == 1 && dep.getD t 0 % 2 == 0 then acc + 1 else acc) 0 ∧
                    co.toNat = (List.range i3.toNat).foldl (fun acc t =>
                      if inSh.getD t 0 == 1 && dep.getD t 0 % 2 == 1 then acc + 1 else acc) 0)
                  (μ := fun (i3, _, _, ()) => n - i3.toNat)
                · fjump; exact ⟨rfl, Nat.zero_le _, rfl, rfl⟩
                · rename_i ml3 ih3 hi3Le hCeEq hCoEq
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hi3Lt : i3.toNat < n := by omega
                      have hi31 : (i3 + 1).toNat = i3.toNat + 1 :=
                        bv64_add1_toNat_pbt (x := i3) (by omega)
                      have hCeLe : ce.toNat ≤ i3.toNat := by
                        rw [hCeEq]; exact foldl_even_le i3.toNat dep inSh
                      have hCoLe : co.toNat ≤ i3.toNat := by
                        rw [hCoEq]; exact foldl_odd_le i3.toNat dep inSh
                      have hCe1 : (ce + 1).toNat = ce.toNat + 1 := bv64_add1_toNat_pbt (by omega)
                      have hCo1 : (co + 1).toNat = co.toNat + 1 := bv64_add1_toNat_pbt (by omega)
                      obtain ⟨lM, hM64⟩ := pbt_ro_u64_load hInRo (by rw [hInLen]; exact hi3Lt)
                      obtain ⟨lD, hD64⟩ := pbt_ro_u64_load hDepRo (by rw [hDepLen]; exact hi3Lt)
                      have hMGet : inSh.getD i3.toNat 0 =
                          inSh[i3.toNat]'(by rw [hInLen]; exact hi3Lt) := by
                        rw [List.getD_eq_getElem?_getD,
                          List.getElem?_eq_getElem (by rw [hInLen]; exact hi3Lt), Option.getD_some]
                      have hDGet : dep.getD i3.toNat 0 =
                          dep[i3.toNat]'(by rw [hDepLen]; exact hi3Lt) := by
                        rw [List.getD_eq_getElem?_getD,
                          List.getElem?_eq_getElem (by rw [hDepLen]; exact hi3Lt), Option.getD_some]
                      apply wp_join_group (ts := [i64, i64]) (P := fun (ce', co', ()) mlC =>
                        m = mlC ∧ ce'.toNat = (List.range (i3.toNat + 1)).foldl (fun acc t =>
                          if inSh.getD t 0 == 1 && dep.getD t 0 % 2 == 0 then acc + 1 else acc) 0 ∧
                        co'.toNat = (List.range (i3.toNat + 1)).foldl (fun acc t =>
                          if inSh.getD t 0 == 1 && dep.getD t 0 % 2 == 1 then acc + 1 else acc) 0)
                      · rintro _Jc ⟨ce', co', ⟨⟩⟩ _ ⟨rfl, hCe', hCo'⟩
                        sym =>
                          fsteps_nogrp
                          · ftactic => rw [hi31]; omega
                          · ftactic =>
                            refine ⟨rfl, by rw [hi31]; omega, by rw [hi31]; exact hCe',
                              by rw [hi31]; exact hCo'⟩
                      · intro Jc hJc; sym => fsteps_nogrp; ftactic =>
                          apply wp_load64_pbt lM; sym =>
                            fsteps_nogrp
                            · ftactic =>
                              have hM1 : inSh.getD i3.toNat 0 = 1 := by
                                rw [hMGet]; exact bv64_eq1_nat hM64 (by assumption)
                              apply wp_join_group (ts := [i64, i64])
                                (P := fun (ce', co', ()) mlC => m = mlC ∧
                                  ce'.toNat = (List.range (i3.toNat + 1)).foldl (fun acc t =>
                                    if inSh.getD t 0 == 1 && dep.getD t 0 % 2 == 0
                                    then acc + 1 else acc) 0 ∧
                                  co'.toNat = (List.range (i3.toNat + 1)).foldl (fun acc t =>
                                    if inSh.getD t 0 == 1 && dep.getD t 0 % 2 == 1
                                    then acc + 1 else acc) 0)
                              · rintro _Jc2 ⟨ce', co', ⟨⟩⟩ _ ⟨rfl, hCe', hCo'⟩
                                sym => fsteps_nogrp; ftactic => exact ⟨rfl, hCe', hCo'⟩
                              · intro Jc2 hJc2; sym => fsteps_nogrp; ftactic =>
                                  apply wp_load64_pbt lD; sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                      have hEv : dep.getD i3.toNat 0 % 2 = 0 := by
                                        rw [hDGet]
                                        have h0 := congrArg BitVec.toNat
                                          (by assumption : BitVec.ofNat 64 _ &&& 1#64 = 0#64)
                                        rw [bv64_and1_toNat, bv64_ofNat_toNat_pbt hD64] at h0
                                        exact h0
                                      exact ⟨rfl, pbt_parity_step_update hCeEq hCoEq
                                        (by rw [hCe1]; simp only [hM1, hEv, and_self, ↓reduceIte])
                                        (by simp only [hM1, hEv, Nat.zero_ne_one, and_false,
                                              ↓reduceIte, Nat.add_zero])⟩
                                    · ftactic =>
                                      have hOd : dep.getD i3.toNat 0 % 2 = 1 := by
                                        rw [hDGet]
                                        have hne : dep[i3.toNat]'(by rw [hDepLen]; exact hi3Lt) % 2
                                            ≠ 0 := fun h0 =>
                                          (by assumption : BitVec.ofNat 64 _ &&& 1#64 ≠ 0#64)
                                            (BitVec.eq_of_toNat_eq (by
                                              rw [bv64_and1_toNat, bv64_ofNat_toNat_pbt hD64, h0]
                                              rfl))
                                        omega
                                      exact ⟨rfl, pbt_parity_step_update hCeEq hCoEq
                                        (by simp only [hM1, hOd, Nat.one_ne_zero, and_false,
                                              ↓reduceIte, Nat.add_zero])
                                        (by rw [hCo1]; simp only [hM1, hOd, and_self, ↓reduceIte])⟩
                            · ftactic =>
                              have hMne : inSh.getD i3.toNat 0 ≠ 1 := fun h1 =>
                                (by assumption : BitVec.ofNat 64 _ ≠ 1#64) (by rw [← hMGet, h1])
                              exact ⟨rfl, pbt_parity_step_update hCeEq hCoEq
                                (by simp only [hMne, false_and, ↓reduceIte, Nat.add_zero])
                                (by simp only [hMne, false_and, ↓reduceIte, Nat.add_zero])⟩
                    · ftactic =>
                      exfalso
                      obtain ⟨hCeFull, hCoFull, _, _⟩ :=
                        pbt_parity_exit_counts (by omega) hCeEq hCoEq hOddLeEven hParLe1
                      omega
                    · ftactic =>
                      exfalso
                      obtain ⟨_, _, hDiffBv, _⟩ :=
                        pbt_parity_exit_counts (by omega) hCeEq hCoEq hOddLeEven hParLe1
                      have hGt : (1 : BitVec 64).toNat < (ce - co).toNat := by assumption
                      rw [hDiffBv] at hGt; have : (1 : BitVec 64).toNat = 1 := rfl; omega
                    · ftactic =>
                      obtain ⟨_, _, _, hDiffEq⟩ :=
                        pbt_parity_exit_counts (by omega) hCeEq hCoEq hOddLeEven hParLe1
                      rw [hDiffEq]; apply hQ _ ?_ ?_ (fun _ => ⟨hParLe1, rfl⟩)
                      · rcases (by omega : pbtForestParityMem n dep inSh = 0 ∨
                            pbtForestParityMem n dep inSh = 1) with h0 | h1
                        · rw [h0]; exact Or.inl rfl
                        · rw [h1]; exact Or.inr (Or.inl rfl)
                      · refine ⟨fun _ => hValid, fun _ => ?_⟩
                        rcases (by omega : pbtForestParityMem n dep inSh = 0 ∨
                            pbtForestParityMem n dep inSh = 1) with h | h <;> (rw [h]; decide)
          · intro J0 hJ0; sym => fsteps_nogrp; ftactic =>
            exact hJ0 n (0#64, ()) m ⟨by simp, rfl, Nat.zero_le _, fun _ _ h => by simp at h⟩

public theorem brep_pbt_eval_nested_bool_mask_wp (Γ : Env)
    (hPar : Γ.Has "brep_pbt_eval_forest_parity" brepPbtEvalForestParitySpec) :
    ∀ xs m Q X, brepPbtEvalNestedBoolMaskSpec xs m Q X →
      Func.wp Γ brep_pbt_eval_nested_bool_mask.body xs m Q X := by
  dsimp [brep_pbt_eval_nested_bool_mask]
  rintro ⟨fvAPtr, fvBPtr, opBv, outPtr, flAPtr, flBPtr, ⟨⟩⟩ m Q X
    ⟨nA, nB, parA, depA, inShA, parB, depB, inShB, R, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((PbtNestedBoolOutSlot outPtr ⋆ PbtU64Slots flAPtr nA ⋆
      PbtU64Slots flBPtr nB) ⋆ R) m)
  have hmEq0 : (PbtNestedBoolOutSlot outPtr ⋆ PbtU64Slots flAPtr nA ⋆
      PbtU64Slots flBPtr nB ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hARoR, hBRoR⟩ := hRoR mR hRm
  have hARo0 := pbtNestForestViewRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hARoR
  have hBRo0 := pbtNestForestViewRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hBRoR
  have hFail : ¬ (opBv.toNat ≤ 2 ∧ PbtNestForestViewValid nA parA depA inShA ∧
      PbtNestForestViewValid nB parB depB inShB) → Q (6#64, ()) m := fun hBad =>
    hQ 6#64 m (Or.inr rfl) ⟨fun h => absurd h (by decide), fun hv => absurd hv hBad⟩
      (fun h => absurd h (by decide)) (fun _ => rfl)
  unfold Func.wp brep_pbt_eval_nested_bool_mask_body
  sym =>
    fsteps_nogrp
    · ftactic =>
      exact hFail fun hv => by have : (2 : BitVec 64).toNat = 2 := rfl; omega
    ftactic =>
    have hopLe2 : opBv.toNat ≤ 2 := by have : (2 : BitVec 64).toNat = 2 := rfl; omega
    apply wp_call_of_spec; apply hPar
    dsimp only [vals, Arg.val, brepPbtEvalForestParitySpec]
    refine ⟨nA, parA, depA, inShA, hARo0, ?_⟩
    intro rcA hRcA hIffA hValA
    by_cases hA6 : rcA = 6#64
    · rw [hA6]
      sym => fsteps_nogrp; ftactic => exact hFail fun hv => (hIffA.mpr hv.2.1) hA6
    · have hValidA : PbtNestForestViewValid nA parA depA inShA := hIffA.mp hA6
      obtain ⟨hInALe1, hInAEq⟩ := hValA hValidA
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hPar
        dsimp only [vals, Arg.val, brepPbtEvalForestParitySpec]
        refine ⟨nB, parB, depB, inShB, hBRo0, ?_⟩
        intro rcB hRcB hIffB hValB
        by_cases hB6 : rcB = 6#64
        · rw [hB6]
          sym => fsteps_nogrp; ftactic => exact hFail fun hv => (hIffB.mpr hv.2.2) hB6
        · have hValidB : PbtNestForestViewValid nB parB depB inShB := hIffB.mp hB6
          obtain ⟨hInBLe1, hInBEq⟩ := hValB hValidB
          sym => fsteps_nogrp; ftactic =>
            rw [hInAEq, hInBEq]
            let inA := pbtForestParityMem nA depA inShA
            let inB := pbtForestParityMem nB depB inShB
            let outM := pbtEvalNestedBoolOut opBv.toNat inA inB
            have hInACases : inA = 0 ∨ inA = 1 := by omega
            have hInBCases : inB = 0 ∨ inB = 1 := by omega
            apply wp_join_group (ts := [i64]) (P := fun (inResBv, ()) mlR => m = mlR ∧
              inResBv = BitVec.ofNat 64 outM.inResult)
            · rintro _Jr ⟨inResBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
              apply wp_join_group (ts := [i64]) (P := fun (survABv, ()) mlSA => m = mlSA ∧
                survABv = BitVec.ofNat 64 outM.surviveAAtCell)
              · rintro _Jsa ⟨survABv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                apply wp_join_group (ts := [i64]) (P := fun (survBBv, ()) mlSB => m = mlSB ∧
                  survBBv = BitVec.ofNat 64 outM.surviveBAtCell)
                · rintro _Jsb ⟨survBBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                  apply wp_join_group (ts := [i64]) (P := fun (flipBBv, ()) mlFB => m = mlFB ∧
                    flipBBv = BitVec.ofNat 64 outM.flipBOp)
                  · rintro _Jfb ⟨flipBBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                    sym => fsteps_nogrp; ftactic =>
                    have hResLe1 : outM.inResult ≤ 1 := by
                      dsimp [outM, pbtEvalNestedBoolOut, pbtBoolOpNat]
                      by_cases h0 : opBv.toNat = 0
                      · simp only [h0, ↓reduceIte]; split <;> omega
                      · simp only [h0, ↓reduceIte]
                        by_cases h1 : opBv.toNat = 1
                        · simp only [h1, ↓reduceIte]; split <;> omega
                        · simp only [h1, ↓reduceIte]; split <;> omega
                    have hSurvALe1 : outM.surviveAAtCell ≤ 1 := by
                      dsimp [outM, pbtEvalNestedBoolOut]; split <;> omega
                    have hSurvBLe1 : outM.surviveBAtCell ≤ 1 := by
                      dsimp [outM, pbtEvalNestedBoolOut]; split <;> omega
                    have hFlipBLe1 : outM.flipBOp ≤ 1 := by
                      dsimp [outM, pbtEvalNestedBoolOut]; split <;> omega
                    obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, hmOut⟩ := pbtNestedBoolOutSlot_store outM
                      (by dsimp [outM, pbtEvalNestedBoolOut]; omega)
                      (by dsimp [outM, pbtEvalNestedBoolOut]; omega)
                      (by omega) (by omega) (by omega) (by omega)
                      (fperm% hmEq0 : (PbtNestedBoolOutSlot outPtr ⋆ _) m)
                    obtain ⟨flA0, hFlA0Len, hmA0⟩ := pbtU64Slots_to_array
                      (fperm% hmOut : (PbtU64Slots flAPtr nA ⋆ _) _)
                    obtain ⟨flB0, hFlB0Len, hmB0⟩ := pbtU64Slots_to_array
                      (fperm% hmA0 : (PbtU64Slots flBPtr nB ⋆ _) _)
                    obtain ⟨_, depAPtr, inAPtr, _, _, hDepALen, hInALen, _, lDepAR, lInAR, lNAR,
                      _, hDepARoR, hInARoR⟩ := hARoR
                    obtain ⟨_, depBPtr, inBPtr, _, _, hDepBLen, hInBLen, _, lDepBR, lInBR, lNBR,
                      _, hDepBRoR, hInBRoR⟩ := hBRoR
                    have hnALe : nA ≤ pbtNestMaxShells := hValidA.1.1
                    have hnBLe : nB ≤ pbtNestMaxShells := hValidB.1.1
                    have hnA64 := bv64_ofNat_toNat_pbt (n := nA)
                      (by unfold pbtNestMaxShells at hnALe; omega)
                    have hnB64 := bv64_ofNat_toNat_pbt (n := nB)
                      (by unfold pbtNestMaxShells at hnBLe; omega)
                    have hEqB0 : (Eq mR ⋆ _) _ := fperm% hmB0
                    have lNA := loadVal_frame hEqB0 lNAR
                    have lDepA := loadVal_frame hEqB0 lDepAR
                    have lInA := loadVal_frame hEqB0 lInAR
                    apply wp_store64_pbt ok0; sym => fsteps_nogrp; ftactic =>
                    apply wp_store64_pbt ok1; sym => fsteps_nogrp; ftactic =>
                    apply wp_store64_pbt ok2; sym => fsteps_nogrp; ftactic =>
                    apply wp_store64_pbt ok3; sym => fsteps_nogrp; ftactic =>
                    apply wp_store64_pbt ok4; sym => fsteps_nogrp; ftactic =>
                    apply wp_store64_pbt ok5; sym => fsteps_nogrp; ftactic =>
                    apply wp_load64_pbt lNA; sym => fsteps_nogrp; ftactic =>
                    apply wp_load64_pbt lDepA; sym => fsteps_nogrp; ftactic =>
                    apply wp_load64_pbt lInA; sym => fsteps_nogrp; ftactic =>
                    floop_inv
                      (inv := fun (i, ()) mlA => i.toNat ≤ nA ∧
                        ∃ flA : List Nat, flA.length = nA ∧
                          (∀ c, c < i.toNat → flA.getD c 0 =
                            pbtNestedShellFlagA opBv.toNat inB (depA.getD c 0) (inShA.getD c 0)) ∧
                          (PbtNestedBoolOutAt outPtr outM ⋆ PbtU64ArrayAt flAPtr flA ⋆
                           PbtU64ArrayAt flBPtr flB0 ⋆ Eq mR) mlA)
                      (μ := fun (i, ()) => nA - i.toNat)
                    · fjump
                      exact ⟨Nat.zero_le _, flA0, hFlA0Len, fun _ h => by simp at h, fperm% hmB0⟩
                    · rename_i mlA ihA hiLe flA hFlALen hFlAPref hmA
                      have hDepARoA :=
                        pbtU64RoArrayAt_lift (fperm% hmA : (_ ⋆ Eq mR) mlA) hDepARoR
                      have hInARoA := pbtU64RoArrayAt_lift (fperm% hmA : (_ ⋆ Eq mR) mlA) hInARoR
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have hiLt : i.toNat < nA := by omega
                          have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat_pbt (x := i)
                            (by unfold pbtNestMaxShells at hnALe; omega)
                          obtain ⟨lD, hD64⟩ :=
                            pbt_ro_u64_load hDepARoA (by rw [hDepALen]; exact hiLt)
                          obtain ⟨lM, hM64⟩ := pbt_ro_u64_load hInARoA (by rw [hInALen]; exact hiLt)
                          let dAi := depA[i.toNat]'(by rw [hDepALen]; exact hiLt)
                          let mAi := inShA[i.toNat]'(by rw [hInALen]; exact hiLt)
                          have hDGet : depA.getD i.toNat 0 = dAi := by
                            rw [List.getD_eq_getElem?_getD,
                              List.getElem?_eq_getElem (by rw [hDepALen]; exact hiLt),
                              Option.getD_some]
                          have hMGet : inShA.getD i.toNat 0 = mAi := by
                            rw [List.getD_eq_getElem?_getD,
                              List.getElem?_eq_getElem (by rw [hInALen]; exact hiLt),
                              Option.getD_some]
                          have hMLe1 : inShA.getD i.toNat 0 ≤ 1 := hValidA.2.2.1 i.toNat hiLt
                          let flVal := pbtNestedShellFlagA opBv.toNat inB
                            (depA.getD i.toNat 0) (inShA.getD i.toNat 0)
                          have hFlBv : ((BitVec.ofNat 64 outM.surviveAAtCell |||
                              ((BitVec.ofNat 64 dAi &&& 1#64) <<< 1#64)) |||
                              (BitVec.ofNat 64 mAi <<< 2#64)) = BitVec.ofNat 64 flVal := by
                            have hAnd : (BitVec.ofNat 64 dAi &&& 1#64) =
                                BitVec.ofNat 64 (depA.getD i.toNat 0 % 2) :=
                              BitVec.eq_of_toNat_eq (by
                                rw [bv64_and1_toNat, bv64_ofNat_toNat_pbt hD64,
                                  bv64_ofNat_toNat_pbt (by omega), hDGet])
                            rw [hAnd, ← hMGet]
                            exact pbt_shell_flag_bv_eq hSurvALe1 (by omega) hMLe1
                          obtain ⟨okFl, hmFl⟩ := pbtU64ArrayAt_store flVal
                            (by dsimp [flVal, pbtNestedShellFlagA]; split <;> omega)
                            (i := i.toNat) (by omega)
                            (fperm% hmA : (PbtU64ArrayAt flAPtr flA ⋆ _) mlA)
                          rw [← bv64_mul8_pbt] at okFl hmFl
                          apply wp_load64_pbt lD; sym => fsteps_nogrp; ftactic =>
                          apply wp_load64_pbt lM; sym => fsteps_nogrp; ftactic =>
                          change wp _ _ _ (Expr.store (t := i64)
                            (Arg.var ((BitVec.ofNat 64 outM.surviveAAtCell |||
                              ((BitVec.ofNat 64 dAi &&& 1#64) <<< 1#64)) |||
                              (BitVec.ofNat 64 mAi <<< 2#64))) _ _) mlA
                          rw [hFlBv]; apply wp_store64_pbt okFl
                          sym =>
                            fsteps_nogrp
                            · ftactic => rw [hi1]; omega
                            · ftactic =>
                              refine ⟨by rw [hi1]; omega, flA.set i.toNat flVal, by simp [hFlALen],
                                fun c hc => ?_, fperm% hmFl⟩
                              rw [List.getD_eq_getElem?_getD,
                                List.getElem?_eq_getElem (by simp [hFlALen]; rw [hi1] at hc; omega),
                                Option.getD_some]
                              by_cases hci : c = i.toNat
                              · subst hci; rw [List.getElem_set_self]
                              · rw [List.getElem_set_ne (Ne.symm hci)]
                                have := hFlAPref c (by rw [hi1] at hc; omega)
                                rwa [List.getD_eq_getElem?_getD,
                                  List.getElem?_eq_getElem (by omega), Option.getD_some] at this
                        · ftactic =>
                          have hiEq : i.toNat = nA := by omega
                          let flagsA := (List.range nA).map fun c =>
                            pbtNestedShellFlagA opBv.toNat inB (depA.getD c 0) (inShA.getD c 0)
                          have hFlAExact : flA = flagsA := by
                            apply List.ext_getElem (by simp [flagsA, hFlALen])
                            intro c hc1 _
                            have hcn : c < nA := by omega
                            have h1 := hFlAPref c (by omega)
                            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc1,
                              Option.getD_some] at h1
                            simpa [flagsA] using h1
                          rw [hFlAExact] at hmA
                          have hEqA : (Eq mR ⋆ _) mlA := fperm% hmA
                          have lNBA := loadVal_frame hEqA lNBR
                          have lDepBA := loadVal_frame hEqA lDepBR
                          have lInBA := loadVal_frame hEqA lInBR
                          apply wp_load64_pbt lNBA; sym => fsteps_nogrp; ftactic =>
                          apply wp_load64_pbt lDepBA; sym => fsteps_nogrp; ftactic =>
                          apply wp_load64_pbt lInBA; sym => fsteps_nogrp; ftactic =>
                          floop_inv
                            (inv := fun (j, ()) mlB => j.toNat ≤ nB ∧
                              ∃ flB : List Nat, flB.length = nB ∧
                                (∀ c, c < j.toNat → flB.getD c 0 =
                                  pbtNestedShellFlagB opBv.toNat inA
                                    (depB.getD c 0) (inShB.getD c 0)) ∧
                                (PbtNestedBoolOutAt outPtr outM ⋆ PbtU64ArrayAt flAPtr flagsA ⋆
                                 PbtU64ArrayAt flBPtr flB ⋆ Eq mR) mlB)
                            (μ := fun (j, ()) => nB - j.toNat)
                          · fjump
                            exact ⟨Nat.zero_le _, flB0, hFlB0Len, fun _ h => by simp at h, hmA⟩
                          · rename_i mlB ihB hjLe flB hFlBLen hFlBPref hmB
                            have hDepBRoB :=
                              pbtU64RoArrayAt_lift (fperm% hmB : (_ ⋆ Eq mR) mlB) hDepBRoR
                            have hInBRoB :=
                              pbtU64RoArrayAt_lift (fperm% hmB : (_ ⋆ Eq mR) mlB) hInBRoR
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hjLt : j.toNat < nB := by omega
                                have hj1 : (j + 1).toNat = j.toNat + 1 :=
                                  bv64_add1_toNat_pbt (x := j)
                                    (by unfold pbtNestMaxShells at hnBLe; omega)
                                obtain ⟨lD, hD64⟩ :=
                                  pbt_ro_u64_load hDepBRoB (by rw [hDepBLen]; exact hjLt)
                                obtain ⟨lM, hM64⟩ :=
                                  pbt_ro_u64_load hInBRoB (by rw [hInBLen]; exact hjLt)
                                let dBj := depB[j.toNat]'(by rw [hDepBLen]; exact hjLt)
                                let mBj := inShB[j.toNat]'(by rw [hInBLen]; exact hjLt)
                                have hDGet : depB.getD j.toNat 0 = dBj := by
                                  rw [List.getD_eq_getElem?_getD,
                                    List.getElem?_eq_getElem (by rw [hDepBLen]; exact hjLt),
                                    Option.getD_some]
                                have hMGet : inShB.getD j.toNat 0 = mBj := by
                                  rw [List.getD_eq_getElem?_getD,
                                    List.getElem?_eq_getElem (by rw [hInBLen]; exact hjLt),
                                    Option.getD_some]
                                have hMLe1 : inShB.getD j.toNat 0 ≤ 1 := hValidB.2.2.1 j.toNat hjLt
                                let flpB : Nat := if opBv.toNat = 2
                                  then 1 - depB.getD j.toNat 0 % 2 else depB.getD j.toNat 0 % 2
                                let flVal := pbtNestedShellFlagB opBv.toNat inA
                                  (depB.getD j.toNat 0) (inShB.getD j.toNat 0)
                                have hFlpBv : ((BitVec.ofNat 64 dBj ^^^
                                    BitVec.ofNat 64 outM.flipBOp) &&& 1#64) =
                                    BitVec.ofNat 64 flpB := by
                                  apply BitVec.eq_of_toNat_eq
                                  dsimp only [dBj] at hDGet
                                  rw [bv64_xor_and1_toNat, bv64_ofNat_toNat_pbt hD64,
                                    bv64_ofNat_toNat_pbt (by omega),
                                    bv64_ofNat_toNat_pbt (by dsimp [flpB]; split <;> omega),
                                    ← hDGet]
                                  dsimp [outM, pbtEvalNestedBoolOut, flpB]
                                  by_cases h2 : opBv.toNat = 2
                                  · simp only [h2, ↓reduceIte]; omega
                                  · simp only [h2, ↓reduceIte]; omega
                                have hFlBv : ((BitVec.ofNat 64 outM.surviveBAtCell |||
                                    (((BitVec.ofNat 64 dBj ^^^ BitVec.ofNat 64 outM.flipBOp) &&&
                                      1#64) <<< 1#64)) ||| (BitVec.ofNat 64 mBj <<< 2#64)) =
                                    BitVec.ofNat 64 flVal := by
                                  rw [hFlpBv, ← hMGet]
                                  exact pbt_shell_flag_bv_eq hSurvBLe1
                                    (by dsimp [flpB]; split <;> omega) hMLe1
                                obtain ⟨okFl, hmFl⟩ := pbtU64ArrayAt_store flVal
                                  (by dsimp [flVal, pbtNestedShellFlagB]
                                      split <;> (try split) <;> omega)
                                  (i := j.toNat) (by omega)
                                  (fperm% hmB : (PbtU64ArrayAt flBPtr flB ⋆ _) mlB)
                                rw [← bv64_mul8_pbt] at okFl hmFl
                                apply wp_load64_pbt lD; sym => fsteps_nogrp; ftactic =>
                                apply wp_load64_pbt lM; sym => fsteps_nogrp; ftactic =>
                                change wp _ _ _ (Expr.store (t := i64)
                                  (Arg.var ((BitVec.ofNat 64 outM.surviveBAtCell |||
                                    (((BitVec.ofNat 64 dBj ^^^ BitVec.ofNat 64 outM.flipBOp) &&&
                                      1#64) <<< 1#64)) ||| (BitVec.ofNat 64 mBj <<< 2#64))) _ _) mlB
                                rw [hFlBv]; apply wp_store64_pbt okFl
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hj1]; omega
                                  · ftactic =>
                                    refine ⟨by rw [hj1]; omega, flB.set j.toNat flVal,
                                      by simp [hFlBLen], fun c hc => ?_, fperm% hmFl⟩
                                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
                                      (by simp [hFlBLen]; rw [hj1] at hc; omega), Option.getD_some]
                                    by_cases hcj : c = j.toNat
                                    · subst hcj; rw [List.getElem_set_self]
                                    · rw [List.getElem_set_ne (Ne.symm hcj)]
                                      have := hFlBPref c (by rw [hj1] at hc; omega)
                                      rwa [List.getD_eq_getElem?_getD,
                                        List.getElem?_eq_getElem (by omega),
                                        Option.getD_some] at this
                              · ftactic =>
                                have hjEq : j.toNat = nB := by omega
                                have hFlBExact : flB = (List.range nB).map fun c =>
                                    pbtNestedShellFlagB opBv.toNat inA
                                      (depB.getD c 0) (inShB.getD c 0) := by
                                  apply List.ext_getElem (by simp [hFlBLen])
                                  intro c hc1 _
                                  have hcn : c < nB := by omega
                                  have h1 := hFlBPref c (by omega)
                                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc1,
                                    Option.getD_some] at h1
                                  simpa using h1
                                rw [hFlBExact] at hmB; dsimp only [flagsA] at hmB
                                exact hQ 1#64 mlB (Or.inl rfl)
                                  ⟨fun _ => ⟨hopLe2, hValidA, hValidB⟩, fun _ => rfl⟩
                                  (fun _ => fperm%
                                    (sep_eq_to_pred_pbt hRm (fperm% hmB : (_ ⋆ Eq mR) mlB)))
                                  (fun h => absurd h (by decide))
                  · intro Jfb hJfb; sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have h2 : opBv.toNat = 2 :=
                          congrArg BitVec.toNat (by assumption : opBv = 2#64)
                        refine ⟨rfl, ?_⟩; dsimp [outM, pbtEvalNestedBoolOut]; simp [h2]
                      · ftactic =>
                        have hne2 : opBv.toNat ≠ 2 := fun h2 =>
                          (by assumption : opBv ≠ 2#64) (BitVec.eq_of_toNat_eq h2)
                        refine ⟨rfl, ?_⟩; dsimp [outM, pbtEvalNestedBoolOut]; simp [hne2]
                · intro Jsb hJsb; sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have h0 : opBv.toNat = 0 :=
                        congrArg BitVec.toNat (by assumption : opBv = 0#64)
                      refine ⟨rfl, ?_⟩
                      dsimp only [outM, pbtEvalNestedBoolOut, inA] at hInACases ⊢
                      simp only [h0, ↓reduceIte]
                      rcases hInACases with ha | ha <;> simp only [ha] <;> decide
                    · ftactic =>
                      have hne0 : opBv.toNat ≠ 0 := fun h0 =>
                        (by assumption : opBv ≠ 0#64) (BitVec.eq_of_toNat_eq h0)
                      refine ⟨rfl, ?_⟩; dsimp only [outM, pbtEvalNestedBoolOut, inA]
                      simp only [hne0, ↓reduceIte]
              · intro Jsa hJsa; sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have h1 : opBv.toNat = 1 :=
                      congrArg BitVec.toNat (by assumption : opBv = 1#64)
                    refine ⟨rfl, ?_⟩; dsimp only [outM, pbtEvalNestedBoolOut, inB]
                    simp only [h1, ↓reduceIte]
                  · ftactic =>
                    have hne1 : opBv.toNat ≠ 1 := fun h1 =>
                      (by assumption : opBv ≠ 1#64) (BitVec.eq_of_toNat_eq h1)
                    refine ⟨rfl, ?_⟩
                    dsimp only [outM, pbtEvalNestedBoolOut, inB] at hInBCases ⊢
                    simp only [hne1, ↓reduceIte]
                    rcases hInBCases with hb | hb <;> simp only [hb] <;> decide
            · intro Jr hJr; sym =>
                fsteps_nogrp
                · ftactic =>
                  have h0 : opBv.toNat = 0 := congrArg BitVec.toNat (by assumption : opBv = 0#64)
                  refine ⟨rfl, ?_⟩
                  dsimp only [outM, pbtEvalNestedBoolOut, pbtBoolOpNat, inA, inB] at *
                  simp only [h0, ↓reduceIte]
                  rcases hInACases with ha | ha <;> rcases hInBCases with hb | hb <;>
                    simp only [ha, hb] <;> decide
                · ftactic =>
                  have hne0 : opBv.toNat ≠ 0 := fun h0 =>
                    (by assumption : opBv ≠ 0#64) (BitVec.eq_of_toNat_eq h0)
                  apply wp_join_group (ts := [i64]) (P := fun (inResBv, ()) mlR => m = mlR ∧
                    inResBv = BitVec.ofNat 64 outM.inResult)
                  · rintro _Jr2 ⟨inResBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                    sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
                  · intro Jr2 hJr2; sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have h1 : opBv.toNat = 1 :=
                          congrArg BitVec.toNat (by assumption : opBv = 1#64)
                        refine ⟨rfl, ?_⟩
                        dsimp only [outM, pbtEvalNestedBoolOut, pbtBoolOpNat, inA, inB] at *
                        simp only [h1, ↓reduceIte]
                        rcases hInACases with ha | ha <;> rcases hInBCases with hb | hb <;>
                          simp only [ha, hb] <;> decide
                      · ftactic =>
                        have hne1 : opBv.toNat ≠ 1 := fun h1 =>
                          (by assumption : opBv ≠ 1#64) (BitVec.eq_of_toNat_eq h1)
                        refine ⟨rfl, ?_⟩
                        dsimp only [outM, pbtEvalNestedBoolOut, pbtBoolOpNat, inA, inB] at *
                        simp only [hne0, hne1, ↓reduceIte]
                        rcases hInACases with ha | ha <;> rcases hInBCases with hb | hb <;>
                          simp only [ha, hb] <;> decide

/-! ## 5. `#assert_std3` Guards (`100%` of Public Theorems) -/

#assert_std3 brep_pbt_validate_nesting_input_wp
#assert_std3 brep_pbt_build_nesting_tree_wp
#assert_std3 brep_pbt_eval_forest_parity_wp
#assert_std3 brep_pbt_eval_nested_bool_mask_wp

end LeanQbe.T.Examples.BRep.Proofs
