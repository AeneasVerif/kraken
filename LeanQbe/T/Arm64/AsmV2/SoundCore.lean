module

public import LeanQbe.T.Arm64.AsmV2.Encode

/-!
# Core Bitfield, `DecodeBitMasks`, and `ByteArray` Soundness (`SoundCore`)

Constructive, strictly `<= std3` (ZERO `bv_decide`, ZERO `native_decide`, ZERO `sorry`) core
lemmas shared by `LeanQbe.T.Arm64.AsmV2.Sound`:
1. Checkable `<regdiagram>` well-formedness & 17-group pairwise disjointness (`decide`).
2. Generic `packWord` / `extractFields` / `decodeWord` inversion (`decodeWord_packWord`).
3. ARMv8-A `DecodeBitMasks` logical-immediate inverse (`decodeBitMask_encodeLogicalImm`).
4. `ByteArray` little-endian `UInt32` / `UInt64` push & readback lemmas.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.AsmV2

open Kraken.AArch64

/-! ## 1. Pure-`Nat` Checkable Row Well-Formedness & Pairwise Disjointness -/

/-- Kernel-fast bit test using pure `Nat` primitives (`div`/`mod`/`pow`). -/
@[expose] public def bitAt (x k : Nat) : Bool :=
  (x / 2 ^ k) % 2 == 1

private theorem bitAt_eq_testBit (x k : Nat) : bitAt x k = x.testBit k := by
  simp only [bitAt, Nat.testBit_eq_decide_div_mod_eq]
  cases h : decide ((x / 2 ^ k) % 2 = 1) <;> simp_all

private theorem bitAt_toNat_eq_getLsbD (w : BitVec 32) {i : Nat} (hi : i < 32) :
    bitAt w.toNat i = w.getLsbD i := by
  rw [bitAt_eq_testBit, BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]

/-- Two 32-bit `(mask, val)` patterns disagree on at least one mutually-fixed bit `k < 32`. -/
@[expose] public def patternsDisjointB (m1 v1 m2 v2 : Nat) : Bool :=
  (List.range 32).any fun k => bitAt m1 k && bitAt m2 k && (bitAt v1 k != bitAt v2 k)

/-- Pattern `(rMask, rVal)` refines group prefix `(gMask, gVal)` on every group-fixed bit. -/
@[expose] public def refinesB (gMask gVal rMask rVal : Nat) : Bool :=
  (List.range 32).all fun k => !bitAt gMask k || (bitAt rMask k && (bitAt rVal k == bitAt gVal k))

/-- Check that every slot in `slots` fits in `0..31`, is disjoint from `fixedMask`, pairwise
disjoint from all other slots, and has unique `FieldName`s. -/
@[expose] public def slotsWfB (fixedMask : Nat) : List FieldSlot → Bool
  | [] => true
  | s :: rest =>
    (0 < s.len) && (s.lo + s.len ≤ 32) &&
    ((List.range s.len).all fun j => !bitAt fixedMask (s.lo + j)) &&
    (rest.all fun s' =>
      decide (s.name ≠ s'.name) && (s.lo + s.len ≤ s'.lo || s'.lo + s'.len ≤ s.lo)) &&
    slotsWfB fixedMask rest

/-- Check full `<regdiagram>` well-formedness for a single `ArmXmlRow`. -/
@[expose] public def rowWfB (r : ArmXmlRow) : Bool :=
  ((List.range 32).all fun k => !bitAt r.fixedVal.toNat k || bitAt r.fixedMask.toNat k) &&
  slotsWfB r.fixedMask.toNat r.fields

/-- Check pairwise disjointness of a list of `(mask, val)` pairs. -/
public def pairwiseDisjointB {α : Type} (m v : α → Nat) : List α → Bool
  | [] => true
  | x :: xs =>
    xs.all (fun y => patternsDisjointB (m x) (v x) (m y) (v y)) && pairwiseDisjointB m v xs

/-- Group-partitioned disjointness check across all 19 groups and 173 rows (`armXmlGroups`). -/
public def allGroupsDisjointB : Bool :=
  pairwiseDisjointB (fun g => g.grpMask.toNat) (fun g => g.grpVal.toNat) armXmlGroups &&
  armXmlGroups.all fun g =>
    g.rows.all (fun r =>
      refinesB g.grpMask.toNat g.grpVal.toNat r.fixedMask.toNat r.fixedVal.toNat) &&
    pairwiseDisjointB (fun r => r.fixedMask.toNat) (fun r => r.fixedVal.toNat) g.rows

/-! ### `O(1)` Bitmask Fast-Path Checkers for `decide` -/

private theorem exists_testBit_lt {n : Nat} :
    ∀ {x : Nat}, x < 2 ^ n → x ≠ 0 → ∃ k, k < n ∧ x.testBit k = true := by
  induction n with
  | zero =>
    intro x hx hne
    exact absurd (Nat.lt_one_iff.mp hx) hne
  | succ m ih =>
    intro x hx hne
    by_cases h0 : x.testBit 0 = true
    · exact ⟨0, Nat.zero_lt_succ m, h0⟩
    · have hmod : x % 2 = 0 := by
        have htb := Nat.testBit_zero x
        cases hm : x % 2 with
        | zero => rfl
        | succ r =>
          have hlt2 := Nat.mod_lt x (by decide : 0 < 2)
          rw [hm] at hlt2
          have hr : r = 0 := Nat.lt_one_iff.mp (Nat.lt_of_succ_lt_succ hlt2)
          subst hr
          rw [hm] at htb
          exact absurd htb h0
      have hdiv_lt : x / 2 < 2 ^ m := by
        rw [Nat.pow_succ] at hx
        exact Nat.div_lt_of_lt_mul (Nat.mul_comm (2 ^ m) 2 ▸ hx)
      have hdiv_ne : x / 2 ≠ 0 := fun h => hne (by
        have heq := Nat.div_add_mod x 2
        rw [h, hmod] at heq
        exact heq.symm)
      obtain ⟨k, hk, htk⟩ := ih hdiv_lt hdiv_ne
      refine ⟨k + 1, Nat.succ_lt_succ hk, ?_⟩
      rw [Nat.testBit_succ]
      exact htk

private theorem land_lt_of_left {a b n : Nat} (ha : a < n) : a &&& b < n :=
  Nat.lt_of_le_of_lt (Nat.and_le_left (n := a) (m := b)) ha

private noncomputable def patternsDisjointFast (m1 v1 m2 v2 : Nat) : Bool :=
  (m1 &&& m2 &&& (v1 ^^^ v2)) != 0

private theorem patternsDisjointB_of_fast {m1 v1 m2 v2 : Nat} (hm1 : m1 < 2 ^ 32)
    (h : patternsDisjointFast m1 v1 m2 v2 = true) :
    patternsDisjointB m1 v1 m2 v2 = true := by
  have hne : m1 &&& m2 &&& (v1 ^^^ v2) ≠ 0 := bne_iff_ne.mp h
  have hlt : m1 &&& m2 &&& (v1 ^^^ v2) < 2 ^ 32 := land_lt_of_left (land_lt_of_left hm1)
  obtain ⟨k, hk, htb⟩ := exists_testBit_lt hlt hne
  simp only [Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true] at htb
  rw [patternsDisjointB, List.any_eq_true]
  refine ⟨k, List.mem_range.mpr hk, ?_⟩
  simp only [bitAt_eq_testBit, htb.1.1, htb.1.2, Bool.and_self, Bool.true_and, bne_iff_ne]
  intro heq
  have hx := htb.2
  rw [heq, Bool.xor_self] at hx
  exact Bool.false_ne_true hx

private noncomputable def refinesFast (gMask gVal rMask rVal : Nat) : Bool :=
  (gMask &&& rMask == gMask) && ((gMask &&& rVal) == (gMask &&& gVal))

private theorem refinesB_of_fast {gMask gVal rMask rVal : Nat}
    (h : refinesFast gMask gVal rMask rVal = true) :
    refinesB gMask gVal rMask rVal = true := by
  simp only [refinesFast, Bool.and_eq_true, beq_iff_eq] at h
  rw [refinesB, List.all_eq_true]
  intro k _
  simp only [bitAt_eq_testBit]
  cases hg : gMask.testBit k
  · rfl
  · have hm := congrArg (fun x => x.testBit k) h.1
    have hv := congrArg (fun x => x.testBit k) h.2
    simp only [Nat.testBit_and, hg, Bool.true_and] at hm hv
    simp [hm, hv]

private noncomputable def slotsWfFast (fixedMask : Nat) : List FieldSlot → Bool
  | [] => true
  | s :: rest =>
    (0 < s.len) && (s.lo + s.len ≤ 32) &&
    ((fixedMask &&& (((1 <<< s.len) - 1) <<< s.lo)) == 0) &&
    (rest.all fun s' =>
      decide (s.name ≠ s'.name) && (s.lo + s.len ≤ s'.lo || s'.lo + s'.len ≤ s.lo)) &&
    slotsWfFast fixedMask rest

private theorem slotsWfB_of_fast (fixedMask : Nat) :
    ∀ {fs : List FieldSlot}, slotsWfFast fixedMask fs = true → slotsWfB fixedMask fs = true
  | [], _ => rfl
  | s :: rest, h => by
    simp only [slotsWfFast, Bool.and_eq_true, beq_iff_eq] at h
    simp only [slotsWfB, Bool.and_eq_true, h.1.1.1.1, h.1.1.1.2, h.1.2,
      slotsWfB_of_fast fixedMask h.2, and_true, true_and]
    rw [List.all_eq_true]
    intro j hj
    have hjlt : j < s.len := List.mem_range.mp hj
    have h0 := congrArg (fun x => x.testBit (s.lo + j)) h.1.1.2
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at h0
    have hge : s.lo ≤ s.lo + j := Nat.le_add_right _ _
    have hsub : s.lo + j - s.lo = j := Nat.add_sub_cancel_left _ _
    have hmask : ((1 <<< s.len) - 1).testBit j = true := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hjlt]
    simp only [hge, decide_true, hsub, hmask, Bool.and_true] at h0
    rw [bitAt_eq_testBit, h0]
    rfl

private noncomputable def rowWfFast (r : ArmXmlRow) : Bool :=
  (r.fixedVal.toNat &&& r.fixedMask.toNat == r.fixedVal.toNat) &&
  slotsWfFast r.fixedMask.toNat r.fields

private theorem rowWfB_of_fast {r : ArmXmlRow} (h : rowWfFast r = true) : rowWfB r = true := by
  simp only [rowWfFast, Bool.and_eq_true, beq_iff_eq] at h
  simp only [rowWfB, Bool.and_eq_true, slotsWfB_of_fast _ h.2, and_true]
  rw [List.all_eq_true]
  intro k _
  simp only [bitAt_eq_testBit]
  cases hv : r.fixedVal.toNat.testBit k
  · rfl
  · have hm := congrArg (fun x => x.testBit k) h.1
    simp only [Nat.testBit_and, hv, Bool.true_and] at hm
    simp [hm]

private noncomputable def pairwiseDisjointFast {α : Type} (m v : α → BitVec 32) : List α → Bool
  | [] => true
  | x :: xs =>
    xs.all (fun y => patternsDisjointFast (m x).toNat (v x).toNat (m y).toNat (v y).toNat) &&
    pairwiseDisjointFast m v xs

private theorem pairwiseDisjointB_of_fast {α : Type} (m v : α → BitVec 32) :
    ∀ (xs : List α), pairwiseDisjointFast m v xs = true →
      pairwiseDisjointB (fun x => (m x).toNat) (fun x => (v x).toNat) xs = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [pairwiseDisjointFast, Bool.and_eq_true, List.all_eq_true] at h
    simp only [pairwiseDisjointB, Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun y hy => patternsDisjointB_of_fast (m x).isLt (h.1 y hy),
      pairwiseDisjointB_of_fast m v xs h.2⟩

private noncomputable def allGroupsDisjointFast : Bool :=
  pairwiseDisjointFast ArmXmlGroup.grpMask ArmXmlGroup.grpVal armXmlGroups &&
  armXmlGroups.all fun g =>
    g.rows.all (fun r =>
      refinesFast g.grpMask.toNat g.grpVal.toNat r.fixedMask.toNat r.fixedVal.toNat) &&
    pairwiseDisjointFast ArmXmlRow.fixedMask ArmXmlRow.fixedVal g.rows

/-- All 173 scalar Arm XML rows are well-formed (`decide`, `<= std3`). -/
public theorem armXmlGroups_rows_wf :
    armXmlGroups.all (fun g => g.rows.all rowWfB) = true := by
  have hfast : armXmlGroups.all (fun g => g.rows.all rowWfFast) = true := by decide
  rw [List.all_eq_true] at hfast ⊢
  intro g hg
  have hgr := hfast g hg
  rw [List.all_eq_true] at hgr ⊢
  exact fun r hr => rowWfB_of_fast (hgr r hr)

/-- All 19 encoding groups and all 173 rows are mutually disjoint (`decide`, `<= std3`). -/
public theorem armXmlGroups_disjoint : allGroupsDisjointB = true := by
  have hfast : allGroupsDisjointFast = true := by decide
  simp only [allGroupsDisjointFast, Bool.and_eq_true, List.all_eq_true] at hfast
  simp only [allGroupsDisjointB, Bool.and_eq_true, List.all_eq_true]
  refine ⟨pairwiseDisjointB_of_fast _ _ armXmlGroups hfast.1, fun g hg => ?_⟩
  have h := hfast.2 g hg
  exact ⟨fun r hr => refinesB_of_fast (h.1 r hr),
    pairwiseDisjointB_of_fast _ _ g.rows h.2⟩

private theorem rowWfB_of_mem {r : ArmXmlRow} (h : r ∈ armXmlTable) : rowWfB r = true := by
  have hall := armXmlGroups_rows_wf
  rw [armXmlTable, List.mem_flatMap] at h
  rcases h with ⟨g, hg, hr⟩
  rw [List.all_eq_true] at hall
  have hgr := hall g hg
  rw [List.all_eq_true] at hgr
  exact hgr r hr

private theorem patternsDisjoint_sound {m1 v1 m2 v2 : BitVec 32}
    (hd : patternsDisjointB m1.toNat v1.toNat m2.toNat v2.toNat = true) (w : BitVec 32) :
    ¬((w &&& m1) = v1 ∧ (w &&& m2) = v2) := by
  intro ⟨h1, h2⟩
  rw [patternsDisjointB, List.any_eq_true] at hd
  rcases hd with ⟨k, hk, hbits⟩
  rw [List.mem_range] at hk
  simp only [Bool.and_eq_true, bne_iff_ne] at hbits
  rcases hbits with ⟨⟨hm1, hm2⟩, hne⟩
  rw [bitAt_toNat_eq_getLsbD m1 hk] at hm1
  rw [bitAt_toNat_eq_getLsbD m2 hk] at hm2
  rw [bitAt_toNat_eq_getLsbD v1 hk, bitAt_toNat_eq_getLsbD v2 hk] at hne
  have e1 := congrArg (fun x => x.getLsbD k) h1
  have e2 := congrArg (fun x => x.getLsbD k) h2
  simp only [BitVec.getLsbD_and, hm1, hm2, Bool.and_true] at e1 e2
  exact hne (e1.symm.trans e2)

private theorem patternsDisjoint_of_refines {g1 g2 : ArmXmlGroup} {r1 r2 : ArmXmlRow}
    (hd : patternsDisjointB g1.grpMask.toNat g1.grpVal.toNat g2.grpMask.toNat g2.grpVal.toNat =
      true)
    (h1 : refinesB g1.grpMask.toNat g1.grpVal.toNat r1.fixedMask.toNat r1.fixedVal.toNat = true)
    (h2 : refinesB g2.grpMask.toNat g2.grpVal.toNat r2.fixedMask.toNat r2.fixedVal.toNat = true) :
    patternsDisjointB r1.fixedMask.toNat r1.fixedVal.toNat r2.fixedMask.toNat r2.fixedVal.toNat =
      true := by
  rw [patternsDisjointB, List.any_eq_true] at hd ⊢
  rcases hd with ⟨k, hk, hbits⟩
  rw [refinesB, List.all_eq_true] at h1 h2
  have hr1 := h1 k hk
  have hr2 := h2 k hk
  simp only [Bool.and_eq_true, bne_iff_ne] at hbits
  rcases hbits with ⟨⟨hm1, hm2⟩, hne⟩
  simp only [hm1, hm2, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hr1 hr2
  refine ⟨k, hk, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, hr1.1, hr2.1, hr1.2, hr2.2]
  exact ⟨⟨trivial, trivial⟩, hne⟩

private theorem pairwise_of_pairwiseDisjointB {α : Type} {m v : α → BitVec 32} :
    ∀ (xs : List α), pairwiseDisjointB (fun x => (m x).toNat) (fun x => (v x).toNat) xs = true →
      xs.Pairwise (fun x y =>
        patternsDisjointB (m x).toNat (v x).toNat (m y).toNat (v y).toNat = true)
  | [], _ => .nil
  | x :: xs, h => by
    simp only [pairwiseDisjointB, Bool.and_eq_true, List.all_eq_true] at h
    exact .cons h.1 (pairwise_of_pairwiseDisjointB xs h.2)

private theorem pairwise_flatMap_disjoint :
    ∀ (gs : List ArmXmlGroup),
      gs.Pairwise (fun g1 g2 =>
        patternsDisjointB g1.grpMask.toNat g1.grpVal.toNat g2.grpMask.toNat g2.grpVal.toNat =
          true) →
      (∀ g ∈ gs,
        (∀ r ∈ g.rows,
          refinesB g.grpMask.toNat g.grpVal.toNat r.fixedMask.toNat r.fixedVal.toNat = true) ∧
        g.rows.Pairwise (fun r1 r2 =>
          patternsDisjointB r1.fixedMask.toNat r1.fixedVal.toNat
            r2.fixedMask.toNat r2.fixedVal.toNat = true)) →
      (gs.flatMap ArmXmlGroup.rows).Pairwise (fun r1 r2 =>
        ∀ w : BitVec 32, ¬(matchFixed r1 w = true ∧ matchFixed r2 w = true))
  | [], _, _ => .nil
  | g :: gs, hgp, hgall => by
    simp only [List.flatMap_cons]
    cases hgp with
    | cons hg_other hgs_p =>
      have hg := hgall g List.mem_cons_self
      have hrest := pairwise_flatMap_disjoint gs hgs_p
        (fun g' hg' => hgall g' (List.mem_cons_of_mem g hg'))
      rw [List.pairwise_append]
      refine ⟨?_, hrest, ?_⟩
      · exact hg.2.imp fun hd w ⟨hm1, hm2⟩ => by
          rw [matchFixed, beq_iff_eq] at hm1 hm2
          exact patternsDisjoint_sound hd w ⟨hm1, hm2⟩
      · intro r1 hr1 r2 hr2 w ⟨hm1, hm2⟩
        rw [List.mem_flatMap] at hr2
        rcases hr2 with ⟨g2, hg2, hr2'⟩
        have hdisj := patternsDisjoint_of_refines (hg_other g2 hg2) (hg.1 r1 hr1)
          ((hgall g2 (List.mem_cons_of_mem g hg2)).1 r2 hr2')
        rw [matchFixed, beq_iff_eq] at hm1 hm2
        exact patternsDisjoint_sound hdisj w ⟨hm1, hm2⟩

public theorem armXmlTable_pairwise_disjoint :
    armXmlTable.Pairwise (fun r1 r2 =>
      ∀ w : BitVec 32, ¬(matchFixed r1 w = true ∧ matchFixed r2 w = true)) := by
  have hall := armXmlGroups_disjoint
  simp only [allGroupsDisjointB, Bool.and_eq_true, List.all_eq_true] at hall
  refine pairwise_flatMap_disjoint armXmlGroups
    (pairwise_of_pairwiseDisjointB armXmlGroups hall.1) ?_
  intro g hg
  have h := hall.2 g hg
  exact ⟨h.1, pairwise_of_pairwiseDisjointB g.rows h.2⟩

private theorem find?_unique_of_pairwise {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {x : α},
      xs.Pairwise (fun a b => ¬(p a = true ∧ p b = true)) →
      x ∈ xs → p x = true → xs.find? p = some x
  | [], _, _, hmem, _ => nomatch hmem
  | a :: xs, x, hp, hmem, hpx => by
    cases hp with
    | cons ha hxs =>
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · simp [List.find?, hpx]
      · have hpa : p a = false := by
          cases h : p a
          · rfl
          · exact False.elim (ha x hmem' ⟨h, hpx⟩)
        simp [List.find?, hpa]
        exact find?_unique_of_pairwise hxs hmem' hpx

/-! ## 2. Generic `packWord` / `extractFields` / `decodeWord` Inversion -/

/-- All field values supplied in `env` fit within their slot widths in `row`. -/
@[expose] public def valsFit (row : ArmXmlRow) (env : FieldEnv) : Prop :=
  ∀ s ∈ row.fields, env.fget s.name < 2 ^ s.len

private theorem getLsbD_shift_ofNat_mod (v lo len i : Nat) (hi : i < 32) :
    (BitVec.ofNat 32 (v % 2 ^ len) <<< lo).getLsbD i =
      if lo ≤ i ∧ i < lo + len then (v % 2 ^ len).testBit (i - lo) else false := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hge : lo ≤ i
  · have hlt32 : i - lo < 32 := Nat.lt_of_le_of_lt (Nat.sub_le i lo) hi
    have hnotlt : ¬ i < lo := Nat.not_lt.mpr hge
    by_cases hlt : i < lo + len
    · have hsublt : i - lo < len := Nat.sub_lt_left_of_lt_add hge (Nat.add_comm lo len ▸ hlt)
      simp only [hi, decide_true, hge, hlt, and_self, ↓reduceIte, Bool.true_and,
        BitVec.getLsbD_ofNat, hlt32, Nat.testBit_mod_two_pow, hnotlt, decide_false,
        Bool.not_false, hsublt]
    · have hsubnlt : ¬ i - lo < len := fun h =>
        hlt (Nat.add_sub_of_le hge ▸ Nat.add_lt_add_left h lo)
      simp only [hi, decide_true, hge, hlt, and_false, ↓reduceIte, Bool.true_and,
        BitVec.getLsbD_ofNat, hlt32, Nat.testBit_mod_two_pow, hnotlt, decide_false,
        Bool.not_false, hsubnlt, Bool.false_and]
  · have hilt : i < lo := Nat.lt_of_not_ge hge
    simp only [hge, false_and, ↓reduceIte, hilt, decide_true, Bool.not_true,
      Bool.and_false, Bool.false_and]

private theorem getLsbD_packFields_outside :
    ∀ (fields : List FieldSlot) (env : FieldEnv) (acc : BitVec 32) (i : Nat),
      i < 32 →
      (∀ s ∈ fields, ¬(s.lo ≤ i ∧ i < s.lo + s.len)) →
      (packFields fields env acc).getLsbD i = acc.getLsbD i
  | [], _, _, _, _, _ => rfl
  | s :: rest, env, acc, i, hi, hout => by
    unfold packFields
    rw [getLsbD_packFields_outside rest env _ i hi
      (fun s' hs' => hout s' (List.mem_cons_of_mem s hs'))]
    rw [BitVec.getLsbD_or, getLsbD_shift_ofNat_mod _ s.lo s.len i hi]
    simp only [hout s List.mem_cons_self, ↓reduceIte, Bool.or_false]

private theorem disjoint_slot_not_mem {a b : FieldSlot} {j : Nat} (hj : j < b.len)
    (hdisj : a.lo + a.len ≤ b.lo ∨ b.lo + b.len ≤ a.lo) :
    ¬(a.lo ≤ b.lo + j ∧ b.lo + j < a.lo + a.len) := fun ⟨h1, h2⟩ =>
  match hdisj with
  | .inl hle => Nat.not_lt.mpr (Nat.le_trans hle (Nat.le_add_right _ _)) h2
  | .inr hle => Nat.not_lt.mpr (Nat.le_trans hle h1) (Nat.add_lt_add_left hj b.lo)

private theorem getLsbD_packFields_inside :
    ∀ (fields : List FieldSlot) (env : FieldEnv) (acc : BitVec 32) (s : FieldSlot) (j : Nat),
      s ∈ fields → j < s.len →
      (∀ s' ∈ fields, s'.lo + s'.len ≤ 32) →
      fields.Pairwise (fun a b => a.lo + a.len ≤ b.lo ∨ b.lo + b.len ≤ a.lo) →
      acc.getLsbD (s.lo + j) = false →
      (packFields fields env acc).getLsbD (s.lo + j) = (env.fget s.name % 2 ^ s.len).testBit j
  | [], _, _, _, _, hmem, _, _, _, _ => nomatch hmem
  | a :: rest, env, acc, s, j, hmem, hj, hfit, hp, hacc0 => by
    cases hp with
    | cons ha hrest =>
      have hi32 : s.lo + j < 32 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj s.lo) (hfit s hmem)
      unfold packFields
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · rw [getLsbD_packFields_outside rest env _ (s.lo + j) hi32]
        · rw [BitVec.getLsbD_or, hacc0, Bool.false_or,
            getLsbD_shift_ofNat_mod _ s.lo s.len (s.lo + j) hi32]
          simp only [Nat.le_add_right, Nat.add_lt_add_left hj s.lo, and_self, ↓reduceIte,
            Nat.add_sub_cancel_left]
        · intro s' hs'
          exact disjoint_slot_not_mem hj (ha s' hs').symm
      · have hnot := disjoint_slot_not_mem hj (ha s hmem')
        have hacc' : (acc ||| (BitVec.ofNat 32 (env.fget a.name % 2 ^ a.len) <<< a.lo)).getLsbD
            (s.lo + j) = false := by
          rw [BitVec.getLsbD_or, hacc0, Bool.false_or,
            getLsbD_shift_ofNat_mod _ a.lo a.len (s.lo + j) hi32]
          simp only [hnot, ↓reduceIte]
        exact getLsbD_packFields_inside rest env _ s j hmem' hj
          (fun s' hs' => hfit s' (List.mem_cons_of_mem a hs')) hrest hacc'

private theorem slotsWfB_extract {fm : Nat} :
    ∀ {fs : List FieldSlot}, slotsWfB fm fs = true →
      (∀ s ∈ fs, s.lo + s.len ≤ 32) ∧
      (∀ s ∈ fs, ∀ j < s.len, bitAt fm (s.lo + j) = false) ∧
      fs.Pairwise (fun a b => a.lo + a.len ≤ b.lo ∨ b.lo + b.len ≤ a.lo) ∧
      (fs.map FieldSlot.name).Nodup
  | [], _ => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), List.Pairwise.nil, List.nodup_nil⟩
  | s :: rest, h => by
    simp only [slotsWfB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨_, hsle⟩, hfm⟩, hother⟩, hrest⟩
    have ihr := slotsWfB_extract hrest
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s' hs'
      rcases List.mem_cons.mp hs' with rfl | hs''
      · exact hsle
      · exact ihr.1 s' hs''
    · intro s' hs' j hj
      rcases List.mem_cons.mp hs' with rfl | hs''
      · exact hfm j (List.mem_range.mpr hj)
      · exact ihr.2.1 s' hs'' j hj
    · exact .cons (fun s' hs' => (hother s' hs').2) ihr.2.2.1
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ihr.2.2.2⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨s', hs', hneq⟩
      exact (hother s' hs').1 hneq.symm

private theorem matchFixed_packWord {row : ArmXmlRow} (hwf : rowWfB row = true) (env : FieldEnv) :
    matchFixed row (packWord row env) = true := by
  simp only [rowWfB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hwf
  have hslots := slotsWfB_extract hwf.2
  rw [matchFixed, beq_iff_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  cases hm : row.fixedMask.getLsbD i
  · rw [Bool.and_false]
    have hvi := hwf.1 i (List.mem_range.mpr hi)
    rw [bitAt_toNat_eq_getLsbD row.fixedVal hi, bitAt_toNat_eq_getLsbD row.fixedMask hi, hm] at hvi
    cases hvi with
    | inl h0 => exact h0.symm
    | inr h1 => exact absurd h1 (by decide)
  · rw [Bool.and_true]
    rw [packWord, getLsbD_packFields_outside row.fields env row.fixedVal i hi]
    intro s hs ⟨hlo, hhi⟩
    have hsublt : i - s.lo < s.len := Nat.sub_lt_left_of_lt_add hlo (Nat.add_comm s.lo s.len ▸ hhi)
    have hbit := hslots.2.1 s hs (i - s.lo) hsublt
    rw [Nat.add_sub_of_le hlo, bitAt_toNat_eq_getLsbD row.fixedMask hi, hm] at hbit
    exact absurd hbit (by decide)

private theorem extractFields_packWord {row : ArmXmlRow} (hwf : rowWfB row = true)
    {env : FieldEnv} (hfit : valsFit row env) :
    extractFields row (packWord row env) = row.fields.map (fun s => (s.name, env.fget s.name)) := by
  simp only [rowWfB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hwf
  have hslots := slotsWfB_extract hwf.2
  unfold extractFields
  apply List.map_congr_left
  intro s hs
  congr 1
  have hlt := hfit s hs
  have hbv : (packWord row env).extractLsb' s.lo s.len = BitVec.ofNat s.len (env.fget s.name) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat]
    simp only [hj, decide_true, Bool.true_and]
    have hval0 : row.fixedVal.getLsbD (s.lo + j) = false := by
      have hi32 : s.lo + j < 32 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj s.lo) (hslots.1 s hs)
      have hfm0 := hslots.2.1 s hs j hj
      have hvi := hwf.1 (s.lo + j) (List.mem_range.mpr hi32)
      rw [bitAt_toNat_eq_getLsbD row.fixedMask hi32] at hfm0 hvi
      rw [bitAt_toNat_eq_getLsbD row.fixedVal hi32] at hvi
      rw [hfm0] at hvi
      cases hvi with
      | inl h0 => exact h0
      | inr h1 => exact absurd h1 (by decide)
    rw [packWord, getLsbD_packFields_inside row.fields env row.fixedVal s j hs hj
      hslots.1 hslots.2.2.1 hval0, Nat.mod_eq_of_lt hlt]
  rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem map_fget_eq_self :
    ∀ (fs : List FieldSlot) (env : FieldEnv),
      (fs.map FieldSlot.name).Nodup →
      env.map Prod.fst = fs.map FieldSlot.name →
      fs.map (fun s => (s.name, env.fget s.name)) = env
  | [], [], _, _ => rfl
  | _ :: _, [], _, h => nomatch h
  | [], _ :: _, _, h => nomatch h
  | s :: fs, (k, v) :: env, hnd, hkeys => by
    simp only [List.map_cons, List.cons.injEq] at hkeys
    rcases hkeys with ⟨rfl, hrest⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, FieldEnv.fget, ↓reduceIte, List.cons.injEq, true_and]
    have hcong : fs.map (fun s' =>
          (s'.name, if s.name = s'.name then v else FieldEnv.fget env s'.name)) =
        fs.map (fun s' => (s'.name, FieldEnv.fget env s'.name)) := by
      apply List.map_congr_left
      intro s' hs'
      have hne : s.name ≠ s'.name := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hs')
      simp [hne]
    rw [hcong]
    exact map_fget_eq_self fs env hnd.2 hrest

/-- Master generic inversion theorem: packing any Arm XML row with in-range fields satisfying its
side-condition decodes back uniquely under `ArmXmlSpec.decodeWord`. -/
public theorem decodeWord_packWord (row : ArmXmlRow) (env : FieldEnv)
    (hmem : row ∈ armXmlTable)
    (hkeys : env.map Prod.fst = row.fields.map FieldSlot.name)
    (hfit : valsFit row env)
    (hcond : evalCond row.cond env = true) :
    decodeWord (packWord row env) =
      some { encId := row.encId, op := row.op, width := row.width, vals := env } := by
  have hwf := rowWfB_of_mem hmem
  have hslots := slotsWfB_extract (Bool.and_eq_true _ _ |>.mp hwf).2
  have hext : extractFields row (packWord row env) = env := by
    rw [extractFields_packWord hwf hfit]
    exact map_fget_eq_self row.fields env hslots.2.2.2 hkeys
  have hmatch : matchRow row (packWord row env) = true := by
    rw [matchRow, Bool.and_eq_true]
    exact ⟨matchFixed_packWord hwf env, by rw [hext]; exact hcond⟩
  have hpair : armXmlTable.Pairwise (fun r1 r2 =>
      ¬(matchRow r1 (packWord row env) = true ∧ matchRow r2 (packWord row env) = true)) :=
    armXmlTable_pairwise_disjoint.imp fun h ⟨h1, h2⟩ => by
      simp only [matchRow, Bool.and_eq_true] at h1 h2
      exact h (packWord row env) ⟨h1.1, h2.1⟩
  have hfind := find?_unique_of_pairwise hpair hmem hmatch
  simp only [decodeWord, hfind, Option.map_some, mkDecoded, hext]

/-- Inductive alignment and bit-width fit between a row's slots and a supplied `FieldEnv`. -/
public inductive SlotsFit : List FieldSlot → FieldEnv → Prop where
  | nil : SlotsFit [] []
  | cons {s : FieldSlot} {k : FieldName} {v : Nat} {fs : List FieldSlot} {env : FieldEnv} :
      s.name = k → v < 2 ^ s.len → SlotsFit fs env → SlotsFit (s :: fs) ((k, v) :: env)

private theorem valsFit_of_slotsFit {fs : List FieldSlot} {env : FieldEnv}
    (hnd : (fs.map FieldSlot.name).Nodup) (h2 : SlotsFit fs env) :
    env.map Prod.fst = fs.map FieldSlot.name ∧ ∀ s ∈ fs, env.fget s.name < 2 ^ s.len := by
  induction h2 with
  | nil => exact ⟨rfl, fun _ h => nomatch h⟩
  | @cons s k v fs' env' hname hlt _ ih =>
    subst hname
    rw [List.map_cons, List.nodup_cons] at hnd
    have ⟨hkeys, hfit⟩ := ih hnd.2
    refine ⟨by simp [hkeys], fun s' hs' => ?_⟩
    rcases List.mem_cons.mp hs' with rfl | hs''
    · simp [FieldEnv.fget, hlt]
    · have hne : s.name ≠ s'.name := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hs'')
      simp only [FieldEnv.fget, hne, ↓reduceIte]
      exact hfit s' hs''

public theorem decodeWord_packWord_row {row : ArmXmlRow} {env : FieldEnv}
    (hmem : row ∈ armXmlTable) (h2 : SlotsFit row.fields env)
    (hcond : evalCond row.cond env = true) :
    decodeWord (packWord row env) =
      some { encId := row.encId, op := row.op, width := row.width, vals := env } := by
  have hwf := rowWfB_of_mem hmem
  have hslots := slotsWfB_extract (Bool.and_eq_true _ _ |>.mp hwf).2
  have ⟨hkeys, hfit⟩ := valsFit_of_slotsFit hslots.2.2.2 h2
  exact decodeWord_packWord row env hmem hkeys hfit hcond

/-! ## 3. ARMv8-A `DecodeBitMasks` Inverse (`<= std3`) -/

private theorem decodeBitMask_encodeLogicalElem (w : RegWidth) (vNat : Nat) :
    ∀ (sizes : List Nat) (n : BitVec 1) (immr imms : BitVec 6),
      encodeLogicalElem w vNat sizes = some (n, immr, imms) →
      decodeBitMask w n immr imms = some (BitVec.ofNat 64 vNat)
  | [], _, _, _, h => nomatch h
  | e :: rest, n, immr, imms, h => by
    dsimp only [encodeLogicalElem] at h
    by_cases hskip : (vNat != repeatElemNat w.bits e (vNat &&& (1 <<< e - 1)) ||
        (vNat &&& (1 <<< e - 1)) == 0 || (vNat &&& (1 <<< e - 1)) == (1 <<< e - 1)) = true
    · simp only [hskip, ↓reduceIte] at h
      exact decodeBitMask_encodeLogicalElem w vNat rest n immr imms h
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at h
      let pat := vNat &&& (1 <<< e - 1)
      let r := (if pat &&& 1 == 0 then e - ctzStep pat e
        else e - bitLenStep ((1 <<< e - 1) ^^^ pat) e) % e
      let d := bitLenStep (rorNat pat e ((e - r) % e)) e
      let sBits := (0x3f ^^^ ((2 * e - 1) &&& 0x3f)) ||| (d - 1)
      by_cases hdec : (decodeBitMask w (if e == 64 then 1#1 else 0#1)
          (BitVec.ofNat 6 r) (BitVec.ofNat 6 sBits) == some (BitVec.ofNat 64 vNat)) = true
      · dsimp only [pat, r, d, sBits] at hdec
        simp only [hdec, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact beq_iff_eq.mp hdec
      · dsimp only [pat, r, d, sBits] at hdec
        simp only [hdec, Bool.false_eq_true, ↓reduceIte] at h
        exact decodeBitMask_encodeLogicalElem w vNat rest n immr imms h

/-- Canonical `encodeLogicalImm` is a right inverse of `decodeBitMask`. -/
public theorem decodeBitMask_encodeLogicalImm (w : RegWidth) (v : BitVec 64)
    (n : BitVec 1) (immr imms : BitVec 6)
    (h : encodeLogicalImm w v = some (n, immr, imms)) :
    decodeBitMask w n immr imms = some v := by
  dsimp only [encodeLogicalImm] at h
  split at h
  · cases h
  · split at h
    · cases h
    · have hdb := decodeBitMask_encodeLogicalElem w v.toNat _ n immr imms h
      simpa [BitVec.ofNat_toNat] using hdb

public theorem encodeLogicalImm_w32_n_zero (v : BitVec 64) (n : BitVec 1) (immr imms : BitVec 6)
    (h : encodeLogicalImm .W32 v = some (n, immr, imms)) : n = 0#1 := by
  have hd := decodeBitMask_encodeLogicalImm .W32 v n immr imms h
  have hlt : n.toNat < 2 := n.isLt
  match hn : n.toNat with
  | 0 => exact BitVec.eq_of_toNat_eq hn
  | 1 =>
    have h1 : n = 1#1 := BitVec.eq_of_toNat_eq hn
    subst h1
    have hw : (RegWidth.W32 == RegWidth.W32) = true := rfl
    simp [decodeBitMask, hw] at hd
  | k + 2 =>
    rw [hn] at hlt
    exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_left 2 k))

/-! ## 5. `ByteArray` Little-Endian Readback & 2-Pass `assembleArm64` Soundness -/

private theorem byteAt_push_lt (bs : ByteArray) (b : UInt8) {i : Nat}
    (hi : i < bs.size) : byteAt (bs.push b) i = byteAt bs i := by
  have hlt : i < (bs.push b).size := by rw [ByteArray.size_push]; exact Nat.lt_succ_of_lt hi
  simp only [byteAt, hlt, hi, ↓reduceDIte]; congr 1; exact Array.getElem_push_lt hi

private theorem byteAt_push_eq (bs : ByteArray) (b : UInt8) :
    byteAt (bs.push b) bs.size = b.toNat := by
  have hlt : bs.size < (bs.push b).size := by rw [ByteArray.size_push]; exact Nat.lt_succ_self _
  simp only [byteAt, hlt, ↓reduceDIte]; congr 1; exact Array.getElem_push_eq

private theorem readU32LE_push_lt (bs : ByteArray) (b : UInt8) {off : Nat} (h : off + 4 ≤ bs.size) :
    readU32LE (bs.push b) off = readU32LE bs off := by
  simp only [readU32LE]
  have h3 : off + 3 < bs.size := Nat.lt_of_succ_le h
  have h2 : off + 2 < bs.size := Nat.lt_of_succ_lt h3
  have h1 : off + 1 < bs.size := Nat.lt_of_succ_lt h2
  have h0 : off < bs.size := Nat.lt_of_succ_lt h1
  rw [byteAt_push_lt bs b h0, byteAt_push_lt bs b h1,
    byteAt_push_lt bs b h2, byteAt_push_lt bs b h3]

public theorem readU32LE_pushU32LE_lt (bs : ByteArray) (w : BitVec 32) {off : Nat}
    (h : off + 4 ≤ bs.size) : readU32LE (pushU32LE bs w) off = readU32LE bs off := by
  unfold pushU32LE
  dsimp only
  let b0 := UInt8.ofNat (w.toNat &&& 0xff)
  let b1 := UInt8.ofNat ((w.toNat >>> 8) &&& 0xff)
  let b2 := UInt8.ofNat ((w.toNat >>> 16) &&& 0xff)
  let b3 := UInt8.ofNat ((w.toNat >>> 24) &&& 0xff)
  let s1 := bs.push b0
  let s2 := s1.push b1
  let s3 := s2.push b2
  have h1 : off + 4 ≤ s1.size := by rw [ByteArray.size_push]; exact Nat.le_succ_of_le h
  have h2 : off + 4 ≤ s2.size := by rw [ByteArray.size_push]; exact Nat.le_succ_of_le h1
  have h3 : off + 4 ≤ s3.size := by rw [ByteArray.size_push]; exact Nat.le_succ_of_le h2
  change readU32LE (s3.push b3) off = readU32LE bs off
  rw [readU32LE_push_lt s3 b3 h3, readU32LE_push_lt s2 b2 h2,
    readU32LE_push_lt s1 b1 h1, readU32LE_push_lt bs b0 h]

public theorem size_pushU32LE (bs : ByteArray) (w : BitVec 32) :
    (pushU32LE bs w).size = bs.size + 4 := by simp [pushU32LE, ByteArray.size_push]

public theorem size_pushU64LE (bs : ByteArray) (v : UInt64) :
    (pushU64LE bs v).size = bs.size + 8 := by simp [pushU64LE, size_pushU32LE]

public theorem size_pushNops (n : Nat) (bs : ByteArray) :
    (pushNops n bs).size = bs.size + 4 * n := by
  induction n generalizing bs with
  | zero => simp [pushNops]
  | succ k ih =>
    simp only [pushNops]
    rw [ih, size_pushU32LE, Nat.mul_succ, Nat.add_assoc, Nat.add_comm 4 (4 * k)]

public theorem size_emitPool (vals : List UInt64) (bs : ByteArray) :
    (emitPool vals bs).size = bs.size + 8 * vals.length := by
  induction vals generalizing bs with
  | nil => simp [emitPool]
  | cons _ _ ih =>
    simp only [emitPool, List.length_cons]
    rw [ih, size_pushU64LE, Nat.mul_succ, Nat.add_assoc, Nat.add_comm 8 (8 * _)]

private theorem mod256_testBit (x i : Nat) :
    (x % 256).testBit i = (decide (i < 8) && x.testBit i) := by
  rw [(Nat.and_two_pow_sub_one_eq_mod x 8).symm, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 8 <;> simp [hi]

private theorem testBit_shift_mod256 (x k i : Nat) (hlo : k ≤ i) (hhi : i < k + 8) :
    ((x >>> k) % 256).testBit (i - k) = x.testBit i := by
  rw [mod256_testBit, Nat.testBit_shiftRight,
    decide_eq_true (Nat.sub_lt_left_of_lt_add hlo (Nat.add_comm k 8 ▸ hhi)),
    Bool.true_and, Nat.add_sub_of_le hlo]

private theorem testBit_mod256_ge {x i : Nat} (hi : 8 ≤ i) : (x % 256).testBit i = false := by
  rw [mod256_testBit, decide_eq_false (Nat.not_lt.mpr hi), Bool.false_and]

private theorem lane_false_of_lt {x k i : Nat} (hlt : i < k) :
    (decide (k ≤ i) && ((x >>> k) % 256).testBit (i - k)) = false := by
  rw [decide_eq_false (Nat.not_le.mpr hlt), Bool.false_and]

private theorem lane_false_of_ge {x k i : Nat} (hge : k + 8 ≤ i) :
    (decide (k ≤ i) && ((x >>> k) % 256).testBit (i - k)) = false := by
  rw [testBit_mod256_ge (Nat.le_sub_of_add_le' (Nat.add_comm k 8 ▸ hge)), Bool.and_false]

private theorem lane_eq_of_in {x k i : Nat} (hlo : k ≤ i) (hhi : i < k + 8) :
    (decide (k ≤ i) && ((x >>> k) % 256).testBit (i - k)) = x.testBit i := by
  rw [decide_eq_true hlo, Bool.true_and, testBit_shift_mod256 x k i hlo hhi]

private theorem reassemble_u32_nat (n : Nat) :
    BitVec.ofNat 32
      (((UInt8.ofNat (n &&& 0xff)).toNat) |||
       (((UInt8.ofNat ((n >>> 8) &&& 0xff)).toNat) <<< 8) |||
       (((UInt8.ofNat ((n >>> 16) &&& 0xff)).toNat) <<< 16) |||
       (((UInt8.ofNat ((n >>> 24) &&& 0xff)).toNat) <<< 24)) = BitVec.ofNat 32 n := by
  have hff : ∀ x : Nat, (x &&& 0xff) % 2 ^ 8 = x % 256 := fun x => by
    rw [show (0xff : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (2 ^ 8 : Nat) = 256 from rfl, Nat.mod_mod]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, UInt8.toNat_ofNat',
    Nat.testBit_or, Nat.testBit_shiftLeft, hff]
  rcases Nat.lt_or_ge i 8 with h8 | h8
  · rw [mod256_testBit, decide_eq_true h8, Bool.true_and,
      lane_false_of_lt h8, lane_false_of_lt (Nat.lt_trans h8 (by decide)),
      lane_false_of_lt (Nat.lt_trans h8 (by decide))]
    simp only [Bool.or_false]
  · rcases Nat.lt_or_ge i 16 with h16 | h16
    · rw [testBit_mod256_ge h8, lane_eq_of_in h8 h16,
        lane_false_of_lt h16, lane_false_of_lt (Nat.lt_trans h16 (by decide))]
      simp only [Bool.false_or, Bool.or_false]
    · rcases Nat.lt_or_ge i 24 with h24 | h24
      · rw [testBit_mod256_ge h8, lane_false_of_ge h16,
          lane_eq_of_in h16 h24, lane_false_of_lt h24]
        simp only [Bool.false_or, Bool.or_false]
      · rw [testBit_mod256_ge h8, lane_false_of_ge h16,
          lane_false_of_ge h24, lane_eq_of_in h24 hi]
        simp only [Bool.false_or]

public theorem readU32LE_pushU32LE_eq (bs : ByteArray) (w : BitVec 32) :
    readU32LE (pushU32LE bs w) bs.size = w := by
  unfold pushU32LE readU32LE
  dsimp only
  let b0 := UInt8.ofNat (w.toNat &&& 0xff)
  let b1 := UInt8.ofNat ((w.toNat >>> 8) &&& 0xff)
  let b2 := UInt8.ofNat ((w.toNat >>> 16) &&& 0xff)
  let b3 := UInt8.ofNat ((w.toNat >>> 24) &&& 0xff)
  let s1 := bs.push b0
  let s2 := s1.push b1
  let s3 := s2.push b2
  let s4 := s3.push b3
  have hs1 : s1.size = bs.size + 1 := ByteArray.size_push
  have hs2 : s2.size = bs.size + 2 := ByteArray.size_push.trans (congrArg (· + 1) hs1)
  have hs3 : s3.size = bs.size + 3 := ByteArray.size_push.trans (congrArg (· + 1) hs2)
  have h0 : byteAt s4 bs.size = b0.toNat := by
    rw [byteAt_push_lt s3 b3 (hs3 ▸ Nat.lt_add_of_pos_right (by decide)),
      byteAt_push_lt s2 b2 (hs2 ▸ Nat.lt_add_of_pos_right (by decide)),
      byteAt_push_lt s1 b1 (hs1 ▸ Nat.lt_succ_self _), byteAt_push_eq]
  have h1 : byteAt s4 (bs.size + 1) = b1.toNat := by
    rw [byteAt_push_lt s3 b3 (hs3 ▸ Nat.add_lt_add_left (by decide : 1 < 3) _),
      byteAt_push_lt s2 b2 (hs2 ▸ Nat.add_lt_add_left (by decide : 1 < 2) _),
      ← hs1, byteAt_push_eq]
  have h2 : byteAt s4 (bs.size + 2) = b2.toNat := by
    rw [byteAt_push_lt s3 b3 (hs3 ▸ Nat.add_lt_add_left (by decide : 2 < 3) _),
      ← hs2, byteAt_push_eq]
  have h3 : byteAt s4 (bs.size + 3) = b3.toNat := by
    rw [← hs3, byteAt_push_eq]
  change BitVec.ofNat 32
    (byteAt s4 bs.size ||| (byteAt s4 (bs.size + 1) <<< 8) |||
     (byteAt s4 (bs.size + 2) <<< 16) ||| (byteAt s4 (bs.size + 3) <<< 24)) = w
  rw [h0, h1, h2, h3]
  dsimp only [b0, b1, b2, b3]
  rw [reassemble_u32_nat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

public theorem readU32LE_pushNops_lt (n : Nat) (bs : ByteArray) {off : Nat}
    (h : off + 4 ≤ bs.size) : readU32LE (pushNops n bs) off = readU32LE bs off := by
  induction n generalizing bs with
  | zero => rfl
  | succ k ih =>
    simp only [pushNops]
    rw [ih _ (by rw [size_pushU32LE]; exact Nat.le_trans h (Nat.le_add_right _ 4)),
      readU32LE_pushU32LE_lt bs nopWord h]

public theorem readU32LE_pushNops_slot (n : Nat) (bs : ByteArray) {k : Nat} (hk : k < n) :
    readU32LE (pushNops n bs) (bs.size + 4 * k) = nopWord := by
  induction n generalizing bs k with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
    simp only [pushNops]
    cases k with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero,
        readU32LE_pushNops_lt m _ (Nat.le_of_eq (size_pushU32LE bs nopWord).symm),
        readU32LE_pushU32LE_eq]
    | succ k' =>
      have hsz : bs.size + 4 * (k' + 1) = (pushU32LE bs nopWord).size + 4 * k' := by
        rw [size_pushU32LE, Nat.mul_succ, Nat.add_assoc, Nat.add_comm 4 (4 * k')]
      rw [hsz]
      exact ih (pushU32LE bs nopWord) (Nat.lt_of_succ_lt_succ hk)

private theorem readU32LE_pushU64LE_lt (bs : ByteArray) (v : UInt64) {off : Nat}
    (h : off + 4 ≤ bs.size) : readU32LE (pushU64LE bs v) off = readU32LE bs off := by
  unfold pushU64LE
  rw [readU32LE_pushU32LE_lt _ _
      (by rw [size_pushU32LE]; exact Nat.le_trans h (Nat.le_add_right _ 4)),
    readU32LE_pushU32LE_lt _ _ h]

public theorem readU32LE_emitPool_lt (vals : List UInt64) (bs : ByteArray) {off : Nat}
    (h : off + 4 ≤ bs.size) : readU32LE (emitPool vals bs) off = readU32LE bs off := by
  induction vals generalizing bs with
  | nil => rfl
  | cons v rest ih =>
    simp only [emitPool]
    rw [ih _ (by rw [size_pushU64LE]; exact Nat.le_trans h (Nat.le_add_right _ 8)),
      readU32LE_pushU64LE_lt bs v h]

private theorem readU64LE_pushU64LE_lt (bs : ByteArray) (v : UInt64) {off : Nat}
    (h : off + 8 ≤ bs.size) : readU64LE (pushU64LE bs v) off = readU64LE bs off := by
  unfold readU64LE
  have h1 : off + 4 ≤ bs.size := Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 8) off) h
  have h2 : off + 4 + 4 ≤ bs.size := Nat.add_assoc off 4 4 ▸ h
  rw [readU32LE_pushU64LE_lt bs v h1, readU32LE_pushU64LE_lt bs v h2]

private theorem readU64LE_pushU64LE_eq (bs : ByteArray) (v : UInt64) :
    readU64LE (pushU64LE bs v) bs.size = v := by
  unfold pushU64LE readU64LE
  rw [readU32LE_pushU32LE_lt _ _ (Nat.le_of_eq (size_pushU32LE bs _).symm),
    readU32LE_pushU32LE_eq]
  have h4 : bs.size + 4 = (pushU32LE bs (BitVec.ofNat 32 (v.toNat &&& 0xffffffff))).size :=
    (size_pushU32LE bs _).symm
  rw [h4, readU32LE_pushU32LE_eq]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (BitVec.ofNat 64 _).getLsbD i = v.toBitVec.getLsbD i
  simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    BitVec.toNat_ofNat, Nat.testBit_or, Nat.testBit_shiftLeft,
    show (0xffffffff : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod, Nat.testBit_mod_two_pow]
  rw [Nat.testBit_shiftRight,
    show v.toBitVec.getLsbD i = v.toNat.testBit i from by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, UInt64.toNat_toBitVec]]
  by_cases h32 : i < 32
  · simp only [h32, decide_true, Bool.true_and, Nat.not_le.mpr h32, decide_false,
      Bool.false_and, Bool.or_false]
  · have hge : 32 ≤ i := Nat.le_of_not_lt h32
    have hsublt : i - 32 < 32 := Nat.sub_lt_left_of_lt_add hge hi
    simp only [h32, decide_false, Bool.false_and, Bool.false_or, hge, decide_true,
      Bool.true_and, hsublt, Nat.add_sub_of_le hge]

private theorem readU64LE_emitPool_lt (vals : List UInt64) (bs : ByteArray) {off : Nat}
    (h : off + 8 ≤ bs.size) : readU64LE (emitPool vals bs) off = readU64LE bs off := by
  induction vals generalizing bs with
  | nil => rfl
  | cons v rest ih =>
    simp only [emitPool]
    rw [ih _ (by rw [size_pushU64LE]; exact Nat.le_trans h (Nat.le_add_right _ 8)),
      readU64LE_pushU64LE_lt bs v h]

public theorem readU64LE_emitPool_slot (vals : List UInt64) (bs : ByteArray)
    (s : Nat) (hs : s < vals.length) :
    readU64LE (emitPool vals bs) (bs.size + 8 * s) = vals[s] := by
  induction vals generalizing bs s with
  | nil => exact absurd hs (Nat.not_lt_zero _)
  | cons v rest ih =>
    simp only [emitPool]
    cases s with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero,
        readU64LE_emitPool_lt rest _ (Nat.le_of_eq (size_pushU64LE bs v).symm),
        readU64LE_pushU64LE_eq]
      rfl
    | succ s' =>
      have hsz : bs.size + 8 * (s' + 1) = (pushU64LE bs v).size + 8 * s' := by
        rw [size_pushU64LE, Nat.mul_succ, Nat.add_assoc, Nat.add_comm 8 (8 * s')]
      rw [hsz]
      exact ih (pushU64LE bs v) s' (Nat.lt_of_succ_lt_succ hs)

/-! ## 3b. Encoding Field & Immediate Helper Lemmas -/

private theorem mem_of_getElem? {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : x ∈ xs := List.mem_of_getElem? h

public theorem groupForOp_mem (op : ArmXmlOp) : groupForOp op ∈ armXmlGroups := by
  have m0 : grpAddSubImm ∈ armXmlGroups := mem_of_getElem? (i := 0) rfl
  have m1 : grpLogImm ∈ armXmlGroups := mem_of_getElem? (i := 1) rfl
  have m2 : grpMoveWide ∈ armXmlGroups := mem_of_getElem? (i := 2) rfl
  have m3 : grpBitfieldExtr ∈ armXmlGroups := mem_of_getElem? (i := 3) rfl
  have m4 : grpPcRel ∈ armXmlGroups := mem_of_getElem? (i := 4) rfl
  have m5 : grpBranchSys ∈ armXmlGroups := mem_of_getElem? (i := 5) rfl
  have m6 : grpLoadLit ∈ armXmlGroups := mem_of_getElem? (i := 6) rfl
  have m7 : grpLdStPair ∈ armXmlGroups := mem_of_getElem? (i := 7) rfl
  have m8 : grpLdStPos ∈ armXmlGroups := mem_of_getElem? (i := 8) rfl
  have m9 : grpLdStReg ∈ armXmlGroups := mem_of_getElem? (i := 9) rfl
  have m10 : grpLdStUnscaled ∈ armXmlGroups := mem_of_getElem? (i := 10) rfl
  have m11 : grpAddSubReg ∈ armXmlGroups := mem_of_getElem? (i := 11) rfl
  have m12 : grpLogShift ∈ armXmlGroups := mem_of_getElem? (i := 12) rfl
  have m13 : grpAddSubCarry ∈ armXmlGroups := mem_of_getElem? (i := 13) rfl
  have m14 : grpCondCmp ∈ armXmlGroups := mem_of_getElem? (i := 14) rfl
  have m15 : grpCondSel ∈ armXmlGroups := mem_of_getElem? (i := 15) rfl
  have m16 : grpDp2Src ∈ armXmlGroups := mem_of_getElem? (i := 16) rfl
  have m17 : grpDp1Src ∈ armXmlGroups := mem_of_getElem? (i := 17) rfl
  have m18 : grpDp3Src ∈ armXmlGroups := mem_of_getElem? (i := 18) rfl
  cases op with
  | addImm | addsImm | subImm | subsImm => exact m0
  | andImm | orrImm | eorImm | andsImm => exact m1
  | movn | movz | movk => exact m2
  | sbfm | ubfm | extr => exact m3
  | adr | adrp => exact m4
  | b | bl | bCond | cbz | cbnz | tbz | tbnz | br | blr | ret | nop => exact m5
  | ldrLit | ldrswLit => exact m6
  | ldp | ldpPre | ldpPost | stp | stpPre | stpPost => exact m7
  | strbPos | ldrbPos | ldrsbPos | strhPos | ldrhPos | ldrshPos
  | strPos | ldrPos | ldrswPos | prfmPos => exact m8
  | strbReg | ldrbReg | ldrsbReg | strhReg | ldrhReg | ldrshReg
  | strReg | ldrReg | ldrswReg | prfmReg => exact m9
  | sturb | ldurb | ldursb | sturh | ldurh | ldursh | stur | ldur | ldursw => exact m10
  | addExt | addsExt | subExt | subsExt | addSh | addsSh | subSh | subsSh => exact m11
  | andSh | orrSh | ornSh | eorSh | andsSh => exact m12
  | adcs | sbcs => exact m13
  | ccmpReg | ccmpImm | ccmnImm => exact m14
  | csel | csinc | csinv | csneg => exact m15
  | udiv | sdiv | lslv | lsrv | asrv | rorv => exact m16
  | rbit | rev16 | rev | clz | cls => exact m17
  | madd | msub | smaddl | umaddl | smulh | umulh => exact m18

public theorem findRow_mem {op : ArmXmlOp} {w : RegWidth} {row : ArmXmlRow}
    (h : findRow op w = some row) : row ∈ armXmlTable := by
  rw [armXmlTable, List.mem_flatMap]
  exact ⟨groupForOp op, groupForOp_mem op, List.mem_of_find?_eq_some h⟩

public theorem xRegCode_lt31 (r : XReg) : xRegCode r < 31 := by cases r <;> decide
public theorem regSpCode_lt32 {w} (r : RegOrSp w) : regSpCode r < 32 := by
  cases r with
  | low x _ =>
    cases x with
    | reg r => exact Nat.lt_succ_of_lt (xRegCode_lt31 r)
    | SP => exact (by decide : 31 < 32)
public theorem regZrCode_lt32 {w} (r : RegOrZr w) : regZrCode r < 32 := by
  cases r with
  | low x _ =>
    cases x with
    | reg r => exact Nat.lt_succ_of_lt (xRegCode_lt31 r)
    | XZR => exact (by decide : 31 < 32)
public theorem condCode_lt16 (c : CondCode) : condCode c < 16 := by cases c <;> decide
public theorem immShiftCode_lt2 (s : ImmShift) : immShiftCode s < 2 := by cases s <;> decide
public theorem shiftTypeCode_lt4 (s : ShiftType) : shiftTypeCode s < 4 := by cases s <;> decide
public theorem extendTypeCode_lt8 (t : ExtendType) : extendTypeCode t < 8 := by cases t <;> decide
public theorem extendAmtCode_le4 (a : ExtendAmount) : extendAmtCode a ≤ 4 := by cases a <;> decide
public theorem memExtendTypeCode_mem (t : MemExtendType) :
    memExtendTypeCode t < 8 ∧
    (memExtendTypeCode t == 2 || memExtendTypeCode t == 3 ||
     memExtendTypeCode t == 6 || memExtendTypeCode t == 7) = true := by
  cases t <;> decide

public theorem movShiftCode_lt {w : RegWidth} (s : MovShift w) :
    match w with | .W32 => movShiftCode s < 2 | .W64 => movShiftCode s < 4 := by
  cases w <;> cases s <;> decide

public theorem regWidth_eq_of_beq {a b : RegWidth} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem int_half_mul_two (k : Nat) :
    (((2 * k : Nat) : Int) / 2 = (k : Int)) ∧ (((2 * k : Nat) : Int) + 1) / 2 = (k : Int) := by
  refine ⟨?_, ?_⟩
  · rw [show (2 : Int) = ((2 : Nat) : Int) from rfl, ← Int.natCast_ediv,
      Nat.mul_div_right k (by decide)]
  · rw [show ((2 * k : Nat) : Int) + 1 = ((2 * k + 1 : Nat) : Int) from rfl,
      show (2 : Int) = ((2 : Nat) : Int) from rfl, ← Int.natCast_ediv,
      Nat.mul_add_div (by decide), Nat.add_zero]

public theorem checkSignedBits_sound {name : String} {bits : Nat} {val : Int} {raw : Nat}
    (hbits : 1 ≤ bits ∧ bits ≤ 64)
    (h : checkSignedBits name bits val = .ok raw) :
    raw < 2 ^ bits ∧ ((BitVec.ofNat bits raw).signExtend 64).toInt = val := by
  unfold checkSignedBits at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i hok
    simp only [Except.ok.injEq] at h
    subst h
    refine ⟨(BitVec.ofInt bits val).isLt, ?_⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.ofNat_eq_natCast] at hok
    have hpow : (1 <<< (bits - 1) : Nat) = 2 ^ (bits - 1) := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [hpow] at hok
    rw [BitVec.toInt_signExtend_of_le hbits.2, BitVec.toInt_ofInt]
    have h2nat : 2 ^ bits = 2 * 2 ^ (bits - 1) := by
      cases bits with
      | zero => exact absurd hbits.1 (by decide)
      | succ k => rw [Nat.succ_sub_one, Nat.pow_succ, Nat.mul_comm]
    have ⟨hd1, hd2⟩ := int_half_mul_two (2 ^ (bits - 1))
    have hpos : 0 < 2 ^ (bits - 1) := Nat.two_pow_pos _
    have hhi_lt : val < ((2 ^ (bits - 1) : Nat) : Int) := by
      have hle : val ≤ ((2 ^ (bits - 1) - 1 : Nat) : Int) := Int.not_lt.mp hok.2
      have hlt1 : ((2 ^ (bits - 1) - 1 : Nat) : Int) < ((2 ^ (bits - 1) : Nat) : Int) :=
        Int.ofNat_lt.mpr (Nat.sub_lt hpos (by decide))
      exact Int.lt_of_le_of_lt hle hlt1
    have hlo' : -(((2 ^ bits : Nat) : Int) / 2) ≤ val := by
      rw [h2nat, hd1]; exact Int.not_lt.mp hok.1
    have hhi' : val < (((2 ^ bits : Nat) : Int) + 1) / 2 := by
      rw [h2nat, hd2]; exact hhi_lt
    exact Int.bmod_eq_of_le hlo' hhi'

public theorem checkWordOffset_sound {name : String} {bits : Nat} {delta : Int} {raw : Nat}
    (hbits : 1 ≤ bits ∧ bits ≤ 64)
    (h : checkWordOffset name bits delta = .ok raw) :
    raw < 2 ^ bits ∧ signedWordDelta bits raw = delta := by
  unfold checkWordOffset at h
  simp only [bind, Except.bind] at h
  by_cases hmod : (delta % 4 != 0) = true
  · simp [hmod] at h
  · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at h
    have hrem : delta % 4 = 0 := by
      cases hq : delta % 4 == 0
      · simp [bne, hq] at hmod
      · exact beq_iff_eq.mp hq
    have ⟨hlt, hto⟩ := checkSignedBits_sound hbits h
    refine ⟨hlt, ?_⟩
    unfold signedWordDelta
    rw [hto]
    have hdiv := Int.mul_ediv_add_emod delta 4
    rw [hrem, Int.add_zero] at hdiv
    exact (Int.mul_comm _ 4).trans hdiv

private theorem int_add_sub_cancel_eq (pc tgtPc : Nat) {d : Int}
    (h : d = (tgtPc : Int) - (pc : Int)) :
    (pc : Int) + d = (tgtPc : Int) := by
  rw [h, Int.add_comm, Int.sub_add_cancel]

public theorem resolveTarget_sound {name : String} {bits pc : Nat}
    {resolveLabel : String → Except String Int} {labels : String → Option Nat}
    (hbits : 1 ≤ bits ∧ bits ≤ 64)
    (hLbl : ∀ l d, resolveLabel l = .ok d →
      ∃ tgtPc : Nat, labels l = some tgtPc ∧ d = (tgtPc : Int) - (pc : Int))
    {tgt : ConstExpr} {raw : Nat}
    (h : resolveTarget name bits resolveLabel tgt = .ok raw) :
    raw < 2 ^ bits ∧ pcRelTargetMatches bits raw pc labels tgt := by
  cases tgt with
  | label l =>
    unfold resolveTarget at h
    simp only [bind, Except.bind] at h
    cases hr : resolveLabel l with
    | error _ => simp [hr] at h
    | ok d =>
      simp only [hr] at h
      have ⟨hlt, hd⟩ := checkWordOffset_sound hbits h
      rcases hLbl l d hr with ⟨tgtPc, hl, heq⟩
      exact ⟨hlt, tgtPc, hl, int_add_sub_cancel_eq pc tgtPc (hd.trans heq)⟩
  | int64 i =>
    have ⟨hlt, hd⟩ := checkWordOffset_sound hbits h
    exact ⟨hlt, hd⟩
  | _ => dsimp only [resolveTarget] at h; cases h

public theorem resolveLitTarget_sound {pc : Nat}
    {resolveLabel : String → Except String Int} {resolvePool : ConstExpr → Except String Int}
    {labels : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    (hLbl : ∀ l d, resolveLabel l = .ok d →
      ∃ tgtPc : Nat, labels l = some tgtPc ∧ d = (tgtPc : Int) - (pc : Int))
    (hPool : ∀ expr d, resolvePool expr = .ok d →
      ∃ v : Int, evalConstInt expr = .ok v ∧
        ∃ addr : Nat, poolAddr (UInt64.ofBitVec (BitVec.ofInt 64 v)) = some addr ∧
          d = (addr : Int) - (pc : Int))
    {lit : Literal} {raw : Nat}
    (h : resolveLitTarget resolveLabel resolvePool lit = .ok raw) :
    raw < 2 ^ 19 ∧ litTargetMatches raw pc labels poolAddr lit := by
  have h19 : 1 ≤ 19 ∧ 19 ≤ 64 := ⟨by decide, by decide⟩
  cases lit with
  | addr a =>
    unfold resolveLitTarget at h
    simp only [bind, Except.bind] at h
    cases hr : resolveLabel a.label with
    | error _ => simp [hr] at h
    | ok d =>
      simp only [hr] at h
      have ⟨hlt, hd⟩ := checkWordOffset_sound h19 h
      rcases hLbl a.label d hr with ⟨tgtPc, hl, heq⟩
      exact ⟨hlt, tgtPc, hl, int_add_sub_cancel_eq pc tgtPc (hd.trans heq)⟩
  | pool p =>
    unfold resolveLitTarget at h
    simp only [bind, Except.bind] at h
    cases hr : resolvePool p.expr with
    | error _ => simp [hr] at h
    | ok d =>
      simp only [hr] at h
      have ⟨hlt, hd⟩ := checkWordOffset_sound h19 h
      rcases hPool p.expr d hr with ⟨v, hv, addr, ha, heq⟩
      exact ⟨hlt, v, hv, addr, ha, int_add_sub_cancel_eq pc addr (hd.trans heq)⟩

public theorem resolveUImm_sound {name : String} {lim : Nat} {c : ConstExpr} {u : Nat}
    (h : resolveUImm name lim c = .ok u) :
    u < lim ∧ ∃ v, evalConstInt c = .ok v ∧ v = Int.ofNat u := by
  unfold resolveUImm at h
  simp only [bind, Except.bind] at h
  cases hc : evalConstInt c with
  | error _ => simp [hc] at h
  | ok v =>
    simp only [hc] at h
    split at h
    · simp at h
    · rename_i hok
      simp only [Except.ok.injEq] at h
      subst h
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.ofNat_eq_natCast] at hok
      have hge0 : 0 ≤ v := Int.not_lt.mp hok.1
      have hltLim : v < (lim : Int) := Int.not_le.mp hok.2
      have hvEq : Int.ofNat v.toNat = v := Int.toNat_of_nonneg hge0
      refine ⟨Int.ofNat_lt.mp (hvEq.symm ▸ hltLim), v, rfl, hvEq.symm⟩

public theorem emitRow_decode_ok {op : ArmXmlOp} {w : RegWidth} {env : FieldEnv}
    {row : ArmXmlRow} {env' : FieldEnv} {r : ArmXmlRow}
    (hf : findRow op w = some r)
    (he : emitRow op w env = .ok (row, env'))
    (h2 : SlotsFit r.fields env)
    (hcond : evalCond r.cond env = true) :
    decodeWord (packWord row env') =
      some { encId := r.encId, op := r.op, width := r.width, vals := env } := by
  unfold emitRow at he
  rw [hf] at he
  simp only [Except.ok.injEq, Prod.mk.injEq] at he
  rcases he with ⟨rfl, rfl⟩
  exact decodeWord_packWord_row (findRow_mem hf) h2 hcond

attribute [scoped grind =] readU32LE_pushU32LE_lt size_pushU32LE size_pushU64LE
  readU32LE_pushU32LE_eq

end LeanQbe.T.Arm64.AsmV2
