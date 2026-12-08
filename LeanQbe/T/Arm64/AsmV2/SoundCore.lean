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
@[expose] public def pairwiseDisjointB {α : Type} (m v : α → Nat) : List α → Bool
  | [] => true
  | x :: xs =>
    xs.all (fun y => patternsDisjointB (m x) (v x) (m y) (v y)) && pairwiseDisjointB m v xs

/-- Group-partitioned disjointness check across all 25 groups and 205 rows (`armXmlAllGroups`). -/
@[expose] public def allGroupsDisjointB : Bool :=
  pairwiseDisjointB (fun g => g.grpMask.toNat) (fun g => g.grpVal.toNat) armXmlAllGroups &&
  armXmlAllGroups.all fun g =>
    g.rows.all (fun r =>
      refinesB g.grpMask.toNat g.grpVal.toNat r.fixedMask.toNat r.fixedVal.toNat) &&
    pairwiseDisjointB (fun r => r.fixedMask.toNat) (fun r => r.fixedVal.toNat) g.rows

/-- All 205 official Arm XML rows (scalar + NEON) are well-formed (`decide`, `<= std3`). -/
public theorem armXmlAllGroups_rows_wf :
    armXmlAllGroups.all (fun g => g.rows.all rowWfB) = true := by decide

/-- All 173 scalar Arm XML rows are well-formed (`decide`, `<= std3`). -/
public theorem armXmlGroups_rows_wf :
    armXmlGroups.all (fun g => g.rows.all rowWfB) = true := by decide

/-- All 25 encoding groups and all 205 rows are mutually disjoint (`decide`, `<= std3`). -/
public theorem armXmlGroups_disjoint : allGroupsDisjointB = true := by decide

private theorem rowWfB_of_mem {r : ArmXmlRow} (h : r ∈ armXmlAllTable) : rowWfB r = true := by
  have hall := armXmlAllGroups_rows_wf
  rw [armXmlAllTable, List.mem_flatMap] at h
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
      have hg := hgall g (by simp)
      have hrest := pairwise_flatMap_disjoint gs hgs_p (fun g' hg' => hgall g' (by simp [hg']))
      rw [List.pairwise_append]
      refine ⟨?_, hrest, ?_⟩
      · exact hg.2.imp fun hd w ⟨hm1, hm2⟩ => by
          rw [matchFixed, beq_iff_eq] at hm1 hm2
          exact patternsDisjoint_sound hd w ⟨hm1, hm2⟩
      · intro r1 hr1 r2 hr2 w ⟨hm1, hm2⟩
        rw [List.mem_flatMap] at hr2
        rcases hr2 with ⟨g2, hg2, hr2'⟩
        have hdisj := patternsDisjoint_of_refines (hg_other g2 hg2) (hg.1 r1 hr1)
          ((hgall g2 (by simp [hg2])).1 r2 hr2')
        rw [matchFixed, beq_iff_eq] at hm1 hm2
        exact patternsDisjoint_sound hdisj w ⟨hm1, hm2⟩

public theorem armXmlAllTable_pairwise_disjoint :
    armXmlAllTable.Pairwise (fun r1 r2 =>
      ∀ w : BitVec 32, ¬(matchFixed r1 w = true ∧ matchFixed r2 w = true)) := by
  have hall := armXmlGroups_disjoint
  simp only [allGroupsDisjointB, Bool.and_eq_true, List.all_eq_true] at hall
  refine pairwise_flatMap_disjoint armXmlAllGroups
    (pairwise_of_pairwiseDisjointB armXmlAllGroups hall.1) ?_
  intro g hg
  have h := hall.2 g hg
  exact ⟨h.1, pairwise_of_pairwiseDisjointB g.rows h.2⟩

public theorem armXmlTable_pairwise_disjoint :
    armXmlTable.Pairwise (fun r1 r2 =>
      ∀ w : BitVec 32, ¬(matchFixed r1 w = true ∧ matchFixed r2 w = true)) := by
  have hall := armXmlAllTable_pairwise_disjoint
  have hcat : armXmlAllTable = armXmlTable ++ armXmlNeonTable := by
    simp [armXmlAllTable, armXmlAllGroups, armXmlTable, armXmlNeonTable, List.flatMap_append]
  rw [hcat] at hall
  exact (List.pairwise_append.mp hall).1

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
  · by_cases hlt : i < lo + len
    · simp only [hi, decide_true, hge, hlt, and_self, ↓reduceIte, Bool.true_and,
        BitVec.getLsbD_ofNat, show i - lo < 32 by omega, Nat.testBit_mod_two_pow]
      simp [show ¬(i < lo) by omega, show i - lo < len by omega]
    · simp only [hi, decide_true, hge, hlt, and_false, ↓reduceIte, Bool.true_and,
        BitVec.getLsbD_ofNat, show i - lo < 32 by omega, Nat.testBit_mod_two_pow]
      simp [show ¬(i < lo) by omega, show ¬(i - lo < len) by omega]
  · simp [hge, show i < lo by omega]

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
    have hsout := hout s (by simp)
    simp [hsout]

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
      have hsfit := hfit s hmem
      have hi32 : s.lo + j < 32 := by omega
      unfold packFields
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · rw [getLsbD_packFields_outside rest env _ (s.lo + j) hi32]
        · rw [BitVec.getLsbD_or, hacc0, Bool.false_or,
            getLsbD_shift_ofNat_mod _ s.lo s.len (s.lo + j) hi32]
          simp [show s.lo ≤ s.lo + j by omega, show s.lo + j < s.lo + s.len by omega]
        · intro s' hs' hcontr
          rcases ha s' hs' with hle | hle <;> omega
      · have hdisj := ha s hmem'
        have hnot : ¬(a.lo ≤ s.lo + j ∧ s.lo + j < a.lo + a.len) := by
          rcases hdisj with hle | hle <;> omega
        have hacc' : (acc ||| (BitVec.ofNat 32 (env.fget a.name % 2 ^ a.len) <<< a.lo)).getLsbD
            (s.lo + j) = false := by
          rw [BitVec.getLsbD_or, hacc0, Bool.false_or,
            getLsbD_shift_ofNat_mod _ a.lo a.len (s.lo + j) hi32]
          simp [hnot]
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
    have hbit := hslots.2.1 s hs (i - s.lo) (by omega)
    rw [show s.lo + (i - s.lo) = i by omega, bitAt_toNat_eq_getLsbD row.fixedMask hi, hm] at hbit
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
      have hsle := hslots.1 s hs
      have hfm0 := hslots.2.1 s hs j hj
      have hvi := hwf.1 (s.lo + j) (List.mem_range.mpr (by omega))
      rw [bitAt_toNat_eq_getLsbD row.fixedMask (by omega)] at hfm0 hvi
      rw [bitAt_toNat_eq_getLsbD row.fixedVal (by omega)] at hvi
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
  | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h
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
    (hmem : row ∈ armXmlAllTable)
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
  have hpair : armXmlAllTable.Pairwise (fun r1 r2 =>
      ¬(matchRow r1 (packWord row env) = true ∧ matchRow r2 (packWord row env) = true)) :=
    armXmlAllTable_pairwise_disjoint.imp fun h ⟨h1, h2⟩ => by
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
    (hmem : row ∈ armXmlAllTable) (h2 : SlotsFit row.fields env)
    (hcond : evalCond row.cond env = true) :
    decodeWord (packWord row env) =
      some { encId := row.encId, op := row.op, width := row.width, vals := env } := by
  have hwf := rowWfB_of_mem hmem
  have hslots := slotsWfB_extract (Bool.and_eq_true _ _ |>.mp hwf).2
  have ⟨hkeys, hfit⟩ := valsFit_of_slotsFit hslots.2.2.2 h2
  exact decodeWord_packWord row env hmem hkeys hfit hcond

/-! ## 3. ARMv8-A `DecodeBitMasks` Inverse (`<= std3`) -/

private theorem decodeBitMask_encodeLogicalElem (w : RegWidth) (vNat : Nat)
    (sizes : List Nat) (n : BitVec 1) (immr imms : BitVec 6)
    (h : encodeLogicalElem w vNat sizes = some (n, immr, imms)) :
    decodeBitMask w n immr imms = some (BitVec.ofNat 64 vNat) := by
  induction sizes with
  | nil => simp [encodeLogicalElem] at h
  | cons e rest ih =>
    unfold encodeLogicalElem at h
    dsimp only at h
    by_cases hskip : (vNat != repeatElemNat w.bits e (vNat &&& (1 <<< e - 1)) ||
        (vNat &&& (1 <<< e - 1)) == 0 || (vNat &&& (1 <<< e - 1)) == (1 <<< e - 1)) = true
    · simp only [hskip, ↓reduceIte] at h; exact ih h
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
        exact ih h

/-- Canonical `encodeLogicalImm` is a right inverse of `decodeBitMask`. -/
public theorem decodeBitMask_encodeLogicalImm (w : RegWidth) (v : BitVec 64)
    (n : BitVec 1) (immr imms : BitVec 6)
    (h : encodeLogicalImm w v = some (n, immr, imms)) :
    decodeBitMask w n immr imms = some v := by
  unfold encodeLogicalImm at h
  dsimp only at h
  by_cases hw32 : (w == .W32 && decide (v.toNat ≥ 2 ^ 32)) = true
  · simp only [hw32, ↓reduceIte] at h; contradiction
  · simp only [hw32, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hzero : (v.toNat == 0 || v.toNat == (1 <<< w.bits - 1)) = true
    · simp only [hzero, ↓reduceIte] at h; contradiction
    · simp only [hzero, Bool.false_eq_true, ↓reduceIte] at h
      have hdb := decodeBitMask_encodeLogicalElem w v.toNat _ n immr imms h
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
  | _ + 2 => omega

/-! ## 5. `ByteArray` Little-Endian Readback & 2-Pass `assembleArm64` Soundness -/

private theorem byteAt_push_lt (bs : ByteArray) (b : UInt8) {i : Nat}
    (hi : i < bs.size) : byteAt (bs.push b) i = byteAt bs i := by
  have hlt : i < (bs.push b).size := by rw [ByteArray.size_push]; exact Nat.lt_succ_of_lt hi
  simp only [byteAt, hlt, hi, ↓reduceDIte]; congr 1; exact Array.getElem_push_lt hi

private theorem byteAt_push_eq (bs : ByteArray) (b : UInt8) :
    byteAt (bs.push b) bs.size = b.toNat := by
  have hlt : bs.size < (bs.push b).size := by rw [ByteArray.size_push]; omega
  simp only [byteAt, hlt, ↓reduceDIte]; congr 1; exact Array.getElem_push_eq

private theorem readU32LE_push_lt (bs : ByteArray) (b : UInt8) {off : Nat} (h : off + 4 ≤ bs.size) :
    readU32LE (bs.push b) off = readU32LE bs off := by
  simp only [readU32LE]
  rw [byteAt_push_lt bs b (by omega), byteAt_push_lt bs b (by omega),
    byteAt_push_lt bs b (by omega), byteAt_push_lt bs b (by omega)]

public theorem readU32LE_pushU32LE_lt (bs : ByteArray) (w : BitVec 32) {off : Nat}
    (h : off + 4 ≤ bs.size) : readU32LE (pushU32LE bs w) off = readU32LE bs off := by
  unfold pushU32LE
  iterate 3 rw [readU32LE_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
  exact readU32LE_push_lt _ _ h

public theorem size_pushU32LE (bs : ByteArray) (w : BitVec 32) :
    (pushU32LE bs w).size = bs.size + 4 := by simp [pushU32LE, ByteArray.size_push]

public theorem size_pushU64LE (bs : ByteArray) (v : UInt64) :
    (pushU64LE bs v).size = bs.size + 8 := by simp [pushU64LE, size_pushU32LE]

public theorem size_pushNops (n : Nat) (bs : ByteArray) :
    (pushNops n bs).size = bs.size + 4 * n := by
  induction n generalizing bs with
  | zero => simp [pushNops]
  | succ k ih => simp only [pushNops]; rw [ih, size_pushU32LE]; omega

public theorem size_emitPool (vals : List UInt64) (bs : ByteArray) :
    (emitPool vals bs).size = bs.size + 8 * vals.length := by
  induction vals generalizing bs with
  | nil => simp [emitPool]
  | cons _ _ ih => simp only [emitPool, List.length_cons]; rw [ih, size_pushU64LE]; omega

private theorem mod256_testBit (x i : Nat) :
    (x % 256).testBit i = (decide (i < 8) && x.testBit i) := by
  rw [(Nat.and_two_pow_sub_one_eq_mod x 8).symm, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 8 <;> simp [hi]

private theorem testBit_shift_mod256 (x k i : Nat) (hlo : k ≤ i) (hhi : i < k + 8) :
    ((x >>> k) % 256).testBit (i - k) = x.testBit i := by
  rw [mod256_testBit, Nat.testBit_shiftRight]
  simp [show i - k < 8 by omega, show k + (i - k) = i by omega]

private theorem reassemble_u32_nat (n : Nat) :
    BitVec.ofNat 32
      (((UInt8.ofNat (n &&& 0xff)).toNat) |||
       (((UInt8.ofNat ((n >>> 8) &&& 0xff)).toNat) <<< 8) |||
       (((UInt8.ofNat ((n >>> 16) &&& 0xff)).toNat) <<< 16) |||
       (((UInt8.ofNat ((n >>> 24) &&& 0xff)).toNat) <<< 24)) = BitVec.ofNat 32 n := by
  have hff : ∀ x : Nat, (x &&& 0xff) % 2 ^ 8 = x % 256 := fun x => by
    rw [show (0xff : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (2 ^ 8 : Nat) = 256 from rfl, Nat.mod_mod]
  have h0 : ∀ x i : Nat, 8 ≤ i → (x % 256).testBit i = false := fun x i hi => by
    rw [mod256_testBit]; simp [decide_eq_false (by omega : ¬ i < 8)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, UInt8.toNat_ofNat',
    Nat.testBit_or, Nat.testBit_shiftLeft, hff]
  rcases Nat.lt_or_ge i 8 with h8 | h8
  · simp [show ¬ 8 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega,
      mod256_testBit, h8]
  · rcases Nat.lt_or_ge i 16 with h16 | h16
    · rw [h0 _ _ h8, testBit_shift_mod256 n 8 i h8 h16]
      simp [h8, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega]
    · rcases Nat.lt_or_ge i 24 with h24 | h24
      · rw [h0 _ _ h8, h0 _ _ (by omega : 8 ≤ i - 8), testBit_shift_mod256 n 16 i h16 h24]
        simp [h8, h16, show ¬ 24 ≤ i by omega]
      · rw [h0 _ _ h8, h0 _ _ (by omega : 8 ≤ i - 8), h0 _ _ (by omega : 8 ≤ i - 16),
          testBit_shift_mod256 n 24 i h24 (by omega)]
        simp [h8, h16, h24]

public theorem readU32LE_pushU32LE_eq (bs : ByteArray) (w : BitVec 32) :
    readU32LE (pushU32LE bs w) bs.size = w := by
  unfold pushU32LE readU32LE
  dsimp only
  let b0 := UInt8.ofNat (w.toNat &&& 0xff)
  let b1 := UInt8.ofNat ((w.toNat >>> 8) &&& 0xff)
  let b2 := UInt8.ofNat ((w.toNat >>> 16) &&& 0xff)
  let b3 := UInt8.ofNat ((w.toNat >>> 24) &&& 0xff)
  have h0 : byteAt ((((bs.push b0).push b1).push b2).push b3) bs.size = b0.toNat := by
    rw [byteAt_push_lt _ _ (by simp [ByteArray.size_push]; omega),
      byteAt_push_lt _ _ (by simp [ByteArray.size_push]; omega),
      byteAt_push_lt _ _ (by simp [ByteArray.size_push]), byteAt_push_eq]
  have h1 : byteAt ((((bs.push b0).push b1).push b2).push b3) (bs.size + 1) = b1.toNat := by
    rw [byteAt_push_lt _ _ (by simp [ByteArray.size_push]),
      byteAt_push_lt _ _ (by simp [ByteArray.size_push])]
    have : bs.size + 1 = (bs.push b0).size := by simp [ByteArray.size_push]
    rw [this, byteAt_push_eq]
  have h2 : byteAt ((((bs.push b0).push b1).push b2).push b3) (bs.size + 2) = b2.toNat := by
    rw [byteAt_push_lt _ _ (by simp [ByteArray.size_push])]
    have : bs.size + 2 = ((bs.push b0).push b1).size := by simp [ByteArray.size_push]
    rw [this, byteAt_push_eq]
  have h3 : byteAt ((((bs.push b0).push b1).push b2).push b3) (bs.size + 3) = b3.toNat := by
    have : bs.size + 3 = (((bs.push b0).push b1).push b2).size := by simp [ByteArray.size_push]
    rw [this, byteAt_push_eq]
  change BitVec.ofNat 32
    (byteAt ((((bs.push b0).push b1).push b2).push b3) bs.size |||
     (byteAt ((((bs.push b0).push b1).push b2).push b3) (bs.size + 1) <<< 8) |||
     (byteAt ((((bs.push b0).push b1).push b2).push b3) (bs.size + 2) <<< 16) |||
     (byteAt ((((bs.push b0).push b1).push b2).push b3) (bs.size + 3) <<< 24)) = w
  rw [h0, h1, h2, h3]
  dsimp only [b0, b1, b2, b3]
  rw [reassemble_u32_nat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

public theorem readU32LE_pushNops_lt (n : Nat) (bs : ByteArray) {off : Nat}
    (h : off + 4 ≤ bs.size) : readU32LE (pushNops n bs) off = readU32LE bs off := by
  induction n generalizing bs with
  | zero => rfl
  | succ k ih =>
    simp only [pushNops]
    rw [ih _ (by rw [size_pushU32LE]; omega), readU32LE_pushU32LE_lt bs nopWord h]

public theorem readU32LE_pushNops_slot (n : Nat) (bs : ByteArray) {k : Nat} (hk : k < n) :
    readU32LE (pushNops n bs) (bs.size + 4 * k) = nopWord := by
  induction n generalizing bs k with
  | zero => omega
  | succ m ih =>
    simp only [pushNops]
    cases k with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero, readU32LE_pushNops_lt m _ (by rw [size_pushU32LE]; omega),
        readU32LE_pushU32LE_eq]
    | succ k' =>
      have hsz : bs.size + 4 * (k' + 1) = (pushU32LE bs nopWord).size + 4 * k' := by
        rw [size_pushU32LE]; omega
      rw [hsz]; exact ih (pushU32LE bs nopWord) (by omega)

private theorem readU32LE_pushU64LE_lt (bs : ByteArray) (v : UInt64) {off : Nat}
    (h : off + 4 ≤ bs.size) : readU32LE (pushU64LE bs v) off = readU32LE bs off := by
  unfold pushU64LE
  rw [readU32LE_pushU32LE_lt _ _ (by rw [size_pushU32LE]; omega), readU32LE_pushU32LE_lt _ _ h]

public theorem readU32LE_emitPool_lt (vals : List UInt64) (bs : ByteArray) {off : Nat}
    (h : off + 4 ≤ bs.size) : readU32LE (emitPool vals bs) off = readU32LE bs off := by
  induction vals generalizing bs with
  | nil => rfl
  | cons v rest ih =>
    simp only [emitPool]
    rw [ih _ (by rw [size_pushU64LE]; omega), readU32LE_pushU64LE_lt bs v h]

private theorem readU64LE_pushU64LE_lt (bs : ByteArray) (v : UInt64) {off : Nat}
    (h : off + 8 ≤ bs.size) : readU64LE (pushU64LE bs v) off = readU64LE bs off := by
  unfold readU64LE
  rw [readU32LE_pushU64LE_lt bs v (by omega), readU32LE_pushU64LE_lt bs v (by omega)]

private theorem readU64LE_pushU64LE_eq (bs : ByteArray) (v : UInt64) :
    readU64LE (pushU64LE bs v) bs.size = v := by
  unfold pushU64LE readU64LE
  rw [readU32LE_pushU32LE_lt _ _ (by rw [size_pushU32LE]; omega), readU32LE_pushU32LE_eq]
  have h4 : bs.size + 4 = (pushU32LE bs (BitVec.ofNat 32 (v.toNat &&& 0xffffffff))).size := by
    rw [size_pushU32LE]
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
  · simp [h32, show ¬ 32 ≤ i by omega]
  · simp [h32, show 32 ≤ i by omega, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]

private theorem readU64LE_emitPool_lt (vals : List UInt64) (bs : ByteArray) {off : Nat}
    (h : off + 8 ≤ bs.size) : readU64LE (emitPool vals bs) off = readU64LE bs off := by
  induction vals generalizing bs with
  | nil => rfl
  | cons v rest ih =>
    simp only [emitPool]
    rw [ih _ (by rw [size_pushU64LE]; omega), readU64LE_pushU64LE_lt bs v h]

public theorem readU64LE_emitPool_slot (vals : List UInt64) (bs : ByteArray)
    (s : Nat) (hs : s < vals.length) :
    readU64LE (emitPool vals bs) (bs.size + 8 * s) = vals[s] := by
  induction vals generalizing bs s with
  | nil => simp at hs
  | cons v rest ih =>
    simp only [emitPool]
    cases s with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero, readU64LE_emitPool_lt rest _ (by rw [size_pushU64LE]; omega),
        readU64LE_pushU64LE_eq]
      rfl
    | succ s' =>
      have hsz : bs.size + 8 * (s' + 1) = (pushU64LE bs v).size + 8 * s' := by
        rw [size_pushU64LE]; omega
      rw [hsz]; exact ih (pushU64LE bs v) s' (by simp at hs; omega)

/-! ## 3b. Encoding Field & Immediate Helper Lemmas -/

public theorem groupForOp_mem (op : ArmXmlOp) : groupForOp op ∈ armXmlAllGroups := by
  cases op <;> (dsimp only [groupForOp]; simp [armXmlAllGroups, armXmlGroups, armXmlNeonGroups])

public theorem findRow_mem {op : ArmXmlOp} {w : RegWidth} {row : ArmXmlRow}
    (h : findRow op w = some row) : row ∈ armXmlAllTable := by
  rw [armXmlAllTable, List.mem_flatMap]
  exact ⟨groupForOp op, groupForOp_mem op, List.mem_of_find?_eq_some h⟩

public theorem vRegCode_lt32 (v : VReg) : vRegCode v < 32 := by cases v <;> decide

public theorem xRegCode_lt31 (r : XReg) : xRegCode r < 31 := by cases r <;> decide
public theorem regSpCode_lt32 {w} (r : RegOrSp w) : regSpCode r < 32 := by
  cases r with
  | low x _ =>
    cases x with
    | reg r => have := xRegCode_lt31 r; simp [regSpCode, xRegOrSpCode]; omega
    | SP => simp [regSpCode, xRegOrSpCode]
public theorem regZrCode_lt32 {w} (r : RegOrZr w) : regZrCode r < 32 := by
  cases r with
  | low x _ =>
    cases x with
    | reg r => have := xRegCode_lt31 r; simp [regZrCode, xRegOrZrCode]; omega
    | XZR => simp [regZrCode, xRegOrZrCode]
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
    simp only [Bool.or_eq_true, decide_eq_true_eq, Int.ofNat_eq_natCast] at hok
    have hpow : (1 <<< (bits - 1) : Nat) = 2 ^ (bits - 1) := by simp [Nat.shiftLeft_eq]
    rw [hpow] at hok
    rw [BitVec.toInt_signExtend_of_le hbits.2, BitVec.toInt_ofInt]
    have h2nat : 2 ^ bits = 2 * 2 ^ (bits - 1) := by
      cases bits with
      | zero => omega
      | succ k => simp [Nat.pow_succ, Nat.mul_comm]
    have h2pos : 0 < 2 ^ (bits - 1) := Nat.two_pow_pos _
    have hlo' : -(((2 ^ bits : Nat) : Int) / 2) ≤ val := by omega
    have hhi' : val < (((2 ^ bits : Nat) : Int) + 1) / 2 := by omega
    rw [Int.bmod_eq_of_le hlo' hhi']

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
    exact ⟨hlt, by unfold signedWordDelta; rw [hto]; omega⟩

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
      rcases hLbl l d hr with ⟨tgtPc, hl, rfl⟩
      exact ⟨hlt, tgtPc, hl, by omega⟩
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
  cases lit with
  | addr a =>
    unfold resolveLitTarget at h
    simp only [bind, Except.bind] at h
    cases hr : resolveLabel a.label with
    | error _ => simp [hr] at h
    | ok d =>
      simp only [hr] at h
      have ⟨hlt, hd⟩ := checkWordOffset_sound (by omega) h
      rcases hLbl a.label d hr with ⟨tgtPc, hl, rfl⟩
      exact ⟨hlt, tgtPc, hl, by omega⟩
  | pool p =>
    unfold resolveLitTarget at h
    simp only [bind, Except.bind] at h
    cases hr : resolvePool p.expr with
    | error _ => simp [hr] at h
    | ok d =>
      simp only [hr] at h
      have ⟨hlt, hd⟩ := checkWordOffset_sound (by omega) h
      rcases hPool p.expr d hr with ⟨v, hv, addr, ha, rfl⟩
      exact ⟨hlt, v, hv, addr, ha, by omega⟩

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
      simp only [Bool.or_eq_true, decide_eq_true_eq, Int.ofNat_eq_natCast] at hok ⊢
      refine ⟨by omega, v, rfl, by omega⟩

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
