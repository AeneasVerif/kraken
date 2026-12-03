/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.StepMiter
public import LeanQbe.T.Examples.Cec.Seq.Compose

/-!
# Pure-Lean Word/Field-Level Lifting for Hierarchical Sequential CEC (`Cec.Seq.FieldCompose`)

Eliminates the `O(|bits|²)` kernel checking bottleneck on hierarchical SoC circuits with
wide multi-bit buses by lifting field/bus-level acyclicity and combinational dependencies
soundly to bit-level `Compose.PortAcyclic`, `RespectsOutDeps`, and `RespectsGlueDeps`:

- **Port-Field / Bus Grouping:** `FieldSpan`, `PortLayout` (verified contiguous fast-path
  `O(|fields|)` and general-order `O(|fields|²)` bounds, disjointness, and coverage), plus
  total bit-to-field mapping `ownerField` and slice agreement `AgreeOnField`.
- **Field-Level Dependency Graph:** `FieldEdge`, `FieldPort`, `FieldDep`, `FieldRank`, and
  the `O(|edges|)` decidable checker `checkFieldAcyclic : Array FieldEdge → Array Nat → Bool`.
- **Sound Lifting Theorems (`0` sorry, `<= std3`):**
  - `fieldRank_lifts_portAcyclic` & `fieldCheck_lifts_portAcyclic`: lift compact field-level
    topological ranks to bit-level `Compose.PortAcyclic`.
  - `fieldDep_lifts_subDep`, `listedFieldDep_lifts_subDep`, `fieldDep_lifts_glueDep`: lift
    per-field combinational non-interference (`RespectsFieldOutDeps`, `RespectsFieldGlueDeps`)
    to bit-level `RespectsOutDeps` / `RespectsGlueDeps`.
  - `compose_equiv_of_fieldAcyclic` & `compose_reuse_identical_of_fieldAcyclic`: drop-in
    wrappers around `Compose.compose_equiv` and `Compose.compose_reuse_identical` driven by
    `checkFieldAcyclic = true`.
  - `compose_equiv_of_manifest`: batch-equivalence theorem taking a `List LeafEquivEntry` of
    named leaf equivalence results, an instance-reuse sharing map, a glue miter, and
    `checkFieldAcyclic = true` to produce top-level `TraceEquiv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

@[expose] public section

/-! ## 1. Port-Field / Bus Grouping (`FieldSpan`, `PortLayout`, `ownerField`) -/

/-- A contiguous bit-field / bus slice `[offset, offset + width)` inside a flat port vector. -/
structure FieldSpan where
  offset : Nat
  width : Nat
  deriving DecidableEq, Repr, Inhabited

namespace FieldSpan

/-- Membership test for bit index `bit` in `[offset, offset + width)`. -/
def contains (sp : FieldSpan) (bit : Nat) : Bool :=
  sp.offset ≤ bit && bit < sp.offset + sp.width

/-- Disjointness test for two field spans. -/
def disjoint (a b : FieldSpan) : Bool :=
  a.offset + a.width ≤ b.offset || b.offset + b.width ≤ a.offset

theorem contains_iff (sp : FieldSpan) (bit : Nat) :
    sp.contains bit = true ↔ sp.offset ≤ bit ∧ bit < sp.offset + sp.width := by
  simp [contains, Bool.and_eq_true, decide_eq_true_eq]

theorem disjoint_iff (a b : FieldSpan) :
    a.disjoint b = true ↔ a.offset + a.width ≤ b.offset ∨ b.offset + b.width ≤ a.offset := by
  simp [disjoint, Bool.or_eq_true, decide_eq_true_eq]

theorem not_contains_both {a b : FieldSpan} {bit : Nat}
    (hd : a.disjoint b = true) (ha : a.contains bit = true) (hb : b.contains bit = true) :
    False := by
  rw [disjoint_iff] at hd
  rw [contains_iff] at ha hb
  omega

end FieldSpan

/-- Bitwise agreement of two `n`-bit vectors on every bit inside `sp`. -/
def AgreeOnField {n : Nat} (sp : FieldSpan) (u v : Bits n) : Prop :=
  ∀ i : Fin n, sp.contains i.val = true → u i = v i

theorem AgreeOnField.of_slice {n : Nat} {sp : FieldSpan} {u v : Bits n}
    (h : ∀ i : Fin n, sp.offset ≤ i.val → i.val < sp.offset + sp.width → u i = v i) :
    AgreeOnField sp u v := by
  intro i hi
  rw [FieldSpan.contains_iff] at hi
  exact h i hi.1 hi.2

theorem AgreeOnField.get {n : Nat} {sp : FieldSpan} {u v : Bits n}
    (h : AgreeOnField sp u v) (i : Fin n)
    (h1 : sp.offset ≤ i.val) (h2 : i.val < sp.offset + sp.width) :
    u i = v i :=
  h i ((FieldSpan.contains_iff sp i.val).mpr ⟨h1, h2⟩)

theorem AgreeOnField.bit {n : Nat} {off : Nat} {u v : Bits n}
    (h : AgreeOnField ⟨off, 1⟩ u v) (hlt : off < n) :
    u ⟨off, hlt⟩ = v ⟨off, hlt⟩ :=
  h ⟨off, hlt⟩ ((FieldSpan.contains_iff ⟨off, 1⟩ off).mpr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩)

/-- Fast `O(|fields|)` loop checking contiguous non-empty fields partitioning `[0, totalBits)`,
using structural recursion on `rem` so `rfl` reduces cleanly across modules. -/
def checkContiguousAux (totalBits : Nat) (fields : Array FieldSpan)
    (rem idx pos : Nat) : Bool :=
  match rem with
  | 0 => pos == totalBits
  | rem' + 1 =>
    if _h : idx < fields.size then
      let f := fields[idx]
      (0 < f.width) && (f.offset == pos) &&
        checkContiguousAux totalBits fields rem' (idx + 1) (pos + f.width)
    else
      pos == totalBits

/-- Fast `O(|fields|)` check that `fields` is a contiguous partition of `[0, totalBits)`. -/
def checkContiguous (totalBits : Nat) (fields : Array FieldSpan) : Bool :=
  checkContiguousAux totalBits fields fields.size 0 0

/-- Pairwise disjointness helper: `fields[j]` is disjoint from all `fields[k]` for `k ≥ k0`. -/
def checkDisjointFromAux (fields : Array FieldSpan) (j k : Nat) : Bool :=
  if hj : j < fields.size then
    if hk : k < fields.size then
      fields[j].disjoint fields[k] && checkDisjointFromAux fields j (k + 1)
    else true
  else true
termination_by fields.size - k

/-- Pairwise disjointness check helper over all `j < k < fields.size`. -/
def checkPairwiseDisjointAux (fields : Array FieldSpan) (j : Nat) : Bool :=
  if _hj : j < fields.size then
    checkDisjointFromAux fields j (j + 1) && checkPairwiseDisjointAux fields (j + 1)
  else true
termination_by fields.size - j

/-- General `O(|fields|²)` check that `fields` are non-empty, in bounds, pairwise disjoint,
and cover every bit in `[0, totalBits)` regardless of field ordering. -/
def checkGeneralLayout (totalBits : Nat) (fields : Array FieldSpan) : Bool :=
  let allInBounds := fields.all fun f => 0 < f.width && f.offset + f.width ≤ totalBits
  let allDisjoint := checkPairwiseDisjointAux fields 0
  let coversAll :=
    (totalBits == 0) ||
    (fields.any (fun f => f.offset == 0 && 0 < f.width) &&
     fields.all (fun f =>
       totalBits ≤ f.offset + f.width ||
       fields.any (fun g =>
         g.offset ≤ f.offset + f.width && f.offset + f.width < g.offset + g.width)))
  allInBounds && allDisjoint && coversAll

/-- Layout well-formedness check: runs the `O(|fields|)` contiguous check first and falls back
to the general `O(|fields|²)` check for out-of-order fields. -/
def checkPortLayout (totalBits : Nat) (fields : Array FieldSpan) : Bool :=
  checkContiguous totalBits fields || checkGeneralLayout totalBits fields

private theorem checkContiguousAux_pos_le {totalBits : Nat} {fields : Array FieldSpan}
    {rem idx pos : Nat} (h : checkContiguousAux totalBits fields rem idx pos = true) :
    pos ≤ totalBits := by
  induction rem generalizing idx pos with
  | zero =>
    simp only [checkContiguousAux, beq_iff_eq] at h
    omega
  | succ rem' ih =>
    unfold checkContiguousAux at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      have hrec := ih h.2
      omega
    · simp only [beq_iff_eq] at h
      omega

private theorem checkContiguousAux_bounds {totalBits : Nat} {fields : Array FieldSpan}
    {rem idx pos : Nat} (hrem : fields.size ≤ idx + rem)
    (h : checkContiguousAux totalBits fields rem idx pos = true)
    {j : Nat} (hj1 : idx ≤ j) (hj2 : j < fields.size) :
    0 < fields[j].width ∧ pos ≤ fields[j].offset ∧
      fields[j].offset + fields[j].width ≤ totalBits := by
  induction rem generalizing idx pos with
  | zero => omega
  | succ rem' ih =>
    unfold checkContiguousAux at h
    have hlt : idx < fields.size := Nat.lt_of_le_of_lt hj1 hj2
    simp only [hlt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨hw, hoff⟩, hrec⟩
    by_cases heq : j = idx
    · subst heq
      have hle := checkContiguousAux_pos_le hrec
      omega
    · have hsub := ih (by omega) hrec (by omega)
      omega

private theorem checkContiguousAux_mono {totalBits : Nat} {fields : Array FieldSpan}
    {rem idx pos : Nat} (hrem : fields.size ≤ idx + rem)
    (h : checkContiguousAux totalBits fields rem idx pos = true)
    {j k : Nat} (hj : idx ≤ j) (hjk : j < k) (hk : k < fields.size) :
    fields[j].offset + fields[j].width ≤ fields[k].offset := by
  induction rem generalizing idx pos with
  | zero => omega
  | succ rem' ih =>
    unfold checkContiguousAux at h
    have hlt : idx < fields.size := by omega
    simp only [hlt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨hw, hoff⟩, hrec⟩
    by_cases heq : j = idx
    · subst heq
      have hk' := checkContiguousAux_bounds (by omega) hrec (by omega) hk
      omega
    · exact ih (by omega) hrec (by omega)

private theorem checkContiguousAux_covers (totalBits : Nat) (fields : Array FieldSpan)
    (rem idx pos x : Nat) (hrem : fields.size ≤ idx + rem)
    (h : checkContiguousAux totalBits fields rem idx pos = true)
    (hx1 : pos ≤ x) (hx2 : x < totalBits) :
    ∃ j : Fin fields.size, idx ≤ j.val ∧ fields[j].contains x = true := by
  induction rem generalizing idx pos with
  | zero =>
    simp only [checkContiguousAux, beq_iff_eq] at h
    omega
  | succ rem' ih =>
    unfold checkContiguousAux at h
    split at h
    · rename_i hlt
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨hw, hoff⟩, hrec⟩
      by_cases hIn : x < pos + fields[idx].width
      · refine ⟨⟨idx, hlt⟩, Nat.le_refl _, ?_⟩
        rw [FieldSpan.contains_iff]
        change fields[idx].offset ≤ x ∧ x < fields[idx].offset + fields[idx].width
        omega
      · have hx1' : pos + fields[idx].width ≤ x := by omega
        rcases ih (idx + 1) (pos + fields[idx].width) (by omega) hrec hx1' with ⟨j, hjle, hjc⟩
        exact ⟨j, by omega, hjc⟩
    · simp only [beq_iff_eq] at h
      omega

private theorem checkDisjointFromAux_sound {fields : Array FieldSpan}
    {j k b : Nat} (h : checkDisjointFromAux fields j k = true)
    (hj : j < fields.size) (hk : k ≤ b) (hb : b < fields.size) :
    fields[j].disjoint fields[b] = true := by
  unfold checkDisjointFromAux at h
  have hkb : k < fields.size := Nat.lt_of_le_of_lt hk hb
  simp only [hj, hkb, ↓reduceDIte, Bool.and_eq_true] at h
  by_cases heq : b = k
  · subst heq; exact h.1
  · exact checkDisjointFromAux_sound h.2 hj (by omega) hb
termination_by fields.size - k

private theorem checkPairwiseDisjointAux_sound {fields : Array FieldSpan}
    {j a b : Nat} (h : checkPairwiseDisjointAux fields j = true)
    (haj : j ≤ a) (hab : a < b) (hb : b < fields.size) :
    fields[a].disjoint fields[b] = true := by
  unfold checkPairwiseDisjointAux at h
  have hj : j < fields.size := by omega
  simp only [hj, ↓reduceDIte, Bool.and_eq_true] at h
  by_cases heq : a = j
  · subst heq
    exact checkDisjointFromAux_sound h.1 hj hab hb
  · exact checkPairwiseDisjointAux_sound h.2 (by omega) hab hb
termination_by fields.size - j

private theorem checkGeneralLayout_covers {totalBits : Nat} {fields : Array FieldSpan}
    (h : checkGeneralLayout totalBits fields = true) (x : Nat) (hx : x < totalBits) :
    ∃ j : Fin fields.size, fields[j].contains x = true := by
  unfold checkGeneralLayout at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨_, _⟩, hcov⟩
  rcases hcov with hzero | ⟨h0, hstep⟩
  · omega
  · induction x with
    | zero =>
      rw [Array.any_eq_true] at h0
      rcases h0 with ⟨j, hjLt, hj⟩
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hj
      refine ⟨⟨j, hjLt⟩, ?_⟩
      rw [FieldSpan.contains_iff]
      change fields[j].offset ≤ 0 ∧ 0 < fields[j].offset + fields[j].width
      omega
    | succ x ih =>
      rcases ih (by omega) with ⟨j, hj⟩
      rw [FieldSpan.contains_iff] at hj
      by_cases hlt : x + 1 < fields[j].offset + fields[j].width
      · refine ⟨j, ?_⟩
        rw [FieldSpan.contains_iff]
        omega
      · have hend : fields[j].offset + fields[j].width = x + 1 := by omega
        rw [Array.all_eq_true] at hstep
        have hstepJ := hstep j.val j.isLt
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hstepJ
        change totalBits ≤ fields[j].offset + fields[j].width ∨ _ at hstepJ
        rcases hstepJ with hge | hnext
        · omega
        · rw [Array.any_eq_true] at hnext
          rcases hnext with ⟨g, hg, hgn⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hgn
          refine ⟨⟨g, hg⟩, ?_⟩
          rw [FieldSpan.contains_iff]
          have hOff : fields[(⟨g, hg⟩ : Fin fields.size)].offset = fields[g].offset := rfl
          have hWid : fields[(⟨g, hg⟩ : Fin fields.size)].width = fields[g].width := rfl
          have hjOff : fields[j.val].offset = fields[j].offset := rfl
          have hjWid : fields[j.val].width = fields[j].width := rfl
          omega

/-- Verified field / bus layout partitioning `totalBits` port bits into disjoint, bounded,
covering `FieldSpan` slices. -/
structure PortLayout (totalBits : Nat) where
  fields : Array FieldSpan
  wf : checkPortLayout totalBits fields = true

namespace PortLayout

theorem fields_bounds {totalBits : Nat} (layout : PortLayout totalBits)
    (j : Fin layout.fields.size) :
    0 < layout.fields[j].width ∧ layout.fields[j].offset + layout.fields[j].width ≤ totalBits := by
  have hwf := layout.wf
  unfold checkPortLayout at hwf
  rw [Bool.or_eq_true] at hwf
  rcases hwf with hc | hg
  · have hb := checkContiguousAux_bounds (by simp) hc (Nat.zero_le j.val) j.isLt
    exact ⟨hb.1, hb.2.2⟩
  · unfold checkGeneralLayout at hg
    simp only [Bool.and_eq_true] at hg
    have hall := Array.all_eq_true.mp hg.1.1 j.val j.isLt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
    exact hall

theorem fields_disjoint {totalBits : Nat} (layout : PortLayout totalBits)
    {j k : Fin layout.fields.size} (hne : j ≠ k) :
    layout.fields[j].disjoint layout.fields[k] = true := by
  have hwf := layout.wf
  unfold checkPortLayout at hwf
  rw [Bool.or_eq_true] at hwf
  have hlt_or : j.val < k.val ∨ k.val < j.val := by
    rcases Nat.lt_trichotomy j.val k.val with h | h | h
    · exact Or.inl h
    · exact absurd (Fin.ext h) hne
    · exact Or.inr h
  rcases hwf with hc | hg
  · rw [FieldSpan.disjoint_iff]
    rcases hlt_or with h | h
    · exact Or.inl (checkContiguousAux_mono (by simp) hc (Nat.zero_le _) h k.isLt)
    · exact Or.inr (checkContiguousAux_mono (by simp) hc (Nat.zero_le _) h j.isLt)
  · unfold checkGeneralLayout at hg
    simp only [Bool.and_eq_true] at hg
    have hd := hg.1.2
    rcases hlt_or with h | h
    · exact checkPairwiseDisjointAux_sound hd (Nat.zero_le _) h k.isLt
    · have hdk := checkPairwiseDisjointAux_sound hd (Nat.zero_le _) h j.isLt
      rw [FieldSpan.disjoint_iff] at hdk ⊢
      exact hdk.symm

theorem fields_covers {totalBits : Nat} (layout : PortLayout totalBits)
    (i : Fin totalBits) :
    ∃ j : Fin layout.fields.size, layout.fields[j].contains i.val = true := by
  have hwf := layout.wf
  unfold checkPortLayout at hwf
  rw [Bool.or_eq_true] at hwf
  rcases hwf with hc | hg
  · rcases checkContiguousAux_covers totalBits layout.fields layout.fields.size 0 0 i.val
      (by simp) hc (Nat.zero_le _) i.isLt with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  · exact checkGeneralLayout_covers hg i.val i.isLt

/-- Empty layout for a 0-bit port vector. -/
def empty : PortLayout 0 where
  fields := #[]
  wf := by
    unfold checkPortLayout checkContiguous checkContiguousAux
    rfl

/-- Single-bus layout covering all `n` bits (`n > 0`) as field `0`. -/
def single (n : Nat) (hn : 0 < n) : PortLayout n where
  fields := #[⟨0, n⟩]
  wf := by
    unfold checkPortLayout checkContiguous checkContiguousAux
    have h1 : decide (0 < n) = true := decide_eq_true hn
    simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.zero_lt_one, ↓reduceDIte, List.getElem_toArray, List.getElem_cons_zero, h1,
      beq_self_eq_true, Bool.and_self, Bool.true_and]
    unfold checkContiguousAux
    simp

/-- Build contiguous field spans `[pos, pos + w)` from a list of positive widths. -/
def mkSpans : List Nat → Nat → List FieldSpan
  | [], _ => []
  | w :: ws, pos => ⟨pos, w⟩ :: mkSpans ws (pos + w)

private def checkContiguousList (totalBits : Nat) : List FieldSpan → Nat → Bool
  | [], pos => pos == totalBits
  | f :: fs, pos =>
    (0 < f.width) && (f.offset == pos) && checkContiguousList totalBits fs (pos + f.width)

private theorem checkContiguousList_mkSpans (ws : List Nat) (pos : Nat)
    (hw : ∀ w ∈ ws, 0 < w) :
    checkContiguousList (pos + ws.sum) (mkSpans ws pos) pos = true := by
  induction ws generalizing pos with
  | nil => simp [mkSpans, checkContiguousList]
  | cons w ws ih =>
    simp only [mkSpans, checkContiguousList, List.sum_cons, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq]
    have hw0 : 0 < w := hw w List.mem_cons_self
    have ih' := ih (pos + w) (fun x hx => hw x (List.mem_cons_of_mem w hx))
    refine ⟨⟨hw0, True.intro⟩, ?_⟩
    simpa [Nat.add_assoc] using ih'

private theorem checkContiguousAux_eq_list (totalBits : Nat) (fs : List FieldSpan)
    (rem idx pos : Nat) (hrem : fs.length ≤ idx + rem) :
    checkContiguousAux totalBits fs.toArray rem idx pos =
      checkContiguousList totalBits (fs.drop idx) pos := by
  induction rem generalizing idx pos with
  | zero =>
    have hge : fs.length ≤ idx := by omega
    rw [List.drop_of_length_le hge]
    rfl
  | succ rem' ih =>
    unfold checkContiguousAux
    split
    · rename_i hlt
      have hlt' : idx < fs.length := by simpa using hlt
      rw [List.drop_eq_getElem_cons hlt']
      simp only [checkContiguousList, List.getElem_toArray]
      rw [ih (idx + 1) (pos + fs[idx].width) (by omega)]
    · rename_i hge
      have hge' : fs.length ≤ idx := by simpa using hge
      rw [List.drop_of_length_le hge']
      rfl

/-- Construct a `PortLayout` directly from a contiguous-check witness. -/
def ofContiguous (totalBits : Nat) (fields : Array FieldSpan)
    (h : checkContiguous totalBits fields = true) : PortLayout totalBits where
  fields := fields
  wf := by unfold checkPortLayout; simp [h]

/-- Construct a `PortLayout` from a list of positive bus widths `[w₀, w₁, ...]`. -/
def ofWidths (widths : List Nat) (hw : ∀ w ∈ widths, 0 < w) :
    PortLayout widths.sum where
  fields := (mkSpans widths 0).toArray
  wf := by
    unfold checkPortLayout checkContiguous
    rw [checkContiguousAux_eq_list _ _ _ 0 0 (by simp), List.drop_zero]
    have h := checkContiguousList_mkSpans widths 0 hw
    have h' : checkContiguousList widths.sum (mkSpans widths 0) 0 = true := by
      simpa [Nat.zero_add] using h
    simp [h']

end PortLayout

/-! ## 2. Bit-to-Field Ownership Mapping (`ownerField`) -/

/-- Linear scan for the owning field of bit `bit` starting at field index `idx`. -/
def findFieldAux (fields : Array FieldSpan) (bit idx : Nat) : Option (Fin fields.size) :=
  if h : idx < fields.size then
    if fields[idx].contains bit then some ⟨idx, h⟩
    else findFieldAux fields bit (idx + 1)
  else none
termination_by fields.size - idx

private theorem findFieldAux_some_spec {fields : Array FieldSpan} {bit idx : Nat}
    {res : Fin fields.size} (h : findFieldAux fields bit idx = some res) :
    idx ≤ res.val ∧ fields[res].contains bit = true := by
  unfold findFieldAux at h
  split at h
  · rename_i hlt
    split at h
    · rename_i hcont
      cases h
      exact ⟨Nat.le_refl _, hcont⟩
    · have hrec := findFieldAux_some_spec h
      exact ⟨Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hrec.1), hrec.2⟩
  · cases h
termination_by fields.size - idx

private theorem findFieldAux_complete {fields : Array FieldSpan} {bit idx : Nat}
    {j : Fin fields.size} (hij : idx ≤ j.val) (hc : fields[j].contains bit = true) :
    (findFieldAux fields bit idx).isSome = true := by
  unfold findFieldAux
  have hlt : idx < fields.size := Nat.lt_of_le_of_lt hij j.isLt
  simp only [hlt, ↓reduceDIte]
  split
  · rfl
  · rename_i hnc
    have hne : idx ≠ j.val := by
      intro heq
      have hjeq : (⟨idx, hlt⟩ : Fin fields.size) = j := Fin.ext heq
      have hidx : fields[idx] = fields[j] := congrArg (fun x : Fin fields.size => fields[x]) hjeq
      rw [hidx] at hnc
      exact hnc hc
    exact findFieldAux_complete (by omega) hc
termination_by fields.size - idx

/-- Total mapping from bit index `i : Fin totalBits` to its unique owning field index in
`layout.fields`. -/
def ownerField {totalBits : Nat} (layout : PortLayout totalBits) (i : Fin totalBits) :
    Fin layout.fields.size :=
  (findFieldAux layout.fields i.val 0).get
    (by
      rcases layout.fields_covers i with ⟨j, hj⟩
      exact findFieldAux_complete (Nat.zero_le _) hj)

theorem ownerField_contains {totalBits : Nat} (layout : PortLayout totalBits)
    (i : Fin totalBits) :
    layout.fields[ownerField layout i].contains i.val = true := by
  unfold ownerField
  have hsome : findFieldAux layout.fields i.val 0 =
      some ((findFieldAux layout.fields i.val 0).get
        (by
          rcases layout.fields_covers i with ⟨j, hj⟩
          exact findFieldAux_complete (Nat.zero_le _) hj)) :=
    (Option.some_get _).symm
  exact (findFieldAux_some_spec hsome).2

theorem ownerField_unique {totalBits : Nat} (layout : PortLayout totalBits)
    {i : Fin totalBits} {fIdx : Fin layout.fields.size}
    (hc : layout.fields[fIdx].contains i.val = true) :
    ownerField layout i = fIdx := by
  if heq : ownerField layout i = fIdx then
    exact heq
  else
    exact False.elim (FieldSpan.not_contains_both (layout.fields_disjoint heq)
      (ownerField_contains layout i) hc)

theorem ownerField_of_slice {totalBits : Nat} (layout : PortLayout totalBits)
    {i : Fin totalBits} {fIdx : Fin layout.fields.size}
    (h1 : layout.fields[fIdx].offset ≤ i.val)
    (h2 : i.val < layout.fields[fIdx].offset + layout.fields[fIdx].width) :
    ownerField layout i = fIdx :=
  ownerField_unique layout ((FieldSpan.contains_iff _ _).mpr ⟨h1, h2⟩)

/-! ## 3. Field-Level Dependency Graph & `O(|edges|)` Acyclicity Checker -/

/-- Directed edge `src → dst` in a flat field-level dependency graph where node IDs index
into a topological rank array `ranks : Array Nat`. -/
structure FieldEdge where
  src : Nat
  dst : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Index-based loop for `checkFieldAcyclic`, structurally recursive on `rem` so `rfl`
reduces cleanly across modules. -/
def checkFieldAcyclicAux (edges : Array FieldEdge) (ranks : Array Nat)
    (rem idx : Nat) : Bool :=
  match rem with
  | 0 => true
  | rem' + 1 =>
    if _h : idx < edges.size then
      let e := edges[idx]
      (if _hs : e.src < ranks.size then
        if _hd : e.dst < ranks.size then
          ranks[e.src] < ranks[e.dst]
        else false
      else false) && checkFieldAcyclicAux edges ranks rem' (idx + 1)
    else true

/-- Decidable `O(|edges|)` acyclicity checker on a field-level dependency graph: verifies that
every edge `(src, dst)` has both endpoints in bounds of `ranks` and `ranks[src] < ranks[dst]`. -/
def checkFieldAcyclic (edges : Array FieldEdge) (ranks : Array Nat) : Bool :=
  checkFieldAcyclicAux edges ranks edges.size 0

private theorem checkFieldAcyclicAux_sound {edges : Array FieldEdge} {ranks : Array Nat}
    {rem idx : Nat} (hrem : edges.size ≤ idx + rem)
    (h : checkFieldAcyclicAux edges ranks rem idx = true) :
    ∀ k (_hk : idx ≤ k) (hlt : k < edges.size),
      ∃ (hs : edges[k].src < ranks.size) (hd : edges[k].dst < ranks.size),
        ranks[edges[k].src] < ranks[edges[k].dst] := by
  induction rem generalizing idx with
  | zero =>
    intro k hk hlt
    omega
  | succ rem' ih =>
    intro k hk hlt
    unfold checkFieldAcyclicAux at h
    have hidx : idx < edges.size := Nat.lt_of_le_of_lt hk hlt
    simp only [hidx, ↓reduceDIte, Bool.and_eq_true] at h
    by_cases heq : k = idx
    · subst heq
      have hi := h.1
      split at hi
      · rename_i hs
        split at hi
        · rename_i hd
          exact ⟨hs, hd, decide_eq_true_eq.mp hi⟩
        · cases hi
      · cases hi
    · exact ih (by omega) h.2 k (by omega) hlt

theorem checkFieldAcyclic_sound {edges : Array FieldEdge} {ranks : Array Nat}
    (h : checkFieldAcyclic edges ranks = true) :
    ∀ e ∈ edges,
      ∃ (hs : e.src < ranks.size) (hd : e.dst < ranks.size),
        ranks[e.src] < ranks[e.dst] := by
  intro e he
  rcases Array.mem_iff_getElem.mp he with ⟨k, hlt, rfl⟩
  exact checkFieldAcyclicAux_sound (by simp) h k (Nat.zero_le _) hlt

/-- Field-level port of a `k`-slot hierarchical system. -/
inductive FieldPort (k : Nat) (inFields outFields : Fin k → Nat) where
  | subIn (s : Fin k) (f : Fin (inFields s))
  | subOut (s : Fin k) (g : Fin (outFields s))
  deriving DecidableEq, Repr

/-- Flat node ID for input field `(s, f)` in `[0, prefixSum inFields k)`. -/
def fieldInId {k : Nat} (inFields : Fin k → Nat) (s : Fin k) (f : Fin (inFields s)) : Nat :=
  prefixSum inFields s.val + f.val

/-- Flat node ID for output field `(s, g)` in
`[prefixSum inFields k, prefixSum inFields k + prefixSum outFields k)`. -/
def fieldOutId {k : Nat} (inFields outFields : Fin k → Nat)
    (s : Fin k) (g : Fin (outFields s)) : Nat :=
  prefixSum inFields k + prefixSum outFields s.val + g.val

/-- Flat node ID for any `FieldPort`. -/
def fieldNodeId {k : Nat} (inFields outFields : Fin k → Nat) :
    FieldPort k inFields outFields → Nat
  | .subIn s f => fieldInId inFields s f
  | .subOut s g => fieldOutId inFields outFields s g

/-- Convenience constructor for an internal submodule field edge `(.subIn s f) → (.subOut s g)`. -/
def FieldEdge.sub {k : Nat} (inFields outFields : Fin k → Nat)
    (s : Fin k) (f : Fin (inFields s)) (g : Fin (outFields s)) : FieldEdge :=
  ⟨fieldInId inFields s f, fieldOutId inFields outFields s g⟩

/-- Convenience constructor for a glue field edge `(.subOut s g) → (.subIn s' f')`. -/
def FieldEdge.glue {k : Nat} (inFields outFields : Fin k → Nat)
    (s : Fin k) (g : Fin (outFields s))
    (s' : Fin k) (f' : Fin (inFields s')) : FieldEdge :=
  ⟨fieldOutId inFields outFields s g, fieldInId inFields s' f'⟩

/-- Field-level combinational dependency matrices for submodules and top-level glue. -/
structure FieldDep (k : Nat) (inFields outFields : Fin k → Nat) where
  subDep : (s : Fin k) → Fin (outFields s) → Fin (inFields s) → Bool
  glueDep : (s' : Fin k) → Fin (inFields s') → (s : Fin k) → Fin (outFields s) → Bool

/-- Topological rank assignment over field ports. -/
abbrev FieldRank (k : Nat) (inFields outFields : Fin k → Nat) : Type :=
  FieldPort k inFields outFields → Nat

/-- Interpret a flat rank array `ranks : Array Nat` as a `FieldRank` via `fieldNodeId`. -/
def FieldRank.ofArray {k : Nat} (inFields outFields : Fin k → Nat) (ranks : Array Nat) :
    FieldRank k inFields outFields :=
  fun p => ranks.getD (fieldNodeId inFields outFields p) 0

/-- Field-level combinational acyclicity predicate. -/
def FieldAcyclic {k : Nat} {inFields outFields : Fin k → Nat}
    (fd : FieldDep k inFields outFields)
    (fRank : FieldRank k inFields outFields) : Prop :=
  (∀ s g f, fd.subDep s g f = true →
    fRank (.subIn s f) < fRank (.subOut s g)) ∧
  (∀ s' f' s g, fd.glueDep s' f' s g = true →
    fRank (.subOut s g) < fRank (FieldPort.subIn s' f'))

/-- Exposed linear membership check on `Array FieldEdge` so `rfl` reduces cross-module. -/
def hasFieldEdgeAux (edges : Array FieldEdge) (target : FieldEdge)
    (rem idx : Nat) : Bool :=
  match rem with
  | 0 => false
  | rem' + 1 =>
    if _h : idx < edges.size then
      (edges[idx] == target) || hasFieldEdgeAux edges target rem' (idx + 1)
    else false

theorem hasFieldEdgeAux_sound {edges : Array FieldEdge} {target : FieldEdge}
    {rem idx : Nat} (h : hasFieldEdgeAux edges target rem idx = true) :
    target ∈ edges := by
  induction rem generalizing idx with
  | zero => cases h
  | succ rem' ih =>
    unfold hasFieldEdgeAux at h
    split at h
    · rename_i hlt
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with heq | hrec
      · rw [← heq]
        exact Array.getElem_mem hlt
      · exact ih hrec
    · cases h

/-- Build a `FieldDep` directly from an explicit list of field edges `edges`. -/
def FieldDep.ofEdges {k : Nat} (inFields outFields : Fin k → Nat)
    (edges : Array FieldEdge) : FieldDep k inFields outFields where
  subDep s g f := hasFieldEdgeAux edges (FieldEdge.sub inFields outFields s f g) edges.size 0
  glueDep s' f' s g :=
    hasFieldEdgeAux edges (FieldEdge.glue inFields outFields s g s' f') edges.size 0

theorem fieldAcyclic_ofEdges {k : Nat} {inFields outFields : Fin k → Nat}
    {edges : Array FieldEdge} {ranks : Array Nat}
    (h : checkFieldAcyclic edges ranks = true) :
    FieldAcyclic (FieldDep.ofEdges inFields outFields edges)
      (FieldRank.ofArray inFields outFields ranks) := by
  have hsnd := checkFieldAcyclic_sound h
  constructor
  · intro s g f hsub
    dsimp only [FieldDep.ofEdges] at hsub
    rcases hsnd _ (hasFieldEdgeAux_sound hsub) with ⟨hs, hd, hlt⟩
    dsimp only [FieldRank.ofArray, fieldNodeId, FieldEdge.sub, Array.getD] at hs hd ⊢
    simp only [hs, hd, ↓reduceDIte]
    exact hlt
  · intro s' f' s g hglue
    dsimp only [FieldDep.ofEdges] at hglue
    rcases hsnd _ (hasFieldEdgeAux_sound hglue) with ⟨hs, hd, hlt⟩
    dsimp only [FieldRank.ofArray, fieldNodeId, FieldEdge.glue, Array.getD] at hs hd ⊢
    simp only [hs, hd, ↓reduceDIte]
    exact hlt

/-- Collect `subDep` edges for slot `s`, output field `g`, starting at input field `fIdx`. -/
def pushSubEdgesField {k : Nat} (inFields outFields : Fin k → Nat)
    (subDep : (s : Fin k) → Fin (outFields s) → Fin (inFields s) → Bool)
    (s : Fin k) (g : Fin (outFields s)) (fIdx : Nat)
    (acc : Array FieldEdge) : Array FieldEdge :=
  if hf : fIdx < inFields s then
    let acc' :=
      if subDep s g ⟨fIdx, hf⟩ then
        acc.push (FieldEdge.sub inFields outFields s ⟨fIdx, hf⟩ g)
      else acc
    pushSubEdgesField inFields outFields subDep s g (fIdx + 1) acc'
  else acc
termination_by inFields s - fIdx

/-- Collect all `subDep` edges for slot `s` starting at output field `gIdx`. -/
def pushSubEdgesSlot {k : Nat} (inFields outFields : Fin k → Nat)
    (subDep : (s : Fin k) → Fin (outFields s) → Fin (inFields s) → Bool)
    (s : Fin k) (gIdx : Nat) (acc : Array FieldEdge) : Array FieldEdge :=
  if hg : gIdx < outFields s then
    let acc' := pushSubEdgesField inFields outFields subDep s ⟨gIdx, hg⟩ 0 acc
    pushSubEdgesSlot inFields outFields subDep s (gIdx + 1) acc'
  else acc
termination_by outFields s - gIdx

private theorem mem_pushSubEdgesField_mono {k : Nat} {inFields outFields : Fin k → Nat}
    {subDep : (s : Fin k) → Fin (outFields s) → Fin (inFields s) → Bool}
    {s : Fin k} {g : Fin (outFields s)} {fIdx : Nat} {acc : Array FieldEdge} {e : FieldEdge}
    (he : e ∈ acc) :
    e ∈ pushSubEdgesField inFields outFields subDep s g fIdx acc := by
  unfold pushSubEdgesField
  split
  · apply mem_pushSubEdgesField_mono
    split
    · exact Array.mem_push.mpr (Or.inl he)
    · exact he
  · exact he
termination_by inFields s - fIdx

private theorem mem_pushSubEdgesSlot_mono {k : Nat} {inFields outFields : Fin k → Nat}
    {subDep : (s : Fin k) → Fin (outFields s) → Fin (inFields s) → Bool}
    {s : Fin k} {gIdx : Nat} {acc : Array FieldEdge} {e : FieldEdge}
    (he : e ∈ acc) :
    e ∈ pushSubEdgesSlot inFields outFields subDep s gIdx acc := by
  unfold pushSubEdgesSlot
  split
  · exact mem_pushSubEdgesSlot_mono (mem_pushSubEdgesField_mono he)
  · exact he
termination_by outFields s - gIdx

private theorem mem_pushSubEdgesField {k : Nat} {inFields outFields : Fin k → Nat}
    {subDep : (s : Fin k) → Fin (outFields s) → Fin (inFields s) → Bool}
    {s : Fin k} {g : Fin (outFields s)} {fIdx : Nat} {acc : Array FieldEdge}
    {f : Fin (inFields s)} (hf1 : fIdx ≤ f.val) (hdep : subDep s g f = true) :
    FieldEdge.sub inFields outFields s f g ∈
      pushSubEdgesField inFields outFields subDep s g fIdx acc := by
  unfold pushSubEdgesField
  have hf : fIdx < inFields s := Nat.lt_of_le_of_lt hf1 f.isLt
  simp only [hf, ↓reduceDIte]
  by_cases heq : fIdx = f.val
  · have hfeq : (⟨fIdx, hf⟩ : Fin (inFields s)) = f := Fin.ext heq
    rw [hfeq, hdep]
    simp only [↓reduceIte]
    exact mem_pushSubEdgesField_mono (Array.mem_push.mpr (Or.inr rfl))
  · exact mem_pushSubEdgesField (by omega) hdep
termination_by inFields s - fIdx

private theorem mem_pushSubEdgesSlot {k : Nat} {inFields outFields : Fin k → Nat}
    {subDep : (s : Fin k) → Fin (outFields s) → Fin (inFields s) → Bool}
    {s : Fin k} {gIdx : Nat} {acc : Array FieldEdge}
    {g : Fin (outFields s)} {f : Fin (inFields s)}
    (hg1 : gIdx ≤ g.val) (hdep : subDep s g f = true) :
    FieldEdge.sub inFields outFields s f g ∈
      pushSubEdgesSlot inFields outFields subDep s gIdx acc := by
  unfold pushSubEdgesSlot
  have hg : gIdx < outFields s := Nat.lt_of_le_of_lt hg1 g.isLt
  simp only [hg, ↓reduceDIte]
  by_cases heq : gIdx = g.val
  · have hgeq : (⟨gIdx, hg⟩ : Fin (outFields s)) = g := Fin.ext heq
    rw [hgeq]
    exact mem_pushSubEdgesSlot_mono (mem_pushSubEdgesField (Nat.zero_le _) hdep)
  · exact mem_pushSubEdgesSlot (by omega) hdep
termination_by outFields s - gIdx

/-- Collect all `subDep` and `glueDep` edges of `fd` into a flat `Array FieldEdge`. -/
def collectFieldEdges {k : Nat} {inFields outFields : Fin k → Nat}
    (fd : FieldDep k inFields outFields) : Array FieldEdge :=
  let subEdges := (List.finRange k).foldl
    (fun acc s => pushSubEdgesSlot inFields outFields fd.subDep s 0 acc) #[]
  (List.finRange k).foldl (fun acc s' =>
    (List.finRange (inFields s')).foldl (fun acc f' =>
      (List.finRange k).foldl (fun acc s =>
        (List.finRange (outFields s)).foldl (fun acc g =>
          if fd.glueDep s' f' s g then
            acc.push (FieldEdge.glue inFields outFields s g s' f')
          else acc) acc) acc) acc) subEdges

private theorem mem_foldl_push_mono {α : Type} {f : Array FieldEdge → α → Array FieldEdge}
    (hf : ∀ acc a, ∀ e ∈ acc, e ∈ f acc a)
    {xs : List α} {acc : Array FieldEdge} {e : FieldEdge} (he : e ∈ acc) :
    e ∈ xs.foldl f acc := by
  induction xs generalizing acc with
  | nil => exact he
  | cons x xs ih => exact ih (hf acc x e he)

private theorem mem_foldl_push_mem {α : Type} {f : Array FieldEdge → α → Array FieldEdge}
    (hfMono : ∀ acc a, ∀ e ∈ acc, e ∈ f acc a)
    {xs : List α} {x : α} (hx : x ∈ xs) {e : FieldEdge}
    (hHere : ∀ acc, e ∈ f acc x) (acc : Array FieldEdge) :
    e ∈ xs.foldl f acc := by
  induction xs generalizing acc with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact mem_foldl_push_mono hfMono (hHere acc)
    · exact ih hmem (f acc y)

theorem subDep_mem_collectFieldEdges {k : Nat} {inFields outFields : Fin k → Nat}
    (fd : FieldDep k inFields outFields) (s : Fin k)
    (g : Fin (outFields s)) (f : Fin (inFields s))
    (h : fd.subDep s g f = true) :
    FieldEdge.sub inFields outFields s f g ∈ collectFieldEdges fd := by
  unfold collectFieldEdges
  have hSubMono : ∀ (acc : Array FieldEdge) (t : Fin k), ∀ e ∈ acc,
      e ∈ pushSubEdgesSlot inFields outFields fd.subDep t 0 acc :=
    fun acc t e he => mem_pushSubEdgesSlot_mono he
  have hSub : FieldEdge.sub inFields outFields s f g ∈
      (List.finRange k).foldl
        (fun acc t => pushSubEdgesSlot inFields outFields fd.subDep t 0 acc) #[] :=
    mem_foldl_push_mem hSubMono (List.mem_finRange s)
      (fun acc => mem_pushSubEdgesSlot (Nat.zero_le _) h) #[]
  apply mem_foldl_push_mono _ hSub
  intro acc _ e he
  apply mem_foldl_push_mono _ he
  intro acc' _ e' he'
  apply mem_foldl_push_mono _ he'
  intro acc'' _ e'' he''
  apply mem_foldl_push_mono _ he''
  intro acc''' g' e''' he'''
  split
  · exact Array.mem_push.mpr (Or.inl he''')
  · exact he'''

theorem glueDep_mem_collectFieldEdges {k : Nat} {inFields outFields : Fin k → Nat}
    (fd : FieldDep k inFields outFields) (s' : Fin k) (f' : Fin (inFields s'))
    (s : Fin k) (g : Fin (outFields s)) (h : fd.glueDep s' f' s g = true) :
    FieldEdge.glue inFields outFields s g s' f' ∈ collectFieldEdges fd := by
  unfold collectFieldEdges
  have hL4 : ∀ (acc : Array FieldEdge) (g0 : Fin (outFields s)) (e : FieldEdge),
      e ∈ acc →
      e ∈ (if fd.glueDep s' f' s g0 then
        acc.push (FieldEdge.glue inFields outFields s g0 s' f') else acc) := by
    intro acc g0 e he
    split
    · exact Array.mem_push.mpr (Or.inl he)
    · exact he
  have hL3 : ∀ (acc : Array FieldEdge) (s0 : Fin k) (e : FieldEdge),
      e ∈ acc →
      e ∈ (List.finRange (outFields s0)).foldl (fun acc g0 =>
        if fd.glueDep s' f' s0 g0 then
          acc.push (FieldEdge.glue inFields outFields s0 g0 s' f') else acc) acc := by
    intro acc s0 e he
    exact mem_foldl_push_mono (fun a x e' he' => by
      split
      · exact Array.mem_push.mpr (Or.inl he')
      · exact he') he
  have hL2 : ∀ (acc : Array FieldEdge) (f0 : Fin (inFields s')) (e : FieldEdge),
      e ∈ acc →
      e ∈ (List.finRange k).foldl (fun acc s0 =>
        (List.finRange (outFields s0)).foldl (fun acc g0 =>
          if fd.glueDep s' f0 s0 g0 then
            acc.push (FieldEdge.glue inFields outFields s0 g0 s' f0) else acc) acc) acc := by
    intro acc f0 e he
    apply mem_foldl_push_mono _ he
    intro a s0 e' he'
    apply mem_foldl_push_mono _ he'
    intro a' g0 e'' he''
    split
    · exact Array.mem_push.mpr (Or.inl he'')
    · exact he''
  have hL1 : ∀ (acc : Array FieldEdge) (s0' : Fin k) (e : FieldEdge),
      e ∈ acc →
      e ∈ (List.finRange (inFields s0')).foldl (fun acc f0 =>
        (List.finRange k).foldl (fun acc s0 =>
          (List.finRange (outFields s0)).foldl (fun acc g0 =>
            if fd.glueDep s0' f0 s0 g0 then
              acc.push (FieldEdge.glue inFields outFields s0 g0 s0' f0)
            else acc) acc) acc) acc := by
    intro acc s0' e he
    apply mem_foldl_push_mono _ he
    intro a f0 e' he'
    apply mem_foldl_push_mono _ he'
    intro a' s0 e'' he''
    apply mem_foldl_push_mono _ he''
    intro a'' g0 e''' he'''
    split
    · exact Array.mem_push.mpr (Or.inl he''')
    · exact he'''
  refine mem_foldl_push_mem hL1 (List.mem_finRange s') (fun acc => ?_) _
  refine mem_foldl_push_mem hL2 (List.mem_finRange f') (fun acc => ?_) _
  refine mem_foldl_push_mem hL3 (List.mem_finRange s) (fun acc => ?_) _
  refine mem_foldl_push_mem hL4 (List.mem_finRange g) (fun acc => ?_) _
  simp only [h, ↓reduceIte]
  exact Array.mem_push.mpr (Or.inr rfl)

/-! ## 4. Sound Lifting Theorems (`fieldRank_lifts_portAcyclic`, `fieldDep_lifts_subDep`) -/

/-- Lift a field-level submodule dependency matrix to bit-level `SubDepFn` via `ownerField`. -/
def liftSubDep {k : Nat} {ifaces : Fin k → BlackboxIface}
    (inLayouts : (s : Fin k) → PortLayout (ifaces s).nIn)
    (outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut)
    (subFieldDep : (s : Fin k) →
      Fin (outLayouts s).fields.size → Fin (inLayouts s).fields.size → Bool) :
    SubDepFn k ifaces :=
  fun s j i => subFieldDep s (ownerField (outLayouts s) j) (ownerField (inLayouts s) i)

/-- Lift a field-level glue dependency matrix to bit-level `GlueDepFn` via `ownerField`. -/
def liftGlueDep {k : Nat} {ifaces : Fin k → BlackboxIface}
    (inLayouts : (s : Fin k) → PortLayout (ifaces s).nIn)
    (outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut)
    (glueFieldDep : (s' : Fin k) → Fin (inLayouts s').fields.size →
      (s : Fin k) → Fin (outLayouts s).fields.size → Bool) :
    GlueDepFn k ifaces :=
  fun s' i s j => glueFieldDep s' (ownerField (inLayouts s') i) s (ownerField (outLayouts s) j)

/-- Lift a field-level topological rank uniformly to every bit inside each field. -/
def liftRank {k : Nat} {ifaces : Fin k → BlackboxIface}
    (inLayouts : (s : Fin k) → PortLayout (ifaces s).nIn)
    (outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut)
    (fRank : FieldRank k
      (fun s => (inLayouts s).fields.size)
      (fun s => (outLayouts s).fields.size)) :
    Port k ifaces → Nat
  | .subIn s i => fRank (.subIn s (ownerField (inLayouts s) i))
  | .subOut s j => fRank (.subOut s (ownerField (outLayouts s) j))

/-- Core Rank-Lifting Theorem: an acyclic field-level dependency graph (`FieldAcyclic`)
expands uniformly to a valid bit-level `Compose.PortAcyclic` witness in `O(|fields|)` time. -/
theorem fieldRank_lifts_portAcyclic {k : Nat} {ifaces : Fin k → BlackboxIface}
    (inLayouts : (s : Fin k) → PortLayout (ifaces s).nIn)
    (outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut)
    (fd : FieldDep k (fun s => (inLayouts s).fields.size) (fun s => (outLayouts s).fields.size))
    (fRank : FieldRank k
      (fun s => (inLayouts s).fields.size)
      (fun s => (outLayouts s).fields.size))
    (hAcyc : FieldAcyclic fd fRank) :
    PortAcyclic
      (liftSubDep inLayouts outLayouts fd.subDep)
      (liftGlueDep inLayouts outLayouts fd.glueDep)
      (liftRank inLayouts outLayouts fRank) := by
  intro p1 p2 hed
  cases hed with
  | @sub s i j h => exact hAcyc.1 s _ _ h
  | @glue s j s' i h => exact hAcyc.2 s' _ s _ h

/-- Decidable Checker Rank-Lifting Theorem: `checkFieldAcyclic edges ranks = true` directly
discharges bit-level `Compose.PortAcyclic` whenever `edges` covers `fd`. -/
theorem fieldCheck_lifts_portAcyclic {k : Nat} {ifaces : Fin k → BlackboxIface}
    (inLayouts : (s : Fin k) → PortLayout (ifaces s).nIn)
    (outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut)
    (fd : FieldDep k (fun s => (inLayouts s).fields.size) (fun s => (outLayouts s).fields.size))
    (edges : Array FieldEdge) (ranks : Array Nat)
    (hSubCov : ∀ s g f, fd.subDep s g f = true →
      FieldEdge.sub (fun t => (inLayouts t).fields.size)
        (fun t => (outLayouts t).fields.size) s f g ∈ edges)
    (hGlueCov : ∀ s' f' s g, fd.glueDep s' f' s g = true →
      FieldEdge.glue (fun t => (inLayouts t).fields.size)
        (fun t => (outLayouts t).fields.size) s g s' f' ∈ edges)
    (hCheck : checkFieldAcyclic edges ranks = true) :
    PortAcyclic
      (liftSubDep inLayouts outLayouts fd.subDep)
      (liftGlueDep inLayouts outLayouts fd.glueDep)
      (liftRank inLayouts outLayouts
        (FieldRank.ofArray (fun s => (inLayouts s).fields.size)
          (fun s => (outLayouts s).fields.size) ranks)) := by
  have hsnd := checkFieldAcyclic_sound hCheck
  refine fieldRank_lifts_portAcyclic inLayouts outLayouts fd _ ⟨?_, ?_⟩
  · intro s g f hsub
    rcases hsnd _ (hSubCov s g f hsub) with ⟨hs, hd, hlt⟩
    dsimp only [FieldRank.ofArray, fieldNodeId, FieldEdge.sub, Array.getD] at hs hd ⊢
    simp only [hs, hd, ↓reduceDIte]
    exact hlt
  · intro s' f' s g hglue
    rcases hsnd _ (hGlueCov s' f' s g hglue) with ⟨hs, hd, hlt⟩
    dsimp only [FieldRank.ofArray, fieldNodeId, FieldEdge.glue, Array.getD] at hs hd ⊢
    simp only [hs, hd, ↓reduceDIte]
    exact hlt

/-- Per-field combinational non-interference for a submodule `c`: every output field `g`
depends only on input fields `f` with `fieldDep g f = true`. -/
def RespectsFieldOutDeps (c : SeqCircuit) {iface : BlackboxIface}
    (hIn : c.nIn = iface.nIn) (hOut : c.nOut = iface.nOut)
    (inLayout : PortLayout iface.nIn) (outLayout : PortLayout iface.nOut)
    (fieldDep : Fin outLayout.fields.size → Fin inLayout.fields.size → Bool) : Prop :=
  ∀ (g : Fin outLayout.fields.size) (inp1 inp2 : Bits iface.nIn) (st : Bits c.nReg),
    (∀ f : Fin inLayout.fields.size, fieldDep g f = true →
      AgreeOnField inLayout.fields[f] inp1 inp2) →
    AgreeOnField outLayout.fields[g]
      (fun j => c.outFn (Bits.cast hIn.symm inp1) st (j.cast hOut.symm))
      (fun j => c.outFn (Bits.cast hIn.symm inp2) st (j.cast hOut.symm))

/-- Listed-input-fields form of `RespectsFieldOutDeps`. -/
def RespectsListedOutDeps (c : SeqCircuit) {iface : BlackboxIface}
    (hIn : c.nIn = iface.nIn) (hOut : c.nOut = iface.nOut)
    (inLayout : PortLayout iface.nIn) (outLayout : PortLayout iface.nOut)
    (deps : Fin outLayout.fields.size → List (Fin inLayout.fields.size)) : Prop :=
  ∀ (g : Fin outLayout.fields.size) (inp1 inp2 : Bits iface.nIn) (st : Bits c.nReg),
    (∀ f ∈ deps g, AgreeOnField inLayout.fields[f] inp1 inp2) →
    AgreeOnField outLayout.fields[g]
      (fun j => c.outFn (Bits.cast hIn.symm inp1) st (j.cast hOut.symm))
      (fun j => c.outFn (Bits.cast hIn.symm inp2) st (j.cast hOut.symm))

/-- Submodule Dependency-Lifting Theorem: per-field output non-interference lifts soundly to
bit-level `Compose.RespectsOutDeps` for all bits inside every field. -/
theorem fieldDep_lifts_subDep {c : SeqCircuit} {iface : BlackboxIface}
    {hIn : c.nIn = iface.nIn} {hOut : c.nOut = iface.nOut}
    (inLayout : PortLayout iface.nIn) (outLayout : PortLayout iface.nOut)
    {fieldDep : Fin outLayout.fields.size → Fin inLayout.fields.size → Bool}
    (hResp : RespectsFieldOutDeps c hIn hOut inLayout outLayout fieldDep) :
    RespectsOutDeps c hIn hOut
      (fun j i => fieldDep (ownerField outLayout j) (ownerField inLayout i)) := by
  intro j inp1 inp2 st hAgree
  let g := ownerField outLayout j
  have hOutAgree : AgreeOnField outLayout.fields[g]
      (fun j' => c.outFn (Bits.cast hIn.symm inp1) st (j'.cast hOut.symm))
      (fun j' => c.outFn (Bits.cast hIn.symm inp2) st (j'.cast hOut.symm)) := by
    apply hResp g inp1 inp2 st
    intro f hdep i hiCont
    have hOwn : ownerField inLayout i = f := ownerField_unique inLayout hiCont
    apply hAgree i
    dsimp only
    rw [hOwn]
    exact hdep
  exact hOutAgree j (ownerField_contains outLayout j)

/-- Listed-fields specialization of `fieldDep_lifts_subDep`. -/
theorem listedFieldDep_lifts_subDep {c : SeqCircuit} {iface : BlackboxIface}
    {hIn : c.nIn = iface.nIn} {hOut : c.nOut = iface.nOut}
    (inLayout : PortLayout iface.nIn) (outLayout : PortLayout iface.nOut)
    {deps : Fin outLayout.fields.size → List (Fin inLayout.fields.size)}
    (hResp : RespectsListedOutDeps c hIn hOut inLayout outLayout deps) :
    RespectsOutDeps c hIn hOut
      (fun j i => (deps (ownerField outLayout j)).contains (ownerField inLayout i)) := by
  apply fieldDep_lifts_subDep inLayout outLayout
    (fieldDep := fun g f => (deps g).contains f)
  intro g inp1 inp2 st hAgree
  apply hResp g inp1 inp2 st
  intro f hf
  exact hAgree f (List.contains_iff_mem.mpr hf)

/-- Per-field combinational non-interference for a top-level `GlueCircuit`: each driven
submodule input field `(s', f')` depends only on submodule output fields `(s, g)` with
`glueFieldDep s' f' s g = true`. -/
def RespectsFieldGlueDeps {k : Nat} {ifaces : Fin k → BlackboxIface}
    (glue : GlueCircuit k ifaces)
    (inLayouts : (s : Fin k) → PortLayout (ifaces s).nIn)
    (outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut)
    (glueFieldDep : (s' : Fin k) → Fin (inLayouts s').fields.size →
      (s : Fin k) → Fin (outLayouts s).fields.size → Bool) : Prop :=
  ∀ s' f' inp gSt out1 out2,
    (∀ s g, glueFieldDep s' f' s g = true →
      AgreeOnField (outLayouts s).fields[g] (out1 s) (out2 s)) →
    AgreeOnField (inLayouts s').fields[f']
      (fun i => glue.subInFn inp gSt out1 s' i)
      (fun i => glue.subInFn inp gSt out2 s' i)

/-- Glue Dependency-Lifting Theorem: per-field glue non-interference lifts soundly to
bit-level `Compose.RespectsGlueDeps`. -/
theorem fieldDep_lifts_glueDep {k : Nat} {ifaces : Fin k → BlackboxIface}
    {glue : GlueCircuit k ifaces}
    (inLayouts : (s : Fin k) → PortLayout (ifaces s).nIn)
    (outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut)
    {glueFieldDep : (s' : Fin k) → Fin (inLayouts s').fields.size →
      (s : Fin k) → Fin (outLayouts s).fields.size → Bool}
    (hResp : RespectsFieldGlueDeps glue inLayouts outLayouts glueFieldDep) :
    RespectsGlueDeps glue (liftGlueDep inLayouts outLayouts glueFieldDep) := by
  intro s' i inp gSt out1 out2 hAgree
  let f' := ownerField (inLayouts s') i
  have hInAgree : AgreeOnField (inLayouts s').fields[f']
      (fun i' => glue.subInFn inp gSt out1 s' i')
      (fun i' => glue.subInFn inp gSt out2 s' i') := by
    apply hResp s' f' inp gSt out1 out2
    intro s g hdep j hjCont
    have hOwn : ownerField (outLayouts s) j = g := ownerField_unique (outLayouts s) hjCont
    apply hAgree s j
    dsimp only [liftGlueDep]
    rw [hOwn]
    exact hdep
  exact hInAgree i (ownerField_contains (inLayouts s') i)

/-! ## 5. Field-Level Hierarchical Systems & Compositional Equivalence Theorems -/

/-- Hierarchical sequential system specification parameterized by compact field/bus layouts
and a field-level dependency graph (`edges`, `ranks`), avoiding `O(|bits|²)` kernel checks. -/
structure FieldHierSpec (k : Nat) (ifaces : Fin k → BlackboxIface) where
  inLayouts : (s : Fin k) → PortLayout (ifaces s).nIn
  outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut
  glue : GlueCircuit k ifaces
  subs : (s : Fin k) → SeqCircuit
  subInOk : ∀ s, (subs s).nIn = (ifaces s).nIn
  subOutOk : ∀ s, (subs s).nOut = (ifaces s).nOut
  fieldDep : FieldDep k
    (fun s => (inLayouts s).fields.size)
    (fun s => (outLayouts s).fields.size)
  edges : Array FieldEdge
  ranks : Array Nat
  subDepCovered : ∀ s g f, fieldDep.subDep s g f = true →
    FieldEdge.sub (fun t => (inLayouts t).fields.size)
      (fun t => (outLayouts t).fields.size) s f g ∈ edges
  glueDepCovered : ∀ s' f' s g, fieldDep.glueDep s' f' s g = true →
    FieldEdge.glue (fun t => (inLayouts t).fields.size)
      (fun t => (outLayouts t).fields.size) s g s' f' ∈ edges
  subRespectsField : ∀ s, RespectsFieldOutDeps (subs s) (subInOk s) (subOutOk s)
    (inLayouts s) (outLayouts s) (fieldDep.subDep s)
  glueRespectsField : RespectsFieldGlueDeps glue inLayouts outLayouts fieldDep.glueDep

namespace FieldHierSpec

/-- Smart constructor building `fieldDep` and edge-coverage proofs directly from an explicit
array of field edges `edges`. -/
def ofEdges {k : Nat} {ifaces : Fin k → BlackboxIface}
    (inLayouts : (s : Fin k) → PortLayout (ifaces s).nIn)
    (outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut)
    (glue : GlueCircuit k ifaces)
    (subs : (s : Fin k) → SeqCircuit)
    (subInOk : ∀ s, (subs s).nIn = (ifaces s).nIn)
    (subOutOk : ∀ s, (subs s).nOut = (ifaces s).nOut)
    (edges : Array FieldEdge) (ranks : Array Nat)
    (subRespectsField : ∀ s, RespectsFieldOutDeps (subs s) (subInOk s) (subOutOk s)
      (inLayouts s) (outLayouts s)
      ((FieldDep.ofEdges (fun t => (inLayouts t).fields.size)
        (fun t => (outLayouts t).fields.size) edges).subDep s))
    (glueRespectsField : RespectsFieldGlueDeps glue inLayouts outLayouts
      (FieldDep.ofEdges (fun t => (inLayouts t).fields.size)
        (fun t => (outLayouts t).fields.size) edges).glueDep) :
    FieldHierSpec k ifaces where
  inLayouts := inLayouts
  outLayouts := outLayouts
  glue := glue
  subs := subs
  subInOk := subInOk
  subOutOk := subOutOk
  fieldDep := FieldDep.ofEdges (fun t => (inLayouts t).fields.size)
    (fun t => (outLayouts t).fields.size) edges
  edges := edges
  ranks := ranks
  subDepCovered := fun _ _ _ h => hasFieldEdgeAux_sound h
  glueDepCovered := fun _ _ _ _ h => hasFieldEdgeAux_sound h
  subRespectsField := subRespectsField
  glueRespectsField := glueRespectsField

/-- Smart constructor automatically collecting `edges` from a given `fieldDep`. -/
def ofFieldDep {k : Nat} {ifaces : Fin k → BlackboxIface}
    (inLayouts : (s : Fin k) → PortLayout (ifaces s).nIn)
    (outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut)
    (glue : GlueCircuit k ifaces)
    (subs : (s : Fin k) → SeqCircuit)
    (subInOk : ∀ s, (subs s).nIn = (ifaces s).nIn)
    (subOutOk : ∀ s, (subs s).nOut = (ifaces s).nOut)
    (fieldDep : FieldDep k
      (fun s => (inLayouts s).fields.size)
      (fun s => (outLayouts s).fields.size))
    (ranks : Array Nat)
    (subRespectsField : ∀ s, RespectsFieldOutDeps (subs s) (subInOk s) (subOutOk s)
      (inLayouts s) (outLayouts s) (fieldDep.subDep s))
    (glueRespectsField : RespectsFieldGlueDeps glue inLayouts outLayouts fieldDep.glueDep) :
    FieldHierSpec k ifaces where
  inLayouts := inLayouts
  outLayouts := outLayouts
  glue := glue
  subs := subs
  subInOk := subInOk
  subOutOk := subOutOk
  fieldDep := fieldDep
  edges := collectFieldEdges fieldDep
  ranks := ranks
  subDepCovered := subDep_mem_collectFieldEdges fieldDep
  glueDepCovered := glueDep_mem_collectFieldEdges fieldDep
  subRespectsField := subRespectsField
  glueRespectsField := glueRespectsField

/-- Lift a `FieldHierSpec` plus a `checkFieldAcyclic = true` witness into a bit-level
`Compose.HierSystem`. -/
def toHierSystem {k : Nat} {ifaces : Fin k → BlackboxIface}
    (spec : FieldHierSpec k ifaces)
    (hAcyclic : checkFieldAcyclic spec.edges spec.ranks = true) :
    HierSystem k ifaces where
  glue := spec.glue
  subs := spec.subs
  subInOk := spec.subInOk
  subOutOk := spec.subOutOk
  subDep := liftSubDep spec.inLayouts spec.outLayouts spec.fieldDep.subDep
  glueDep := liftGlueDep spec.inLayouts spec.outLayouts spec.fieldDep.glueDep
  rank := liftRank spec.inLayouts spec.outLayouts
    (FieldRank.ofArray (fun s => (spec.inLayouts s).fields.size)
      (fun s => (spec.outLayouts s).fields.size) spec.ranks)
  acyclic := fieldCheck_lifts_portAcyclic spec.inLayouts spec.outLayouts spec.fieldDep
    spec.edges spec.ranks spec.subDepCovered spec.glueDepCovered hAcyclic
  subRespects s := fieldDep_lifts_subDep (spec.inLayouts s) (spec.outLayouts s)
    (spec.subRespectsField s)
  glueRespects := fieldDep_lifts_glueDep spec.inLayouts spec.outLayouts spec.glueRespectsField

end FieldHierSpec

/-- Drop-in wrapper around `Compose.compose_equiv` driven by compact `checkFieldAcyclic = true`
witnesses rather than bit-level `PortAcyclic`. -/
theorem compose_equiv_of_fieldAcyclic {k : Nat} {ifaces : Fin k → BlackboxIface}
    (specG specI : FieldHierSpec k ifaces)
    (hAcyclicG : checkFieldAcyclic specG.edges specG.ranks = true)
    (hAcyclicI : checkFieldAcyclic specI.edges specI.ranks = true)
    (hIn : specI.glue.nIn = specG.glue.nIn) (hOut : specI.glue.nOut = specG.glue.nOut)
    (R_glue Inv_glue : Bits specG.glue.nReg → Bits specI.glue.nReg → Prop)
    (subR subInv : (s : Fin k) → Bits (specG.subs s).nReg → Bits (specI.subs s).nReg → Prop)
    (subInAssume : (s : Fin k) → Bits (ifaces s).nIn → Prop)
    (hGlue : GlueStepMiterHolds specG.glue specI.glue hIn hOut R_glue Inv_glue subInAssume)
    (hSubs : ∀ s : Fin k,
      StepMiterHolds (specG.subs s) (specI.subs s)
        ((specI.subInOk s).trans (specG.subInOk s).symm)
        ((specI.subOutOk s).trans (specG.subOutOk s).symm)
        (subR s) (subInv s))
    (hDomG : ∀ s inp' stG, subInAssume s inp' →
      (specG.subs s).assume (Bits.cast (specG.subInOk s).symm inp') stG)
    (hDomI : ∀ s inp' stI, subInAssume s inp' →
      (specI.subs s).assume (Bits.cast (specI.subInOk s).symm inp') stI) :
    TraceEquiv
      (composeCircuit (specG.toHierSystem hAcyclicG))
      (composeCircuit (specI.toHierSystem hAcyclicI)) hIn hOut
      (fun stG stI =>
        ProdStateRel (specG.toHierSystem hAcyclicG) (specI.toHierSystem hAcyclicI)
          R_glue subR stG stI ∧
        ProdStateRel (specG.toHierSystem hAcyclicG) (specI.toHierSystem hAcyclicI)
          Inv_glue subInv stG stI) :=
  compose_equiv (specG.toHierSystem hAcyclicG) (specI.toHierSystem hAcyclicI)
    hIn hOut R_glue Inv_glue subR subInv subInAssume hGlue hSubs hDomG hDomI

/-- Drop-in wrapper around `Compose.compose_reuse_identical` driven by compact
`checkFieldAcyclic = true` witnesses. -/
theorem compose_reuse_identical_of_fieldAcyclic {nRep nOther : Nat}
    {ifaces : Fin (nRep + nOther) → BlackboxIface}
    (specG specI : FieldHierSpec (nRep + nOther) ifaces)
    (hAcyclicG : checkFieldAcyclic specG.edges specG.ranks = true)
    (hAcyclicI : checkFieldAcyclic specI.edges specI.ranks = true)
    (hIn : specI.glue.nIn = specG.glue.nIn) (hOut : specI.glue.nOut = specG.glue.nOut)
    (coreIface : BlackboxIface)
    (coreG coreI : SeqCircuit)
    (hCoreInG : coreG.nIn = coreIface.nIn) (hCoreOutG : coreG.nOut = coreIface.nOut)
    (hCoreInI : coreI.nIn = coreIface.nIn) (hCoreOutI : coreI.nOut = coreIface.nOut)
    (hRepIface : ∀ s : Fin (nRep + nOther), s.val < nRep → ifaces s = coreIface)
    (hRepSubG : ∀ s : Fin (nRep + nOther), s.val < nRep → specG.subs s = coreG)
    (hRepSubI : ∀ s : Fin (nRep + nOther), s.val < nRep → specI.subs s = coreI)
    (coreR coreInv : Bits coreG.nReg → Bits coreI.nReg → Prop)
    (coreInAssume : Bits coreIface.nIn → Prop)
    (hCoreStep :
      StepMiterHolds coreG coreI
        (hCoreInI.trans hCoreInG.symm) (hCoreOutI.trans hCoreOutG.symm)
        coreR coreInv)
    (hCoreDomG : ∀ inp' stG, coreInAssume inp' →
      coreG.assume (Bits.cast hCoreInG.symm inp') stG)
    (hCoreDomI : ∀ inp' stI, coreInAssume inp' →
      coreI.assume (Bits.cast hCoreInI.symm inp') stI)
    (R_glue Inv_glue : Bits specG.glue.nReg → Bits specI.glue.nReg → Prop)
    (otherR otherInv :
      (s : Fin (nRep + nOther)) → Bits (specG.subs s).nReg → Bits (specI.subs s).nReg → Prop)
    (otherInAssume : (s : Fin (nRep + nOther)) → Bits (ifaces s).nIn → Prop)
    (hOtherSteps : ∀ s : Fin (nRep + nOther), ¬ s.val < nRep →
      StepMiterHolds (specG.subs s) (specI.subs s)
        ((specI.subInOk s).trans (specG.subInOk s).symm)
        ((specI.subOutOk s).trans (specG.subOutOk s).symm)
        (otherR s) (otherInv s))
    (hOtherDomG : ∀ s, ¬ s.val < nRep → ∀ inp' stG, otherInAssume s inp' →
      (specG.subs s).assume (Bits.cast (specG.subInOk s).symm inp') stG)
    (hOtherDomI : ∀ s, ¬ s.val < nRep → ∀ inp' stI, otherInAssume s inp' →
      (specI.subs s).assume (Bits.cast (specI.subInOk s).symm inp') stI)
    (hGlue : GlueStepMiterHolds specG.glue specI.glue hIn hOut R_glue Inv_glue
      (fun s inp' =>
        if h : s.val < nRep then
          coreInAssume (Bits.cast (congrArg BlackboxIface.nIn (hRepIface s h)) inp')
        else otherInAssume s inp')) :
    TraceEquiv
      (composeCircuit (specG.toHierSystem hAcyclicG))
      (composeCircuit (specI.toHierSystem hAcyclicI)) hIn hOut
      (fun stG stI =>
        ProdStateRel (specG.toHierSystem hAcyclicG) (specI.toHierSystem hAcyclicI) R_glue
          (fun s stGs stIs =>
            if h : s.val < nRep then
              coreR (Bits.cast (congrArg SeqCircuit.nReg (hRepSubG s h)) stGs)
                    (Bits.cast (congrArg SeqCircuit.nReg (hRepSubI s h)) stIs)
            else otherR s stGs stIs) stG stI ∧
        ProdStateRel (specG.toHierSystem hAcyclicG) (specI.toHierSystem hAcyclicI) Inv_glue
          (fun s stGs stIs =>
            if h : s.val < nRep then
              coreInv (Bits.cast (congrArg SeqCircuit.nReg (hRepSubG s h)) stGs)
                      (Bits.cast (congrArg SeqCircuit.nReg (hRepSubI s h)) stIs)
            else otherInv s stGs stIs) stG stI) :=
  compose_reuse_identical (specG.toHierSystem hAcyclicG) (specI.toHierSystem hAcyclicI)
    hIn hOut coreIface coreG coreI hCoreInG hCoreOutG hCoreInI hCoreOutI
    hRepIface hRepSubG hRepSubI coreR coreInv coreInAssume
    hCoreStep hCoreDomG hCoreDomI R_glue Inv_glue
    otherR otherInv otherInAssume hOtherSteps hOtherDomG hOtherDomI hGlue

/-! ## 6. Manifest / Batch-Equivalence Composition (`compose_equiv_of_manifest`) -/

/-- Named leaf module equivalence entry in a batch CEC manifest, verified once and shared
across any number of hierarchical slots mapped to it. -/
structure LeafEquivEntry where
  name : String
  iface : BlackboxIface
  gold : SeqCircuit
  impl : SeqCircuit
  hInG : gold.nIn = iface.nIn
  hOutG : gold.nOut = iface.nOut
  hInI : impl.nIn = iface.nIn
  hOutI : impl.nOut = iface.nOut
  R : Bits gold.nReg → Bits impl.nReg → Prop
  Inv : Bits gold.nReg → Bits impl.nReg → Prop := fun _ _ => True
  inAssume : Bits iface.nIn → Prop := fun _ => True
  stepOk : StepMiterHolds gold impl
    (hInI.trans hInG.symm) (hOutI.trans hOutG.symm) R Inv
  domG : ∀ inp' stG, inAssume inp' →
    gold.assume (Bits.cast hInG.symm inp') stG
  domI : ∀ inp' stI, inAssume inp' →
    impl.assume (Bits.cast hInI.symm inp') stI

/-- Look up the first manifest entry index matching `name`. -/
def findManifestEntry (manifest : List LeafEquivEntry) (name : String) :
    Option (Fin manifest.length) :=
  (List.finRange manifest.length).find? fun idx => (manifest[idx]).name == name

private theorem stepMiterHolds_congr {g1 g2 i1 i2 : SeqCircuit}
    (hg : g1 = g2) (hi : i1 = i2)
    {hIn1 : i1.nIn = g1.nIn} {hOut1 : i1.nOut = g1.nOut}
    {hIn2 : i2.nIn = g2.nIn} {hOut2 : i2.nOut = g2.nOut}
    {R1 Inv1 : Bits g1.nReg → Bits i1.nReg → Prop}
    {R2 Inv2 : Bits g2.nReg → Bits i2.nReg → Prop}
    (hR : ∀ sG sI, R1 sG sI ↔
      R2 (Bits.cast (congrArg SeqCircuit.nReg hg) sG)
         (Bits.cast (congrArg SeqCircuit.nReg hi) sI))
    (hInv : ∀ sG sI, Inv1 sG sI ↔
      Inv2 (Bits.cast (congrArg SeqCircuit.nReg hg) sG)
           (Bits.cast (congrArg SeqCircuit.nReg hi) sI))
    (hstep : StepMiterHolds g2 i2 hIn2 hOut2 R2 Inv2) :
    StepMiterHolds g1 i1 hIn1 hOut1 R1 Inv1 := by
  subst hg
  subst hi
  intro inp sG sI inpI hAG hAI hR1 hI1
  have hm := hstep inp sG sI hAG hAI ((hR sG sI).mp hR1) ((hInv sG sI).mp hI1)
  refine ⟨?_, ?_, ?_⟩
  · simpa [Bits.cast_apply, inpI] using hm.1
  · exact (hR _ _).mpr (by simpa [Bits.cast_rfl] using hm.2.1)
  · exact (hInv _ _).mpr (by simpa [Bits.cast_rfl] using hm.2.2)

private theorem assume_congr {c1 c2 : SeqCircuit} {if1 if2 : BlackboxIface}
    (hc : c1 = c2) (hif : if1 = if2)
    (hIn1 : c1.nIn = if1.nIn) (hIn2 : c2.nIn = if2.nIn)
    {inAssume : Bits if2.nIn → Prop}
    (hdom : ∀ inp' st, inAssume inp' → c2.assume (Bits.cast hIn2.symm inp') st)
    (inp' : Bits if1.nIn) (st : Bits c1.nReg)
    (hass : inAssume (Bits.cast (congrArg BlackboxIface.nIn hif) inp')) :
    c1.assume (Bits.cast hIn1.symm inp') st := by
  subst hc
  subst hif
  simpa [Bits.cast_rfl] using hdom inp' st hass

/-- Batch / Manifest-Equivalence Theorem: given a list of named leaf equivalence results
`manifest`, an instance-reuse `shareMap` assigning each of the `k` system slots to a manifest
entry, a glue miter `hGlue`, and `checkFieldAcyclic = true` witnesses for gold and impl, the
composed hierarchical circuits are cycle-for-cycle `TraceEquiv`. -/
theorem compose_equiv_of_manifest {k : Nat} {ifaces : Fin k → BlackboxIface}
    (manifest : List LeafEquivEntry)
    (shareMap : Fin k → Fin manifest.length)
    (specG specI : FieldHierSpec k ifaces)
    (hAcyclicG : checkFieldAcyclic specG.edges specG.ranks = true)
    (hAcyclicI : checkFieldAcyclic specI.edges specI.ranks = true)
    (hIn : specI.glue.nIn = specG.glue.nIn) (hOut : specI.glue.nOut = specG.glue.nOut)
    (hSlotIface : ∀ s, ifaces s = (manifest[shareMap s]).iface)
    (hSlotSubG : ∀ s, specG.subs s = (manifest[shareMap s]).gold)
    (hSlotSubI : ∀ s, specI.subs s = (manifest[shareMap s]).impl)
    (R_glue Inv_glue : Bits specG.glue.nReg → Bits specI.glue.nReg → Prop)
    (hGlue : GlueStepMiterHolds specG.glue specI.glue hIn hOut R_glue Inv_glue
      (fun s inp' => (manifest[shareMap s]).inAssume
        (Bits.cast (congrArg BlackboxIface.nIn (hSlotIface s)) inp'))) :
    TraceEquiv
      (composeCircuit (specG.toHierSystem hAcyclicG))
      (composeCircuit (specI.toHierSystem hAcyclicI)) hIn hOut
      (fun stG stI =>
        ProdStateRel (specG.toHierSystem hAcyclicG) (specI.toHierSystem hAcyclicI) R_glue
          (fun s stGs stIs =>
            (manifest[shareMap s]).R
              (Bits.cast (congrArg SeqCircuit.nReg (hSlotSubG s)) stGs)
              (Bits.cast (congrArg SeqCircuit.nReg (hSlotSubI s)) stIs)) stG stI ∧
        ProdStateRel (specG.toHierSystem hAcyclicG) (specI.toHierSystem hAcyclicI) Inv_glue
          (fun s stGs stIs =>
            (manifest[shareMap s]).Inv
              (Bits.cast (congrArg SeqCircuit.nReg (hSlotSubG s)) stGs)
              (Bits.cast (congrArg SeqCircuit.nReg (hSlotSubI s)) stIs)) stG stI) := by
  let subR : (s : Fin k) → Bits (specG.subs s).nReg → Bits (specI.subs s).nReg → Prop :=
    fun s stGs stIs =>
      (manifest[shareMap s]).R
        (Bits.cast (congrArg SeqCircuit.nReg (hSlotSubG s)) stGs)
        (Bits.cast (congrArg SeqCircuit.nReg (hSlotSubI s)) stIs)
  let subInv : (s : Fin k) → Bits (specG.subs s).nReg → Bits (specI.subs s).nReg → Prop :=
    fun s stGs stIs =>
      (manifest[shareMap s]).Inv
        (Bits.cast (congrArg SeqCircuit.nReg (hSlotSubG s)) stGs)
        (Bits.cast (congrArg SeqCircuit.nReg (hSlotSubI s)) stIs)
  let subInAssume : (s : Fin k) → Bits (ifaces s).nIn → Prop :=
    fun s inp' => (manifest[shareMap s]).inAssume
      (Bits.cast (congrArg BlackboxIface.nIn (hSlotIface s)) inp')
  refine compose_equiv_of_fieldAcyclic specG specI hAcyclicG hAcyclicI
    hIn hOut R_glue Inv_glue subR subInv subInAssume hGlue ?_ ?_ ?_
  · intro s
    exact stepMiterHolds_congr (hSlotSubG s) (hSlotSubI s)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (manifest[shareMap s]).stepOk
  · intro s inp' stG hass
    exact assume_congr (hSlotSubG s) (hSlotIface s) (specG.subInOk s)
      (manifest[shareMap s]).hInG (manifest[shareMap s]).domG inp' stG hass
  · intro s inp' stI hass
    exact assume_congr (hSlotSubI s) (hSlotIface s) (specI.subInOk s)
      (manifest[shareMap s]).hInI (manifest[shareMap s]).domI inp' stI hass

end

end LeanQbe.T.Examples.Cec.Seq
