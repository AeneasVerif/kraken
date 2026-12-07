module

public import LeanQbe.T.BlockLayout
import LeanQbe.T.RegaLabClean

/-!
# Target-Generic Combinatorial & Index-Map Lemmas for `BlockLayout` (`BlockLayoutLemmas`)

Proves:
1. `LayoutOpsLaw`: pure syntax laws for any `LayoutOps D C`.
2. `parseBlocksAux_reconstruct` / `assignSynLabels_origDirs`: exact directive reconstruction.
3. Label hygiene: `layoutDirs_label_mem_of_mem`, `layoutDirs_label_mem_or_syn`, and
   `layoutDirs_labelsUnique`.
4. `LayoutIndexMap`: exact index-to-index map `mapIdx : Nat → Nat` between `origCode` and
   `layoutDirs ops origCode` satisfying invariants (P1)–(P6), used by `BlockLayoutTarget` to lift
   any `Target` generically.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T
namespace BlockLayout

/-! ## 1. Syntax Consistency Laws & Index-Map Contract -/

/-- Pure syntax consistency laws required of any `LayoutOps D C` instantiation. -/
structure LayoutOpsLaw {D C : Type} (ops : LayoutOps D C) : Prop where
  labelOf_mkLabel : ∀ l, ops.labelOf? (ops.mkLabel l) = some l
  eq_mkLabel_of_labelOf : ∀ d l, ops.labelOf? d = some l → d = ops.mkLabel l
  jmpOf_mkJmp : ∀ l, ops.jmpOf? (ops.mkJmp l) = some l
  eq_mkJmp_of_jmpOf : ∀ d l, ops.jmpOf? d = some l → d = ops.mkJmp l
  condOf_mkCond : ∀ c l, ops.condOf? (ops.mkCond c l) = some (c, l)
  eq_mkCond_of_condOf : ∀ d c l, ops.condOf? d = some (c, l) → d = ops.mkCond c l
  labelOf_mkJmp : ∀ l, ops.labelOf? (ops.mkJmp l) = none
  labelOf_mkCond : ∀ c l, ops.labelOf? (ops.mkCond c l) = none
  jmpOf_mkLabel : ∀ l, ops.jmpOf? (ops.mkLabel l) = none
  condOf_mkLabel : ∀ l, ops.condOf? (ops.mkLabel l) = none
  jmpOf_mkCond : ∀ c l, ops.jmpOf? (ops.mkCond c l) = none
  condOf_mkJmp : ∀ l, ops.condOf? (ops.mkJmp l) = none
  isNoFall_mkLabel : ∀ l, ops.isNoFall (ops.mkLabel l) = false
  isCall_mkLabel : ∀ l, ops.isCall (ops.mkLabel l) = false
  isCall_mkJmp : ∀ l, ops.isCall (ops.mkJmp l) = false
  isCall_mkCond : ∀ c l, ops.isCall (ops.mkCond c l) = false
  isNoFall_mkCond : ∀ c l, ops.isNoFall (ops.mkCond c l) = false
  isNoFall_of_isCall : ∀ d, ops.isCall d = true → ops.isNoFall d = false

/-- Every directive in `code` at indices `j ∈ [a, b)` is a `.label` directive (zero-size). -/
@[expose] def AllLabelsBetween {D C : Type} (ops : LayoutOps D C)
    (code : List D) (a b : Nat) : Prop :=
  a ≤ b ∧ ∀ j, a ≤ j → j < b → ∃ l, code[j]? = some (ops.mkLabel l)

/-- Symmetric closure of `AllLabelsBetween`: `a` and `b` are separated solely by zero-size `.label`
directives, so they always share the exact same machine address. -/
@[expose] def SameAddrByLabels {D C : Type} (ops : LayoutOps D C)
    (code : List D) (a b : Nat) : Prop :=
  AllLabelsBetween ops code a b ∨ AllLabelsBetween ops code b a

/-- Either `j` shares the same label-separated address as `a`, or `a` reaches a label
`l` (at the same label-separated address as `j`) via a single `mkJmp l`. -/
@[expose] def ReachesByLabelsOrJmp {D C : Type} (ops : LayoutOps D C)
    (code : List D) (a j : Nat) : Prop :=
  SameAddrByLabels ops code a j ∨
  ∃ (a' : Nat) (l : Sym),
    SameAddrByLabels ops code a a' ∧
    code[a']? = some (ops.mkJmp l) ∧
    ∃ (jl : Nat), code[jl]? = some (ops.mkLabel l) ∧ SameAddrByLabels ops code jl j

/-- Complete structural correspondence between `origCode` and `newCode` (either identity fallback
or active `emitPerm` layout). -/
structure LayoutIndexMap {D C : Type} (ops : LayoutOps D C)
    (origCode newCode : List D) : Prop where
  isIdOrActive :
    newCode = origCode ∨
    (∃ (mapIdx : Nat → Nat),
      (∀ i ≤ origCode.length, mapIdx i ≤ newCode.length) ∧
      mapIdx origCode.length = newCode.length ∧
      -- (P1) Labels:
      (∀ i l, origCode[i]? = some (ops.mkLabel l) →
        newCode[mapIdx i]? = some (ops.mkLabel l) ∧
        SameAddrByLabels ops newCode (mapIdx i) (mapIdx (i + 1))) ∧
      -- (P2) Body (non-label, non-local-branch) directives:
      (∀ i d, origCode[i]? = some d →
        ops.labelOf? d = none →
        (∀ l, ops.jmpOf? d = some l → ops.mkLabel l ∉ origCode) →
        (∀ c l, ops.condOf? d = some (c, l) → ops.mkLabel l ∉ origCode) →
        newCode[mapIdx i]? = some d ∧
        (ops.isNoFall d = true ∨ ReachesByLabelsOrJmp ops newCode (mapIdx i + 1) (mapIdx (i + 1))) ∧
        (ops.isCall d = true → SameAddrByLabels ops newCode (mapIdx i + 1) (mapIdx (i + 1)))) ∧
      -- (P3) Local unconditional jumps:
      (∀ i l, origCode[i]? = some (ops.mkJmp l) → ops.mkLabel l ∈ origCode →
        (∃ jl, newCode[jl]? = some (ops.mkLabel l) ∧ SameAddrByLabels ops newCode (mapIdx i) jl) ∨
        newCode[mapIdx i]? = some (ops.mkJmp l)) ∧
      -- (P4) Local conditional branches:
      (∀ i c l1, origCode[i]? = some (ops.mkCond c l1) → ops.mkLabel l1 ∈ origCode →
        (newCode[mapIdx i]? = some (ops.mkCond c l1) ∧
          ReachesByLabelsOrJmp ops newCode (mapIdx i + 1) (mapIdx (i + 1))) ∨
        (∃ l2 jl2, newCode[mapIdx i]? = some (ops.mkCond (ops.negCond c) l2) ∧
          newCode[jl2]? = some (ops.mkLabel l2) ∧
          SameAddrByLabels ops newCode jl2 (mapIdx (i + 1)) ∧
          ((∃ jl1, newCode[jl1]? = some (ops.mkLabel l1) ∧
              SameAddrByLabels ops newCode (mapIdx i + 1) jl1) ∨
           newCode[mapIdx i + 1]? = some (ops.mkJmp l1)))) ∧
      -- (P5) All directives in origCode are relocatable:
      (∀ d ∈ origCode, ops.isRelocatable d = true) ∧
      -- (P6) Length bound:
      origCode.length < 2 ^ 30)

/-! ## 2. Basic List / Label Helpers -/

theorem LayoutOpsLaw.mkLabel_inj {D C : Type} {ops : LayoutOps D C} (hlaw : LayoutOpsLaw ops)
    {a b : Sym} (h : ops.mkLabel a = ops.mkLabel b) : a = b := by
  have := congrArg ops.labelOf? h
  rw [hlaw.labelOf_mkLabel, hlaw.labelOf_mkLabel] at this
  exact Option.some.inj this

theorem collectLabels_mem_iff {D C : Type} {ops : LayoutOps D C} (hlaw : LayoutOpsLaw ops)
    (ds : List D) (l : Sym) :
    l ∈ collectLabels ops ds ↔ ops.mkLabel l ∈ ds := by
  induction ds with
  | nil => simp [collectLabels]
  | cons d rest ih =>
    simp only [collectLabels]
    cases h : ops.labelOf? d with
    | none =>
      simp only [List.mem_cons, ih]
      constructor
      · exact Or.inr
      · rintro (rfl | hm)
        · rw [hlaw.labelOf_mkLabel] at h; cases h
        · exact hm
    | some l' =>
      have hd := hlaw.eq_mkLabel_of_labelOf d l' h
      subst hd
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | hm); exact Or.inl rfl; exact Or.inr hm
      · rintro (heq | hm); exact Or.inl (hlaw.mkLabel_inj heq); exact Or.inr hm

theorem symsNodup_iff_nodup (ss : List Sym) : symsNodup ss = true ↔ ss.Nodup := by
  induction ss with
  | nil => simp [symsNodup]
  | cons s rest ih =>
    simp only [symsNodup, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, ih, List.nodup_cons]

theorem nodup_collectLabels_iff_unique {D C : Type} {ops : LayoutOps D C} (hlaw : LayoutOpsLaw ops)
    (ds : List D) :
    (collectLabels ops ds).Nodup ↔
      ∀ (i j : Nat) (l : Sym), ds[i]? = some (ops.mkLabel l) →
        ds[j]? = some (ops.mkLabel l) → i = j := by
  induction ds with
  | nil => simp [collectLabels]
  | cons d rest ih =>
    simp only [collectLabels]
    cases h : ops.labelOf? d with
    | none =>
      rw [ih]
      constructor
      · intro hu i j l hi hj
        cases i <;> cases j
        · rfl
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi; rw [hlaw.labelOf_mkLabel] at h; cases h
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj; rw [hlaw.labelOf_mkLabel] at h; cases h
        · simp only [List.getElem?_cons_succ] at hi hj
          exact congrArg Nat.succ (hu _ _ l hi hj)
      · intro hu i j l hi hj
        exact Nat.succ.inj (hu (i + 1) (j + 1) l (by simpa using hi) (by simpa using hj))
    | some l0 =>
      have hd := hlaw.eq_mkLabel_of_labelOf d l0 h
      subst hd
      rw [List.nodup_cons, ih, collectLabels_mem_iff hlaw]
      constructor
      · rintro ⟨hnot, hu⟩ i j l hi hj
        cases i <;> cases j
        · rfl
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          have heq := hlaw.mkLabel_inj hi
          subst heq
          exact absurd (List.mem_of_getElem? (by simpa using hj)) hnot
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          have heq := hlaw.mkLabel_inj hj
          subst heq
          exact absurd (List.mem_of_getElem? (by simpa using hi)) hnot
        · simp only [List.getElem?_cons_succ] at hi hj
          exact congrArg Nat.succ (hu _ _ l hi hj)
      · intro hu
        refine ⟨fun hmem => ?_, fun i j l hi hj =>
          Nat.succ.inj (hu (i + 1) (j + 1) l (by simpa using hi) (by simpa using hj))⟩
        obtain ⟨k, hk⟩ := List.getElem?_of_mem hmem
        exact absurd (hu 0 (k + 1) l0 rfl (by simpa using hk)) (Nat.zero_ne_add_one k)

theorem collectLabels_append {D C : Type} (ops : LayoutOps D C) (xs ys : List D) :
    collectLabels ops (xs ++ ys) = collectLabels ops xs ++ collectLabels ops ys := by
  induction xs with
  | nil => rfl
  | cons d rest ih =>
    simp only [List.cons_append, collectLabels]
    cases ops.labelOf? d <;> simp [ih]

theorem collectLabels_map_mkLabel {D C : Type} {ops : LayoutOps D C} (hlaw : LayoutOpsLaw ops)
    (ls : List Sym) : collectLabels ops (ls.map ops.mkLabel) = ls := by
  induction ls with
  | nil => rfl
  | cons l rest ih => simp [collectLabels, hlaw.labelOf_mkLabel, ih]

theorem collectLabels_eq_nil_of_none {D C : Type} (ops : LayoutOps D C) (ds : List D)
    (h : ∀ d ∈ ds, ops.labelOf? d = none) : collectLabels ops ds = [] := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    simp [collectLabels, h d List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem d hx))]

/-! ## 3. Exact Reconstruction & Invariants of `parseBlocksAux` and `assignSynLabels` -/

/-- Structural invariant on every parsed block in `parseBlocksAux`. -/
@[expose] def BlockClean {D C : Type} (ops : LayoutOps D C) (defined : List Sym)
    (b : RawBlock D C) : Prop :=
  (∀ d ∈ b.body, ops.labelOf? d = none ∧
    localJmpOf? ops defined d = none ∧ localCondOf? ops defined d = none) ∧
  (match b.term with
   | .fallthrough true => ∃ d, b.body.getLast? = some d ∧ ops.isNoFall d = true
   | .fallthrough false => True
   | .jmp tgt => tgt ∈ defined
   | .condFall _ tgt => tgt ∈ defined
   | .condJmp _ tgt fall => tgt ∈ defined ∧ fall ∈ defined)

/-- Non-final `.fallthrough false` blocks always have a nonempty `body`. -/
@[expose] def NonFinalFallNonempty {D C : Type} (bs : List (RawBlock D C)) : Prop :=
  ∀ i (hi : i + 1 < bs.length),
    bs[i].term = .fallthrough false → bs[i].body ≠ []

private theorem localJmpOf?_some {D C : Type} {ops : LayoutOps D C} (hlaw : LayoutOpsLaw ops)
    {defined : List Sym} {d : D} {tgt : Sym}
    (h : localJmpOf? ops defined d = some tgt) :
    d = ops.mkJmp tgt ∧ tgt ∈ defined := by
  unfold localJmpOf? at h
  cases hj : ops.jmpOf? d with
  | none => simp [hj] at h
  | some l =>
    simp only [hj] at h
    by_cases hc : defined.contains l = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨hlaw.eq_mkJmp_of_jmpOf d l hj, by simpa [List.contains_eq_mem] using hc⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem localCondOf?_some {D C : Type} {ops : LayoutOps D C} (hlaw : LayoutOpsLaw ops)
    {defined : List Sym} {d : D} {cc : C} {tgt : Sym}
    (h : localCondOf? ops defined d = some (cc, tgt)) :
    d = ops.mkCond cc tgt ∧ tgt ∈ defined := by
  unfold localCondOf? at h
  cases hc : ops.condOf? d with
  | none => simp [hc] at h
  | some p =>
    rcases p with ⟨c, l⟩
    simp only [hc] at h
    by_cases hm : defined.contains l = true
    · simp only [hm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hlaw.eq_mkCond_of_condOf d c l hc, by simpa [List.contains_eq_mem] using hm⟩
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem getLast?_reverse_cons {α : Type} (d : α) (xs : List α) :
    (d :: xs).reverse.getLast? = some d := by
  simp [List.reverse_cons]

theorem parseBlocksAux_props {D C : Type} {ops : LayoutOps D C} (hlaw : LayoutOpsLaw ops)
    (defined : List Sym) :
    ∀ (n : Nat) (xs : List D), xs.length ≤ n →
      ∀ (curLbls : List Sym) (curBody : List D) (acc : List (RawBlock D C)),
        (∀ d ∈ curBody, ops.labelOf? d = none ∧
          localJmpOf? ops defined d = none ∧ localCondOf? ops defined d = none) →
        (∀ b ∈ acc, BlockClean ops defined b) →
        (∀ b ∈ acc, b.term = .fallthrough false → b.body ≠ []) →
        (∀ b ∈ acc, b.synLbl? = none) →
        let res := parseBlocksAux ops defined curLbls curBody acc xs
        res.flatMap (RawBlock.origDirs ops) =
          acc.reverse.flatMap (RawBlock.origDirs ops) ++
          curLbls.reverse.map ops.mkLabel ++ curBody.reverse ++ xs ∧
        (∀ b ∈ res, BlockClean ops defined b) ∧
        NonFinalFallNonempty res ∧
        (∀ b ∈ res, b.synLbl? = none) := by
  intro n
  induction n with
  | zero =>
    intro xs hlen curLbls curBody acc hcb hacc hnf hsyn
    cases xs with
    | cons _ _ => simp at hlen
    | nil =>
      dsimp only
      rw [parseBlocksAux.eq_def]
      simp only
      by_cases hemp : (curLbls.isEmpty && curBody.isEmpty) = true
      · simp only [hemp, ↓reduceIte]
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hemp
        rcases hemp with ⟨rfl, rfl⟩
        refine ⟨by simp, fun b hb => hacc b (List.mem_reverse.mp hb), ?_,
          fun b hb => hsyn b (List.mem_reverse.mp hb)⟩
        intro i hi ht
        have hmem : acc.reverse[i] ∈ acc := List.mem_reverse.mp (List.getElem_mem (by omega))
        exact hnf _ hmem ht
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte, List.reverse_cons, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine ⟨by simp [RawBlock.origDirs, List.append_assoc], ?_, ?_, ?_⟩
        · intro b hb
          rcases List.mem_append.mp hb with h1 | h2
          · exact hacc b (List.mem_reverse.mp h1)
          · simp only [List.mem_singleton] at h2; subst h2
            refine ⟨fun d hd => hcb d (List.mem_reverse.mp hd), ?_⟩
            cases curBody with
            | nil => trivial
            | cons d0 rest =>
              dsimp only
              cases hnf0 : ops.isNoFall d0
              · trivial
              · exact ⟨d0, getLast?_reverse_cons d0 rest, hnf0⟩
        · intro i hi ht
          simp only [List.length_append, List.length_singleton] at hi
          have hlt : i < acc.reverse.length := by omega
          rw [List.getElem_append_left hlt] at ht ⊢
          exact hnf _ (List.mem_reverse.mp (List.getElem_mem hlt)) ht
        · intro b hb
          rcases List.mem_append.mp hb with h1 | h2
          · exact hsyn b (List.mem_reverse.mp h1)
          · simp only [List.mem_singleton] at h2; subst h2; rfl
  | succ m ih =>
    intro xs hlen curLbls curBody acc hcb hacc hnf hsyn
    cases xs with
    | nil => exact ih [] (by simp) curLbls curBody acc hcb hacc hnf hsyn
    | cons d rest =>
      have hrest : rest.length ≤ m := by simp only [List.length_cons] at hlen; omega
      dsimp only
      rw [parseBlocksAux.eq_def]
      simp only
      cases hl : ops.labelOf? d with
      | some l =>
        have hd := hlaw.eq_mkLabel_of_labelOf d l hl
        subst hd
        simp only
        by_cases hbe : curBody.isEmpty = true
        · simp only [hbe, ↓reduceIte]
          have hcbNil : curBody = [] := List.isEmpty_iff.mp hbe
          subst hcbNil
          have ⟨h1, h2, h3, h4⟩ := ih rest hrest (l :: curLbls) [] acc (by simp) hacc hnf hsyn
          refine ⟨?_, h2, h3, h4⟩
          rw [h1]; simp [List.reverse_cons, List.append_assoc]
        · simp only [hbe, Bool.false_eq_true, ↓reduceIte]
          have hne : curBody.reverse ≠ [] := by
            intro he; apply hbe; simp [List.reverse_eq_nil_iff.mp he]
          let blk : RawBlock D C :=
            { lbls := curLbls.reverse, synLbl? := none, body := curBody.reverse,
              term := .fallthrough false }
          have hblkC : BlockClean ops defined blk :=
            ⟨fun x hx => hcb x (List.mem_reverse.mp hx), trivial⟩
          have ⟨h1, h2, h3, h4⟩ := ih rest hrest [l] [] (blk :: acc) (by simp)
            (fun b hb => by
              rcases List.mem_cons.mp hb with rfl | hb'; exact hblkC; exact hacc b hb')
            (fun b hb ht => by
              rcases List.mem_cons.mp hb with rfl | hb'; exact hne; exact hnf b hb' ht)
            (fun b hb => by rcases List.mem_cons.mp hb with rfl | hb'; rfl; exact hsyn b hb')
          refine ⟨?_, h2, h3, h4⟩
          rw [h1]; simp [blk, RawBlock.origDirs, List.reverse_cons, List.append_assoc]
      | none =>
        simp only
        cases hj : localJmpOf? ops defined d with
        | some tgt =>
          have ⟨hd, htgt⟩ := localJmpOf?_some hlaw hj
          subst hd
          simp only
          let blk : RawBlock D C :=
            { lbls := curLbls.reverse, synLbl? := none, body := curBody.reverse,
              term := .jmp tgt }
          have hblkC : BlockClean ops defined blk :=
            ⟨fun x hx => hcb x (List.mem_reverse.mp hx), htgt⟩
          have ⟨h1, h2, h3, h4⟩ := ih rest hrest [] [] (blk :: acc) (by simp)
            (fun b hb => by
              rcases List.mem_cons.mp hb with rfl | hb'; exact hblkC; exact hacc b hb')
            (fun b hb ht => by
              rcases List.mem_cons.mp hb with rfl | hb'; cases ht; exact hnf b hb' ht)
            (fun b hb => by rcases List.mem_cons.mp hb with rfl | hb'; rfl; exact hsyn b hb')
          refine ⟨?_, h2, h3, h4⟩
          rw [h1]; simp [blk, RawBlock.origDirs, List.reverse_cons, List.append_assoc]
        | none =>
          simp only
          cases hc : localCondOf? ops defined d with
          | some p =>
            rcases p with ⟨cc, tgt⟩
            have ⟨hd, htgt⟩ := localCondOf?_some hlaw hc
            subst hd
            simp only
            cases rest with
            | nil =>
              simp only
              let blk : RawBlock D C :=
                { lbls := curLbls.reverse, synLbl? := none, body := curBody.reverse,
                  term := .condFall cc tgt }
              have hblkC : BlockClean ops defined blk :=
                ⟨fun x hx => hcb x (List.mem_reverse.mp hx), htgt⟩
              have ⟨h1, h2, h3, h4⟩ := ih [] (by omega) [] [] (blk :: acc) (by simp)
                (fun b hb => by
                  rcases List.mem_cons.mp hb with rfl | hb'; exact hblkC; exact hacc b hb')
                (fun b hb ht => by
                  rcases List.mem_cons.mp hb with rfl | hb'; cases ht; exact hnf b hb' ht)
                (fun b hb => by rcases List.mem_cons.mp hb with rfl | hb'; rfl; exact hsyn b hb')
              refine ⟨?_, h2, h3, h4⟩
              rw [h1]; simp [blk, RawBlock.origDirs, List.reverse_cons, List.append_assoc]
            | cons d2 rest2 =>
              simp only
              cases hj2 : localJmpOf? ops defined d2 with
              | some fall =>
                have ⟨hd2, hfall⟩ := localJmpOf?_some hlaw hj2
                subst hd2
                simp only
                let blk : RawBlock D C :=
                  { lbls := curLbls.reverse, synLbl? := none, body := curBody.reverse,
                    term := .condJmp cc tgt fall }
                have hblkC : BlockClean ops defined blk :=
                  ⟨fun x hx => hcb x (List.mem_reverse.mp hx), ⟨htgt, hfall⟩⟩
                have hrest2 : rest2.length ≤ m := by simp only [List.length_cons] at hrest; omega
                have ⟨h1, h2, h3, h4⟩ := ih rest2 hrest2 [] [] (blk :: acc) (by simp)
                  (fun b hb => by
                    rcases List.mem_cons.mp hb with rfl | hb'; exact hblkC; exact hacc b hb')
                  (fun b hb ht => by
                    rcases List.mem_cons.mp hb with rfl | hb'; cases ht; exact hnf b hb' ht)
                  (fun b hb => by rcases List.mem_cons.mp hb with rfl | hb'; rfl; exact hsyn b hb')
                refine ⟨?_, h2, h3, h4⟩
                rw [h1]; simp [blk, RawBlock.origDirs, List.reverse_cons, List.append_assoc]
              | none =>
                simp only
                let blk : RawBlock D C :=
                  { lbls := curLbls.reverse, synLbl? := none, body := curBody.reverse,
                    term := .condFall cc tgt }
                have hblkC : BlockClean ops defined blk :=
                  ⟨fun x hx => hcb x (List.mem_reverse.mp hx), htgt⟩
                have ⟨h1, h2, h3, h4⟩ := ih (d2 :: rest2) hrest [] [] (blk :: acc) (by simp)
                  (fun b hb => by
                    rcases List.mem_cons.mp hb with rfl | hb'; exact hblkC; exact hacc b hb')
                  (fun b hb ht => by
                    rcases List.mem_cons.mp hb with rfl | hb'; cases ht; exact hnf b hb' ht)
                  (fun b hb => by rcases List.mem_cons.mp hb with rfl | hb'; rfl; exact hsyn b hb')
                refine ⟨?_, h2, h3, h4⟩
                rw [h1]; simp [blk, RawBlock.origDirs, List.reverse_cons, List.append_assoc]
          | none =>
            simp only
            have hdClean : ops.labelOf? d = none ∧
                localJmpOf? ops defined d = none ∧ localCondOf? ops defined d = none :=
              ⟨hl, hj, hc⟩
            by_cases hnfD : ops.isNoFall d = true
            · simp only [hnfD, ↓reduceIte]
              let blk : RawBlock D C :=
                { lbls := curLbls.reverse, synLbl? := none, body := (d :: curBody).reverse,
                  term := .fallthrough true }
              have hblkC : BlockClean ops defined blk := by
                refine ⟨fun x hx => ?_, ⟨d, getLast?_reverse_cons d curBody, hnfD⟩⟩
                rcases List.mem_cons.mp (List.mem_reverse.mp hx) with rfl | hx'
                · exact hdClean
                · exact hcb x hx'
              have ⟨h1, h2, h3, h4⟩ := ih rest hrest [] [] (blk :: acc) (by simp)
                (fun b hb => by
                  rcases List.mem_cons.mp hb with rfl | hb'; exact hblkC; exact hacc b hb')
                (fun b hb ht => by
                  rcases List.mem_cons.mp hb with rfl | hb'; cases ht; exact hnf b hb' ht)
                (fun b hb => by rcases List.mem_cons.mp hb with rfl | hb'; rfl; exact hsyn b hb')
              refine ⟨?_, h2, h3, h4⟩
              rw [h1]; simp [blk, RawBlock.origDirs, List.reverse_cons, List.append_assoc]
            · simp only [hnfD, Bool.false_eq_true, ↓reduceIte]
              have hcb' : ∀ x ∈ d :: curBody, ops.labelOf? x = none ∧
                  localJmpOf? ops defined x = none ∧ localCondOf? ops defined x = none := by
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact hdClean
                · exact hcb x hx'
              have ⟨h1, h2, h3, h4⟩ := ih rest hrest curLbls (d :: curBody) acc hcb' hacc hnf hsyn
              refine ⟨?_, h2, h3, h4⟩
              rw [h1]; simp [List.reverse_cons, List.append_assoc]

theorem assignSynLabels_length {D C : Type} (fn : Sym) (base : Nat) :
    ∀ (idx : Nat) (bs : List (RawBlock D C)),
      (assignSynLabels fn base idx bs).length = bs.length
  | _, [] => rfl
  | idx, _ :: rest => by simp [assignSynLabels, assignSynLabels_length fn base (idx + 1) rest]

theorem assignSynLabels_getElem {D C : Type} (fn : Sym) (base : Nat) :
    ∀ (idx : Nat) (bs : List (RawBlock D C)) (i : Nat) (hi : i < bs.length),
      (assignSynLabels fn base idx bs)[i]'(by rw [assignSynLabels_length]; exact hi) =
        if bs[i].lbls.isEmpty then
          { bs[i] with synLbl? := some (Rega.lname fn (base + idx + i)) }
        else bs[i]
  | _, [], _, hi => by simp at hi
  | idx, b :: rest, 0, _ => by simp [assignSynLabels]
  | idx, b :: rest, i + 1, hi => by
    simp only [assignSynLabels, List.getElem_cons_succ]
    rw [assignSynLabels_getElem fn base (idx + 1) rest i (by simpa using hi)]
    have : base + (idx + 1) + i = base + idx + (i + 1) := by omega
    rw [this]

theorem assignSynLabels_origDirs {D C : Type} (ops : LayoutOps D C) (fn : Sym) (base : Nat) :
    ∀ (idx : Nat) (bs : List (RawBlock D C)),
      (assignSynLabels fn base idx bs).flatMap (RawBlock.origDirs ops) =
        bs.flatMap (RawBlock.origDirs ops)
  | _, [] => rfl
  | idx, b :: rest => by
    simp only [assignSynLabels, List.flatMap_cons]
    have hb :
        (if b.lbls.isEmpty then { b with synLbl? := some (Rega.lname fn (base + idx)) }
         else b).origDirs ops =
        b.origDirs ops := by
      split <;> rfl
    rw [hb, assignSynLabels_origDirs ops fn base (idx + 1) rest]

theorem assignSynLabels_lbls {D C : Type} (fn : Sym) (base : Nat) :
    ∀ (idx : Nat) (bs : List (RawBlock D C)),
      (assignSynLabels fn base idx bs).flatMap (·.lbls) = bs.flatMap (·.lbls)
  | _, [] => rfl
  | idx, b :: rest => by
    simp only [assignSynLabels, List.flatMap_cons]
    have hb :
        (if b.lbls.isEmpty then { b with synLbl? := some (Rega.lname fn (base + idx)) }
         else b).lbls = b.lbls := by
      split <;> rfl
    rw [hb, assignSynLabels_lbls fn base (idx + 1) rest]

theorem collectLabels_origDirs {D C : Type} {ops : LayoutOps D C} (hlaw : LayoutOpsLaw ops)
    {defined : List Sym} {b : RawBlock D C} (hc : BlockClean ops defined b) :
    collectLabels ops (b.origDirs ops) = b.lbls := by
  unfold RawBlock.origDirs
  rw [collectLabels_append, collectLabels_append, collectLabels_map_mkLabel hlaw,
    collectLabels_eq_nil_of_none ops b.body (fun d hd => (hc.1 d hd).1)]
  cases b.term with
  | fallthrough _ => simp [collectLabels]
  | jmp tgt => simp [collectLabels, hlaw.labelOf_mkJmp]
  | condFall cc tgt => simp [collectLabels, hlaw.labelOf_mkCond]
  | condJmp cc tgt fall => simp [collectLabels, hlaw.labelOf_mkCond, hlaw.labelOf_mkJmp]

theorem collectLabels_flatMap_origDirs {D C : Type} {ops : LayoutOps D C} (hlaw : LayoutOpsLaw ops)
    {defined : List Sym} :
    ∀ (bs : List (RawBlock D C)), (∀ b ∈ bs, BlockClean ops defined b) →
      collectLabels ops (bs.flatMap (RawBlock.origDirs ops)) = bs.flatMap (·.lbls)
  | [], _ => rfl
  | b :: rest, hc => by
    simp only [List.flatMap_cons, collectLabels_append,
      collectLabels_origDirs hlaw (hc b List.mem_cons_self),
      collectLabels_flatMap_origDirs hlaw rest (fun x hx => hc x (List.mem_cons_of_mem b hx))]

/-! ## 4. Permutation Checker Soundness (`isPermAux`, `checkPerm`) -/

private theorem isPermAux_sound :
    ∀ (order : List Nat) (n : Nat) (seen : Array Bool),
      seen.size = n →
      isPermAux n order seen = true →
      (∀ x ∈ order, x < n ∧ seen[x]! = false) ∧ order.Nodup := by
  intro order
  induction order with
  | nil => intro n seen _ _; exact ⟨by simp, List.nodup_nil⟩
  | cons i rest ih =>
    intro n seen hsz hp
    unfold isPermAux at hp
    split at hp
    · rename_i hlt
      split at hp
      · cases hp
      · rename_i hfalse
        have hfl : seen[i] = false := Bool.eq_false_iff.mpr hfalse
        have hlt_n : i < n := by omega
        have ⟨hrest, hnd⟩ := ih n (seen.set i true) (by simp [hsz]) hp
        refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨fun hmem => ?_, hnd⟩⟩
        · rcases List.mem_cons.mp hx with hxi | hx'
          · subst hxi
            exact ⟨hlt_n, by rw [getElem!_pos seen x hlt]; exact hfl⟩
          · have ⟨hxlt, hxseen⟩ := hrest x hx'
            have hne : x ≠ i := by
              intro heq; subst heq
              have hget : (seen.set x true)[x]! = true := by
                rw [getElem!_pos (seen.set x true) x (by simp [hlt]), Array.getElem_set_self]
              rw [hget] at hxseen; cases hxseen
            have hxlt' : x < seen.size := by omega
            have hget : (seen.set i true)[x]! = seen[x]! := by
              rw [getElem!_pos (seen.set i true) x (by simp [hxlt']),
                  getElem!_pos seen x hxlt', Array.getElem_set_ne (h := Ne.symm hne)]
            rw [hget] at hxseen
            exact ⟨hxlt, hxseen⟩
        · have ⟨_, hiseen⟩ := hrest i hmem
          have hget : (seen.set i true)[i]! = true := by
            rw [getElem!_pos (seen.set i true) i (by simp [hlt]), Array.getElem_set_self]
          rw [hget] at hiseen; cases hiseen
    · cases hp

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | a :: xs, ys, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ xs, x ∈ ys.erase a := fun x hx => by
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr (hsub x (List.mem_cons_of_mem a hx))
    have ih := nodup_length_le_of_subset xs (ys.erase a) hnd.2 hsub'
    have hlen_er := List.length_erase_of_mem ha
    have hpos : 0 < ys.length := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

/-- A `Nodup` list of length `n` with all elements `< n` contains every `b < n`. -/
private theorem mem_of_nodup_length_lt :
    ∀ (order : List Nat) (n : Nat),
      order.length = n → order.Nodup → (∀ x ∈ order, x < n) →
      ∀ b < n, b ∈ order := by
  intro order n hlen hnd hlt b hb
  by_cases hm : b ∈ order
  · exact hm
  · exfalso
    have hsub : ∀ x ∈ order, x ∈ (List.range n).erase b := fun x hx =>
      (List.mem_erase_of_ne (fun heq => by subst heq; exact hm hx)).mpr
        (List.mem_range.mpr (hlt x hx))
    have hle := nodup_length_le_of_subset order ((List.range n).erase b) hnd hsub
    have hlen_er : ((List.range n).erase b).length = n - 1 := by
      rw [List.length_erase_of_mem (List.mem_range.mpr hb), List.length_range]
    omega

theorem isPermAux_complete {order : List Nat} {n : Nat}
    (hlen : order.length = n)
    (hp : isPermAux n order (Array.replicate n false) = true) :
    (∀ x ∈ order, x < n) ∧ order.Nodup ∧ (∀ b < n, b ∈ order) := by
  have ⟨hb, hnd⟩ := isPermAux_sound order n (Array.replicate n false) (by simp) hp
  have hlt : ∀ x ∈ order, x < n := fun x hx => (hb x hx).1
  exact ⟨hlt, hnd, mem_of_nodup_length_lt order n hlen hnd hlt⟩

/-! ## 5. Label Hygiene Theorems (`layoutDirs_label_mem_*`, `layoutDirs_labelsUnique`) -/

private theorem emitTermWithRefs_noLab {D C : Type} {ops : LayoutOps D C} (hlaw : LayoutOpsLaw ops)
    (bs : Array (RawBlock D C)) (bid : Nat) (nextLbls : List Sym) (flipMask : BlockMask) :
    ∀ d ∈ (emitTermWithRefs ops bs bid nextLbls flipMask).1, ops.labelOf? d = none := by
  unfold emitTermWithRefs
  split
  · rename_i hbid
    dsimp only
    cases htm : bs[bid].term with
    | fallthrough nf =>
      cases nf
      · simp only; split
        · split <;> simp [hlaw.labelOf_mkJmp]
        · simp
      · simp
    | jmp tgt => simp only; split <;> simp [hlaw.labelOf_mkJmp]
    | condFall cc tgt =>
      simp only; split
      · split
        · simp [hlaw.labelOf_mkCond]
        · split
          · simp [hlaw.labelOf_mkCond]
          · split <;> simp [hlaw.labelOf_mkCond, hlaw.labelOf_mkJmp]
      · simp [hlaw.labelOf_mkCond]
    | condJmp cc tgt fall =>
      simp only; split
      · simp [hlaw.labelOf_mkCond]
      · split
        · simp [hlaw.labelOf_mkCond]
        · split <;> simp [hlaw.labelOf_mkCond, hlaw.labelOf_mkJmp]
  · simp

private theorem collectTerms_bids {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (flipMask : BlockMask) :
    ∀ (order : List Nat), (collectTerms ops bs flipMask order).1.map Prod.fst = order
  | [] => rfl
  | [_] => rfl
  | _ :: nxt :: rest => by
    simp only [collectTerms, List.map_cons, List.cons.injEq, true_and]
    exact collectTerms_bids ops bs flipMask (nxt :: rest)

private theorem collectTerms_noLab {D C : Type} {ops : LayoutOps D C} (hlaw : LayoutOpsLaw ops)
    (bs : Array (RawBlock D C)) (flipMask : BlockMask) :
    ∀ (order : List Nat), ∀ p ∈ (collectTerms ops bs flipMask order).1,
      ∀ d ∈ p.2, ops.labelOf? d = none
  | [] => by simp [collectTerms]
  | [bid] => by
    intro p hp d hd
    simp only [collectTerms, List.mem_singleton] at hp; subst hp
    exact emitTermWithRefs_noLab hlaw bs bid [] flipMask d hd
  | bid :: nxt :: rest => by
    intro p hp d hd
    simp only [collectTerms, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact emitTermWithRefs_noLab hlaw bs bid _ flipMask d hd
    · exact collectTerms_noLab hlaw bs flipMask (nxt :: rest) p hp' d hd

private theorem collectLabels_emitOneBlock {D C : Type} {ops : LayoutOps D C}
    (hlaw : LayoutOpsLaw ops) {defined : List Sym}
    {bs : Array (RawBlock D C)} (hclean : ∀ i (hi : i < bs.size), BlockClean ops defined bs[i])
    (usedRefs : List Sym) {bid : Nat} (hbid : bid < bs.size) {td : List D}
    (htd : ∀ d ∈ td, ops.labelOf? d = none) :
    collectLabels ops (emitOneBlock ops bs usedRefs bid td) =
      bs[bid].lbls ++
        match bs[bid].synLbl? with
        | some s => if usedRefs.contains s then [s] else []
        | none => [] := by
  unfold emitOneBlock
  simp only [hbid, ↓reduceDIte]
  rw [collectLabels_append, collectLabels_append, collectLabels_append,
    collectLabels_map_mkLabel hlaw,
    collectLabels_eq_nil_of_none ops bs[bid].body (fun d hd => ((hclean bid hbid).1 d hd).1),
    collectLabels_eq_nil_of_none ops td htd, List.append_nil, List.append_nil]
  congr 1
  cases bs[bid].synLbl? with
  | none => rfl
  | some s =>
    simp only
    by_cases hc : usedRefs.contains s = true
    · simp only [hc, ↓reduceIte, collectLabels, hlaw.labelOf_mkLabel]
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, collectLabels]

private theorem collectLabels_emitPerm_sub {D C : Type} {ops : LayoutOps D C}
    (hlaw : LayoutOpsLaw ops) {defined : List Sym}
    {bs : Array (RawBlock D C)} (hclean : ∀ i (hi : i < bs.size), BlockClean ops defined bs[i])
    (usedRefs : List Sym) :
    ∀ (ts : List (Nat × List D)),
      (∀ p ∈ ts, p.1 < bs.size ∧ ∀ d ∈ p.2, ops.labelOf? d = none) →
      collectLabels ops (ts.flatMap fun (bid, td) => emitOneBlock ops bs usedRefs bid td) =
        ts.flatMap fun (bid, _) =>
          if h : bid < bs.size then
            bs[bid].lbls ++
              match bs[bid].synLbl? with
              | some s => if usedRefs.contains s then [s] else []
              | none => []
          else []
  | [], _ => rfl
  | (bid, td) :: rest, hts => by
    have ⟨hbid, htd⟩ := hts (bid, td) List.mem_cons_self
    simp only [List.flatMap_cons, collectLabels_append,
      collectLabels_emitOneBlock hlaw hclean usedRefs hbid htd, hbid, ↓reduceDIte]
    rw [collectLabels_emitPerm_sub hlaw hclean usedRefs rest
      (fun p hp => hts p (List.mem_cons_of_mem _ hp))]

/-- Helper: `l` belongs to a block's labels iff `l ∈ bs[bid].lbls` for some `bid < bs.size`. -/
private theorem mem_flatMap_lbls_iff {D C : Type} (bs : Array (RawBlock D C)) (l : Sym) :
    l ∈ bs.toList.flatMap (·.lbls) ↔ ∃ (bid : Nat) (h : bid < bs.size), l ∈ bs[bid].lbls := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨b, hb, hl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    exact ⟨i, by simpa using hi, hl⟩
  · rintro ⟨i, hi, hl⟩
    exact ⟨bs[i], List.getElem_mem (by simpa using hi), hl⟩

private theorem eq_true_of_not_bang {b : Bool} (h : ¬((!b) = true)) : b = true := by
  cases b <;> simp_all

/-- Every label originally in `dirs` remains present in `layoutDirs ops dirs`. -/
theorem layoutDirs_label_mem_of_mem {D C : Type} {ops : LayoutOps D C} (hlaw : LayoutOpsLaw ops)
    (dirs : List D) (l : Sym) (hm : ops.mkLabel l ∈ dirs) :
    ops.mkLabel l ∈ layoutDirs ops dirs := by
  unfold layoutDirs
  split; · exact hm
  cases dirs with
  | nil => cases hm
  | cons d0 rest =>
    dsimp only
    cases h0 : ops.labelOf? d0 with
    | none => exact hm
    | some fn =>
      dsimp only
      split; · exact hm
      split; · exact hm
      split; · exact hm
      split; · exact hm
      split; · exact hm
      rename_i hlen hrel hnd hgt hfresh htv
      rcases hpf : planOrderAndFlips ops (assignSynLabels fn (freshLabelBase fn
        (collectLabels ops (d0 :: rest))) 0 (parseBlocksAux ops
        (collectLabels ops (d0 :: rest)) [] [] [] (d0 :: rest))).toArray with ⟨order, flipMask⟩
      split; · exact hm
      rename_i hcp
      have hnd := eq_true_of_not_bang hnd
      have hcp := eq_true_of_not_bang hcp
      let defined := collectLabels ops (d0 :: rest)
      let rawBlocks := parseBlocksAux ops defined [] [] [] (d0 :: rest)
      let base := freshLabelBase fn defined
      let blocksList := assignSynLabels fn base 0 rawBlocks
      let bs := blocksList.toArray
      have ⟨hrec, hcleanRaw, _, _⟩ :=
        parseBlocksAux_props hlaw defined (d0 :: rest).length (d0 :: rest) (Nat.le_refl _)
          [] [] [] (by simp) (by simp) (by simp) (by simp)
      simp only [List.reverse_nil, List.flatMap_nil, List.map_nil, List.nil_append] at hrec
      have hcleanBs : ∀ i (hi : i < bs.size), BlockClean ops defined bs[i] := by
        intro i hi
        have hi' : i < rawBlocks.length := by
          simpa [bs, blocksList, assignSynLabels_length] using hi
        have hget : bs[i] = blocksList[i]'(by simpa [bs] using hi) := rfl
        rw [hget, assignSynLabels_getElem fn base 0 rawBlocks i hi']
        have hci := hcleanRaw rawBlocks[i] (List.getElem_mem hi')
        split <;> exact hci
      simp only [checkPerm, Bool.and_eq_true, beq_iff_eq] at hcp
      rcases hcp with ⟨⟨⟨holen, _⟩, hperm⟩, _⟩
      have ⟨hlt, _, hall⟩ := isPermAux_complete holen hperm
      have hl_def : l ∈ defined := (collectLabels_mem_iff hlaw _ l).mpr hm
      have hlbls_eq : bs.toList.flatMap (·.lbls) = defined := by
        have h1 := collectLabels_flatMap_origDirs hlaw rawBlocks hcleanRaw
        rw [hrec] at h1
        simpa [bs, blocksList, assignSynLabels_lbls] using h1.symm
      rw [← hlbls_eq] at hl_def
      obtain ⟨bid, hbid, hmem_bid⟩ := (mem_flatMap_lbls_iff bs l).mp hl_def
      have hbid_ord : bid ∈ order := hall bid hbid
      rw [← collectLabels_mem_iff hlaw]
      unfold emitPerm
      let ct := collectTerms ops bs flipMask order
      have hts : ∀ p ∈ ct.1, p.1 < bs.size ∧ ∀ d ∈ p.2, ops.labelOf? d = none := fun p hp => by
        have h1 : p.1 ∈ order := by
          rw [← collectTerms_bids ops bs flipMask order]; exact List.mem_map_of_mem hp
        exact ⟨hlt p.1 h1, collectTerms_noLab hlaw bs flipMask order p hp⟩
      change l ∈ collectLabels ops (ct.1.flatMap fun (bid, td) => emitOneBlock ops bs ct.2 bid td)
      rw [collectLabels_emitPerm_sub hlaw hcleanBs ct.2 ct.1 hts, List.mem_flatMap]
      have hmem_p : ∃ td, (bid, td) ∈ ct.1 := by
        rw [← collectTerms_bids ops bs flipMask order] at hbid_ord
        rcases List.mem_map.mp hbid_ord with ⟨⟨b', td⟩, hmp, hbeq⟩
        simp only at hbeq; subst hbeq; exact ⟨td, hmp⟩
      rcases hmem_p with ⟨td, hmp⟩
      refine ⟨(bid, td), hmp, ?_⟩
      simp only [hbid, ↓reduceDIte, List.mem_append]
      exact Or.inl hmem_bid

/-- Every label in `layoutDirs ops dirs` is either already in `dirs` or a fresh synthetic label
`Rega.lname fn a` (where `dirs` starts with `ops.mkLabel fn`). -/
theorem layoutDirs_label_mem_or_syn {D C : Type} {ops : LayoutOps D C} (hlaw : LayoutOpsLaw ops)
    (dirs : List D) (fn l : Sym) (hhd : dirs.head? = some (ops.mkLabel fn))
    (hm : ops.mkLabel l ∈ layoutDirs ops dirs) :
    ops.mkLabel l ∈ dirs ∨ ∃ a, l = Rega.lname fn a := by
  unfold layoutDirs at hm
  split at hm; · exact Or.inl hm
  cases dirs with
  | nil => cases hm
  | cons d0 rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    simp only [hlaw.labelOf_mkLabel] at hm
    split at hm; · exact Or.inl hm
    split at hm; · exact Or.inl hm
    split at hm; · exact Or.inl hm
    split at hm; · exact Or.inl hm
    split at hm; · exact Or.inl hm
    rename_i hlen hrel hnd hgt hfresh htv
    rcases hpf : planOrderAndFlips ops (assignSynLabels fn (freshLabelBase fn
      (collectLabels ops (ops.mkLabel fn :: rest))) 0 (parseBlocksAux ops
      (collectLabels ops (ops.mkLabel fn :: rest)) [] [] []
      (ops.mkLabel fn :: rest))).toArray with ⟨order, flipMask⟩
    simp only [hpf] at hm
    split at hm; · exact Or.inl hm
    rename_i hcp
    have hcp := eq_true_of_not_bang hcp
    let defined := collectLabels ops (ops.mkLabel fn :: rest)
    let rawBlocks := parseBlocksAux ops defined [] [] [] (ops.mkLabel fn :: rest)
    let base := freshLabelBase fn defined
    let blocksList := assignSynLabels fn base 0 rawBlocks
    let bs := blocksList.toArray
    have ⟨hrec, hcleanRaw, _, hsynNone⟩ :=
      parseBlocksAux_props hlaw defined (ops.mkLabel fn :: rest).length (ops.mkLabel fn :: rest)
        (Nat.le_refl _) [] [] [] (by simp) (by simp) (by simp) (by simp)
    simp only [List.reverse_nil, List.flatMap_nil, List.map_nil, List.nil_append] at hrec
    have hcleanBs : ∀ i (hi : i < bs.size), BlockClean ops defined bs[i] := by
      intro i hi
      have hi' : i < rawBlocks.length := by
        simpa [bs, blocksList, assignSynLabels_length] using hi
      have hget : bs[i] = blocksList[i]'(by simpa [bs] using hi) := rfl
      rw [hget, assignSynLabels_getElem fn base 0 rawBlocks i hi']
      have hci := hcleanRaw rawBlocks[i] (List.getElem_mem hi')
      split <;> exact hci
    simp only [checkPerm, Bool.and_eq_true, beq_iff_eq] at hcp
    rcases hcp with ⟨⟨⟨holen, _⟩, hperm⟩, _⟩
    have ⟨hlt, _, _⟩ := isPermAux_complete holen hperm
    rw [← collectLabels_mem_iff hlaw] at hm
    unfold emitPerm at hm
    let ct := collectTerms ops bs flipMask order
    have hts : ∀ p ∈ ct.1, p.1 < bs.size ∧ ∀ d ∈ p.2, ops.labelOf? d = none := fun p hp => by
      have h1 : p.1 ∈ order := by
        rw [← collectTerms_bids ops bs flipMask order]; exact List.mem_map_of_mem hp
      exact ⟨hlt p.1 h1, collectTerms_noLab hlaw bs flipMask order p hp⟩
    change l ∈ collectLabels ops
      (ct.1.flatMap fun (bid, td) => emitOneBlock ops bs ct.2 bid td) at hm
    rw [collectLabels_emitPerm_sub hlaw hcleanBs ct.2 ct.1 hts, List.mem_flatMap] at hm
    rcases hm with ⟨⟨bid, td⟩, hmp, hmem⟩
    have hbid : bid < bs.size := (hts (bid, td) hmp).1
    simp only [hbid, ↓reduceDIte, List.mem_append] at hmem
    rcases hmem with hl_orig | hl_syn
    · left
      rw [← collectLabels_mem_iff hlaw]
      have hlbls_eq : bs.toList.flatMap (·.lbls) = defined := by
        have h1 := collectLabels_flatMap_origDirs hlaw rawBlocks hcleanRaw
        rw [hrec] at h1
        simpa [bs, blocksList, assignSynLabels_lbls] using h1.symm
      change l ∈ defined
      rw [← hlbls_eq]
      exact (mem_flatMap_lbls_iff bs l).mpr ⟨bid, hbid, hl_orig⟩
    · right
      have hi' : bid < rawBlocks.length := by
        simpa [bs, blocksList, assignSynLabels_length] using hbid
      have hget : bs[bid] = blocksList[bid]'(by simpa [bs] using hbid) := rfl
      rw [hget, assignSynLabels_getElem fn base 0 rawBlocks bid hi'] at hl_syn
      by_cases hemp : rawBlocks[bid].lbls.isEmpty = true
      · simp only [hemp, ↓reduceIte] at hl_syn
        split at hl_syn
        · simp only [List.mem_singleton] at hl_syn; exact ⟨base + 0 + bid, hl_syn⟩
        · cases hl_syn
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hl_syn
        rw [hsynNone rawBlocks[bid] (List.getElem_mem hi')] at hl_syn
        cases hl_syn

private theorem nodup_flatMap_disj {α β : Type} {xs : List α} {f : α → List β}
    (hnd : xs.Nodup)
    (hinner : ∀ x ∈ xs, (f x).Nodup)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ b ∈ f x, b ∉ f y) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨hinner a List.mem_cons_self,
      ih hnd.2 (fun x hx => hinner x (List.mem_cons_of_mem a hx))
        (fun x hx y hy hne =>
          hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne),
      fun b hba b' hbr heq => ?_⟩
    subst heq
    rcases List.mem_flatMap.mp hbr with ⟨y, hy, hby⟩
    have hne : a ≠ y := fun heq => hnd.1 (heq ▸ hy)
    exact hdisj a List.mem_cons_self y (List.mem_cons_of_mem a hy) hne b hba hby

/-- Helper: if `(bs.toList.flatMap (·.lbls)).Nodup`, then each `bs[i].lbls` is `Nodup` and distinct
blocks have disjoint `lbls`. -/
private theorem lbls_nodup_disj_of_flatMap {D C : Type} (bs : Array (RawBlock D C))
    (hnd : (bs.toList.flatMap (·.lbls)).Nodup) :
    (∀ i (hi : i < bs.size), bs[i].lbls.Nodup) ∧
    (∀ i j (hi : i < bs.size) (hj : j < bs.size), i ≠ j →
      ∀ l ∈ bs[i].lbls, l ∉ bs[j].lbls) := by
  have aux : ∀ (ls : List (RawBlock D C)), (ls.flatMap (·.lbls)).Nodup →
      (∀ i (hi : i < ls.length), ls[i].lbls.Nodup) ∧
      (∀ i j (hi : i < ls.length) (hj : j < ls.length), i ≠ j →
        ∀ l ∈ ls[i].lbls, l ∉ ls[j].lbls) := by
    intro ls
    induction ls with
    | nil => intro _; exact ⟨fun _ hi => by simp at hi, fun _ _ hi => by simp at hi⟩
    | cons a rest ih =>
      intro h
      simp only [List.flatMap_cons, List.nodup_append] at h
      have ⟨h1, h2⟩ := ih h.2.1
      refine ⟨fun i hi => ?_, fun i j hi hj hne l hli hlj => ?_⟩
      · cases i with
        | zero => exact h.1
        | succ i' => exact h1 i' (by simpa using hi)
      · cases i with
        | zero =>
          cases j with
          | zero => exact absurd rfl hne
          | succ j' =>
            have hj' : j' < rest.length := by simpa using hj
            exact h.2.2 l hli l (List.mem_flatMap.mpr ⟨rest[j'], List.getElem_mem hj', hlj⟩) rfl
        | succ i' =>
          cases j with
          | zero =>
            have hi' : i' < rest.length := by simpa using hi
            exact h.2.2 l hlj l (List.mem_flatMap.mpr ⟨rest[i'], List.getElem_mem hi', hli⟩) rfl
          | succ j' =>
            exact h2 i' j' (by simpa using hi) (by simpa using hj)
              (fun he => hne (congrArg Nat.succ he)) l hli hlj
  exact aux bs.toList hnd

/-- `layoutDirs` preserves label uniqueness across the entire directive list. -/
theorem layoutDirs_labelsUnique {D C : Type} {ops : LayoutOps D C} (hlaw : LayoutOpsLaw ops)
    (dirs : List D)
    (hu : ∀ (i j : Nat) (l : Sym), dirs[i]? = some (ops.mkLabel l) →
      dirs[j]? = some (ops.mkLabel l) → i = j) :
    ∀ (i j : Nat) (l : Sym), (layoutDirs ops dirs)[i]? = some (ops.mkLabel l) →
      (layoutDirs ops dirs)[j]? = some (ops.mkLabel l) → i = j := by
  rw [← nodup_collectLabels_iff_unique hlaw]
  unfold layoutDirs
  split; · exact (nodup_collectLabels_iff_unique hlaw dirs).mpr hu
  cases dirs with
  | nil => simp [collectLabels]
  | cons d0 rest =>
    dsimp only
    cases h0 : ops.labelOf? d0 with
    | none => exact (nodup_collectLabels_iff_unique hlaw _).mpr hu
    | some fn =>
      dsimp only
      split; · exact (nodup_collectLabels_iff_unique hlaw _).mpr hu
      split; · exact (nodup_collectLabels_iff_unique hlaw _).mpr hu
      split; · exact (nodup_collectLabels_iff_unique hlaw _).mpr hu
      split; · exact (nodup_collectLabels_iff_unique hlaw _).mpr hu
      split; · exact (nodup_collectLabels_iff_unique hlaw _).mpr hu
      rename_i hlen hrel hnd_b hgt hfresh htv
      rcases hpf : planOrderAndFlips ops (assignSynLabels fn (freshLabelBase fn
        (collectLabels ops (d0 :: rest))) 0 (parseBlocksAux ops
        (collectLabels ops (d0 :: rest)) [] [] [] (d0 :: rest))).toArray with ⟨order, flipMask⟩
      split; · exact (nodup_collectLabels_iff_unique hlaw _).mpr hu
      rename_i hcp
      have hnd_b := eq_true_of_not_bang hnd_b
      have hfresh := eq_true_of_not_bang hfresh
      have hcp := eq_true_of_not_bang hcp
      let defined := collectLabels ops (d0 :: rest)
      let rawBlocks := parseBlocksAux ops defined [] [] [] (d0 :: rest)
      let base := freshLabelBase fn defined
      let blocksList := assignSynLabels fn base 0 rawBlocks
      let bs := blocksList.toArray
      have ⟨hrec, hcleanRaw, _, hsynNone⟩ :=
        parseBlocksAux_props hlaw defined (d0 :: rest).length (d0 :: rest) (Nat.le_refl _)
          [] [] [] (by simp) (by simp) (by simp) (by simp)
      simp only [List.reverse_nil, List.flatMap_nil, List.map_nil, List.nil_append] at hrec
      have hcleanBs : ∀ i (hi : i < bs.size), BlockClean ops defined bs[i] := by
        intro i hi
        have hi' : i < rawBlocks.length := by
          simpa [bs, blocksList, assignSynLabels_length] using hi
        have hget : bs[i] = blocksList[i]'(by simpa [bs] using hi) := rfl
        rw [hget, assignSynLabels_getElem fn base 0 rawBlocks i hi']
        have hci := hcleanRaw rawBlocks[i] (List.getElem_mem hi')
        split <;> exact hci
      simp only [checkPerm, Bool.and_eq_true, beq_iff_eq] at hcp
      rcases hcp with ⟨⟨⟨holen, _⟩, hperm⟩, _⟩
      have ⟨hlt, hnd_ord, _⟩ := isPermAux_complete holen hperm
      have hlbls_eq : bs.toList.flatMap (·.lbls) = defined := by
        have h1 := collectLabels_flatMap_origDirs hlaw rawBlocks hcleanRaw
        rw [hrec] at h1
        simpa [bs, blocksList, assignSynLabels_lbls] using h1.symm
      have hnd_def : defined.Nodup := (symsNodup_iff_nodup defined).mp hnd_b
      rw [← hlbls_eq] at hnd_def
      have ⟨hnd_each, hdisj_each⟩ := lbls_nodup_disj_of_flatMap bs hnd_def
      have hsyn_info : ∀ i (hi : i < bs.size) (s : Sym), bs[i].synLbl? = some s →
          s = Rega.lname fn (base + 0 + i) ∧ s ∉ defined := by
        intro i hi s hs
        have hi' : i < rawBlocks.length := by
          simpa [bs, blocksList, assignSynLabels_length] using hi
        have hfresh_i :=
          List.all_eq_true.mp hfresh (bs[i]) (List.getElem_mem (by simpa [bs] using hi))
        rw [hs] at hfresh_i
        simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hfresh_i
        have hget : bs[i] = blocksList[i]'(by simpa [bs] using hi) := rfl
        rw [hget, assignSynLabels_getElem fn base 0 rawBlocks i hi'] at hs
        by_cases hemp : rawBlocks[i].lbls.isEmpty = true
        · simp only [hemp, ↓reduceIte, Option.some.injEq] at hs
          exact ⟨hs.symm, hfresh_i⟩
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hs
          rw [hsynNone rawBlocks[i] (List.getElem_mem hi')] at hs; cases hs
      unfold emitPerm
      let ct := collectTerms ops bs flipMask order
      have hts : ∀ p ∈ ct.1, p.1 < bs.size ∧ ∀ d ∈ p.2, ops.labelOf? d = none := fun p hp => by
        have h1 : p.1 ∈ order := by
          rw [← collectTerms_bids ops bs flipMask order]; exact List.mem_map_of_mem hp
        exact ⟨hlt p.1 h1, collectTerms_noLab hlaw bs flipMask order p hp⟩
      change (collectLabels ops
        (ct.1.flatMap fun (bid, td) => emitOneBlock ops bs ct.2 bid td)).Nodup
      rw [collectLabels_emitPerm_sub hlaw hcleanBs ct.2 ct.1 hts]
      -- Notice the inner function only depends on `p.1`; rewrite via `List.flatMap_map`!
      have hfm : (ct.1.flatMap fun (bid, _) =>
          if h : bid < bs.size then
            bs[bid].lbls ++
              match bs[bid].synLbl? with
              | some s => if ct.2.contains s then [s] else []
              | none => []
          else []) =
        order.flatMap fun bid =>
          if h : bid < bs.size then
            bs[bid].lbls ++
              match bs[bid].synLbl? with
              | some s => if ct.2.contains s then [s] else []
              | none => []
          else [] := by
        rw [← collectTerms_bids ops bs flipMask order, List.flatMap_map]
      rw [hfm]
      refine nodup_flatMap_disj hnd_ord ?_ ?_
      · intro bid hbid_m
        have hbid : bid < bs.size := hlt bid hbid_m
        simp only [hbid, ↓reduceDIte, List.nodup_append]
        refine ⟨hnd_each bid hbid, ?_, ?_⟩
        · cases bs[bid].synLbl? with
          | none => exact List.nodup_nil
          | some s =>
            simp only
            by_cases hc : ct.2.contains s = true
            · simp only [hc, ↓reduceIte]; simp
            · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
              exact List.nodup_nil
        · intro l hl l' hs heq
          subst heq
          cases hsb : bs[bid].synLbl? with
          | none => simp [hsb] at hs
          | some s =>
            simp only [hsb] at hs
            by_cases hc : ct.2.contains s = true
            · simp only [hc, ↓reduceIte, List.mem_singleton] at hs
              have ⟨_, hnot⟩ := hsyn_info bid hbid s hsb
              have hmem_d : s ∈ defined := by
                rw [← hlbls_eq, ← hs]; exact (mem_flatMap_lbls_iff bs l).mpr ⟨bid, hbid, hl⟩
              exact hnot hmem_d
            · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte,
                List.not_mem_nil] at hs
      · intro x hx y hy hne l hlx hly
        have hxlt : x < bs.size := hlt x hx
        have hylt : y < bs.size := hlt y hy
        simp only [hxlt, hylt, ↓reduceDIte, List.mem_append] at hlx hly
        rcases hlx with hlx1 | hlx2 <;> rcases hly with hly1 | hly2
        · exact hdisj_each x y hxlt hylt hne l hlx1 hly1
        · cases hsy : bs[y].synLbl? with
          | none => simp [hsy] at hly2
          | some s =>
            simp only [hsy] at hly2
            by_cases hc : ct.2.contains s = true
            · simp only [hc, ↓reduceIte, List.mem_singleton] at hly2
              have ⟨_, hnot⟩ := hsyn_info y hylt s hsy
              exact hnot (by
                rw [← hlbls_eq, ← hly2]; exact (mem_flatMap_lbls_iff bs l).mpr ⟨x, hxlt, hlx1⟩)
            · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte,
                List.not_mem_nil] at hly2
        · cases hsx : bs[x].synLbl? with
          | none => simp [hsx] at hlx2
          | some s =>
            simp only [hsx] at hlx2
            by_cases hc : ct.2.contains s = true
            · simp only [hc, ↓reduceIte, List.mem_singleton] at hlx2
              have ⟨_, hnot⟩ := hsyn_info x hxlt s hsx
              exact hnot (by
                rw [← hlbls_eq, ← hlx2]; exact (mem_flatMap_lbls_iff bs l).mpr ⟨y, hylt, hly1⟩)
            · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte,
                List.not_mem_nil] at hlx2
        · cases hsx : bs[x].synLbl? with
          | none => simp [hsx] at hlx2
          | some sx =>
            cases hsy : bs[y].synLbl? with
            | none => simp [hsy] at hly2
            | some sy =>
              simp only [hsx] at hlx2; simp only [hsy] at hly2
              by_cases hcx : ct.2.contains sx = true
              · by_cases hcy : ct.2.contains sy = true
                · simp only [hcx, hcy, ↓reduceIte, List.mem_singleton] at hlx2 hly2
                  have ⟨h1, _⟩ := hsyn_info x hxlt sx hsx
                  have ⟨h2, _⟩ := hsyn_info y hylt sy hsy
                  have hxy : sx = sy := hlx2.symm.trans hly2
                  rw [← hxy] at h2
                  have heq := Rega.lname_inj (h1.symm.trans h2)
                  exact hne (by omega)
                · simp only [Bool.eq_false_iff.mpr hcy, Bool.false_eq_true, ↓reduceIte,
                    List.not_mem_nil] at hly2
              · simp only [Bool.eq_false_iff.mpr hcx, Bool.false_eq_true, ↓reduceIte,
                  List.not_mem_nil] at hlx2

end BlockLayout
end LeanQbe.T
