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

private theorem collectLabels_nil {D C : Type} (ops : LayoutOps D C) :
    collectLabels ops [] = [] := rfl

private theorem collectLabels_cons_none {D C : Type} (ops : LayoutOps D C) {d : D}
    (h : ops.labelOf? d = none) (ds : List D) :
    collectLabels ops (d :: ds) = collectLabels ops ds := by
  change (match ops.labelOf? d with | some l => l :: _ | none => _) = _
  rw [h]

private theorem collectLabels_cons_some {D C : Type} (ops : LayoutOps D C) {d : D} {l : Sym}
    (h : ops.labelOf? d = some l) (ds : List D) :
    collectLabels ops (d :: ds) = l :: collectLabels ops ds := by
  change (match ops.labelOf? d with | some l => l :: _ | none => _) = _
  rw [h]

theorem collectLabels_mem_iff {D C : Type} {ops : LayoutOps D C} (hlaw : LayoutOpsLaw ops)
    (ds : List D) (l : Sym) :
    l ∈ collectLabels ops ds ↔ ops.mkLabel l ∈ ds := by
  induction ds with
  | nil => rw [collectLabels_nil]; simp
  | cons d rest ih =>
    cases h : ops.labelOf? d with
    | none =>
      rw [collectLabels_cons_none ops h]
      simp only [List.mem_cons, ih]
      constructor
      · exact Or.inr
      · rintro (rfl | hm)
        · rw [hlaw.labelOf_mkLabel] at h; cases h
        · exact hm
    | some l' =>
      rw [collectLabels_cons_some ops h]
      have hd := hlaw.eq_mkLabel_of_labelOf d l' h
      subst hd
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | hm); exact Or.inl rfl; exact Or.inr hm
      · rintro (heq | hm); exact Or.inl (hlaw.mkLabel_inj heq); exact Or.inr hm

private theorem symsNodup_nil : symsNodup [] = true := rfl

private theorem symsNodup_cons (s : Sym) (ss : List Sym) :
    symsNodup (s :: ss) = (!ss.contains s && symsNodup ss) := rfl

theorem symsNodup_iff_nodup (ss : List Sym) : symsNodup ss = true ↔ ss.Nodup := by
  induction ss with
  | nil => rw [symsNodup_nil]; simp
  | cons s rest ih =>
    rw [symsNodup_cons]
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, ih, List.nodup_cons]

theorem nodup_collectLabels_iff_unique {D C : Type} {ops : LayoutOps D C} (hlaw : LayoutOpsLaw ops)
    (ds : List D) :
    (collectLabels ops ds).Nodup ↔
      ∀ (i j : Nat) (l : Sym), ds[i]? = some (ops.mkLabel l) →
        ds[j]? = some (ops.mkLabel l) → i = j := by
  induction ds with
  | nil => rw [collectLabels_nil]; simp
  | cons d rest ih =>
    cases h : ops.labelOf? d with
    | none =>
      rw [collectLabels_cons_none ops h, ih]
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
      rw [collectLabels_cons_some ops h]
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
  | nil => rw [List.nil_append, collectLabels_nil, List.nil_append]
  | cons d rest ih =>
    cases h : ops.labelOf? d with
    | none =>
      rw [List.cons_append, collectLabels_cons_none ops h, collectLabels_cons_none ops h, ih]
    | some l =>
      rw [List.cons_append, collectLabels_cons_some ops h, collectLabels_cons_some ops h,
        List.cons_append, ih]

theorem collectLabels_map_mkLabel {D C : Type} {ops : LayoutOps D C} (hlaw : LayoutOpsLaw ops)
    (ls : List Sym) : collectLabels ops (ls.map ops.mkLabel) = ls := by
  induction ls with
  | nil => rw [List.map_nil, collectLabels_nil]
  | cons l rest ih =>
    rw [List.map_cons, collectLabels_cons_some ops (hlaw.labelOf_mkLabel l), ih]

theorem collectLabels_eq_nil_of_none {D C : Type} (ops : LayoutOps D C) (ds : List D)
    (h : ∀ d ∈ ds, ops.labelOf? d = none) : collectLabels ops ds = [] := by
  induction ds with
  | nil => rw [collectLabels_nil]
  | cons d rest ih =>
    rw [collectLabels_cons_none ops (h d List.mem_cons_self),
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
  change (match ops.jmpOf? d with
    | some l => if defined.contains l then some l else none
    | none => none) = some tgt at h
  cases hj : ops.jmpOf? d with
  | none => rw [hj] at h; cases h
  | some l =>
    rw [hj] at h
    change (if defined.contains l then some l else none) = some tgt at h
    by_cases hc : defined.contains l = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨hlaw.eq_mkJmp_of_jmpOf d l hj, by simpa [List.contains_eq_mem] using hc⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem localCondOf?_some {D C : Type} {ops : LayoutOps D C} (hlaw : LayoutOpsLaw ops)
    {defined : List Sym} {d : D} {cc : C} {tgt : Sym}
    (h : localCondOf? ops defined d = some (cc, tgt)) :
    d = ops.mkCond cc tgt ∧ tgt ∈ defined := by
  change (match ops.condOf? d with
    | some (c, l) => if defined.contains l then some (c, l) else none
    | none => none) = some (cc, tgt) at h
  cases hc : ops.condOf? d with
  | none => rw [hc] at h; cases h
  | some p =>
    rcases p with ⟨c, l⟩
    rw [hc] at h
    change (if defined.contains l then some (c, l) else none) = some (cc, tgt) at h
    by_cases hm : defined.contains l = true
    · simp only [hm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hlaw.eq_mkCond_of_condOf d c l hc, by simpa [List.contains_eq_mem] using hm⟩
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem getLast?_reverse_cons {α : Type} (d : α) (xs : List α) :
    (d :: xs).reverse.getLast? = some d := by
  simp [List.reverse_cons]

private theorem origDirs_fallthrough {D C : Type} (ops : LayoutOps D C) (lbls : List Sym)
    (synLbl? : Option Sym) (body : List D) (nf : Bool) :
    RawBlock.origDirs ops { lbls, synLbl?, body, term := .fallthrough nf } =
      lbls.map ops.mkLabel ++ body := by
  change lbls.map ops.mkLabel ++ body ++ [] = _
  exact List.append_nil _

private theorem origDirs_jmp {D C : Type} (ops : LayoutOps D C) (lbls : List Sym)
    (synLbl? : Option Sym) (body : List D) (tgt : Sym) :
    RawBlock.origDirs ops { lbls, synLbl?, body, term := .jmp tgt } =
      lbls.map ops.mkLabel ++ body ++ [ops.mkJmp tgt] := rfl

private theorem origDirs_condFall {D C : Type} (ops : LayoutOps D C) (lbls : List Sym)
    (synLbl? : Option Sym) (body : List D) (cc : C) (tgt : Sym) :
    RawBlock.origDirs ops { lbls, synLbl?, body, term := .condFall cc tgt } =
      lbls.map ops.mkLabel ++ body ++ [ops.mkCond cc tgt] := rfl

private theorem parseBlocksAux_nil {D C : Type} (ops : LayoutOps D C) (defined : List Sym)
    (curLbls : List Sym) (curBody : List D) (acc : List (RawBlock D C)) :
    parseBlocksAux ops defined curLbls curBody acc [] =
      if curLbls.isEmpty && curBody.isEmpty then acc.reverse
      else
        let nf := match curBody with | d :: _ => ops.isNoFall d | [] => false
        ({ lbls := curLbls.reverse, synLbl? := none, body := curBody.reverse,
           term := .fallthrough nf } :: acc).reverse := rfl

private theorem parseBlocksAux_cons {D C : Type} (ops : LayoutOps D C) (defined : List Sym)
    (curLbls : List Sym) (curBody : List D) (acc : List (RawBlock D C)) (d : D) (rest : List D) :
    parseBlocksAux ops defined curLbls curBody acc (d :: rest) =
      match ops.labelOf? d with
      | some l =>
        if curBody.isEmpty then parseBlocksAux ops defined (l :: curLbls) [] acc rest
        else
          let blk : RawBlock D C :=
            { lbls := curLbls.reverse, synLbl? := none, body := curBody.reverse,
              term := .fallthrough false }
          parseBlocksAux ops defined [l] [] (blk :: acc) rest
      | none =>
        match localJmpOf? ops defined d with
        | some tgt =>
          let blk : RawBlock D C :=
            { lbls := curLbls.reverse, synLbl? := none, body := curBody.reverse, term := .jmp tgt }
          parseBlocksAux ops defined [] [] (blk :: acc) rest
        | none =>
          match localCondOf? ops defined d with
          | some (cc, tgt) =>
            match rest with
            | d2 :: rest2 =>
              match localJmpOf? ops defined d2 with
              | some fall =>
                let blk : RawBlock D C :=
                  { lbls := curLbls.reverse, synLbl? := none, body := curBody.reverse,
                    term := .condJmp cc tgt fall }
                parseBlocksAux ops defined [] [] (blk :: acc) rest2
              | none =>
                let blk : RawBlock D C :=
                  { lbls := curLbls.reverse, synLbl? := none, body := curBody.reverse,
                    term := .condFall cc tgt }
                parseBlocksAux ops defined [] [] (blk :: acc) (d2 :: rest2)
            | [] =>
              let blk : RawBlock D C :=
                { lbls := curLbls.reverse, synLbl? := none, body := curBody.reverse,
                  term := .condFall cc tgt }
              parseBlocksAux ops defined [] [] (blk :: acc) []
          | none =>
            if ops.isNoFall d then
              let blk : RawBlock D C :=
                { lbls := curLbls.reverse, synLbl? := none, body := (d :: curBody).reverse,
                  term := .fallthrough true }
              parseBlocksAux ops defined [] [] (blk :: acc) rest
            else parseBlocksAux ops defined curLbls (d :: curBody) acc rest := by
  delta parseBlocksAux; dsimp only [List.brecOn, List.rec, parseBlocksAux._f]
  cases ops.labelOf? d with
  | some _ => rfl
  | none =>
    cases localJmpOf? ops defined d with
    | some _ => rfl
    | none =>
      cases localCondOf? ops defined d with
      | none => rfl
      | some p =>
        rcases p with ⟨_, _⟩
        cases rest with
        | nil => rfl
        | cons d2 _ => cases localJmpOf? ops defined d2 <;> rfl

private theorem origDirs_condJmp {D C : Type} (ops : LayoutOps D C) (lbls : List Sym)
    (synLbl? : Option Sym) (body : List D) (cc : C) (tgt fall : Sym) :
    RawBlock.origDirs ops { lbls, synLbl?, body, term := .condJmp cc tgt fall } =
      lbls.map ops.mkLabel ++ body ++ [ops.mkCond cc tgt, ops.mkJmp fall] := rfl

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
      rw [parseBlocksAux_nil]
      dsimp only
      by_cases hemp : (curLbls.isEmpty && curBody.isEmpty) = true
      · simp only [hemp, ↓reduceIte]
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hemp
        rcases hemp with ⟨rfl, rfl⟩
        refine ⟨by simp, fun b hb => hacc b (List.mem_reverse.mp hb), ?_,
          fun b hb => hsyn b (List.mem_reverse.mp hb)⟩
        intro i hi ht
        have hmem : acc.reverse[i] ∈ acc :=
          List.mem_reverse.mp (List.getElem_mem (by omega))
        exact hnf _ hmem ht
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte, List.reverse_cons, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [origDirs_fallthrough]; simp [List.append_assoc]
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
      rw [parseBlocksAux_cons]
      dsimp only
      cases hl : ops.labelOf? d with
      | some l =>
        have hd := hlaw.eq_mkLabel_of_labelOf d l hl
        subst hd
        dsimp only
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
          rw [h1, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
          dsimp only [blk]; rw [origDirs_fallthrough]
          simp [List.append_assoc]
      | none =>
        dsimp only
        cases hj : localJmpOf? ops defined d with
        | some tgt =>
          have ⟨hd, htgt⟩ := localJmpOf?_some hlaw hj
          subst hd
          dsimp only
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
          rw [h1, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
          dsimp only [blk]; rw [origDirs_jmp]
          simp [List.append_assoc]
        | none =>
          dsimp only
          cases hc : localCondOf? ops defined d with
          | some p =>
            rcases p with ⟨cc, tgt⟩
            have ⟨hd, htgt⟩ := localCondOf?_some hlaw hc
            subst hd
            dsimp only
            cases rest with
            | nil =>
              dsimp only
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
              rw [h1, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
              dsimp only [blk]; rw [origDirs_condFall]
              simp [List.append_assoc]
            | cons d2 rest2 =>
              dsimp only
              cases hj2 : localJmpOf? ops defined d2 with
              | some fall =>
                have ⟨hd2, hfall⟩ := localJmpOf?_some hlaw hj2
                subst hd2
                dsimp only
                let blk : RawBlock D C :=
                  { lbls := curLbls.reverse, synLbl? := none, body := curBody.reverse,
                    term := .condJmp cc tgt fall }
                have hblkC : BlockClean ops defined blk :=
                  ⟨fun x hx => hcb x (List.mem_reverse.mp hx), ⟨htgt, hfall⟩⟩
                have hrest2 : rest2.length ≤ m := by
                  simp only [List.length_cons] at hrest; omega
                have ⟨h1, h2, h3, h4⟩ := ih rest2 hrest2 [] [] (blk :: acc) (by simp)
                  (fun b hb => by
                    rcases List.mem_cons.mp hb with rfl | hb'; exact hblkC; exact hacc b hb')
                  (fun b hb ht => by
                    rcases List.mem_cons.mp hb with rfl | hb'; cases ht; exact hnf b hb' ht)
                  (fun b hb => by rcases List.mem_cons.mp hb with rfl | hb'; rfl; exact hsyn b hb')
                refine ⟨?_, h2, h3, h4⟩
                rw [h1, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
                dsimp only [blk]; rw [origDirs_condJmp]
                simp [List.append_assoc]
              | none =>
                dsimp only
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
                rw [h1, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
                dsimp only [blk]; rw [origDirs_condFall]
                simp [List.append_assoc]
          | none =>
            dsimp only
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
              rw [h1, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
              dsimp only [blk]; rw [origDirs_fallthrough]
              simp [List.append_assoc]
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

private theorem assignSynLabels_nil {D C : Type} (fn : Sym) (base idx : Nat) :
    assignSynLabels (D := D) (C := C) fn base idx [] = [] := rfl

private theorem assignSynLabels_cons {D C : Type} (fn : Sym) (base idx : Nat)
    (b : RawBlock D C) (bs : List (RawBlock D C)) :
    assignSynLabels fn base idx (b :: bs) =
      (if b.lbls.isEmpty then { b with synLbl? := some (Rega.lname fn (base + idx)) } else b) ::
        assignSynLabels fn base (idx + 1) bs := rfl

theorem assignSynLabels_length {D C : Type} (fn : Sym) (base : Nat) :
    ∀ (idx : Nat) (bs : List (RawBlock D C)),
      (assignSynLabels fn base idx bs).length = bs.length
  | _, [] => rfl
  | idx, _ :: rest => by
    rw [assignSynLabels_cons, List.length_cons, List.length_cons,
      assignSynLabels_length fn base (idx + 1) rest]

theorem assignSynLabels_getElem {D C : Type} (fn : Sym) (base : Nat) :
    ∀ (idx : Nat) (bs : List (RawBlock D C)) (i : Nat) (hi : i < bs.length),
      (assignSynLabels fn base idx bs)[i]'(by rw [assignSynLabels_length]; exact hi) =
        if bs[i].lbls.isEmpty then
          { bs[i] with synLbl? := some (Rega.lname fn (base + idx + i)) }
        else bs[i]
  | _, [], _, hi => by simp at hi
  | idx, b :: rest, 0, _ => by
    simp only [assignSynLabels_cons, List.getElem_cons_zero, Nat.add_zero]
  | idx, b :: rest, i + 1, hi => by
    simp only [assignSynLabels_cons, List.getElem_cons_succ]
    rw [assignSynLabels_getElem fn base (idx + 1) rest i (by simpa using hi)]
    have : base + (idx + 1) + i = base + idx + (i + 1) := by omega
    rw [this]

theorem assignSynLabels_origDirs {D C : Type} (ops : LayoutOps D C) (fn : Sym) (base : Nat) :
    ∀ (idx : Nat) (bs : List (RawBlock D C)),
      (assignSynLabels fn base idx bs).flatMap (RawBlock.origDirs ops) =
        bs.flatMap (RawBlock.origDirs ops)
  | _, [] => rfl
  | idx, b :: rest => by
    rw [assignSynLabels_cons, List.flatMap_cons, List.flatMap_cons]
    have hb :
        (if b.lbls.isEmpty then { b with synLbl? := some (Rega.lname fn (base + idx)) }
         else b).origDirs ops =
        b.origDirs ops := by
      by_cases hemp : b.lbls.isEmpty = true
      · rw [ite_eq_left hemp]; cases b with | mk _ _ _ t => cases t <;> rfl
      · rw [ite_eq_right hemp]
    rw [hb, assignSynLabels_origDirs ops fn base (idx + 1) rest]

theorem assignSynLabels_lbls {D C : Type} (fn : Sym) (base : Nat) :
    ∀ (idx : Nat) (bs : List (RawBlock D C)),
      (assignSynLabels fn base idx bs).flatMap (·.lbls) = bs.flatMap (·.lbls)
  | _, [] => rfl
  | idx, b :: rest => by
    rw [assignSynLabels_cons, List.flatMap_cons, List.flatMap_cons]
    have hb :
        (if b.lbls.isEmpty then { b with synLbl? := some (Rega.lname fn (base + idx)) }
         else b).lbls = b.lbls := by
      by_cases hemp : b.lbls.isEmpty = true
      · rw [ite_eq_left hemp]
      · rw [ite_eq_right hemp]
    rw [hb, assignSynLabels_lbls fn base (idx + 1) rest]

theorem collectLabels_origDirs {D C : Type} {ops : LayoutOps D C} (hlaw : LayoutOpsLaw ops)
    {defined : List Sym} {b : RawBlock D C} (hc : BlockClean ops defined b) :
    collectLabels ops (b.origDirs ops) = b.lbls := by
  rcases b with ⟨lbls, synLbl?, body, term⟩
  have hnone : ∀ d ∈ body, ops.labelOf? d = none := fun d hd => (hc.1 d hd).1
  cases term with
  | fallthrough nf =>
    rw [origDirs_fallthrough, collectLabels_append, collectLabels_map_mkLabel hlaw,
      collectLabels_eq_nil_of_none ops body hnone, List.append_nil]
  | jmp tgt =>
    rw [origDirs_jmp, collectLabels_append, collectLabels_append, collectLabels_map_mkLabel hlaw,
      collectLabels_eq_nil_of_none ops body hnone,
      collectLabels_cons_none ops (hlaw.labelOf_mkJmp tgt), collectLabels_nil,
      List.append_nil, List.append_nil]
  | condFall cc tgt =>
    rw [origDirs_condFall, collectLabels_append, collectLabels_append,
      collectLabels_map_mkLabel hlaw, collectLabels_eq_nil_of_none ops body hnone,
      collectLabels_cons_none ops (hlaw.labelOf_mkCond cc tgt), collectLabels_nil,
      List.append_nil, List.append_nil]
  | condJmp cc tgt fall =>
    rw [origDirs_condJmp, collectLabels_append, collectLabels_append,
      collectLabels_map_mkLabel hlaw, collectLabels_eq_nil_of_none ops body hnone,
      collectLabels_cons_none ops (hlaw.labelOf_mkCond cc tgt),
      collectLabels_cons_none ops (hlaw.labelOf_mkJmp fall), collectLabels_nil,
      List.append_nil, List.append_nil]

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

private theorem isPermAux_cons (n i : Nat) (rest : List Nat) (seen : Array Bool) :
    isPermAux n (i :: rest) seen =
      if h : i < seen.size then
        if seen[i] then false else isPermAux n rest (seen.set i true)
      else false := rfl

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
    rw [isPermAux_cons] at hp
    by_cases hlt : i < seen.size
    · rw [dite_eq_left_of_eq_true (eq_true hlt)] at hp
      by_cases hsi : seen[i] = true
      · rw [ite_eq_left hsi] at hp; cases hp
      · rw [ite_eq_right hsi] at hp
        have hfl : seen[i] = false := Bool.eq_false_iff.mpr hsi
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
    · rw [dite_eq_right_of_eq_false (eq_false hlt)] at hp; cases hp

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

/-! ## 4b. Tail-Block Deduplication Checker & Merged-Label Soundness -/

/-- Total canonical-representative lookup (`rep[i]` for `i < rep.size`, identity otherwise). -/
@[expose] def repAt (rep : Array Nat) (i : Nat) : Nat :=
  if hr : i < rep.size then rep[i] else i

/-- Block `u` has unconditional non-call control flow to block `t`. -/
@[expose] def UncondTargetSpec {D C : Type} (bs : Array (RawBlock D C))
    (u : Nat) (_hu : u < bs.size) (t : Nat) : Prop :=
  ∃ ht : t < bs.size,
    (∃ lbl, bs[u].term = .jmp lbl ∧ lbl ∈ bs[t].allLbls) ∨
    (bs[u].term = .fallthrough false ∧ t = u + 1)

/-- Validated deduplication witness `(rep, keptOrder)` over `bs`. -/
structure DedupValid {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (rep : Array Nat) (keptOrder : List Nat) : Prop where
  rep_size : rep.size = bs.size
  kept_lt : ∀ c ∈ keptOrder, c < bs.size
  kept_canon : ∀ c ∈ keptOrder, repAt rep c = c
  kept_nodup : keptOrder.Nodup
  canon_in_kept : ∀ c < bs.size, repAt rep c = c → c ∈ keptOrder
  cpAux : checkPermAux ops bs keptOrder = true
  rep_lt : ∀ b < bs.size, repAt rep b < bs.size
  rep_idem : ∀ b < bs.size, repAt rep (repAt rep b) = repAt rep b
  merged : ∀ b (hb : b < bs.size), repAt rep b ≠ b →
    ∃ hc : repAt rep b < bs.size,
      0 < b ∧ 0 < repAt rep b ∧
      0 < bs[b].body.length ∧
      bs[b].body = bs[repAt rep b].body ∧
      ((bs[b].term = .fallthrough true ∧ bs[repAt rep b].term = .fallthrough true) ∨
       (∃ t, bs[b].term = .jmp t ∧ bs[repAt rep b].term = .jmp t) ∨
       (blockEndsInCall ops bs[b] = false ∧
        blockEndsInCall ops bs[repAt rep b] = false ∧
        ∃ tb tc,
          UncondTargetSpec bs b hb tb ∧
          UncondTargetSpec bs (repAt rep b) hc tc ∧
          repAt rep tb = repAt rep tc))

theorem dirListEq_eq_true {D : Type} {decEq : DecidableEq D} {xs ys : List D}
    (h : dirListEq decEq xs ys = true) : xs = ys := by
  change (match decEqList decEq xs ys with | isTrue _ => true | isFalse _ => false) = true at h
  cases hdec : decEqList decEq xs ys with
  | isTrue hp => exact hp
  | isFalse _ => rw [hdec] at h; cases h

private theorem isKeptPermAux_cons (n : Nat) (rep : Array Nat) (i : Nat) (rest : List Nat)
    (seen : Array Bool) :
    isKeptPermAux n rep (i :: rest) seen =
      if h : i < seen.size then
        if seen[i] || !(if hr : i < rep.size then rep[i] == i else false) then false
        else isKeptPermAux n rep rest (seen.set i true)
      else false := rfl

private theorem isKeptPermAux_sound (rep : Array Nat) :
    ∀ (ord : List Nat) (n : Nat) (seen : Array Bool),
      seen.size = n →
      isKeptPermAux n rep ord seen = true →
      (∀ x ∈ ord, x < n ∧ repAt rep x = x ∧ seen[x]! = false) ∧ ord.Nodup := by
  intro ord
  induction ord with
  | nil => intro n seen _ _; exact ⟨by simp, List.nodup_nil⟩
  | cons i rest ih =>
    intro n seen hsz hp
    rw [isKeptPermAux_cons] at hp
    by_cases hlt : i < seen.size
    · simp only [hlt, ↓reduceDIte] at hp
      by_cases hbad : (seen[i] || !(if hr : i < rep.size then rep[i] == i else false)) = true
      · simp [hbad] at hp
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hp
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hbad
        rcases hbad with ⟨hns, hcanon_b⟩
        have hfl : seen[i] = false := Bool.eq_false_iff.mpr hns
        have hcanon : repAt rep i = i := by
          dsimp only [repAt]
          by_cases hr : i < rep.size
          · simp only [hr, ↓reduceDIte] at hcanon_b ⊢; exact beq_iff_eq.mp hcanon_b
          · simp [hr] at hcanon_b
        have hlt_n : i < n := by omega
        have ⟨hrest, hnd⟩ := ih n (seen.set i true) (by simp [hsz]) hp
        refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨fun hmem => ?_, hnd⟩⟩
        · rcases List.mem_cons.mp hx with hxi | hx'
          · subst hxi
            exact ⟨hlt_n, hcanon, by rw [getElem!_pos seen x hlt]; exact hfl⟩
          · have ⟨hxlt, hxc, hxseen⟩ := hrest x hx'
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
            exact ⟨hxlt, hxc, hxseen⟩
        · have ⟨_, _, hiseen⟩ := hrest i hmem
          have hget : (seen.set i true)[i]! = true := by
            rw [getElem!_pos (seen.set i true) i (by simp [hlt]), Array.getElem_set_self]
          rw [hget] at hiseen; cases hiseen
    · simp [hlt] at hp

private theorem isKeptPermAux_complete {keptOrder : List Nat} {n : Nat} {rep : Array Nat}
    (hrep_sz : rep.size = n)
    (hlen : keptOrder.length = (canonRepsList n rep).length)
    (hp : isKeptPermAux n rep keptOrder (Array.replicate n false) = true) :
    (∀ c ∈ keptOrder, c < n) ∧
    (∀ c ∈ keptOrder, repAt rep c = c) ∧
    keptOrder.Nodup ∧
    (∀ c < n, repAt rep c = c → c ∈ keptOrder) := by
  have ⟨hb, hnd⟩ := isKeptPermAux_sound rep keptOrder n (Array.replicate n false) (by simp) hp
  have hlt : ∀ c ∈ keptOrder, c < n := fun c hc => (hb c hc).1
  have hcan : ∀ c ∈ keptOrder, repAt rep c = c := fun c hc => (hb c hc).2.1
  refine ⟨hlt, hcan, hnd, fun c hc hrc => ?_⟩
  by_cases hm : c ∈ keptOrder
  · exact hm
  · exfalso
    have hmem_cr : ∀ x < n, repAt rep x = x → x ∈ canonRepsList n rep := fun x hx hrx => by
      dsimp only [canonRepsList]
      rw [List.mem_filter]
      have hxr : x < rep.size := by omega
      simp only [repAt, hxr, ↓reduceDIte] at hrx
      exact ⟨List.mem_range.mpr hx, by simp [hxr, hrx]⟩
    have hc_in : c ∈ canonRepsList n rep := hmem_cr c hc hrc
    have hsub : ∀ x ∈ keptOrder, x ∈ (canonRepsList n rep).erase c := fun x hx =>
      (List.mem_erase_of_ne (fun heq => by subst heq; exact hm hx)).mpr
        (hmem_cr x (hlt x hx) (hcan x hx))
    have hle := nodup_length_le_of_subset keptOrder ((canonRepsList n rep).erase c) hnd hsub
    have hlen_er := List.length_erase_of_mem hc_in
    have hpos : 0 < (canonRepsList n rep).length := List.length_pos_of_mem hc_in
    omega

private theorem verifiedUncondTarget?_sound {D C : Type} {ops : LayoutOps D C}
    {bs : Array (RawBlock D C)} {tgtHint : Array Nat} {u t : Nat}
    (h : verifiedUncondTarget? ops bs tgtHint u = some t) :
    ∃ hu : u < bs.size, blockEndsInCall ops bs[u] = false ∧ UncondTargetSpec bs u hu t := by
  change (if hu : u < bs.size then
    if blockEndsInCall ops bs[u] then none
    else match bs[u].term with
      | .jmp tgt =>
        if hh : u < tgtHint.size then
          if ht : tgtHint[u] < bs.size then
            if bs[tgtHint[u]].allLbls.contains tgt then some tgtHint[u] else none
          else none
        else none
      | .fallthrough false => if u + 1 < bs.size then some (u + 1) else none
      | _ => none
    else none) = some t at h
  by_cases hu : u < bs.size
  · rw [dite_eq_left_of_eq_true (eq_true hu)] at h
    by_cases hec : blockEndsInCall ops bs[u] = true
    · rw [ite_eq_left hec] at h; cases h
    · have hecf : blockEndsInCall ops bs[u] = false := Bool.eq_false_iff.mpr hec
      rw [ite_eq_right hec] at h
      refine ⟨hu, hecf, ?_⟩
      cases htm : bs[u].term with
      | jmp tgt =>
        have h2 : (if hh : u < tgtHint.size then
            if ht : tgtHint[u] < bs.size then
              if bs[tgtHint[u]].allLbls.contains tgt then some tgtHint[u] else none
            else none
          else none) = some t := by rw [htm] at h; exact h
        by_cases hh : u < tgtHint.size
        · simp only [hh, ↓reduceDIte] at h2
          by_cases ht : tgtHint[u] < bs.size
          · simp only [ht, ↓reduceDIte] at h2
            by_cases hl : bs[tgtHint[u]].allLbls.contains tgt = true
            · simp only [hl, ↓reduceIte, Option.some.injEq] at h2
              subst h2
              exact ⟨ht, Or.inl ⟨tgt, htm, by simpa [List.contains_eq_mem] using hl⟩⟩
            · simp only [hl] at h2; cases h2
          · simp [ht] at h2
        · simp [hh] at h2
      | fallthrough nf =>
        cases nf with
        | true => rw [htm] at h; cases h
        | false =>
          have h2 : (if u + 1 < bs.size then some (u + 1) else none) = some t := by
            rw [htm] at h; exact h
          by_cases hu1 : u + 1 < bs.size
          · simp only [hu1, ↓reduceIte, Option.some.injEq] at h2
            subst h2
            exact ⟨hu1, Or.inr ⟨htm, rfl⟩⟩
          · simp [hu1] at h2
      | condFall _ _ => rw [htm] at h; cases h
      | condJmp _ _ _ => rw [htm] at h; cases h
  · rw [dite_eq_right_of_eq_false (eq_false hu)] at h; cases h

private theorem checkOneRep_term_sound {D C : Type} {ops : LayoutOps D C}
    {bs : Array (RawBlock D C)} {rep tgtHint : Array Nat} {b c : Nat}
    (hb : b < bs.size) (hc : c < bs.size)
    (ht : (match bs[b].term, bs[c].term with
      | .fallthrough true, .fallthrough true => true
      | .jmp t1, .jmp t2 =>
        if t1 == t2 then true
        else
          match verifiedUncondTarget? ops bs tgtHint b,
                verifiedUncondTarget? ops bs tgtHint c with
          | some tb, some tc =>
            if htb : tb < rep.size then
              if htc : tc < rep.size then rep[tb] == rep[tc] else false
            else false
          | _, _ => false
      | _, _ =>
        match verifiedUncondTarget? ops bs tgtHint b,
              verifiedUncondTarget? ops bs tgtHint c with
        | some tb, some tc =>
          if htb : tb < rep.size then
            if htc : tc < rep.size then rep[tb] == rep[tc] else false
          else false
        | _, _ => false) = true) :
    (bs[b].term = .fallthrough true ∧ bs[c].term = .fallthrough true) ∨
    (∃ t, bs[b].term = .jmp t ∧ bs[c].term = .jmp t) ∨
    (blockEndsInCall ops bs[b] = false ∧ blockEndsInCall ops bs[c] = false ∧
      ∃ tb tc, UncondTargetSpec bs b hb tb ∧ UncondTargetSpec bs c hc tc ∧
        repAt rep tb = repAt rep tc) := by
  have hcas : ∀ (hv1 hv2 : Option Nat),
      hv1 = verifiedUncondTarget? ops bs tgtHint b →
      hv2 = verifiedUncondTarget? ops bs tgtHint c →
      (match hv1, hv2 with
       | some tb, some tc =>
         if htb : tb < rep.size then
           if htc : tc < rep.size then rep[tb] == rep[tc] else false
         else false
       | _, _ => false) = true →
      blockEndsInCall ops bs[b] = false ∧ blockEndsInCall ops bs[c] = false ∧
      ∃ tb tc, UncondTargetSpec bs b hb tb ∧ UncondTargetSpec bs c hc tc ∧
        repAt rep tb = repAt rep tc := by
    intro hv1 hv2 he1 he2 hm
    cases hv1 with
    | none => cases hm
    | some tb =>
      cases hv2 with
      | none => cases hm
      | some tc =>
        dsimp only at hm
        by_cases htb : tb < rep.size
        · simp only [htb, ↓reduceDIte] at hm
          by_cases htc : tc < rep.size
          · simp only [htc, ↓reduceDIte] at hm
            obtain ⟨_, hecb, hspb⟩ := verifiedUncondTarget?_sound he1.symm
            obtain ⟨_, hecc, hspc⟩ := verifiedUncondTarget?_sound he2.symm
            refine ⟨hecb, hecc, tb, tc, hspb, hspc, ?_⟩
            dsimp only [repAt]
            simp only [htb, htc, ↓reduceDIte]
            exact beq_iff_eq.mp hm
          · simp [htc] at hm
        · simp [htb] at hm
  cases htm1 : bs[b].term with
  | fallthrough nf1 =>
    cases nf1 with
    | true =>
      cases htm2 : bs[c].term with
      | fallthrough nf2 =>
        cases nf2 with
        | true => exact Or.inl ⟨rfl, rfl⟩
        | false =>
          exact Or.inr (Or.inr (hcas _ _ rfl rfl (by rw [htm1, htm2] at ht; exact ht)))
      | jmp _ =>
        exact Or.inr (Or.inr (hcas _ _ rfl rfl (by rw [htm1, htm2] at ht; exact ht)))
      | condFall _ _ =>
        exact Or.inr (Or.inr (hcas _ _ rfl rfl (by rw [htm1, htm2] at ht; exact ht)))
      | condJmp _ _ _ =>
        exact Or.inr (Or.inr (hcas _ _ rfl rfl (by rw [htm1, htm2] at ht; exact ht)))
    | false =>
      have hm : (match verifiedUncondTarget? ops bs tgtHint b,
            verifiedUncondTarget? ops bs tgtHint c with
          | some tb, some tc =>
            if htb : tb < rep.size then
              if htc : tc < rep.size then rep[tb] == rep[tc] else false
            else false
          | _, _ => false) = true := by
        cases htm2 : bs[c].term <;> rw [htm1, htm2] at ht <;> exact ht
      exact Or.inr (Or.inr (hcas _ _ rfl rfl hm))
  | jmp t1 =>
    cases htm2 : bs[c].term with
    | jmp t2 =>
      have hjmp : (if t1 == t2 then true else
          match verifiedUncondTarget? ops bs tgtHint b,
                verifiedUncondTarget? ops bs tgtHint c with
          | some tb, some tc =>
            if htb : tb < rep.size then
              if htc : tc < rep.size then rep[tb] == rep[tc] else false
            else false
          | _, _ => false) = true := by rw [htm1, htm2] at ht; exact ht
      by_cases htt : (t1 == t2) = true
      · exact Or.inr (Or.inl ⟨t1, rfl, (beq_iff_eq.mp htt) ▸ rfl⟩)
      · rw [ite_eq_right htt] at hjmp
        exact Or.inr (Or.inr (hcas _ _ rfl rfl hjmp))
    | fallthrough _ =>
      exact Or.inr (Or.inr (hcas _ _ rfl rfl (by rw [htm1, htm2] at ht; exact ht)))
    | condFall _ _ =>
      exact Or.inr (Or.inr (hcas _ _ rfl rfl (by rw [htm1, htm2] at ht; exact ht)))
    | condJmp _ _ _ =>
      exact Or.inr (Or.inr (hcas _ _ rfl rfl (by rw [htm1, htm2] at ht; exact ht)))
  | condFall _ _ =>
    have hm : (match verifiedUncondTarget? ops bs tgtHint b,
          verifiedUncondTarget? ops bs tgtHint c with
        | some tb, some tc =>
          if htb : tb < rep.size then
            if htc : tc < rep.size then rep[tb] == rep[tc] else false
          else false
        | _, _ => false) = true := by
      cases htm2 : bs[c].term <;> rw [htm1, htm2] at ht <;> exact ht
    exact Or.inr (Or.inr (hcas _ _ rfl rfl hm))
  | condJmp _ _ _ =>
    have hm : (match verifiedUncondTarget? ops bs tgtHint b,
          verifiedUncondTarget? ops bs tgtHint c with
        | some tb, some tc =>
          if htb : tb < rep.size then
            if htc : tc < rep.size then rep[tb] == rep[tc] else false
          else false
        | _, _ => false) = true := by
      cases htm2 : bs[c].term <;> rw [htm1, htm2] at ht <;> exact ht
    exact Or.inr (Or.inr (hcas _ _ rfl rfl hm))

private theorem checkOneRep_sound {D C : Type} {ops : LayoutOps D C} {decEq : DecidableEq D}
    {bs : Array (RawBlock D C)} {rep tgtHint : Array Nat} (hrep_sz : rep.size = bs.size)
    {b : Nat} (hb : b < bs.size)
    (hok : checkOneRep ops decEq bs rep tgtHint b = true) :
    repAt rep b < bs.size ∧
    repAt rep (repAt rep b) = repAt rep b ∧
    (repAt rep b ≠ b →
      ∃ hc : repAt rep b < bs.size,
        0 < b ∧ 0 < repAt rep b ∧
        0 < bs[b].body.length ∧
        bs[b].body = bs[repAt rep b].body ∧
        ((bs[b].term = .fallthrough true ∧ bs[repAt rep b].term = .fallthrough true) ∨
         (∃ t, bs[b].term = .jmp t ∧ bs[repAt rep b].term = .jmp t) ∨
         (blockEndsInCall ops bs[b] = false ∧
          blockEndsInCall ops bs[repAt rep b] = false ∧
          ∃ tb tc,
            UncondTargetSpec bs b hb tb ∧
            UncondTargetSpec bs (repAt rep b) hc tc ∧
            repAt rep tb = repAt rep tc))) := by
  have hbr : b < rep.size := by omega
  have h1 : (if hc : rep[b] < bs.size ∧ rep[b] < rep.size then
      if rep[rep[b]] != rep[b] then false
      else if b == rep[b] then true
      else
        0 < b && 0 < rep[b] && !bs[b].body.isEmpty && dirListEq decEq bs[b].body bs[rep[b]].body &&
        match bs[b].term, bs[rep[b]].term with
        | .fallthrough true, .fallthrough true => true
        | .jmp t1, .jmp t2 =>
          if t1 == t2 then true
          else
            match verifiedUncondTarget? ops bs tgtHint b,
                  verifiedUncondTarget? ops bs tgtHint rep[b] with
            | some tb, some tc =>
              if htb : tb < rep.size then
                if htc : tc < rep.size then rep[tb] == rep[tc] else false
              else false
            | _, _ => false
        | _, _ =>
          match verifiedUncondTarget? ops bs tgtHint b,
                verifiedUncondTarget? ops bs tgtHint rep[b] with
          | some tb, some tc =>
            if htb : tb < rep.size then
              if htc : tc < rep.size then rep[tb] == rep[tc] else false
            else false
          | _, _ => false
      else false) = true := by
    change (if h : b < bs.size ∧ b < rep.size then _ else false) = true at hok
    rw [dite_eq_left_of_eq_true (eq_true ⟨hb, hbr⟩)] at hok
    exact hok
  have hrep_eq : repAt rep b = rep[b] := by dsimp only [repAt]; simp [hbr]
  by_cases hc_both : rep[b] < bs.size ∧ rep[b] < rep.size
  · rw [dite_eq_left_of_eq_true (eq_true hc_both)] at h1
    have hc : repAt rep b < bs.size := by rw [hrep_eq]; exact hc_both.1
    by_cases hne_c : (rep[rep[b]] != rep[b]) = true
    · rw [ite_eq_left hne_c] at h1; cases h1
    · rw [ite_eq_right hne_c] at h1
      have hidem : repAt rep (repAt rep b) = repAt rep b := by
        rw [hrep_eq]
        dsimp only [repAt]
        simp only [hc_both.2, ↓reduceDIte]
        cases hq : rep[rep[b]] == rep[b]
        · simp [bne, hq] at hne_c
        · exact beq_iff_eq.mp hq
      refine ⟨hc, hidem, fun hne => ?_⟩
      have hbeq_f : (b == rep[b]) = false := by
        rw [hrep_eq] at hne
        exact beq_eq_false_iff_ne.mpr (Ne.symm hne)
      rw [ite_eq_right (by simp [hbeq_f])] at h1
      obtain ⟨hpre, hterm_ok⟩ := Bool.and_eq_true _ _ |>.mp h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
      rcases hpre with ⟨⟨⟨hb_pos, hc_pos⟩, hne_body⟩, hbody_eq⟩
      have hbody_pos : 0 < bs[b].body.length := by
        cases hbd : bs[b].body with
        | nil => simp [hbd] at hne_body
        | cons _ _ => simp
      have hbody : bs[b].body = bs[repAt rep b].body := by
        simpa only [hrep_eq] using dirListEq_eq_true hbody_eq
      refine ⟨hc, hb_pos, by simpa only [hrep_eq] using hc_pos, hbody_pos, hbody, ?_⟩
      simpa only [← hrep_eq] using checkOneRep_term_sound hb hc_both.1 hterm_ok
  · rw [dite_eq_right_of_eq_false (eq_false hc_both)] at h1; cases h1

theorem dedupValid_of_checkDedup {D C : Type} {ops : LayoutOps D C} {decEq : DecidableEq D}
    {bs : Array (RawBlock D C)} {rep tgtHint : Array Nat} {keptOrder : List Nat}
    (h : checkDedup ops decEq bs rep tgtHint keptOrder = true) :
    DedupValid ops bs rep keptOrder := by
  dsimp only [checkDedup] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hrep_sz, _⟩, _⟩, hlen⟩, hkp⟩, hcpAux⟩, hall_rep⟩
  have ⟨hlt, hcan, hnd, hcin⟩ := isKeptPermAux_complete hrep_sz hlen hkp
  have hone : ∀ b (hb : b < bs.size), _ := fun b hb =>
    checkOneRep_sound hrep_sz hb (List.all_eq_true.mp hall_rep b (List.mem_range.mpr hb))
  exact {
    rep_size := hrep_sz
    kept_lt := hlt
    kept_canon := hcan
    kept_nodup := hnd
    canon_in_kept := hcin
    cpAux := hcpAux
    rep_lt := fun b hb => (hone b hb).1
    rep_idem := fun b hb => (hone b hb).2.1
    merged := fun b hb hne => (hone b hb).2.2 hne
  }

private theorem ite_none_left_eq_some {α : Type} {c : Prop} [Decidable c]
    {b : Option α} {v : α} (h : (if c then none else b) = some v) : ¬c ∧ b = some v := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

private theorem ite_none_right_eq_some {α : Type} {c : Prop} [Decidable c]
    {a : Option α} {v : α} (h : (if c then a else none) = some v) : c ∧ a = some v := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact ⟨hc, h⟩
  · rw [ite_eq_right hc] at h; cases h

theorem tryPlanDedup_sound {D C : Type} {ops : LayoutOps D C}
    {bs : Array (RawBlock D C)} {order : List Nat} {rep : Array Nat} {keptOrder : List Nat}
    (h : tryPlanDedup ops bs order = some (rep, keptOrder)) :
    DedupValid ops bs rep keptOrder := by
  change (match ops.dirDecEq? with
    | none => none
    | some decEq =>
      if bs.size ≤ 2 then none
      else _) = some (rep, keptOrder) at h
  cases hdec : ops.dirDecEq? with
  | none => rw [hdec] at h; cases h
  | some decEq =>
    rw [hdec] at h
    dsimp only at h
    by_cases hn : bs.size ≤ 2
    · rw [ite_eq_left hn] at h; cases h
    · rw [ite_eq_right hn] at h
      have ⟨_, h2⟩ := ite_none_left_eq_some h
      have ⟨hcd, h3⟩ := ite_none_right_eq_some h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h3
      rcases h3 with ⟨rfl, rfl⟩
      exact dedupValid_of_checkDedup hcd

private theorem repAt_range (n i : Nat) : repAt (List.range n).toArray i = i := by
  dsimp only [repAt]
  by_cases hi : i < (List.range n).toArray.size
  · simp only [hi, ↓reduceDIte, List.getElem_toArray, List.getElem_range]
  · simp only [hi, ↓reduceDIte]

theorem dedupValid_id {D C : Type} {ops : LayoutOps D C}
    {bs : Array (RawBlock D C)} {order : List Nat}
    (hcp : checkPerm ops bs order = true) :
    DedupValid ops bs (List.range bs.size).toArray order := by
  simp only [checkPerm, Bool.and_eq_true, beq_iff_eq] at hcp
  rcases hcp with ⟨⟨⟨holen, _⟩, hperm⟩, hcpAux⟩
  have ⟨hlt, hnd, hall⟩ := isPermAux_complete holen hperm
  exact {
    rep_size := by simp
    kept_lt := hlt
    kept_canon := fun c _ => repAt_range bs.size c
    kept_nodup := hnd
    canon_in_kept := fun c hc _ => hall c hc
    cpAux := hcpAux
    rep_lt := fun b hb => by rw [repAt_range]; exact hb
    rep_idem := fun b _ => by rw [repAt_range, repAt_range]
    merged := fun b _ hne => False.elim (hne (repAt_range bs.size b))
  }

private theorem addExtraBids_zero (rep : Array Nat) (acc : Array (List Nat)) :
    addExtraBids 0 rep acc = acc := rfl

private theorem addExtraBids_succ (i : Nat) (rep : Array Nat) (acc : Array (List Nat)) :
    addExtraBids (i + 1) rep acc =
      addExtraBids i rep
        (if hr : i < rep.size then
          let c := rep[i]
          if hc : i != c ∧ c < acc.size then acc.set c (i :: acc[c]) else acc
         else acc) := rfl

private theorem addExtraBids_size :
    ∀ (k : Nat) (rep : Array Nat) (acc : Array (List Nat)),
      (addExtraBids k rep acc).size = acc.size
  | 0, _, acc => rfl
  | i + 1, rep, acc => by
    rw [addExtraBids_succ]
    have hsz :
        (if hr : i < rep.size then
          let c := rep[i]
          if hc : i != c ∧ c < acc.size then acc.set c (i :: acc[c]) else acc
         else acc).size = acc.size := by
      by_cases hr : i < rep.size
      · rw [dite_eq_left_of_eq_true (eq_true hr)]
        dsimp only
        by_cases hc : i != rep[i] ∧ rep[i] < acc.size
        · rw [dite_eq_left_of_eq_true (eq_true hc)]; simp
        · rw [dite_eq_right_of_eq_false (eq_false hc)]
      · rw [dite_eq_right_of_eq_false (eq_false hr)]
    rw [addExtraBids_size i rep _, hsz]

private theorem addExtraBids_id (n : Nat) :
    ∀ (k : Nat), k ≤ n → ∀ (acc : Array (List Nat)),
      addExtraBids k (List.range n).toArray acc = acc
  | 0, _, _ => rfl
  | i + 1, hle, acc => by
    rw [addExtraBids_succ]
    have hi : i < (List.range n).toArray.size := by simp; omega
    have hget : ((List.range n).toArray)[i]'hi = i := by simp
    have hne_f : ¬((i != ((List.range n).toArray)[i]'hi) = true ∧
        ((List.range n).toArray)[i]'hi < acc.size) := by
      rw [hget]; simp
    simp only [hi, ↓reduceDIte, hne_f]
    exact addExtraBids_id n i (by omega) acc

private theorem addExtraBids_mem_bang (rep : Array Nat) :
    ∀ (k : Nat) (acc : Array (List Nat)) (c : Nat),
      c < acc.size → k ≤ rep.size →
      ∀ m, m ∈ (addExtraBids k rep acc)[c]! ↔
        (m < k ∧ m ≠ c ∧ repAt rep m = c) ∨ m ∈ acc[c]!
  | 0, _, _, _, _, _ => by rw [addExtraBids_zero]; simp
  | i + 1, acc, c, hc, hle, m => by
    rw [addExtraBids_succ]
    have hi : i < rep.size := by omega
    simp only [hi, ↓reduceDIte]
    by_cases hcond : (i != rep[i]) = true ∧ rep[i] < acc.size
    · simp only [hcond.1, hcond.2, and_self, ↓reduceDIte]
      rw [addExtraBids_mem_bang rep i (acc.set rep[i] (i :: acc[rep[i]])) c
        (by simp [hc]) (by omega) m]
      have hset_mem : m ∈ (acc.set rep[i] (i :: acc[rep[i]]))[c]! ↔
          (m = i ∧ i ≠ c ∧ repAt rep i = c) ∨ m ∈ acc[c]! := by
        rw [getElem!_pos (acc.set rep[i] (i :: acc[rep[i]])) c (by simp [hc]),
            getElem!_pos acc c hc]
        by_cases hrc : rep[i] = c
        · subst hrc
          have hne_ic : i ≠ rep[i] := bne_iff_ne.mp hcond.1
          rw [Array.getElem_set_self]
          simp only [List.mem_cons]
          have hri : repAt rep i = rep[i] := by dsimp only [repAt]; simp [hi]
          exact ⟨fun h => h.elim (fun hm => Or.inl ⟨hm, hne_ic, hri⟩) Or.inr,
                 fun h => h.elim (fun ⟨hm, _, _⟩ => Or.inl hm) Or.inr⟩
        · rw [Array.getElem_set_ne (pj := hc) (h := hrc)]
          have hri_ne : ¬(repAt rep i = c) := by dsimp only [repAt]; simp [hi, hrc]
          simp only [hri_ne, and_false, false_or]
      rw [hset_mem]
      constructor
      · rintro (⟨hmk, hmc, hrm⟩ | (⟨rfl, hic, hri⟩ | hma))
        · exact Or.inl ⟨by omega, hmc, hrm⟩
        · exact Or.inl ⟨by omega, hic, hri⟩
        · exact Or.inr hma
      · rintro (⟨hmk, hmc, hrm⟩ | hma)
        · by_cases hmi : m = i
          · subst hmi; exact Or.inr (Or.inl ⟨rfl, hmc, hrm⟩)
          · exact Or.inl ⟨by omega, hmc, hrm⟩
        · exact Or.inr (Or.inr hma)
    · rw [dite_eq_right_of_eq_false (eq_false hcond)]
      rw [addExtraBids_mem_bang rep i acc c hc (by omega) m]
      constructor
      · rintro (⟨hmk, hmc, hrm⟩ | hma)
        · exact Or.inl ⟨by omega, hmc, hrm⟩
        · exact Or.inr hma
      · rintro (⟨hmk, hmc, hrm⟩ | hma)
        · by_cases hmi : m = i
          · exfalso; subst hmi
            dsimp only [repAt] at hrm
            simp only [hi, ↓reduceDIte] at hrm
            exact hcond ⟨bne_iff_ne.mpr (hrm ▸ hmc), hrm ▸ hc⟩
          · exact Or.inl ⟨by omega, hmc, hrm⟩
        · exact Or.inr hma

private theorem addExtraBids_mem (rep : Array Nat)
    (k : Nat) (acc : Array (List Nat)) (c : Nat) (hc : c < acc.size)
    (hle : k ≤ rep.size) (m : Nat) :
    m ∈ (addExtraBids k rep acc)[c]'(by rw [addExtraBids_size]; exact hc) ↔
      (m < k ∧ m ≠ c ∧ repAt rep m = c) ∨ m ∈ acc[c]'hc := by
  have h1 : (addExtraBids k rep acc)[c]'(by rw [addExtraBids_size]; exact hc) =
      (addExtraBids k rep acc)[c]! :=
    (getElem!_pos (addExtraBids k rep acc) c (by rw [addExtraBids_size]; exact hc)).symm
  have h2 : acc[c]'hc = acc[c]! := (getElem!_pos acc c hc).symm
  rw [h1, h2]
  exact addExtraBids_mem_bang rep k acc c hc hle m

private theorem addExtraBids_nodup_bang (rep : Array Nat) :
    ∀ (k : Nat) (acc : Array (List Nat)),
      k ≤ rep.size →
      (∀ c < acc.size, (acc[c]!).Nodup ∧ ∀ x ∈ acc[c]!, k ≤ x) →
      ∀ c < acc.size, ((addExtraBids k rep acc)[c]!).Nodup
  | 0, _, _, hacc, c, hc => (hacc c hc).1
  | idx + 1, acc, hle, hacc, c, hc => by
    rw [addExtraBids_succ]
    have hi : idx < rep.size := by omega
    simp only [hi, ↓reduceDIte]
    by_cases hcond : (idx != rep[idx]) = true ∧ rep[idx] < acc.size
    · simp only [hcond.1, hcond.2, and_self, ↓reduceDIte]
      refine addExtraBids_nodup_bang rep idx (acc.set rep[idx] (idx :: acc[rep[idx]])) (by omega)
        (fun d hd => ?_) c (by simp [hc])
      have hd0 : d < acc.size := by simp at hd; exact hd
      rw [getElem!_pos (acc.set rep[idx] (idx :: acc[rep[idx]])) d hd]
      by_cases hrd : rep[idx] = d
      · subst hrd
        rw [Array.getElem_set_self]
        have ⟨hnd_d, hge_d⟩ := hacc rep[idx] hd0
        rw [getElem!_pos acc rep[idx] hd0] at hnd_d hge_d
        refine ⟨List.nodup_cons.mpr ⟨fun hm => by have := hge_d idx hm; omega, hnd_d⟩,
          fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with hxeq | hx'
        · omega
        · have := hge_d x hx'; omega
      · rw [Array.getElem_set_ne (pj := hd0) (h := hrd), ← getElem!_pos acc d hd0]
        have ⟨hnd_d, hge_d⟩ := hacc d hd0
        exact ⟨hnd_d, fun x hx => by have := hge_d x hx; omega⟩
    · rw [dite_eq_right_of_eq_false (eq_false hcond)]
      exact addExtraBids_nodup_bang rep idx acc (by omega)
        (fun d hd => ⟨(hacc d hd).1, fun x hx => by have := (hacc d hd).2 x hx; omega⟩) c hc

private theorem addExtraBids_nodup (rep : Array Nat)
    (k : Nat) (acc : Array (List Nat)) (hle : k ≤ rep.size)
    (hacc : ∀ c (hc : c < acc.size), (acc[c]'hc).Nodup ∧ ∀ x ∈ acc[c]'hc, k ≤ x)
    (c : Nat) (hc : c < acc.size) :
    ((addExtraBids k rep acc)[c]'(by rw [addExtraBids_size]; exact hc)).Nodup := by
  have h1 : (addExtraBids k rep acc)[c]'(by rw [addExtraBids_size]; exact hc) =
      (addExtraBids k rep acc)[c]! :=
    (getElem!_pos (addExtraBids k rep acc) c (by rw [addExtraBids_size]; exact hc)).symm
  rw [h1]
  refine addExtraBids_nodup_bang rep k acc hle (fun d hd => ?_) c hc
  rw [getElem!_pos acc d hd]
  exact hacc d hd

theorem mergedOrigArr_size {D C : Type} (bs : Array (RawBlock D C)) (rep : Array Nat) :
    (buildMergedLabelArrays bs rep).1.size = bs.size := by
  dsimp only [buildMergedLabelArrays]; simp

theorem mergedSynArr_size {D C : Type} (bs : Array (RawBlock D C)) (rep : Array Nat) :
    (buildMergedLabelArrays bs rep).2.1.size = bs.size := by
  dsimp only [buildMergedLabelArrays]; simp

theorem mergedAllArr_size {D C : Type} (bs : Array (RawBlock D C)) (rep : Array Nat) :
    (buildMergedLabelArrays bs rep).2.2.size = bs.size := by
  dsimp only [buildMergedLabelArrays]; simp

private theorem allLbls_none {D C : Type} {b : RawBlock D C} (h : b.synLbl? = none) :
    b.allLbls = b.lbls := by
  change (match b.synLbl? with | some s => b.lbls ++ [s] | none => b.lbls) = _
  rw [h]

private theorem allLbls_some {D C : Type} {b : RawBlock D C} {s : Sym}
    (h : b.synLbl? = some s) :
    b.allLbls = b.lbls ++ [s] := by
  change (match b.synLbl? with | some s => b.lbls ++ [s] | none => b.lbls) = _
  rw [h]

theorem mergedOrigArr_mem_iff {D C : Type} {bs : Array (RawBlock D C)} {rep : Array Nat}
    (hrep_sz : rep.size = bs.size) {c : Nat} (hc : c < bs.size) (hcan : repAt rep c = c)
    (l : Sym) :
    l ∈ (buildMergedLabelArrays bs rep).1[c]'(by rw [mergedOrigArr_size]; exact hc) ↔
      ∃ (m : Nat) (hm : m < bs.size), repAt rep m = c ∧ l ∈ bs[m].lbls := by
  dsimp only [buildMergedLabelArrays]
  have hex_sz : (addExtraBids bs.size rep (Array.replicate bs.size [])).size = bs.size := by
    rw [addExtraBids_size]; simp
  simp only [Array.getElem_ofFn, hex_sz, hc, ↓reduceDIte, List.mem_flatMap]
  have hmem_ex : ∀ m,
      m ∈ c :: (addExtraBids bs.size rep (Array.replicate bs.size []))[c]'(by omega) ↔
        m < bs.size ∧ repAt rep m = c := fun m => by
    rw [List.mem_cons,
      addExtraBids_mem rep bs.size (Array.replicate bs.size []) c (by simp [hc]) (by omega) m]
    simp only [Array.getElem_replicate, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | ⟨hmlt, _, hrm⟩)
      · exact ⟨hc, hcan⟩
      · exact ⟨hmlt, hrm⟩
    · rintro ⟨hmlt, hrm⟩
      by_cases hmc : m = c
      · exact Or.inl hmc
      · exact Or.inr ⟨hmlt, hmc, hrm⟩
  constructor
  · rintro ⟨m, hm_in, hl_in⟩
    have ⟨hmlt, hrm⟩ := (hmem_ex m).mp hm_in
    simp only [hmlt, ↓reduceDIte] at hl_in
    exact ⟨m, hmlt, hrm, hl_in⟩
  · rintro ⟨m, hmlt, hrm, hl_in⟩
    exact ⟨m, (hmem_ex m).mpr ⟨hmlt, hrm⟩, by simp [hmlt, hl_in]⟩

theorem mergedSynArr_mem_iff {D C : Type} {bs : Array (RawBlock D C)} {rep : Array Nat}
    (hrep_sz : rep.size = bs.size) {c : Nat} (hc : c < bs.size) (hcan : repAt rep c = c)
    (s : Sym) :
    s ∈ (buildMergedLabelArrays bs rep).2.1[c]'(by rw [mergedSynArr_size]; exact hc) ↔
      ∃ (m : Nat) (hm : m < bs.size), repAt rep m = c ∧ bs[m].synLbl? = some s := by
  dsimp only [buildMergedLabelArrays]
  have hex_sz : (addExtraBids bs.size rep (Array.replicate bs.size [])).size = bs.size := by
    rw [addExtraBids_size]; simp
  simp only [Array.getElem_ofFn, hex_sz, hc, ↓reduceDIte, List.mem_filterMap]
  have hmem_ex : ∀ m,
      m ∈ c :: (addExtraBids bs.size rep (Array.replicate bs.size []))[c]'(by omega) ↔
        m < bs.size ∧ repAt rep m = c := fun m => by
    rw [List.mem_cons,
      addExtraBids_mem rep bs.size (Array.replicate bs.size []) c (by simp [hc]) (by omega) m]
    simp only [Array.getElem_replicate, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | ⟨hmlt, _, hrm⟩)
      · exact ⟨hc, hcan⟩
      · exact ⟨hmlt, hrm⟩
    · rintro ⟨hmlt, hrm⟩
      by_cases hmc : m = c
      · exact Or.inl hmc
      · exact Or.inr ⟨hmlt, hmc, hrm⟩
  constructor
  · rintro ⟨m, hm_in, hs_in⟩
    have ⟨hmlt, hrm⟩ := (hmem_ex m).mp hm_in
    simp only [hmlt, ↓reduceDIte] at hs_in
    exact ⟨m, hmlt, hrm, hs_in⟩
  · rintro ⟨m, hmlt, hrm, hs_in⟩
    exact ⟨m, (hmem_ex m).mpr ⟨hmlt, hrm⟩, by simp [hmlt, hs_in]⟩

private theorem mergedAllArr_getElem {D C : Type} (bs : Array (RawBlock D C)) (rep : Array Nat)
    {c : Nat} (hc : c < bs.size) :
    (buildMergedLabelArrays bs rep).2.2[c]'(by rw [mergedAllArr_size]; exact hc) =
      (buildMergedLabelArrays bs rep).1[c]'(by rw [mergedOrigArr_size]; exact hc) ++
      (buildMergedLabelArrays bs rep).2.1[c]'(by rw [mergedSynArr_size]; exact hc) := by
  dsimp only [buildMergedLabelArrays]
  exact Array.getElem_ofFn _

theorem mergedAllArr_mem_iff {D C : Type} {bs : Array (RawBlock D C)} {rep : Array Nat}
    (hrep_sz : rep.size = bs.size) {c : Nat} (hc : c < bs.size) (hcan : repAt rep c = c)
    (l : Sym) :
    l ∈ (buildMergedLabelArrays bs rep).2.2[c]'(by rw [mergedAllArr_size]; exact hc) ↔
      ∃ (m : Nat) (hm : m < bs.size), repAt rep m = c ∧ l ∈ bs[m].allLbls := by
  rw [mergedAllArr_getElem bs rep hc, List.mem_append, mergedOrigArr_mem_iff hrep_sz hc hcan,
    mergedSynArr_mem_iff hrep_sz hc hcan]
  constructor
  · rintro (⟨m, hm, hrm, hl⟩ | ⟨m, hm, hrm, hs⟩)
    · refine ⟨m, hm, hrm, ?_⟩
      cases hs' : bs[m].synLbl? with
      | none => rw [allLbls_none hs']; exact hl
      | some s' => rw [allLbls_some hs']; exact List.mem_append_left _ hl
    · refine ⟨m, hm, hrm, ?_⟩
      rw [allLbls_some hs]; simp
  · rintro ⟨m, hm, hrm, hall⟩
    cases hs : bs[m].synLbl? with
    | none => rw [allLbls_none hs] at hall; exact Or.inl ⟨m, hm, hrm, hall⟩
    | some s' =>
      rw [allLbls_some hs] at hall
      rcases List.mem_append.mp hall with hl | hsing
      · exact Or.inl ⟨m, hm, hrm, hl⟩
      · simp only [List.mem_singleton] at hsing; subst hsing
        exact Or.inr ⟨m, hm, hrm, hs⟩

private theorem collectTerms_nil {D C : Type} (ops : LayoutOps D C)
    (bs : Array (RawBlock D C)) (flipMask : BlockMask) :
    collectTerms ops bs flipMask [] = ([], []) := rfl

private theorem collectTerms_singleton {D C : Type} (ops : LayoutOps D C)
    (bs : Array (RawBlock D C)) (flipMask : BlockMask) (bid : Nat) :
    collectTerms ops bs flipMask [bid] =
      let (td, refs) := emitTermWithRefs ops bs bid [] flipMask
      ([(bid, td)], refs) := rfl

private theorem collectTerms_cons_cons {D C : Type} (ops : LayoutOps D C)
    (bs : Array (RawBlock D C)) (flipMask : BlockMask) (bid nxt : Nat) (rest : List Nat) :
    collectTerms ops bs flipMask (bid :: nxt :: rest) =
      let nextLbls := if h : nxt < bs.size then bs[nxt].allLbls else []
      let (td, refs) := emitTermWithRefs ops bs bid nextLbls flipMask
      let (tailTerms, tailRefs) := collectTerms ops bs flipMask (nxt :: rest)
      ((bid, td) :: tailTerms, refs ++ tailRefs) := rfl

private theorem collectTermsDedup_nil {D C : Type} (ops : LayoutOps D C)
    (bs : Array (RawBlock D C)) (allArr : Array (List Sym)) (flipMask : BlockMask) :
    collectTermsDedup ops bs allArr flipMask [] = ([], []) := rfl

private theorem collectTermsDedup_singleton {D C : Type} (ops : LayoutOps D C)
    (bs : Array (RawBlock D C)) (allArr : Array (List Sym)) (flipMask : BlockMask)
    (bid : Nat) :
    collectTermsDedup ops bs allArr flipMask [bid] =
      let (td, refs) := emitTermWithRefs ops bs bid [] flipMask
      ([(bid, td)], refs) := rfl

private theorem collectTermsDedup_cons_cons {D C : Type} (ops : LayoutOps D C)
    (bs : Array (RawBlock D C)) (allArr : Array (List Sym)) (flipMask : BlockMask)
    (bid nxt : Nat) (rest : List Nat) :
    collectTermsDedup ops bs allArr flipMask (bid :: nxt :: rest) =
      let nextLbls := if h : nxt < allArr.size then allArr[nxt] else []
      let (td, refs) := emitTermWithRefs ops bs bid nextLbls flipMask
      let (tailTerms, tailRefs) := collectTermsDedup ops bs allArr flipMask (nxt :: rest)
      ((bid, td) :: tailTerms, refs ++ tailRefs) := rfl

theorem collectTermsDedup_length {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (allArr : Array (List Sym)) (flipMask : BlockMask) :
    ∀ (ord : List Nat), (collectTermsDedup ops bs allArr flipMask ord).1.length = ord.length
  | [] => rfl
  | [_] => rfl
  | bid :: nxt :: rest => by
    rw [collectTermsDedup_cons_cons]
    dsimp only
    rw [List.length_cons, List.length_cons,
      collectTermsDedup_length ops bs allArr flipMask (nxt :: rest)]

theorem collectTermsDedup_bids {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (allArr : Array (List Sym)) (flipMask : BlockMask) :
    ∀ (ord : List Nat), (collectTermsDedup ops bs allArr flipMask ord).1.map Prod.fst = ord
  | [] => rfl
  | [_] => rfl
  | bid :: nxt :: rest => by
    rw [collectTermsDedup_cons_cons]
    dsimp only
    rw [List.map_cons, collectTermsDedup_bids ops bs allArr flipMask (nxt :: rest)]

theorem collectTermsDedup_getElem {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (allArr : Array (List Sym)) (flipMask : BlockMask) :
    ∀ (ord : List Nat) (pos : Nat) (hpos : pos < ord.length),
      let nextLbls : List Sym :=
        match ord[pos + 1]? with
        | some nxt => if h : nxt < allArr.size then allArr[nxt] else []
        | none => []
      let er := emitTermWithRefs ops bs ord[pos] nextLbls flipMask
      (collectTermsDedup ops bs allArr flipMask ord).1[pos]'(by
          rw [collectTermsDedup_length]; exact hpos) =
        (ord[pos], er.1) ∧
      ∀ r ∈ er.2, r ∈ (collectTermsDedup ops bs allArr flipMask ord).2
  | [], _, hpos => by simp at hpos
  | [bid], 0, _ => by
    dsimp only
    simp only [List.getElem_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      collectTermsDedup_singleton]
    exact ⟨trivial, fun _ hr => hr⟩
  | [_], _ + 1, hpos => by simp at hpos
  | bid :: nxt :: rest, 0, _ => by
    dsimp only
    simp only [List.getElem_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero,
      collectTermsDedup_cons_cons]
    exact ⟨trivial, fun r hr => List.mem_append_left _ hr⟩
  | bid :: nxt :: rest, pos + 1, hpos => by
    dsimp only
    have hpos' : pos < (nxt :: rest).length := by simpa using hpos
    have ⟨h1, h2⟩ := collectTermsDedup_getElem ops bs allArr flipMask (nxt :: rest) pos hpos'
    have h1' : (collectTermsDedup ops bs allArr flipMask (bid :: nxt :: rest)).1[pos + 1]'(by
        rw [collectTermsDedup_length]; exact hpos) =
        ((collectTermsDedup ops bs allArr flipMask (nxt :: rest)).1[pos]'(by
          rw [collectTermsDedup_length]; exact hpos')) := by
      simp only [collectTermsDedup_cons_cons, List.getElem_cons_succ]
    have h2' : ∀ r ∈ (collectTermsDedup ops bs allArr flipMask (nxt :: rest)).2,
        r ∈ (collectTermsDedup ops bs allArr flipMask (bid :: nxt :: rest)).2 := by
      rw [collectTermsDedup_cons_cons]
      exact fun r hr => List.mem_append_right _ hr
    rw [List.getElem_cons_succ, List.getElem?_cons_succ]
    exact ⟨h1'.trans h1, fun r hr => h2' r (h2 r hr)⟩

private theorem emitPerm_none_eq_emitPermDedup_id {D C : Type} (ops : LayoutOps D C)
    (bs : Array (RawBlock D C)) (order : List Nat) (flipMask : BlockMask) :
    (let (terms, usedRefs) := collectTerms ops bs flipMask order
     terms.flatMap fun (bid, td) => emitOneBlock ops bs usedRefs bid td) =
    emitPermDedup ops bs (List.range bs.size).toArray order flipMask := by
  let idRep := (List.range bs.size).toArray
  let mla := buildMergedLabelArrays bs idRep
  have hex_id : addExtraBids bs.size idRep (Array.replicate bs.size []) =
      Array.replicate bs.size [] :=
    addExtraBids_id bs.size bs.size (Nat.le_refl _) _
  have horig_at : ∀ c (hc : c < bs.size),
      mla.1[c]'(by rw [mergedOrigArr_size]; exact hc) = bs[c].lbls := fun c hc => by
    dsimp only [mla, buildMergedLabelArrays]
    simp [Array.getElem_ofFn, hex_id]
  have hsyn_at : ∀ c (hc : c < bs.size),
      mla.2.1[c]'(by rw [mergedSynArr_size]; exact hc) =
        (match bs[c].synLbl? with | some s => [s] | none => []) := fun c hc => by
    dsimp only [mla, buildMergedLabelArrays]
    simp only [Array.getElem_ofFn, hex_id, Array.size_replicate, hc, ↓reduceDIte,
      Array.getElem_replicate, List.filterMap_cons, List.filterMap_nil]
    cases bs[c].synLbl? <;> rfl
  have hall_at : ∀ c (hc : c < bs.size),
      mla.2.2[c]'(by rw [mergedAllArr_size]; exact hc) = bs[c].allLbls := fun c hc => by
    rw [mergedAllArr_getElem bs idRep hc, horig_at c hc, hsyn_at c hc]
    cases hs : bs[c].synLbl? with
    | none => rw [allLbls_none hs, List.append_nil]
    | some s => rw [allLbls_some hs]
  have hct_eq : ∀ (ord : List Nat),
      collectTerms ops bs flipMask ord = collectTermsDedup ops bs mla.2.2 flipMask ord := by
    intro ord
    induction ord with
    | nil => rfl
    | cons b rest ih =>
      cases rest with
      | nil => rfl
      | cons nxt rest2 =>
        rw [collectTerms_cons_cons, collectTermsDedup_cons_cons]
        have hnl : (if h : nxt < bs.size then bs[nxt].allLbls else []) =
            (if h : nxt < mla.2.2.size then mla.2.2[nxt] else []) := by
          by_cases h : nxt < bs.size
          · have h' : nxt < mla.2.2.size := by rw [mergedAllArr_size]; exact h
            rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h'),
              hall_at nxt h]
          · have h' : ¬(nxt < mla.2.2.size) := by rw [mergedAllArr_size]; exact h
            rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]
        rw [hnl, ih]
  have hblk_eq : ∀ (usedRefs : List Sym) (bid : Nat) (td : List D),
      emitOneBlock ops bs usedRefs bid td =
        emitOneBlockDedup ops bs mla.1 mla.2.1 usedRefs bid td := fun usedRefs bid td => by
    dsimp only [emitOneBlock, emitOneBlockDedup]
    by_cases hb : bid < bs.size
    · have ho : bid < mla.1.size := by rw [mergedOrigArr_size]; exact hb
      have hs : bid < mla.2.1.size := by rw [mergedSynArr_size]; exact hb
      rw [dite_eq_left_of_eq_true (eq_true hb), dite_eq_left_of_eq_true (eq_true hb),
        dite_eq_left_of_eq_true (eq_true ho), dite_eq_left_of_eq_true (eq_true hs)]
      rw [horig_at bid hb, hsyn_at bid hb]
      cases hsb : bs[bid].synLbl? with
      | none =>
        simp only [List.filter_nil, List.append_nil]
      | some s =>
        dsimp only
        by_cases hc : usedRefs.contains s = true
        · simp only [List.filter_cons, List.filter_nil, ↓reduceIte, hc,
            List.map_append, List.map_cons, List.map_nil]
        · simp only [List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte, hc,
            List.append_nil]
    · rw [dite_eq_right_of_eq_false (eq_false hb), dite_eq_right_of_eq_false (eq_false hb)]
  dsimp only [emitPermDedup]
  change (let (terms, usedRefs) := collectTerms ops bs flipMask order
          terms.flatMap fun (bid, td) => emitOneBlock ops bs usedRefs bid td) =
         (let (terms, usedRefs) := collectTermsDedup ops bs mla.2.2 flipMask order
          terms.flatMap fun (c, td) => emitOneBlockDedup ops bs mla.1 mla.2.1 usedRefs c td)
  rw [← hct_eq order]
  rcases collectTerms ops bs flipMask order with ⟨terms, usedRefs⟩
  dsimp only
  congr 1; funext ⟨bid, td⟩; exact hblk_eq usedRefs bid td

theorem emitPerm_exists_dedup {D C : Type} {ops : LayoutOps D C}
    {bs : Array (RawBlock D C)} {order : List Nat} {flipMask : BlockMask}
    (hcp : checkPerm ops bs order = true) :
    ∃ (rep : Array Nat) (keptOrder : List Nat),
      DedupValid ops bs rep keptOrder ∧
      emitPerm ops bs order flipMask = emitPermDedup ops bs rep keptOrder flipMask := by
  cases htp : tryPlanDedup ops bs order with
  | some p =>
    rcases p with ⟨rep, keptOrder⟩
    refine ⟨rep, keptOrder, tryPlanDedup_sound htp, ?_⟩
    dsimp only [emitPerm]; rw [htp]
  | none =>
    refine ⟨(List.range bs.size).toArray, order, dedupValid_id hcp, ?_⟩
    dsimp only [emitPerm]; rw [htp]
    exact emitPerm_none_eq_emitPermDedup_id ops bs order flipMask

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

private theorem collectTermsDedup_noLab {D C : Type} {ops : LayoutOps D C}
    (hlaw : LayoutOpsLaw ops) (bs : Array (RawBlock D C)) (allArr : Array (List Sym))
    (flipMask : BlockMask) :
    ∀ (ord : List Nat), ∀ p ∈ (collectTermsDedup ops bs allArr flipMask ord).1,
      ∀ d ∈ p.2, ops.labelOf? d = none
  | [] => by rw [collectTermsDedup_nil]; simp
  | [bid] => by
    intro p hp d hd
    rw [collectTermsDedup_singleton] at hp
    simp only [List.mem_singleton] at hp; subst hp
    exact emitTermWithRefs_noLab hlaw bs bid [] flipMask d hd
  | bid :: nxt :: rest => by
    intro p hp d hd
    rw [collectTermsDedup_cons_cons] at hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact emitTermWithRefs_noLab hlaw bs bid _ flipMask d hd
    · exact collectTermsDedup_noLab hlaw bs allArr flipMask (nxt :: rest) p hp' d hd

private theorem collectLabels_emitOneBlockDedup {D C : Type} {ops : LayoutOps D C}
    (hlaw : LayoutOpsLaw ops) {defined : List Sym}
    {bs : Array (RawBlock D C)} (hclean : ∀ i (hi : i < bs.size), BlockClean ops defined bs[i])
    (origArr synArr : Array (List Sym)) (ho_sz : origArr.size = bs.size)
    (hs_sz : synArr.size = bs.size) (usedRefs : List Sym)
    {c : Nat} (hc : c < bs.size) {td : List D}
    (htd : ∀ d ∈ td, ops.labelOf? d = none) :
    collectLabels ops (emitOneBlockDedup ops bs origArr synArr usedRefs c td) =
      origArr[c]'(ho_sz ▸ hc) ++ (synArr[c]'(hs_sz ▸ hc)).filter (usedRefs.contains ·) := by
  dsimp only [emitOneBlockDedup]
  have ho : c < origArr.size := ho_sz ▸ hc
  have hs : c < synArr.size := hs_sz ▸ hc
  simp only [hc, ho, hs, ↓reduceDIte]
  rw [collectLabels_append, collectLabels_append, collectLabels_map_mkLabel hlaw,
    collectLabels_eq_nil_of_none ops bs[c].body (fun d hd => ((hclean c hc).1 d hd).1),
    collectLabels_eq_nil_of_none ops td htd, List.append_nil, List.append_nil]

private theorem collectLabels_emitPermDedup_sub {D C : Type} {ops : LayoutOps D C}
    (hlaw : LayoutOpsLaw ops) {defined : List Sym}
    {bs : Array (RawBlock D C)} (hclean : ∀ i (hi : i < bs.size), BlockClean ops defined bs[i])
    (origArr synArr : Array (List Sym)) (ho_sz : origArr.size = bs.size)
    (hs_sz : synArr.size = bs.size) (usedRefs : List Sym) :
    ∀ (ts : List (Nat × List D)),
      (∀ p ∈ ts, p.1 < bs.size ∧ ∀ d ∈ p.2, ops.labelOf? d = none) →
      collectLabels ops
          (ts.flatMap fun (c, td) => emitOneBlockDedup ops bs origArr synArr usedRefs c td) =
        ts.flatMap fun (c, _) =>
          if hc : c < bs.size then
            origArr[c]'(ho_sz ▸ hc) ++ (synArr[c]'(hs_sz ▸ hc)).filter (usedRefs.contains ·)
          else []
  | [], _ => rfl
  | (c, td) :: rest, hts => by
    have ⟨hc, htd⟩ := hts (c, td) List.mem_cons_self
    simp only [List.flatMap_cons, collectLabels_append,
      collectLabels_emitOneBlockDedup hlaw hclean origArr synArr ho_sz hs_sz usedRefs hc htd,
      hc, ↓reduceDIte]
    rw [collectLabels_emitPermDedup_sub hlaw hclean origArr synArr ho_sz hs_sz usedRefs rest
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

private theorem layoutDirs_cases {D C : Type} (ops : LayoutOps D C) (dirs : List D) :
    layoutDirs ops dirs = dirs ∨
    ∃ (d0 : D) (rest : List D) (fn : Sym),
      dirs = d0 :: rest ∧
      ops.labelOf? d0 = some fn ∧
      symsNodup (collectLabels ops dirs) = true ∧
      let defined := collectLabels ops dirs
      let rawBlocks := parseBlocksAux ops defined [] [] [] dirs
      let base := freshLabelBase fn defined
      let blocksList := assignSynLabels fn base 0 rawBlocks
      let bs := blocksList.toArray
      let pf := planOrderAndFlips ops bs
      synLabelsFresh defined blocksList = true ∧
      checkPerm ops bs pf.1 = true ∧
      layoutDirs ops dirs = emitPerm ops bs pf.1 pf.2 := by
  have h00 : (if dirs.length ≥ 2 ^ 30 then dirs
    else match dirs with
      | [] => []
      | d0 :: _ =>
        match ops.labelOf? d0 with
        | none => dirs
        | some fn =>
          if !dirs.all ops.isRelocatable then dirs
          else
            let defined := collectLabels ops dirs
            if !symsNodup defined then dirs
            else
              let rawBlocks := parseBlocksAux ops defined [] [] [] dirs
              if rawBlocks.length ≤ 2 then dirs
              else
                let base := freshLabelBase fn defined
                let blocksList := assignSynLabels fn base 0 rawBlocks
                if !synLabelsFresh defined blocksList then dirs
                else
                  let bs := blocksList.toArray
                  if !blocksTermsValid bs then dirs
                  else
                    match planOrderAndFlips ops bs with
                    | (order, flipMask) =>
                      if !checkPerm ops bs order then dirs
                      else emitPerm ops bs order flipMask) = layoutDirs ops dirs := rfl
  by_cases hlen : dirs.length ≥ 2 ^ 30
  · left; exact ((ite_eq_left hlen).symm.trans h00).symm
  · have h1 := (ite_eq_right hlen).symm.trans h00
    cases hdirs : dirs with
    | nil => left; rfl
    | cons d0 rest =>
      rw [hdirs] at h1
      have h1' : (match ops.labelOf? d0 with
        | none => d0 :: rest
        | some fn =>
          if !(d0 :: rest).all ops.isRelocatable then d0 :: rest
          else
            let defined := collectLabels ops (d0 :: rest)
            if !symsNodup defined then d0 :: rest
            else
              let rawBlocks := parseBlocksAux ops defined [] [] [] (d0 :: rest)
              if rawBlocks.length ≤ 2 then d0 :: rest
              else
                let base := freshLabelBase fn defined
                let blocksList := assignSynLabels fn base 0 rawBlocks
                if !synLabelsFresh defined blocksList then d0 :: rest
                else
                  let bs := blocksList.toArray
                  if !blocksTermsValid bs then d0 :: rest
                  else
                    match planOrderAndFlips ops bs with
                    | (order, flipMask) =>
                      if !checkPerm ops bs order then d0 :: rest
                      else emitPerm ops bs order flipMask) = layoutDirs ops (d0 :: rest) := by
        rw [← h1]
      cases h0 : ops.labelOf? d0 with
      | none => left; rw [← h1', h0]
      | some fn =>
        have h2 : (if !(d0 :: rest).all ops.isRelocatable then d0 :: rest
          else
            let defined := collectLabels ops (d0 :: rest)
            if !symsNodup defined then d0 :: rest
            else
              let rawBlocks := parseBlocksAux ops defined [] [] [] (d0 :: rest)
              if rawBlocks.length ≤ 2 then d0 :: rest
              else
                let base := freshLabelBase fn defined
                let blocksList := assignSynLabels fn base 0 rawBlocks
                if !synLabelsFresh defined blocksList then d0 :: rest
                else
                  let bs := blocksList.toArray
                  if !blocksTermsValid bs then d0 :: rest
                  else
                    match planOrderAndFlips ops bs with
                    | (order, flipMask) =>
                      if !checkPerm ops bs order then d0 :: rest
                      else emitPerm ops bs order flipMask) = layoutDirs ops (d0 :: rest) := by
          rw [← h1', h0]
        by_cases hrel : (!(d0 :: rest).all ops.isRelocatable) = true
        · left; exact ((ite_eq_left hrel).symm.trans h2).symm
        · have h3 := (ite_eq_right hrel).symm.trans h2
          dsimp only at h3
          by_cases hnd : (!symsNodup (collectLabels ops (d0 :: rest))) = true
          · left; exact ((ite_eq_left hnd).symm.trans h3).symm
          · have h4 := (ite_eq_right hnd).symm.trans h3
            by_cases hgt :
                (parseBlocksAux ops (collectLabels ops (d0 :: rest)) [] [] []
                  (d0 :: rest)).length ≤ 2
            · left; exact ((ite_eq_left hgt).symm.trans h4).symm
            · have h5 := (ite_eq_right hgt).symm.trans h4
              by_cases hfr : (!synLabelsFresh (collectLabels ops (d0 :: rest))
                  (assignSynLabels fn (freshLabelBase fn (collectLabels ops (d0 :: rest))) 0
                    (parseBlocksAux ops (collectLabels ops (d0 :: rest)) [] [] []
                      (d0 :: rest)))) = true
              · left; exact ((ite_eq_left hfr).symm.trans h5).symm
              · have h6 := (ite_eq_right hfr).symm.trans h5
                by_cases htv : (!blocksTermsValid
                    (assignSynLabels fn (freshLabelBase fn (collectLabels ops (d0 :: rest))) 0
                      (parseBlocksAux ops (collectLabels ops (d0 :: rest)) [] [] []
                        (d0 :: rest))).toArray) = true
                · left; exact ((ite_eq_left htv).symm.trans h6).symm
                · have h7 := (ite_eq_right htv).symm.trans h6
                  rcases hpf : planOrderAndFlips ops
                    (assignSynLabels fn (freshLabelBase fn (collectLabels ops (d0 :: rest))) 0
                      (parseBlocksAux ops (collectLabels ops (d0 :: rest)) [] [] []
                        (d0 :: rest))).toArray with
                    ⟨order, flipMask⟩
                  have h8 : (if !checkPerm ops
                        (assignSynLabels fn (freshLabelBase fn (collectLabels ops (d0 :: rest))) 0
                          (parseBlocksAux ops (collectLabels ops (d0 :: rest)) [] [] []
                            (d0 :: rest))).toArray
                        order
                      then d0 :: rest
                      else emitPerm ops
                        (assignSynLabels fn (freshLabelBase fn (collectLabels ops (d0 :: rest))) 0
                          (parseBlocksAux ops (collectLabels ops (d0 :: rest)) [] [] []
                            (d0 :: rest))).toArray
                        order flipMask) = layoutDirs ops (d0 :: rest) := by
                    rw [← h7, hpf]
                  by_cases hcp : (!checkPerm ops
                      (assignSynLabels fn (freshLabelBase fn (collectLabels ops (d0 :: rest))) 0
                        (parseBlocksAux ops (collectLabels ops (d0 :: rest)) [] [] []
                          (d0 :: rest))).toArray
                      order) = true
                  · left; exact ((ite_eq_left hcp).symm.trans h8).symm
                  · right
                    refine ⟨d0, rest, fn, rfl, h0, eq_true_of_not_bang hnd,
                      eq_true_of_not_bang hfr, ?_, ?_⟩
                    · rw [hpf]; exact eq_true_of_not_bang hcp
                    · rw [hpf]
                      exact ((ite_eq_right hcp).symm.trans h8).symm

/-- Every label originally in `dirs` remains present in `layoutDirs ops dirs`. -/
theorem layoutDirs_label_mem_of_mem {D C : Type} {ops : LayoutOps D C} (hlaw : LayoutOpsLaw ops)
    (dirs : List D) (l : Sym) (hm : ops.mkLabel l ∈ dirs) :
    ops.mkLabel l ∈ layoutDirs ops dirs := by
  rcases layoutDirs_cases ops dirs with hid | ⟨d0, rest, fn, rfl, h0, _, _, hcp, hemit_ld⟩
  · rw [hid]; exact hm
  · rw [hemit_ld]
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
      by_cases hemp : rawBlocks[i].lbls.isEmpty = true
      · rw [ite_eq_left hemp]; exact hci
      · rw [ite_eq_right hemp]; exact hci
    obtain ⟨rep, keptOrder, hdv, hemit⟩ := emitPerm_exists_dedup hcp
    rw [hemit, ← collectLabels_mem_iff hlaw]
    have hl_def : l ∈ defined := (collectLabels_mem_iff hlaw _ l).mpr hm
    have hlbls_eq : bs.toList.flatMap (·.lbls) = defined := by
      have h1 := collectLabels_flatMap_origDirs hlaw rawBlocks hcleanRaw
      rw [hrec] at h1
      simpa [bs, blocksList, assignSynLabels_lbls] using h1.symm
    rw [← hlbls_eq] at hl_def
    obtain ⟨bid, hbid, hmem_bid⟩ := (mem_flatMap_lbls_iff bs l).mp hl_def
    let c := repAt rep bid
    have hc_lt : c < bs.size := hdv.rep_lt bid hbid
    have hc_can : repAt rep c = c := hdv.rep_idem bid hbid
    have hc_ord : c ∈ keptOrder := hdv.canon_in_kept c hc_lt hc_can
    dsimp only [emitPermDedup]
    let mla := buildMergedLabelArrays bs rep
    let ct := collectTermsDedup ops bs mla.2.2 (planOrderAndFlips ops bs).2 keptOrder
    have ho_sz : mla.1.size = bs.size := mergedOrigArr_size bs rep
    have hs_sz : mla.2.1.size = bs.size := mergedSynArr_size bs rep
    have hts : ∀ p ∈ ct.1, p.1 < bs.size ∧ ∀ d ∈ p.2, ops.labelOf? d = none := fun p hp => by
      have h1 : p.1 ∈ keptOrder := by
        rw [← collectTermsDedup_bids ops bs mla.2.2 (planOrderAndFlips ops bs).2 keptOrder]
        exact List.mem_map_of_mem hp
      exact ⟨hdv.kept_lt p.1 h1,
        collectTermsDedup_noLab hlaw bs mla.2.2 (planOrderAndFlips ops bs).2 keptOrder p hp⟩
    change l ∈ collectLabels ops
      (ct.1.flatMap fun (c', td) => emitOneBlockDedup ops bs mla.1 mla.2.1 ct.2 c' td)
    rw [collectLabels_emitPermDedup_sub hlaw hcleanBs mla.1 mla.2.1 ho_sz hs_sz ct.2 ct.1 hts,
      List.mem_flatMap]
    have hmem_p : ∃ td, (c, td) ∈ ct.1 := by
      rw [← collectTermsDedup_bids ops bs mla.2.2 (planOrderAndFlips ops bs).2 keptOrder] at hc_ord
      rcases List.mem_map.mp hc_ord with ⟨⟨b', td⟩, hmp, hbeq⟩
      simp only at hbeq; subst hbeq; exact ⟨td, hmp⟩
    rcases hmem_p with ⟨td, hmp⟩
    refine ⟨(c, td), hmp, ?_⟩
    simp only [hc_lt, ↓reduceDIte, List.mem_append]
    exact Or.inl ((mergedOrigArr_mem_iff hdv.rep_size hc_lt hc_can l).mpr ⟨bid, hbid, rfl,
      hmem_bid⟩)

/-- Every label in `layoutDirs ops dirs` is either already in `dirs` or a fresh synthetic label
`Rega.lname fn a` (where `dirs` starts with `ops.mkLabel fn`). -/
theorem layoutDirs_label_mem_or_syn {D C : Type} {ops : LayoutOps D C} (hlaw : LayoutOpsLaw ops)
    (dirs : List D) (fn l : Sym) (hhd : dirs.head? = some (ops.mkLabel fn))
    (hm : ops.mkLabel l ∈ layoutDirs ops dirs) :
    ops.mkLabel l ∈ dirs ∨ ∃ a, l = Rega.lname fn a := by
  rcases layoutDirs_cases ops dirs with hid | ⟨d0, rest, fn', rfl, h0, _, _, hcp, hemit_ld⟩
  · left; rwa [← hid]
  · simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    rw [hlaw.labelOf_mkLabel] at h0
    injection h0 with hfn; subst hfn
    rw [hemit_ld] at hm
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
      by_cases hemp : rawBlocks[i].lbls.isEmpty = true
      · rw [ite_eq_left hemp]; exact hci
      · rw [ite_eq_right hemp]; exact hci
    obtain ⟨rep, keptOrder, hdv, hemit⟩ := emitPerm_exists_dedup hcp
    rw [hemit, ← collectLabels_mem_iff hlaw] at hm
    dsimp only [emitPermDedup] at hm
    let mla := buildMergedLabelArrays bs rep
    let ct := collectTermsDedup ops bs mla.2.2 (planOrderAndFlips ops bs).2 keptOrder
    have ho_sz : mla.1.size = bs.size := mergedOrigArr_size bs rep
    have hs_sz : mla.2.1.size = bs.size := mergedSynArr_size bs rep
    have hts : ∀ p ∈ ct.1, p.1 < bs.size ∧ ∀ d ∈ p.2, ops.labelOf? d = none := fun p hp => by
      have h1 : p.1 ∈ keptOrder := by
        rw [← collectTermsDedup_bids ops bs mla.2.2 (planOrderAndFlips ops bs).2 keptOrder]
        exact List.mem_map_of_mem hp
      exact ⟨hdv.kept_lt p.1 h1,
        collectTermsDedup_noLab hlaw bs mla.2.2 (planOrderAndFlips ops bs).2 keptOrder p hp⟩
    change l ∈ collectLabels ops
      (ct.1.flatMap fun (c, td) => emitOneBlockDedup ops bs mla.1 mla.2.1 ct.2 c td) at hm
    rw [collectLabels_emitPermDedup_sub hlaw hcleanBs mla.1 mla.2.1 ho_sz hs_sz ct.2 ct.1 hts,
      List.mem_flatMap] at hm
    rcases hm with ⟨⟨c, td⟩, hmp, hmem⟩
    have hc_ord : c ∈ keptOrder := by
      rw [← collectTermsDedup_bids ops bs mla.2.2 (planOrderAndFlips ops bs).2 keptOrder]
      exact List.mem_map_of_mem hmp
    have hc_lt : c < bs.size := hdv.kept_lt c hc_ord
    have hc_can : repAt rep c = c := hdv.kept_canon c hc_ord
    simp only [hc_lt, ↓reduceDIte, List.mem_append] at hmem
    rcases hmem with hl_orig | hl_syn
    · left
      obtain ⟨bid, hbid, _, hl_bid⟩ :=
        (mergedOrigArr_mem_iff hdv.rep_size hc_lt hc_can l).mp hl_orig
      rw [← collectLabels_mem_iff hlaw]
      have hlbls_eq : bs.toList.flatMap (·.lbls) = defined := by
        have h1 := collectLabels_flatMap_origDirs hlaw rawBlocks hcleanRaw
        rw [hrec] at h1
        simpa [bs, blocksList, assignSynLabels_lbls] using h1.symm
      change l ∈ defined
      rw [← hlbls_eq]
      exact (mem_flatMap_lbls_iff bs l).mpr ⟨bid, hbid, hl_bid⟩
    · right
      have hl_syn' := (List.mem_filter.mp hl_syn).1
      obtain ⟨bid, hbid, _, hs_bid⟩ :=
        (mergedSynArr_mem_iff hdv.rep_size hc_lt hc_can l).mp hl_syn'
      have hi' : bid < rawBlocks.length := by
        simpa [bs, blocksList, assignSynLabels_length] using hbid
      have hget : bs[bid] = blocksList[bid]'(by simpa [bs] using hbid) := rfl
      rw [hget, assignSynLabels_getElem fn base 0 rawBlocks bid hi'] at hs_bid
      by_cases hemp : rawBlocks[bid].lbls.isEmpty = true
      · simp only [hemp, ↓reduceIte, Option.some.injEq] at hs_bid
        exact ⟨base + 0 + bid, hs_bid.symm⟩
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hs_bid
        rw [hsynNone rawBlocks[bid] (List.getElem_mem hi')] at hs_bid
        cases hs_bid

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

private theorem nodup_filter_of_nodup {α : Type} (p : α → Bool) {xs : List α} (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    by_cases hp : p a = true
    · rw [ite_eq_left hp]
      exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩
    · rw [ite_eq_right hp]
      exact ih h.2

private theorem filterMap_eq_flatMap_opt {α β : Type} (f : α → Option β) :
    ∀ (xs : List α), xs.filterMap f = xs.flatMap (fun x => match f x with
      | some y => [y]
      | none => [])
  | [] => rfl
  | x :: rest => by
    simp only [List.filterMap_cons, List.flatMap_cons]
    cases f x <;> simp [filterMap_eq_flatMap_opt f rest]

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
  rcases layoutDirs_cases ops dirs with hid | ⟨d0, rest, fn, rfl, h0, hnd_b, hfresh, hcp, hemit_ld⟩
  · rw [hid]; exact (nodup_collectLabels_iff_unique hlaw dirs).mpr hu
  · rw [hemit_ld]
    let defined := collectLabels ops (d0 :: rest)
    let rawBlocks := parseBlocksAux ops defined [] [] [] (d0 :: rest)
    let base := freshLabelBase fn defined
    let blocksList := assignSynLabels fn base 0 rawBlocks
    let bs := blocksList.toArray
    let pf := planOrderAndFlips ops bs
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
      by_cases hemp : rawBlocks[i].lbls.isEmpty = true
      · rw [ite_eq_left hemp]; exact hci
      · rw [ite_eq_right hemp]; exact hci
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
    obtain ⟨rep, keptOrder, hdv, hemit⟩ := emitPerm_exists_dedup (flipMask := pf.2) hcp
    change (collectLabels ops (emitPerm ops bs pf.1 pf.2)).Nodup
    rw [hemit]
    unfold emitPermDedup
    let mla := buildMergedLabelArrays bs rep
    let ct := collectTermsDedup ops bs mla.2.2 pf.2 keptOrder
    have ho_sz : mla.1.size = bs.size := mergedOrigArr_size bs rep
    have hs_sz : mla.2.1.size = bs.size := mergedSynArr_size bs rep
    have hts : ∀ p ∈ ct.1, p.1 < bs.size ∧ ∀ d ∈ p.2, ops.labelOf? d = none := fun p hp => by
      have h1 : p.1 ∈ keptOrder := by
        rw [← collectTermsDedup_bids ops bs mla.2.2 pf.2 keptOrder]
        exact List.mem_map_of_mem hp
      exact ⟨hdv.kept_lt p.1 h1, collectTermsDedup_noLab hlaw bs mla.2.2 pf.2 keptOrder p hp⟩
    change (collectLabels ops
      (ct.1.flatMap fun (c, td) => emitOneBlockDedup ops bs mla.1 mla.2.1 ct.2 c td)).Nodup
    rw [collectLabels_emitPermDedup_sub hlaw hcleanBs mla.1 mla.2.1 ho_sz hs_sz ct.2 ct.1 hts]
    have hfm : (ct.1.flatMap fun (c, _) =>
        if hc : c < bs.size then
          mla.1[c]'(ho_sz ▸ hc) ++ (mla.2.1[c]'(hs_sz ▸ hc)).filter (ct.2.contains ·)
        else []) =
      keptOrder.flatMap fun c =>
        if hc : c < bs.size then
          mla.1[c]'(ho_sz ▸ hc) ++ (mla.2.1[c]'(hs_sz ▸ hc)).filter (ct.2.contains ·)
        else [] := by
      rw [← collectTermsDedup_bids ops bs mla.2.2 pf.2 keptOrder, List.flatMap_map]
    rw [hfm]
    let extras := addExtraBids bs.size rep (Array.replicate bs.size [])
    have hex_sz : extras.size = bs.size := by dsimp only [extras]; rw [addExtraBids_size]; simp
    have hmems_nd : ∀ c (hc : c < bs.size), repAt rep c = c →
        (c :: extras[c]'(hex_sz ▸ hc)).Nodup ∧
        (∀ m ∈ c :: extras[c]'(hex_sz ▸ hc), m < bs.size ∧ repAt rep m = c) := by
      intro c hc hcan
      have hnd_ex : (extras[c]'(hex_sz ▸ hc)).Nodup := by
        dsimp only [extras]
        exact addExtraBids_nodup rep bs.size (Array.replicate bs.size [])
          (Nat.le_of_eq hdv.rep_size.symm)
          (fun d _ => ⟨by simp, by simp⟩) c (by simp [hc])
      have hc_not : c ∉ extras[c]'(hex_sz ▸ hc) := by
        intro hm
        dsimp only [extras] at hm
        have := (addExtraBids_mem rep bs.size (Array.replicate bs.size []) c (by simp [hc])
          (Nat.le_of_eq hdv.rep_size.symm) c).mp hm
        rcases this with ⟨_, hne, _⟩ | hnil
        · exact hne rfl
        · simp at hnil
      refine ⟨List.nodup_cons.mpr ⟨hc_not, hnd_ex⟩, fun m hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact ⟨hc, hcan⟩
      · dsimp only [extras] at hm'
        have := (addExtraBids_mem rep bs.size (Array.replicate bs.size []) c (by simp [hc])
          (Nat.le_of_eq hdv.rep_size.symm) m).mp hm'
        rcases this with ⟨hmlt, _, hrm⟩ | hnil
        · exact ⟨hmlt, hrm⟩
        · simp at hnil
    refine nodup_flatMap_disj hdv.kept_nodup ?_ ?_
    · intro c hc_ord
      have hc : c < bs.size := hdv.kept_lt c hc_ord
      have hcan : repAt rep c = c := hdv.kept_canon c hc_ord
      have ⟨hm_nd, hm_prop⟩ := hmems_nd c hc hcan
      simp only [hc, ↓reduceDIte, List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · have horig_def : mla.1[c]'(ho_sz ▸ hc) =
            (c :: extras[c]'(hex_sz ▸ hc)).flatMap
              (fun m => if hm : m < bs.size then bs[m].lbls else []) := by
          have hex_sz' :
              (addExtraBids bs.size rep (Array.replicate bs.size [])).size = bs.size := hex_sz
          dsimp only [mla, extras, buildMergedLabelArrays]
          simp only [Array.getElem_ofFn, hex_sz', hc, ↓reduceDIte]
        rw [horig_def]
        refine nodup_flatMap_disj hm_nd (fun m hm => ?_) (fun m1 hm1 m2 hm2 hne l hl1 hl2 => ?_)
        · have hmlt := (hm_prop m hm).1
          simp only [hmlt, ↓reduceDIte]; exact hnd_each m hmlt
        · have hm1lt := (hm_prop m1 hm1).1
          have hm2lt := (hm_prop m2 hm2).1
          simp only [hm1lt, hm2lt, ↓reduceDIte] at hl1 hl2
          exact hdisj_each m1 m2 hm1lt hm2lt hne l hl1 hl2
      · apply nodup_filter_of_nodup
        have hsyn_def : mla.2.1[c]'(hs_sz ▸ hc) =
            (c :: extras[c]'(hex_sz ▸ hc)).filterMap
              (fun m => if hm : m < bs.size then bs[m].synLbl? else none) := by
          have hex_sz' :
              (addExtraBids bs.size rep (Array.replicate bs.size [])).size = bs.size := hex_sz
          dsimp only [mla, extras, buildMergedLabelArrays]
          simp only [Array.getElem_ofFn, hex_sz', hc, ↓reduceDIte]
        rw [hsyn_def, filterMap_eq_flatMap_opt]
        refine nodup_flatMap_disj hm_nd (fun m hm => ?_) (fun m1 hm1 m2 hm2 hne s hs1 hs2 => ?_)
        · have hmlt := (hm_prop m hm).1
          simp only [hmlt, ↓reduceDIte]
          cases bs[m].synLbl? <;> simp
        · have hm1lt := (hm_prop m1 hm1).1
          have hm2lt := (hm_prop m2 hm2).1
          simp only [hm1lt, hm2lt, ↓reduceDIte] at hs1 hs2
          cases h1 : bs[m1].synLbl? with
          | none => simp [h1] at hs1
          | some s1 =>
            cases h2 : bs[m2].synLbl? with
            | none => simp [h2] at hs2
            | some s2 =>
              simp only [h1, h2, List.mem_singleton] at hs1 hs2
              have ⟨he1, _⟩ := hsyn_info m1 hm1lt s1 h1
              have ⟨he2, _⟩ := hsyn_info m2 hm2lt s2 h2
              have hss : s1 = s2 := hs1.symm.trans hs2
              rw [← hss] at he2
              have := Rega.lname_inj (he1.symm.trans he2)
              exact hne (by omega)
      · intro l hl s hs heq
        subst heq
        obtain ⟨m1, hm1lt, _, hl1⟩ := (mergedOrigArr_mem_iff hdv.rep_size hc hcan l).mp hl
        obtain ⟨m2, hm2lt, _, hs2⟩ :=
          (mergedSynArr_mem_iff hdv.rep_size hc hcan l).mp (List.mem_filter.mp hs).1
        have ⟨_, hnot⟩ := hsyn_info m2 hm2lt l hs2
        exact hnot (by rw [← hlbls_eq]; exact (mem_flatMap_lbls_iff bs l).mpr ⟨m1, hm1lt, hl1⟩)
    · intro x hx y hy hne l hlx hly
      have hxlt : x < bs.size := hdv.kept_lt x hx
      have hylt : y < bs.size := hdv.kept_lt y hy
      have hxcan : repAt rep x = x := hdv.kept_canon x hx
      have hycan : repAt rep y = y := hdv.kept_canon y hy
      simp only [hxlt, hylt, ↓reduceDIte, List.mem_append] at hlx hly
      rcases hlx with hlx1 | hlx2 <;> rcases hly with hly1 | hly2
      · obtain ⟨mx, hmx, hrmx, hl_mx⟩ := (mergedOrigArr_mem_iff hdv.rep_size hxlt hxcan l).mp hlx1
        obtain ⟨my, hmy, hrmy, hl_my⟩ := (mergedOrigArr_mem_iff hdv.rep_size hylt hycan l).mp hly1
        have hne_m : mx ≠ my := fun he => hne (hrmx.symm.trans (he ▸ hrmy))
        exact hdisj_each mx my hmx hmy hne_m l hl_mx hl_my
      · obtain ⟨mx, hmx, _, hl_mx⟩ := (mergedOrigArr_mem_iff hdv.rep_size hxlt hxcan l).mp hlx1
        obtain ⟨my, hmy, _, hs_my⟩ :=
          (mergedSynArr_mem_iff hdv.rep_size hylt hycan l).mp (List.mem_filter.mp hly2).1
        have ⟨_, hnot⟩ := hsyn_info my hmy l hs_my
        exact hnot (by rw [← hlbls_eq]; exact (mem_flatMap_lbls_iff bs l).mpr ⟨mx, hmx, hl_mx⟩)
      · obtain ⟨mx, hmx, _, hs_mx⟩ :=
          (mergedSynArr_mem_iff hdv.rep_size hxlt hxcan l).mp (List.mem_filter.mp hlx2).1
        obtain ⟨my, hmy, _, hl_my⟩ := (mergedOrigArr_mem_iff hdv.rep_size hylt hycan l).mp hly1
        have ⟨_, hnot⟩ := hsyn_info mx hmx l hs_mx
        exact hnot (by rw [← hlbls_eq]; exact (mem_flatMap_lbls_iff bs l).mpr ⟨my, hmy, hl_my⟩)
      · obtain ⟨mx, hmx, hrmx, hs_mx⟩ :=
          (mergedSynArr_mem_iff hdv.rep_size hxlt hxcan l).mp (List.mem_filter.mp hlx2).1
        obtain ⟨my, hmy, hrmy, hs_my⟩ :=
          (mergedSynArr_mem_iff hdv.rep_size hylt hycan l).mp (List.mem_filter.mp hly2).1
        have ⟨he1, _⟩ := hsyn_info mx hmx l hs_mx
        have ⟨he2, _⟩ := hsyn_info my hmy l hs_my
        have hm_eq : mx = my := by have := Rega.lname_inj (he1.symm.trans he2); omega
        exact hne (hrmx.symm.trans (hm_eq ▸ hrmy))

end BlockLayout
end LeanQbe.T
