module

public import LeanQbe.T.BlockLayoutLemmas
import LeanQbe.T.RegaLabClean

/-!
# Exact Index-Map Construction for `BlockLayout` (`BlockLayoutIndex`)

Proves `layoutDirs_indexMap`: for any `ops : LayoutOps D C` satisfying `LayoutOpsLaw ops` and any
`origCode : List D`, `LayoutIndexMap ops origCode (layoutDirs ops origCode)` holds (either identity
fallback or an explicit `mapIdx : Nat → Nat` satisfying (P1)–(P6)).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T
namespace BlockLayout

/-! ## 1. `List.flatMap` Prefix-Offset & Block-Lookup Combinators -/

/-- Starting index of block `idx` inside `xs.flatMap f`. -/
@[expose] def prefixLen {α β : Type} (f : α → List β) (xs : List α) (idx : Nat) : Nat :=
  ((xs.take idx).flatMap f).length

/-- Decompose flat index `i` inside `xs.flatMap f` into `(blockIdx, offsetInBlock)`. -/
@[expose] def findBlock {α β : Type} (f : α → List β) : List α → Nat → Nat × Nat
  | [], _ => (0, 0)
  | a :: rest, i =>
    if i < (f a).length then (0, i)
    else
      let (k, o) := findBlock f rest (i - (f a).length)
      (k + 1, o)

theorem prefixLen_zero {α β : Type} (f : α → List β) (xs : List α) :
    prefixLen f xs 0 = 0 := rfl

theorem prefixLen_cons_succ {α β : Type} (f : α → List β) (a : α) (rest : List α) (idx : Nat) :
    prefixLen f (a :: rest) (idx + 1) = (f a).length + prefixLen f rest idx := by
  simp [prefixLen, List.take_succ_cons, List.flatMap_cons, List.length_append]

theorem prefixLen_length {α β : Type} (f : α → List β) (xs : List α) :
    prefixLen f xs xs.length = (xs.flatMap f).length := by
  simp [prefixLen]

theorem prefixLen_succ {α β : Type} (f : α → List β) :
    ∀ (xs : List α) (idx : Nat) (h : idx < xs.length),
      prefixLen f xs (idx + 1) = prefixLen f xs idx + (f xs[idx]).length
  | [], _, h => by simp at h
  | a :: rest, 0, _ => by simp [prefixLen]
  | a :: rest, idx + 1, h => by
    rw [prefixLen_cons_succ, prefixLen_cons_succ,
      prefixLen_succ f rest idx (by simpa using h)]
    simp only [List.getElem_cons_succ]
    omega

theorem prefixLen_le {α β : Type} (f : α → List β) :
    ∀ (xs : List α) (idx : Nat), prefixLen f xs idx ≤ (xs.flatMap f).length
  | [], _ => by simp [prefixLen]
  | a :: rest, 0 => by simp [prefixLen]
  | a :: rest, idx + 1 => by
    rw [prefixLen_cons_succ, List.flatMap_cons, List.length_append]
    exact Nat.add_le_add_left (prefixLen_le f rest idx) _

theorem flatMap_getElem?_of_block {α β : Type} (f : α → List β) :
    ∀ (xs : List α) (idx : Nat) (h : idx < xs.length) (off : Nat),
      off < (f xs[idx]).length →
      (xs.flatMap f)[prefixLen f xs idx + off]? = (f xs[idx])[off]?
  | [], _, h, _, _ => by simp at h
  | a :: rest, 0, _, off, hoff => by
    simp only [prefixLen_zero, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero] at hoff ⊢
    rw [List.getElem?_append_left hoff]
  | a :: rest, idx + 1, h, off, hoff => by
    rw [prefixLen_cons_succ, List.flatMap_cons, Nat.add_assoc,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact flatMap_getElem?_of_block f rest idx (by simpa using h) off (by simpa using hoff)

theorem findBlock_spec {α β : Type} (f : α → List β) :
    ∀ (xs : List α) (i : Nat), i < (xs.flatMap f).length →
      let p := findBlock f xs i
      ∃ h : p.1 < xs.length, p.2 < (f xs[p.1]).length ∧ i = prefixLen f xs p.1 + p.2
  | [], i, hi => by simp at hi
  | a :: rest, i, hi => by
    simp only [findBlock]
    by_cases hlt : i < (f a).length
    · simp only [hlt, ↓reduceIte]
      exact ⟨Nat.zero_lt_succ _, hlt, by simp [prefixLen]⟩
    · simp only [hlt, ↓reduceIte]
      simp only [List.flatMap_cons, List.length_append] at hi
      have hsub : i - (f a).length < (rest.flatMap f).length := by omega
      obtain ⟨hk, ho, heq⟩ := findBlock_spec f rest (i - (f a).length) hsub
      refine ⟨Nat.succ_lt_succ hk, ho, ?_⟩
      simp only [prefixLen_cons_succ]; omega

theorem findBlock_of_prefixLen {α β : Type} (f : α → List β) :
    ∀ (xs : List α) (idx : Nat) (h : idx < xs.length) (off : Nat),
      off < (f xs[idx]).length →
      findBlock f xs (prefixLen f xs idx + off) = (idx, off)
  | [], _, h, _, _ => by simp at h
  | a :: rest, 0, _, off, hoff => by
    simp only [List.getElem_cons_zero] at hoff
    simp [prefixLen, findBlock, hoff]
  | a :: rest, idx + 1, h, off, hoff => by
    rw [prefixLen_cons_succ, findBlock]
    have hge : ¬((f a).length + prefixLen f rest idx + off < (f a).length) := by omega
    simp only [hge, ↓reduceIte]
    have hsub : (f a).length + prefixLen f rest idx + off - (f a).length =
        prefixLen f rest idx + off := by omega
    rw [hsub, findBlock_of_prefixLen f rest idx (by simpa using h) off (by simpa using hoff)]

/-! ## 2. Non-Empty Original Blocks & `collectTerms` / `checkPermAux` Properties -/

theorem parseBlocksAux_origDirs_pos {D C : Type} {ops : LayoutOps D C} (defined : List Sym) :
    ∀ (n : Nat) (xs : List D), xs.length ≤ n →
      ∀ (curLbls : List Sym) (curBody : List D) (acc : List (RawBlock D C)),
        (∀ b ∈ acc, 0 < (b.origDirs ops).length) →
        ∀ b ∈ parseBlocksAux ops defined curLbls curBody acc xs, 0 < (b.origDirs ops).length := by
  intro n
  induction n with
  | zero =>
    intro xs hlen curLbls curBody acc hacc b hb
    cases xs with
    | cons _ _ => simp at hlen
    | nil =>
      rw [parseBlocksAux.eq_def] at hb
      simp only at hb
      by_cases hemp : (curLbls.isEmpty && curBody.isEmpty) = true
      · simp only [hemp, ↓reduceIte] at hb
        exact hacc b (List.mem_reverse.mp hb)
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte, List.reverse_cons, List.mem_append,
          List.mem_singleton] at hb
        rcases hb with h1 | rfl
        · exact hacc b (List.mem_reverse.mp h1)
        · simp only [RawBlock.origDirs, List.length_append, List.length_map, List.length_reverse]
          cases curLbls <;> cases curBody <;> simp at hemp ⊢ <;> omega
  | succ m ih =>
    intro xs hlen curLbls curBody acc hacc b hb
    cases xs with
    | nil => exact ih [] (by simp) curLbls curBody acc hacc b hb
    | cons d rest =>
      have hrest : rest.length ≤ m := by simp only [List.length_cons] at hlen; omega
      rw [parseBlocksAux.eq_def] at hb
      simp only at hb
      cases hl : ops.labelOf? d with
      | some l =>
        simp only [hl] at hb
        by_cases hbe : curBody.isEmpty = true
        · simp only [hbe, ↓reduceIte] at hb
          exact ih rest hrest (l :: curLbls) [] acc hacc b hb
        · simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hb
          have hpos : 0 < curBody.length := by
            cases curBody with | nil => simp at hbe | cons _ _ => simp
          refine ih rest hrest [l] [] _ (fun b' hb' => ?_) b hb
          rcases List.mem_cons.mp hb' with rfl | h'
          · simp [RawBlock.origDirs]; omega
          · exact hacc b' h'
      | none =>
        simp only [hl] at hb
        cases hj : localJmpOf? ops defined d with
        | some tgt =>
          simp only [hj] at hb
          refine ih rest hrest [] [] _ (fun b' hb' => ?_) b hb
          rcases List.mem_cons.mp hb' with rfl | h'
          · simp [RawBlock.origDirs]; omega
          · exact hacc b' h'
        | none =>
          simp only [hj] at hb
          cases hc : localCondOf? ops defined d with
          | some p =>
            rcases p with ⟨cc, tgt⟩
            simp only [hc] at hb
            cases rest with
            | nil =>
              simp only at hb
              refine ih [] (by omega) [] [] _ (fun b' hb' => ?_) b hb
              rcases List.mem_cons.mp hb' with rfl | h'
              · simp [RawBlock.origDirs]; omega
              · exact hacc b' h'
            | cons d2 rest2 =>
              simp only at hb
              cases hj2 : localJmpOf? ops defined d2 with
              | some fall =>
                simp only [hj2] at hb
                have hrest2 : rest2.length ≤ m := by simp only [List.length_cons] at hrest; omega
                refine ih rest2 hrest2 [] [] _ (fun b' hb' => ?_) b hb
                rcases List.mem_cons.mp hb' with rfl | h'
                · simp [RawBlock.origDirs]; omega
                · exact hacc b' h'
              | none =>
                simp only [hj2] at hb
                refine ih (d2 :: rest2) hrest [] [] _ (fun b' hb' => ?_) b hb
                rcases List.mem_cons.mp hb' with rfl | h'
                · simp [RawBlock.origDirs]; omega
                · exact hacc b' h'
          | none =>
            simp only [hc] at hb
            by_cases hnf : ops.isNoFall d = true
            · simp only [hnf, ↓reduceIte] at hb
              refine ih rest hrest [] [] _ (fun b' hb' => ?_) b hb
              rcases List.mem_cons.mp hb' with rfl | h'
              · simp [RawBlock.origDirs]; omega
              · exact hacc b' h'
            · simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hb
              exact ih rest hrest curLbls (d :: curBody) acc hacc b hb

theorem collectTerms_length {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (flipMask : BlockMask) :
    ∀ (order : List Nat), (collectTerms ops bs flipMask order).1.length = order.length
  | [] => rfl
  | [_] => rfl
  | _ :: nxt :: rest => by
    simp only [collectTerms, List.length_cons]
    exact congrArg Nat.succ (collectTerms_length ops bs flipMask (nxt :: rest))

theorem collectTerms_getElem {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (flipMask : BlockMask) :
    ∀ (order : List Nat) (pos : Nat) (hpos : pos < order.length),
      let nextLbls : List Sym :=
        match order[pos + 1]? with
        | some nxt => if h : nxt < bs.size then bs[nxt].allLbls else []
        | none => []
      let er := emitTermWithRefs ops bs order[pos] nextLbls flipMask
      (collectTerms ops bs flipMask order).1[pos]'(by rw [collectTerms_length]; exact hpos) =
        (order[pos], er.1) ∧
      ∀ r ∈ er.2, r ∈ (collectTerms ops bs flipMask order).2
  | [], _, hpos => by simp at hpos
  | [bid], 0, _ => by
    simp only [collectTerms, List.getElem_cons_zero, List.getElem?_cons_succ, List.getElem?_nil]
    exact ⟨trivial, fun _ hr => hr⟩
  | [_], _ + 1, hpos => by simp at hpos
  | bid :: nxt :: rest, 0, _ => by
    simp only [collectTerms, List.getElem_cons_zero, List.getElem?_cons_succ,
      List.getElem?_cons_zero]
    exact ⟨trivial, fun r hr => List.mem_append_left _ hr⟩
  | bid :: nxt :: rest, pos + 1, hpos => by
    simp only [collectTerms, List.getElem_cons_succ, List.getElem?_cons_succ]
    have ⟨h1, h2⟩ := collectTerms_getElem ops bs flipMask (nxt :: rest) pos (by simpa using hpos)
    exact ⟨h1, fun r hr => List.mem_append_right _ (h2 r hr)⟩

theorem checkPermAux_at {D C : Type} {ops : LayoutOps D C} {bs : Array (RawBlock D C)} :
    ∀ (order : List Nat), checkPermAux ops bs order = true →
      ∀ (pos : Nat) (hpos : pos < order.length),
        ∃ hbid : order[pos] < bs.size,
          match bs[order[pos]].term with
          | .fallthrough false =>
            if order[pos] + 1 < bs.size then
              blockEndsInCall ops bs[order[pos]] = true → order[pos + 1]? = some (order[pos] + 1)
            else
              pos + 1 = order.length
          | .condFall _ _ => order[pos] + 1 < bs.size
          | _ => True
  | [], _, _, hpos => by simp at hpos
  | bid :: rest, hcp, 0, _ => by
    unfold checkPermAux at hcp
    split at hcp
    · rename_i hbid
      simp only [Bool.and_eq_true] at hcp
      refine ⟨hbid, ?_⟩
      simp only [List.getElem_cons_zero, List.getElem?_cons_succ]
      have hok := hcp.1
      cases htm : bs[bid].term with
      | fallthrough nf =>
        cases nf
        · simp only [htm] at hok ⊢
          split at hok
          · rename_i hlt
            simp only [hlt, ↓reduceIte]
            split at hok
            · intro _; simpa [List.head?_eq_getElem?] using hok
            · rename_i hnc; intro hc; exact absurd hc hnc
          · rename_i hge
            simp only [hge, ↓reduceIte]
            have hr : rest = [] := List.isEmpty_iff.mp hok
            subst hr; simp
        · trivial
      | jmp _ => trivial
      | condFall _ _ => simp only [htm, decide_eq_true_eq] at hok; exact hok
      | condJmp _ _ _ => trivial
    · cases hcp
  | bid :: rest, hcp, pos + 1, hpos => by
    unfold checkPermAux at hcp
    split at hcp
    · simp only [Bool.and_eq_true] at hcp
      have hpos' : pos < rest.length := by simpa using hpos
      have ⟨hbid, hm⟩ := checkPermAux_at rest hcp.2 pos hpos'
      refine ⟨hbid, ?_⟩
      simp only [List.getElem_cons_succ, List.getElem?_cons_succ, List.length_cons]
      cases htm : bs[rest[pos]].term with
      | fallthrough nf =>
        cases nf
        · simp only [htm] at hm ⊢
          split at hm
          · rename_i hlt; simp only [hlt, ↓reduceIte]; exact hm
          · rename_i hge; simp only [hge, ↓reduceIte]; omega
        · trivial
      | jmp _ => trivial
      | condFall _ _ => simp only [htm] at hm; exact hm
      | condJmp _ _ _ => trivial
    · cases hcp

theorem AllLabelsBetween.refl {D C : Type} (ops : LayoutOps D C) (code : List D) (a : Nat) :
    AllLabelsBetween ops code a a :=
  ⟨Nat.le_refl _, fun _ h1 h2 => absurd h1 (Nat.not_le_of_gt h2)⟩

theorem SameAddrByLabels.refl {D C : Type} (ops : LayoutOps D C) (code : List D) (a : Nat) :
    SameAddrByLabels ops code a a :=
  Or.inl (AllLabelsBetween.refl ops code a)

/-! ## 3. Modular `ActiveCtx` & Independent Proof Lemmas for (P1)–(P4) -/

private def posInOrder (order : List Nat) (bid : Nat) : Nat :=
  order.idxOf bid

private theorem posInOrder_spec {order : List Nat} {bid : Nat} (hm : bid ∈ order) :
    ∃ h : posInOrder order bid < order.length, order[posInOrder order bid] = bid :=
  ⟨List.idxOf_lt_length_of_mem hm, List.getElem_idxOf (List.idxOf_lt_length_of_mem hm)⟩

private theorem nodup_getElem_inj {α : Type} :
    ∀ {xs : List α}, xs.Nodup → ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length),
      xs[i] = xs[j] → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | a :: rest, hnd, 0, 0, _, _, _ => rfl
  | a :: rest, hnd, 0, j + 1, _, hj, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact absurd (heq ▸ List.getElem_mem (by simpa using hj)) hnd.1
  | a :: rest, hnd, i + 1, 0, hi, _, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact absurd (heq.symm ▸ List.getElem_mem (by simpa using hi)) hnd.1
  | a :: rest, hnd, i + 1, j + 1, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_succ] at heq
    exact congrArg Nat.succ (nodup_getElem_inj hnd.2 (by simpa using hi) (by simpa using hj) heq)

private theorem posInOrder_unique {order : List Nat} (hnd : order.Nodup)
    {pos : Nat} (hpos : pos < order.length) :
    posInOrder order order[pos] = pos := by
  have ⟨hlt, hget⟩ := posInOrder_spec (List.getElem_mem hpos)
  exact nodup_getElem_inj hnd hlt hpos hget

private def findBidOfLabel {D C : Type} (bs : Array (RawBlock D C)) (l : Sym) : Nat :=
  match (List.range bs.size).find?
    (fun i => if h : i < bs.size then bs[i].allLbls.contains l else false) with
  | some i => i
  | none => 0

private theorem findBidOfLabel_spec {D C : Type} (bs : Array (RawBlock D C)) {l : Sym}
    (hex : ∃ (bid : Nat) (h : bid < bs.size), l ∈ bs[bid].allLbls) :
    ∃ h : findBidOfLabel bs l < bs.size, l ∈ bs[findBidOfLabel bs l].allLbls := by
  unfold findBidOfLabel
  cases hf : (List.range bs.size).find?
    (fun i => if h : i < bs.size then bs[i].allLbls.contains l else false) with
  | some i =>
    have hpred := List.find?_some hf
    have hi : i < bs.size := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    simp only [hi, ↓reduceDIte, List.contains_eq_mem, decide_eq_true_eq] at hpred
    exact ⟨hi, hpred⟩
  | none =>
    rcases hex with ⟨bid, hbid, hl⟩
    have hnone := List.find?_eq_none.mp hf bid (List.mem_range.mpr hbid)
    simp only [hbid, ↓reduceDIte, List.contains_eq_mem, decide_eq_true_eq] at hnone
    exact absurd hl hnone

private theorem findBidOfLabel_eq_of_disj {D C : Type} {bs : Array (RawBlock D C)}
    (hdisj : ∀ i j (hi : i < bs.size) (hj : j < bs.size), i ≠ j →
      ∀ l ∈ bs[i].allLbls, l ∉ bs[j].allLbls)
    {bid : Nat} (hbid : bid < bs.size) {l : Sym} (hl : l ∈ bs[bid].allLbls) :
    findBidOfLabel bs l = bid := by
  have ⟨hi, hli⟩ := findBidOfLabel_spec bs ⟨bid, hbid, hl⟩
  by_cases heq : findBidOfLabel bs l = bid
  · exact heq
  · exact absurd hl (hdisj _ _ hi hbid heq l hli)

/-- Bundled invariants of an active `layoutDirs` invocation, keeping each proof lemma small and
fast. -/
structure ActiveCtx {D C : Type} (ops : LayoutOps D C) where
  hlaw : LayoutOpsLaw ops
  orig : List D
  defined : List Sym
  bs : Array (RawBlock D C)
  order : List Nat
  flipMask : BlockMask
  hdef_eq : defined = collectLabels ops orig
  hrec : bs.toList.flatMap (RawBlock.origDirs ops) = orig
  hposBs : ∀ i (hi : i < bs.size), 0 < (bs[i].origDirs ops).length
  hcleanBs : ∀ i (hi : i < bs.size), BlockClean ops defined bs[i]
  hnfBs : ∀ i (hi : i + 1 < bs.size), bs[i].term = .fallthrough false → bs[i].body ≠ []
  hlbls_eq : bs.toList.flatMap (·.lbls) = defined
  hhas_idLbl : ∀ i (hi : i < bs.size), bs[i].idLbl ∈ bs[i].allLbls
  hdisj_allLbls : ∀ i j (hi : i < bs.size) (hj : j < bs.size), i ≠ j →
    ∀ l ∈ bs[i].allLbls, l ∉ bs[j].allLbls
  holen : order.length = bs.size
  hlt_ord : ∀ x ∈ order, x < bs.size
  hnd_ord : order.Nodup
  hall_ord : ∀ b < bs.size, b ∈ order
  hcpAux : checkPermAux ops bs order = true

namespace ActiveCtx

section
variable {D C : Type} {ops : LayoutOps D C} (ctx : ActiveCtx ops)
include ctx

private def ct : List (Nat × List D) × List Sym :=
  collectTerms ops ctx.bs ctx.flipMask ctx.order

private def flipOf (bid : Nat) : Bool :=
  ctx.flipMask != 0 && inBitMask ctx.flipMask bid

private def emitFn : Nat × List D → List D :=
  fun (bid, td) => emitOneBlock ops ctx.bs ctx.ct.2 bid td

private def newCode : List D :=
  ctx.ct.1.flatMap ctx.emitFn

private def synLen (bid : Nat) : Nat :=
  if h : bid < ctx.bs.size then
    match ctx.bs[bid].synLbl? with
    | some s => if ctx.ct.2.contains s then 1 else 0
    | none => 0
  else 0

private def entryNew (bid : Nat) : Nat :=
  prefixLen ctx.emitFn ctx.ct.1 (posInOrder ctx.order bid)

private def bodyStartNew (bid : Nat) : Nat :=
  if h : bid < ctx.bs.size then ctx.entryNew bid + ctx.bs[bid].lbls.length + ctx.synLen bid else 0

private def termStartNew (bid : Nat) : Nat :=
  if h : bid < ctx.bs.size then ctx.bodyStartNew bid + ctx.bs[bid].body.length else 0

private def nextLblsOf (bid : Nat) : List Sym :=
  match ctx.order[posInOrder ctx.order bid + 1]? with
  | some nxt => if h : nxt < ctx.bs.size then ctx.bs[nxt].allLbls else []
  | none => []

private def mapIdx (i : Nat) : Nat :=
  if i ≥ ctx.orig.length then ctx.newCode.length
  else
    let p := findBlock (RawBlock.origDirs ops) ctx.bs.toList i
    if hbid : p.1 < ctx.bs.size then
      let b := ctx.bs[p.1]
      let L := b.lbls.length
      let B := b.body.length
      if p.2 < L then ctx.entryNew p.1 + p.2
      else if p.2 < L + B then ctx.bodyStartNew p.1 + (p.2 - L)
      else
        let toff := p.2 - (L + B)
        match b.term with
        | .jmp _ => ctx.termStartNew p.1
        | .condFall _ _ => ctx.termStartNew p.1
        | .condJmp _ tgt fall =>
          if toff == 0 then ctx.termStartNew p.1
          else
            let nextLbls := ctx.nextLblsOf p.1
            if nextLbls.contains fall then ctx.termStartNew p.1 + 1
            else if nextLbls.contains tgt then ctx.entryNew (findBidOfLabel ctx.bs fall)
            else if ctx.flipOf p.1 then ctx.entryNew (findBidOfLabel ctx.bs fall)
            else ctx.termStartNew p.1 + 1
        | .fallthrough _ => ctx.termStartNew p.1
    else ctx.newCode.length

private theorem newBlock_eq (bid : Nat) (hbid : bid < ctx.bs.size) :
    let pos := posInOrder ctx.order bid
    ∃ hpos : pos < ctx.order.length,
      ctx.order[pos] = bid ∧
      let er := emitTermWithRefs ops ctx.bs bid (ctx.nextLblsOf bid) ctx.flipMask
      let b := ctx.bs[bid]
      let synDirs :=
        match b.synLbl? with
        | some s => if ctx.ct.2.contains s then [ops.mkLabel s] else []
        | none => []
      synDirs.length = ctx.synLen bid ∧
      ctx.emitFn (ctx.ct.1[pos]'(by rw [ct, collectTerms_length]; exact hpos)) =
        b.lbls.map ops.mkLabel ++ synDirs ++ b.body ++ er.1 ∧
      (∀ r ∈ er.2, r ∈ ctx.ct.2) ∧
      (∀ off < (b.lbls.map ops.mkLabel ++ synDirs ++ b.body ++ er.1).length,
        ctx.newCode[ctx.entryNew bid + off]? =
          (b.lbls.map ops.mkLabel ++ synDirs ++ b.body ++ er.1)[off]?) ∧
      ctx.entryNew bid + (b.lbls.map ops.mkLabel ++ synDirs ++ b.body ++ er.1).length =
        prefixLen ctx.emitFn ctx.ct.1 (pos + 1) := by
  have ⟨hpos, hord⟩ := posInOrder_spec (ctx.hall_ord bid hbid)
  have ⟨hct_get, hrefs⟩ :=
    collectTerms_getElem ops ctx.bs ctx.flipMask ctx.order (posInOrder ctx.order bid) hpos
  have hpos_ct : posInOrder ctx.order bid < ctx.ct.1.length := by
    rw [ct, collectTerms_length]; exact hpos
  have heq_em : ctx.emitFn (ctx.ct.1[posInOrder ctx.order bid]'hpos_ct) =
      ctx.bs[bid].lbls.map ops.mkLabel ++
        (match ctx.bs[bid].synLbl? with
         | some s => if ctx.ct.2.contains s then [ops.mkLabel s] else []
         | none => []) ++ ctx.bs[bid].body ++
        (emitTermWithRefs ops ctx.bs bid (ctx.nextLblsOf bid) ctx.flipMask).1 := by
    have hct_eq : ctx.ct.1[posInOrder ctx.order bid]'hpos_ct =
        (bid, (emitTermWithRefs ops ctx.bs bid (ctx.nextLblsOf bid) ctx.flipMask).1) := by
      simpa only [ct, hord, nextLblsOf] using hct_get
    rw [hct_eq]
    unfold emitFn emitOneBlock
    simp only [hbid, ↓reduceDIte]
    rfl
  refine ⟨hpos, hord, ?_, heq_em, ?_, ?_, ?_⟩
  · simp only [synLen, hbid, ↓reduceDIte]
    cases ctx.bs[bid].synLbl? with
    | none => rfl
    | some s =>
      simp only
      by_cases hc : ctx.ct.2.contains s = true
      · simp only [hc, ↓reduceIte, List.length_singleton]
      · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, List.length_nil]
  · intro r hr
    exact hrefs r (by simpa [hord, nextLblsOf] using hr)
  · intro off hoff
    have hf := flatMap_getElem?_of_block ctx.emitFn ctx.ct.1 (posInOrder ctx.order bid) hpos_ct off
      (by rw [heq_em]; exact hoff)
    rw [heq_em] at hf
    exact hf
  · have hps := prefixLen_succ ctx.emitFn ctx.ct.1 (posInOrder ctx.order bid) hpos_ct
    rw [heq_em] at hps
    exact hps.symm

private theorem get_newCode_lbl (bid : Nat) (hbid : bid < ctx.bs.size)
    (off : Nat) (hoff : off < ctx.bs[bid].lbls.length) :
    ctx.newCode[ctx.entryNew bid + off]? = some (ops.mkLabel ctx.bs[bid].lbls[off]) := by
  obtain ⟨_, _, hsynL, _, _, hgetN, _⟩ := ctx.newBlock_eq bid hbid
  rw [hgetN off (by simp only [List.length_append, List.length_map, hsynL]; omega),
      List.getElem?_append_left (by simp only [List.length_append, List.length_map, hsynL]; omega),
      List.getElem?_append_left (by simp only [List.length_append, List.length_map, hsynL]; omega),
      List.getElem?_append_left (by simp only [List.length_map]; omega),
      List.getElem?_map, List.getElem?_eq_getElem hoff]
  rfl

private theorem get_newCode_body (bid : Nat) (hbid : bid < ctx.bs.size)
    (off : Nat) (hoff : off < ctx.bs[bid].body.length) :
    ctx.newCode[ctx.bodyStartNew bid + off]? = some ctx.bs[bid].body[off] := by
  obtain ⟨_, _, hsynL, _, _, hgetN, _⟩ := ctx.newBlock_eq bid hbid
  have hbn : ctx.bodyStartNew bid = ctx.entryNew bid + ctx.bs[bid].lbls.length + ctx.synLen bid :=
    by
    simp [bodyStartNew, hbid]
  let offN := ctx.bs[bid].lbls.length + ctx.synLen bid + off
  rw [show ctx.bodyStartNew bid + off = ctx.entryNew bid + offN by omega,
      hgetN offN (by simp only [List.length_append, List.length_map, hsynL, offN]; omega),
      List.getElem?_append_left (by
        simp only [List.length_append, List.length_map, hsynL, offN]; omega),
      List.getElem?_append_right (by
        simp only [List.length_append, List.length_map, hsynL, offN]; omega)]
  have hsub : offN - (ctx.bs[bid].lbls.length + ctx.synLen bid) = off := by omega
  simp only [List.length_append, List.length_map, hsynL, hsub, List.getElem?_eq_getElem hoff]

private theorem get_newCode_term (bid : Nat) (hbid : bid < ctx.bs.size)
    (off : Nat)
    (hoff : off < (emitTermWithRefs ops ctx.bs bid (ctx.nextLblsOf bid) ctx.flipMask).1.length) :
    ctx.newCode[ctx.termStartNew bid + off]? =
      (emitTermWithRefs ops ctx.bs bid (ctx.nextLblsOf bid) ctx.flipMask).1[off]? := by
  obtain ⟨_, _, hsynL, _, _, hgetN, _⟩ := ctx.newBlock_eq bid hbid
  have hbn : ctx.bodyStartNew bid = ctx.entryNew bid + ctx.bs[bid].lbls.length + ctx.synLen bid :=
    by
    simp [bodyStartNew, hbid]
  have htn : ctx.termStartNew bid = ctx.bodyStartNew bid + ctx.bs[bid].body.length := by
    simp [termStartNew, hbid]
  let offN := ctx.bs[bid].lbls.length + ctx.synLen bid + ctx.bs[bid].body.length + off
  rw [show ctx.termStartNew bid + off = ctx.entryNew bid + offN by omega,
      hgetN offN (by simp only [List.length_append, List.length_map, hsynL, offN]; omega),
      List.getElem?_append_right (by
        simp only [List.length_append, List.length_map, hsynL, offN]; omega)]
  have hsub : offN - (ctx.bs[bid].lbls.length + ctx.synLen bid + ctx.bs[bid].body.length) = off :=
    by omega
  simp only [List.length_append, List.length_map, hsynL, hsub]

private theorem end_newCode_block (bid : Nat) (hbid : bid < ctx.bs.size) :
    ctx.termStartNew bid +
        (emitTermWithRefs ops ctx.bs bid (ctx.nextLblsOf bid) ctx.flipMask).1.length =
      prefixLen ctx.emitFn ctx.ct.1 (posInOrder ctx.order bid + 1) := by
  obtain ⟨_, _, hsynL, _, _, _, hend⟩ := ctx.newBlock_eq bid hbid
  have hbn : ctx.bodyStartNew bid = ctx.entryNew bid + ctx.bs[bid].lbls.length + ctx.synLen bid :=
    by
    simp [bodyStartNew, hbid]
  have htn : ctx.termStartNew bid = ctx.bodyStartNew bid + ctx.bs[bid].body.length := by
    simp [termStartNew, hbid]
  simp only [List.length_append, List.length_map, hsynL] at hend
  omega

private theorem allLbls_block (bid : Nat) (hbid : bid < ctx.bs.size) (a b : Nat)
    (ha : ctx.entryNew bid ≤ a) (hab : a ≤ b) (hb : b ≤ ctx.bodyStartNew bid) :
    AllLabelsBetween ops ctx.newCode a b := by
  obtain ⟨_, _, hsynL, _, _, hgetN, _⟩ := ctx.newBlock_eq bid hbid
  refine ⟨hab, fun j hja hjb => ?_⟩
  have hbn : ctx.bodyStartNew bid = ctx.entryNew bid + ctx.bs[bid].lbls.length + ctx.synLen bid :=
    by
    simp [bodyStartNew, hbid]
  let off := j - ctx.entryNew bid
  have hj_eq : j = ctx.entryNew bid + off := by omega
  have hoff_lt : off < ctx.bs[bid].lbls.length + ctx.synLen bid := by omega
  by_cases h1 : off < ctx.bs[bid].lbls.length
  · rw [hj_eq, ctx.get_newCode_lbl bid hbid off h1]
    exact ⟨ctx.bs[bid].lbls[off], rfl⟩
  · have hsyn_le : ctx.synLen bid ≤ 1 := by
      simp only [synLen, hbid, ↓reduceDIte]
      cases ctx.bs[bid].synLbl? with
      | none => exact Nat.zero_le 1
      | some s =>
        simp only
        by_cases hc : ctx.ct.2.contains s = true
        · simp only [hc, ↓reduceIte]; exact Nat.le_refl 1
        · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le 1
    have hoff_eq : off = ctx.bs[bid].lbls.length := by omega
    have hsyn_pos : ctx.synLen bid = 1 := by omega
    cases hs : ctx.bs[bid].synLbl? with
    | none => simp [synLen, hbid, hs] at hsyn_pos
    | some s =>
      have hc : ctx.ct.2.contains s = true := by
        cases hcc : ctx.ct.2.contains s
        · simp only [synLen, hbid, ↓reduceDIte, hs, hcc, Bool.false_eq_true, ↓reduceIte] at hsyn_pos
          cases hsyn_pos
        · rfl
      rw [hj_eq, hgetN off (by simp only [List.length_append, List.length_map, hsynL]; omega),
          List.getElem?_append_left (by
            simp only [List.length_append, List.length_map, hsynL]; omega),
          List.getElem?_append_left (by
            simp only [List.length_append, List.length_map, hsynL]; omega),
          List.getElem?_append_right (by simp only [List.length_map]; omega)]
      simp only [List.length_map, hoff_eq, Nat.sub_self, hs, hc, ↓reduceIte,
        List.getElem?_cons_zero]
      exact ⟨s, rfl⟩

private theorem sameAddr_block (bid : Nat) (hbid : bid < ctx.bs.size) (a b : Nat)
    (ha1 : ctx.entryNew bid ≤ a) (ha2 : a ≤ ctx.bodyStartNew bid)
    (hb1 : ctx.entryNew bid ≤ b) (hb2 : b ≤ ctx.bodyStartNew bid) :
    SameAddrByLabels ops ctx.newCode a b :=
  if hab : a ≤ b then Or.inl (ctx.allLbls_block bid hbid a b ha1 hab hb2)
  else Or.inr (ctx.allLbls_block bid hbid b a hb1 (Nat.le_of_lt (Nat.lt_of_not_le hab)) ha2)

private theorem label_at_block (bid : Nat) (hbid : bid < ctx.bs.size) (l : Sym)
    (hl : l ∈ ctx.bs[bid].lbls ∨ (ctx.bs[bid].synLbl? = some l ∧ l ∈ ctx.ct.2)) :
    ∃ jl, ctx.entryNew bid ≤ jl ∧ jl < ctx.bodyStartNew bid ∧
      ctx.newCode[jl]? = some (ops.mkLabel l) := by
  obtain ⟨_, _, hsynL, _, _, hgetN, _⟩ := ctx.newBlock_eq bid hbid
  have hbn : ctx.bodyStartNew bid = ctx.entryNew bid + ctx.bs[bid].lbls.length + ctx.synLen bid :=
    by
    simp [bodyStartNew, hbid]
  rcases hl with hl_orig | ⟨hsyn, href⟩
  · obtain ⟨off, hoff, rfl⟩ := List.getElem_of_mem hl_orig
    exact ⟨ctx.entryNew bid + off, Nat.le_add_right _ _, by omega,
      ctx.get_newCode_lbl bid hbid off hoff⟩
  · have hc : ctx.ct.2.contains l = true := by simpa [List.contains_eq_mem] using href
    have hsl : ctx.synLen bid = 1 := by
      simp only [synLen, hbid, ↓reduceDIte, hsyn, hc, ↓reduceIte]
    refine ⟨ctx.entryNew bid + ctx.bs[bid].lbls.length, Nat.le_add_right _ _, by omega, ?_⟩
    rw [hgetN ctx.bs[bid].lbls.length (by
          simp only [List.length_append, List.length_map, hsynL]; omega),
        List.getElem?_append_left (by
          simp only [List.length_append, List.length_map, hsynL]; omega),
        List.getElem?_append_left (by
          simp only [List.length_append, List.length_map, hsynL]; omega),
        List.getElem?_append_right (by simp only [List.length_map]; omega)]
    simp only [List.length_map, Nat.sub_self, hsyn, hc, ↓reduceIte, List.getElem?_cons_zero]

private theorem mapIdx_lbl {i bid off : Nat} (hlt : i < ctx.orig.length)
    (hfb : findBlock (RawBlock.origDirs ops) ctx.bs.toList i = (bid, off))
    (hbid : bid < ctx.bs.size) (hL : off < ctx.bs[bid].lbls.length) :
    ctx.mapIdx i = ctx.entryNew bid + off := by
  have hnge : ¬(i ≥ ctx.orig.length) := by omega
  unfold mapIdx
  simp only [hnge, ↓reduceIte, hfb, hbid, ↓reduceDIte, hL]

private theorem mapIdx_body {i bid off : Nat} (hlt : i < ctx.orig.length)
    (hfb : findBlock (RawBlock.origDirs ops) ctx.bs.toList i = (bid, off))
    (hbid : bid < ctx.bs.size) (hgeL : ctx.bs[bid].lbls.length ≤ off)
    (hB : off < ctx.bs[bid].lbls.length + ctx.bs[bid].body.length) :
    ctx.mapIdx i = ctx.bodyStartNew bid + (off - ctx.bs[bid].lbls.length) := by
  have hnge : ¬(i ≥ ctx.orig.length) := by omega
  have hnotL : ¬(off < ctx.bs[bid].lbls.length) := by omega
  unfold mapIdx
  simp only [hnge, ↓reduceIte, hfb, hbid, ↓reduceDIte, hnotL, hB]

private theorem mapIdx_term0 {i bid off : Nat} (hlt : i < ctx.orig.length)
    (hfb : findBlock (RawBlock.origDirs ops) ctx.bs.toList i = (bid, off))
    (hbid : bid < ctx.bs.size) (hoff : off = ctx.bs[bid].lbls.length + ctx.bs[bid].body.length) :
    ctx.mapIdx i = ctx.termStartNew bid := by
  have hnge : ¬(i ≥ ctx.orig.length) := by omega
  have hnotL : ¬(off < ctx.bs[bid].lbls.length) := by omega
  have hnotLB : ¬(off < ctx.bs[bid].lbls.length + ctx.bs[bid].body.length) := by omega
  unfold mapIdx
  simp only [hnge, ↓reduceIte, hfb, hbid, ↓reduceDIte, hnotL, hnotLB]
  cases ctx.bs[bid].term <;> simp only [hoff, Nat.sub_self, beq_self_eq_true, ↓reduceIte]

private theorem mapIdx_condJmp1 {i bid off : Nat} {cc : C} {tgt fall : Sym}
    (hlt : i < ctx.orig.length)
    (hfb : findBlock (RawBlock.origDirs ops) ctx.bs.toList i = (bid, off))
    (hbid : bid < ctx.bs.size)
    (htm : ctx.bs[bid].term = .condJmp cc tgt fall)
    (hoff : off = ctx.bs[bid].lbls.length + ctx.bs[bid].body.length + 1) :
    ctx.mapIdx i =
      if (ctx.nextLblsOf bid).contains fall then ctx.termStartNew bid + 1
      else if (ctx.nextLblsOf bid).contains tgt then ctx.entryNew (findBidOfLabel ctx.bs fall)
      else if ctx.flipOf bid then ctx.entryNew (findBidOfLabel ctx.bs fall)
      else ctx.termStartNew bid + 1 := by
  have hnge : ¬(i ≥ ctx.orig.length) := by omega
  have hnotL : ¬(off < ctx.bs[bid].lbls.length) := by omega
  have hnotLB : ¬(off < ctx.bs[bid].lbls.length + ctx.bs[bid].body.length) := by omega
  have hsub : off - (ctx.bs[bid].lbls.length + ctx.bs[bid].body.length) = 1 := by omega
  unfold mapIdx
  simp only [hnge, ↓reduceIte, hfb, hbid, ↓reduceDIte, hnotL, hnotLB, htm, hsub]
  rfl

private theorem mapIdx_end : ctx.mapIdx ctx.orig.length = ctx.newCode.length := by
  unfold mapIdx; simp

private theorem map_block_start (bid : Nat) (hbid : bid < ctx.bs.size) :
    ctx.entryNew bid ≤ ctx.mapIdx (prefixLen (RawBlock.origDirs ops) ctx.bs.toList bid) ∧
    ctx.mapIdx (prefixLen (RawBlock.origDirs ops) ctx.bs.toList bid) ≤ ctx.bodyStartNew bid := by
  have hbidL : bid < ctx.bs.toList.length := by simpa using hbid
  have hlt_orig : prefixLen (RawBlock.origDirs ops) ctx.bs.toList bid < ctx.orig.length := by
    rw [← ctx.hrec]
    have hp := prefixLen_succ (RawBlock.origDirs ops) ctx.bs.toList bid hbidL
    have hle := prefixLen_le (RawBlock.origDirs ops) ctx.bs.toList (bid + 1)
    have hpos : 0 < (ctx.bs.toList[bid].origDirs ops).length := ctx.hposBs bid hbid
    omega
  have hfb :=
    findBlock_of_prefixLen (RawBlock.origDirs ops) ctx.bs.toList bid hbidL 0 (ctx.hposBs bid hbid)
  simp only [Nat.add_zero] at hfb
  have hbn : ctx.bodyStartNew bid = ctx.entryNew bid + ctx.bs[bid].lbls.length + ctx.synLen bid :=
    by
    simp [bodyStartNew, hbid]
  have htn : ctx.termStartNew bid = ctx.bodyStartNew bid + ctx.bs[bid].body.length := by
    simp [termStartNew, hbid]
  by_cases hL : 0 < ctx.bs[bid].lbls.length
  · rw [ctx.mapIdx_lbl hlt_orig hfb hbid hL]; omega
  · have hL0 : ctx.bs[bid].lbls.length = 0 := by omega
    by_cases hB : 0 < ctx.bs[bid].body.length
    · rw [ctx.mapIdx_body hlt_orig hfb hbid (by omega) (by omega)]; omega
    · have hB0 : ctx.bs[bid].body.length = 0 := by omega
      rw [ctx.mapIdx_term0 hlt_orig hfb hbid (by omega)]; omega

private theorem next_eq_entry (bid : Nat) (_hbid : bid < ctx.bs.size)
    (tgtBid : Nat) (htgt : tgtBid < ctx.bs.size) (l : Sym)
    (hl : l ∈ ctx.bs[tgtBid].allLbls) (hcont : (ctx.nextLblsOf bid).contains l = true) :
    ctx.order[posInOrder ctx.order bid + 1]? = some tgtBid ∧
    prefixLen ctx.emitFn ctx.ct.1 (posInOrder ctx.order bid + 1) = ctx.entryNew tgtBid := by
  unfold nextLblsOf at hcont
  cases hnxt : ctx.order[posInOrder ctx.order bid + 1]? with
  | none => simp [hnxt] at hcont
  | some nxt =>
    simp only [hnxt] at hcont
    have hnxt_lt : nxt < ctx.bs.size := ctx.hlt_ord nxt (List.mem_of_getElem? hnxt)
    simp only [hnxt_lt, ↓reduceDIte, List.contains_eq_mem, decide_eq_true_eq] at hcont
    have heq : nxt = tgtBid := by
      by_cases he : nxt = tgtBid
      · exact he
      · exact absurd hcont (fun h => ctx.hdisj_allLbls nxt tgtBid hnxt_lt htgt he l h hl)
    have hnxt' : ctx.order[posInOrder ctx.order bid + 1]? = some tgtBid := by rw [← heq]; exact hnxt
    refine ⟨congrArg some heq, ?_⟩
    have hpos_lt : posInOrder ctx.order bid + 1 < ctx.order.length := by
      cases Nat.lt_or_ge (posInOrder ctx.order bid + 1) ctx.order.length with
      | inl h => exact h
      | inr h => rw [List.getElem?_eq_none h] at hnxt'; cases hnxt'
    have hord_eq : ctx.order[posInOrder ctx.order bid + 1] = tgtBid := by
      rw [List.getElem?_eq_getElem hpos_lt] at hnxt'; exact Option.some.inj hnxt'
    have hpos_nxt : posInOrder ctx.order tgtBid = posInOrder ctx.order bid + 1 := by
      rw [← hord_eq, posInOrder_unique ctx.hnd_ord hpos_lt]
    simp [entryNew, hpos_nxt]

private theorem def_in_bs (l : Sym) (hl : l ∈ ctx.defined) :
    ∃ (tgtBid : Nat) (h : tgtBid < ctx.bs.size), l ∈ ctx.bs[tgtBid].lbls := by
  rw [← ctx.hlbls_eq] at hl
  rcases List.mem_flatMap.mp hl with ⟨b, hb, hlb⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  exact ⟨k, by simpa using hk, hlb⟩

private theorem idLbl_pres (bid : Nat) (hbid : bid < ctx.bs.size)
    (href : ctx.bs[bid].idLbl ∈ ctx.ct.2) :
    ctx.bs[bid].idLbl ∈ ctx.bs[bid].lbls ∨
      (ctx.bs[bid].synLbl? = some ctx.bs[bid].idLbl ∧ ctx.bs[bid].idLbl ∈ ctx.ct.2) := by
  have hall := ctx.hhas_idLbl bid hbid
  unfold RawBlock.allLbls at hall
  cases hs : ctx.bs[bid].synLbl? with
  | none => rw [hs] at hall; exact Or.inl hall
  | some s =>
    rw [hs] at hall
    rcases List.mem_append.mp hall with h1 | h2
    · exact Or.inl h1
    · simp only [List.mem_singleton] at h2; subst h2; exact Or.inr ⟨rfl, href⟩

private theorem mapIdx_le (i : Nat) (_hi : i ≤ ctx.orig.length) :
    ctx.mapIdx i ≤ ctx.newCode.length := by
  by_cases hge : i ≥ ctx.orig.length
  · simp [mapIdx, hge]
  · have hlt : i < ctx.orig.length := by omega
    have ⟨hbid, _, _⟩ :=
      findBlock_spec (RawBlock.origDirs ops) ctx.bs.toList i (by rw [ctx.hrec]; exact hlt)
    let p := findBlock (RawBlock.origDirs ops) ctx.bs.toList i
    have hbid' : p.1 < ctx.bs.size := by simpa [p] using hbid
    have hend := ctx.end_newCode_block p.1 hbid'
    have hle_end : prefixLen ctx.emitFn ctx.ct.1 (posInOrder ctx.order p.1 + 1) ≤ ctx.newCode.length
      :=
      prefixLen_le ctx.emitFn ctx.ct.1 _
    have hbn : ctx.bodyStartNew p.1 = ctx.entryNew p.1 + ctx.bs[p.1].lbls.length + ctx.synLen p.1 :=
      by
      simp [bodyStartNew, hbid']
    have htn : ctx.termStartNew p.1 = ctx.bodyStartNew p.1 + ctx.bs[p.1].body.length := by
      simp [termStartNew, hbid']
    have hfb : findBlock (RawBlock.origDirs ops) ctx.bs.toList i = (p.1, p.2) := rfl
    by_cases hL : p.2 < ctx.bs[p.1].lbls.length
    · rw [ctx.mapIdx_lbl hlt hfb hbid' hL]; omega
    · by_cases hB : p.2 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length
      · rw [ctx.mapIdx_body hlt hfb hbid' (by omega) hB]; omega
      · by_cases h0 : p.2 = ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length
        · rw [ctx.mapIdx_term0 hlt hfb hbid' h0]; omega
        · cases htm : ctx.bs[p.1].term with
          | fallthrough _ | jmp _ | condFall _ _ =>
            have hnge : ¬(i ≥ ctx.orig.length) := by omega
            have hnotL : ¬(p.2 < ctx.bs[p.1].lbls.length) := by omega
            have hnotLB : ¬(p.2 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length) := by omega
            unfold mapIdx
            simp only [hnge, ↓reduceIte, hfb, hbid', ↓reduceDIte, hnotL, hnotLB, htm]
            omega
          | condJmp cc tgt fall =>
            have hoff2 : p.2 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length + 2 := by
              have ⟨_, hoff, _⟩ :=
                findBlock_spec (RawBlock.origDirs ops) ctx.bs.toList i (by rw [ctx.hrec]; exact hlt)
              have hoff' : p.2 < (ctx.bs[p.1].origDirs ops).length := hoff
              simpa only [RawBlock.origDirs, htm, List.length_append, List.length_map,
                List.length_cons, List.length_nil] using hoff'
            rw [ctx.mapIdx_condJmp1 hlt hfb hbid' htm (by omega)]
            by_cases hcf : (ctx.nextLblsOf p.1).contains fall = true
            · simp only [hcf, ↓reduceIte]
              simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hcf, ↓reduceIte,
                List.length_singleton] at hend
              omega
            · have hcff : (ctx.nextLblsOf p.1).contains fall = false := Bool.eq_false_iff.mpr hcf
              simp only [hcff, Bool.false_eq_true, ↓reduceIte]
              by_cases hct : (ctx.nextLblsOf p.1).contains tgt = true
              · simp only [hct, ↓reduceIte]
                exact prefixLen_le ctx.emitFn ctx.ct.1 _
              · have hctf : (ctx.nextLblsOf p.1).contains tgt = false := Bool.eq_false_iff.mpr hct
                simp only [hctf, Bool.false_eq_true, ↓reduceIte]
                by_cases hflp : ctx.flipOf p.1 = true
                · simp only [hflp, ↓reduceIte]
                  exact prefixLen_le ctx.emitFn ctx.ct.1 _
                · have hflpf : ctx.flipOf p.1 = false := Bool.eq_false_iff.mpr hflp
                  simp only [hflpf, Bool.false_eq_true, ↓reduceIte]
                  simp only [flipOf] at hflpf
                  simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm,
                    hcff, hctf, hflpf, Bool.false_eq_true, ↓reduceIte, List.length_cons,
                    List.length_nil] at hend
                  omega

private theorem orig_lt_of_off {bid off : Nat} (hbid : bid < ctx.bs.size)
    (hoff : off < (ctx.bs[bid].origDirs ops).length) :
    prefixLen (RawBlock.origDirs ops) ctx.bs.toList bid + off < ctx.orig.length := by
  rw [← ctx.hrec]
  have hbidL : bid < ctx.bs.toList.length := by simpa using hbid
  have hp1 := prefixLen_succ (RawBlock.origDirs ops) ctx.bs.toList bid hbidL
  have hle1 := prefixLen_le (RawBlock.origDirs ops) ctx.bs.toList (bid + 1)
  have hget : ctx.bs.toList[bid] = ctx.bs[bid] := rfl
  rw [hget] at hp1
  omega

private theorem orig_eq_len_of_last {bid : Nat} (hbid : bid < ctx.bs.size)
    (hlast : bid + 1 = ctx.bs.size) :
    prefixLen (RawBlock.origDirs ops) ctx.bs.toList bid + (ctx.bs[bid].origDirs ops).length =
      ctx.orig.length := by
  rw [← ctx.hrec]
  have hbidL : bid < ctx.bs.toList.length := by simpa using hbid
  have hp1 := prefixLen_succ (RawBlock.origDirs ops) ctx.bs.toList bid hbidL
  have hpl := prefixLen_length (RawBlock.origDirs ops) ctx.bs.toList
  have hget : ctx.bs.toList[bid] = ctx.bs[bid] := rfl
  have hsz : ctx.bs.toList.length = ctx.bs.size := Array.length_toList
  rw [hget] at hp1
  rw [← hpl, hsz, ← hlast, hp1]

private theorem orig_next_block_start {bid : Nat} (hbid : bid < ctx.bs.size) :
    prefixLen (RawBlock.origDirs ops) ctx.bs.toList bid + (ctx.bs[bid].origDirs ops).length =
      prefixLen (RawBlock.origDirs ops) ctx.bs.toList (bid + 1) := by
  have hbidL : bid < ctx.bs.toList.length := by simpa using hbid
  have hp1 := prefixLen_succ (RawBlock.origDirs ops) ctx.bs.toList bid hbidL
  have hget : ctx.bs.toList[bid] = ctx.bs[bid] := rfl
  rw [hget] at hp1
  exact hp1.symm

private theorem p1_label (i : Nat) (l : Sym) (hi : ctx.orig[i]? = some (ops.mkLabel l)) :
    ctx.newCode[ctx.mapIdx i]? = some (ops.mkLabel l) ∧
    SameAddrByLabels ops ctx.newCode (ctx.mapIdx i) (ctx.mapIdx (i + 1)) := by
  have hlt : i < ctx.orig.length := by
    cases Nat.lt_or_ge i ctx.orig.length with
    | inl h => exact h
    | inr h => rw [List.getElem?_eq_none h] at hi; cases hi
  have ⟨hbid, hoff, hi_eq⟩ :=
    findBlock_spec (RawBlock.origDirs ops) ctx.bs.toList i (by rw [ctx.hrec]; exact hlt)
  let p := findBlock (RawBlock.origDirs ops) ctx.bs.toList i
  have hbid' : p.1 < ctx.bs.size := by simpa [p] using hbid
  have hoff' : p.2 < (ctx.bs[p.1].origDirs ops).length := hoff
  have hget_orig : ctx.orig[i]? = (ctx.bs[p.1].origDirs ops)[p.2]? := by
    rw [← ctx.hrec, hi_eq]
    exact flatMap_getElem?_of_block (RawBlock.origDirs ops) ctx.bs.toList p.1 hbid p.2 hoff
  rw [hi] at hget_orig
  have hL_lt : p.2 < ctx.bs[p.1].lbls.length := by
    by_cases hltL : p.2 < ctx.bs[p.1].lbls.length
    · exact hltL
    · exfalso
      have hge' : ctx.bs[p.1].lbls.length ≤ p.2 := Nat.le_of_not_lt hltL
      unfold RawBlock.origDirs at hget_orig
      rw [List.append_assoc, List.getElem?_append_right (by simp; omega)] at hget_orig
      have hmem_rest := List.mem_of_getElem? hget_orig.symm
      rcases List.mem_append.mp hmem_rest with hmb | hmt
      · have hnone := ((ctx.hcleanBs p.1 hbid').1 (ops.mkLabel l) hmb).1
        rw [ctx.hlaw.labelOf_mkLabel] at hnone; cases hnone
      · cases htm : ctx.bs[p.1].term with
        | fallthrough _ => rw [htm] at hmt; cases hmt
        | jmp tgt =>
          rw [htm] at hmt; simp only [List.mem_singleton] at hmt
          have := congrArg ops.labelOf? hmt
          rw [ctx.hlaw.labelOf_mkLabel, ctx.hlaw.labelOf_mkJmp] at this; cases this
        | condFall cc tgt =>
          rw [htm] at hmt; simp only [List.mem_singleton] at hmt
          have := congrArg ops.labelOf? hmt
          rw [ctx.hlaw.labelOf_mkLabel, ctx.hlaw.labelOf_mkCond] at this; cases this
        | condJmp cc tgt fall =>
          rw [htm] at hmt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmt
          rcases hmt with h1 | h2
          · have := congrArg ops.labelOf? h1
            rw [ctx.hlaw.labelOf_mkLabel, ctx.hlaw.labelOf_mkCond] at this; cases this
          · have := congrArg ops.labelOf? h2
            rw [ctx.hlaw.labelOf_mkLabel, ctx.hlaw.labelOf_mkJmp] at this; cases this
  have hlbl_eq : ctx.bs[p.1].lbls[p.2] = l := by
    unfold RawBlock.origDirs at hget_orig
    rw [List.getElem?_append_left (by simp; omega),
        List.getElem?_append_left (by simp; omega),
        List.getElem?_map, List.getElem?_eq_getElem hL_lt] at hget_orig
    exact ctx.hlaw.mkLabel_inj (Option.some.inj hget_orig.symm)
  obtain ⟨hpos, hord, _, _, _, _, _⟩ := ctx.newBlock_eq p.1 hbid'
  have hend := ctx.end_newCode_block p.1 hbid'
  have hmap_i : ctx.mapIdx i = ctx.entryNew p.1 + p.2 := by
    have hnge : ¬(i ≥ ctx.orig.length) := by omega
    simp [mapIdx, hnge, p, hbid', hL_lt]
  have hbn : ctx.bodyStartNew p.1 = ctx.entryNew p.1 + ctx.bs[p.1].lbls.length + ctx.synLen p.1 :=
    by
    simp [bodyStartNew, hbid']
  refine ⟨?_, ?_⟩
  · rw [hmap_i, ctx.get_newCode_lbl p.1 hbid' p.2 hL_lt, hlbl_eq]
  · rw [hmap_i]
    by_cases hL1 : p.2 + 1 < ctx.bs[p.1].lbls.length
    · have hlen_od : p.2 + 1 < (ctx.bs[p.1].origDirs ops).length := by
        simp only [RawBlock.origDirs, List.length_append, List.length_map]; omega
      have hi1_lt : i + 1 < ctx.orig.length := by
        rw [hi_eq, Nat.add_assoc]; exact ctx.orig_lt_of_off hbid' hlen_od
      have hfb1 : findBlock (RawBlock.origDirs ops) ctx.bs.toList (i + 1) = (p.1, p.2 + 1) := by
        rw [hi_eq, Nat.add_assoc]
        exact findBlock_of_prefixLen (RawBlock.origDirs ops) ctx.bs.toList p.1 hbid (p.2 + 1)
          hlen_od
      have hmap_i1 : ctx.mapIdx (i + 1) = ctx.entryNew p.1 + (p.2 + 1) := by
        have hnge : ¬(i + 1 ≥ ctx.orig.length) := by omega
        simp [mapIdx, hnge, hfb1, hbid', hL1]
      rw [hmap_i1]
      exact ctx.sameAddr_block p.1 hbid' _ _ (by omega) (by omega) (by omega) (by omega)
    · have hp2_last : p.2 + 1 = ctx.bs[p.1].lbls.length := by omega
      by_cases hmore : p.2 + 1 < (ctx.bs[p.1].origDirs ops).length
      · have hi1_lt : i + 1 < ctx.orig.length := by
          rw [hi_eq, Nat.add_assoc]; exact ctx.orig_lt_of_off hbid' hmore
        have hfb1 : findBlock (RawBlock.origDirs ops) ctx.bs.toList (i + 1) = (p.1, p.2 + 1) := by
          rw [hi_eq, Nat.add_assoc]
          exact findBlock_of_prefixLen (RawBlock.origDirs ops) ctx.bs.toList p.1 hbid (p.2 + 1)
            hmore
        have hmap_i1 : ctx.mapIdx (i + 1) = ctx.bodyStartNew p.1 := by
          by_cases hB : p.2 + 1 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length
          · rw [ctx.mapIdx_body hi1_lt hfb1 hbid' (by omega) hB, hp2_last, Nat.sub_self,
              Nat.add_zero]
          · have hB0 : ctx.bs[p.1].body.length = 0 := by omega
            rw [ctx.mapIdx_term0 hi1_lt hfb1 hbid' (by omega)]
            simp [termStartNew, hbid', hB0]
        rw [hmap_i1]
        exact ctx.sameAddr_block p.1 hbid' _ _ (by omega) (by omega) (by omega) (Nat.le_refl _)
      · have hB0 : ctx.bs[p.1].body = [] := by
          unfold RawBlock.origDirs at hmore
          cases hbd : ctx.bs[p.1].body with
          | nil => rfl
          | cons _ _ => simp [hbd] at hmore; omega
        have htm_fall : ctx.bs[p.1].term = .fallthrough false := by
          cases htm : ctx.bs[p.1].term with
          | fallthrough nf =>
            cases nf with
            | false => rfl
            | true =>
              have hcl := (ctx.hcleanBs p.1 hbid').2
              rw [htm, hB0] at hcl
              rcases hcl with ⟨_, hgl, _⟩; simp at hgl
          | jmp _ => simp [RawBlock.origDirs, htm] at hmore; omega
          | condFall _ _ => simp [RawBlock.origDirs, htm] at hmore; omega
          | condJmp _ _ _ => simp [RawBlock.origDirs, htm] at hmore; omega
        have hlast_bid : p.1 + 1 = ctx.bs.size := by
          by_cases he : p.1 + 1 = ctx.bs.size
          · exact he
          · exact absurd hB0 (ctx.hnfBs p.1 (by omega) htm_fall)
        have hlen_od : (ctx.bs[p.1].origDirs ops).length = p.2 + 1 := by omega
        have hi_p : i = prefixLen (RawBlock.origDirs ops) ctx.bs.toList p.1 + p.2 := hi_eq
        have hi1_eq : i + 1 = ctx.orig.length := by
          have := ctx.orig_eq_len_of_last hbid' hlast_bid
          omega
        have hmap_i1 : ctx.mapIdx (i + 1) = ctx.newCode.length := by simp [mapIdx, hi1_eq]
        have ⟨_, hcp_pos⟩ := checkPermAux_at ctx.order ctx.hcpAux (posInOrder ctx.order p.1) hpos
        simp only [hord, htm_fall] at hcp_pos
        have hnot_lt : ¬(p.1 + 1 < ctx.bs.size) := by omega
        simp only [hnot_lt, ↓reduceIte] at hcp_pos
        have hct_end : prefixLen ctx.emitFn ctx.ct.1 (posInOrder ctx.order p.1 + 1) =
          ctx.newCode.length := by
          rw [hcp_pos, ← collectTerms_length ops ctx.bs ctx.flipMask ctx.order]
          exact prefixLen_length ctx.emitFn ctx.ct.1
        have hterm_nil :
            (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 = [] := by
          simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm_fall, hnot_lt, ↓reduceDIte]
        have htn : ctx.termStartNew p.1 = ctx.bodyStartNew p.1 := by simp [termStartNew, hbid', hB0]
        rw [hterm_nil, hct_end, htn, List.length_nil, Nat.add_zero] at hend
        rw [hmap_i1, ← hend]
        exact ctx.sameAddr_block p.1 hbid' _ _ (by omega) (by omega) (by omega) (Nat.le_refl _)

private theorem p2_body (i : Nat) (d : D) (hi : ctx.orig[i]? = some d)
    (hnoLab : ops.labelOf? d = none)
    (hnoJmp : ∀ l, ops.jmpOf? d = some l → ops.mkLabel l ∉ ctx.orig)
    (hnoCond : ∀ c l, ops.condOf? d = some (c, l) → ops.mkLabel l ∉ ctx.orig) :
    ctx.newCode[ctx.mapIdx i]? = some d ∧
    (ops.isNoFall d = true ∨ ReachesByLabelsOrJmp ops ctx.newCode (ctx.mapIdx i + 1) (ctx.mapIdx (i
      + 1))) ∧
    (ops.isCall d = true → SameAddrByLabels ops ctx.newCode (ctx.mapIdx i + 1) (ctx.mapIdx (i +
      1))) := by
  have hlt : i < ctx.orig.length := by
    cases Nat.lt_or_ge i ctx.orig.length with
    | inl h => exact h
    | inr h => rw [List.getElem?_eq_none h] at hi; cases hi
  have ⟨hbid, hoff, hi_eq⟩ :=
    findBlock_spec (RawBlock.origDirs ops) ctx.bs.toList i (by rw [ctx.hrec]; exact hlt)
  let p := findBlock (RawBlock.origDirs ops) ctx.bs.toList i
  have hbid' : p.1 < ctx.bs.size := by simpa [p] using hbid
  have hget_orig : ctx.orig[i]? = (ctx.bs[p.1].origDirs ops)[p.2]? := by
    rw [← ctx.hrec, hi_eq]
    exact flatMap_getElem?_of_block (RawBlock.origDirs ops) ctx.bs.toList p.1 hbid p.2 hoff
  rw [hi] at hget_orig
  have hgeL : ctx.bs[p.1].lbls.length ≤ p.2 := by
    by_cases hge : ctx.bs[p.1].lbls.length ≤ p.2
    · exact hge
    · exfalso
      have hltL' : p.2 < ctx.bs[p.1].lbls.length := Nat.lt_of_not_ge hge
      unfold RawBlock.origDirs at hget_orig
      rw [List.getElem?_append_left (by simp; omega),
          List.getElem?_append_left (by simp; omega),
          List.getElem?_map, List.getElem?_eq_getElem hltL'] at hget_orig
      have hd := Option.some.inj hget_orig
      rw [hd, ctx.hlaw.labelOf_mkLabel] at hnoLab; cases hnoLab
  have hltLB : p.2 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length := by
    by_cases hltLB' : p.2 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length
    · exact hltLB'
    · exfalso
      have hgeLB' : ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length ≤ p.2 :=
        Nat.le_of_not_lt hltLB'
      unfold RawBlock.origDirs at hget_orig
      rw [List.getElem?_append_right (by simp; omega)] at hget_orig
      have hmt := List.mem_of_getElem? hget_orig.symm
      have hcl := (ctx.hcleanBs p.1 hbid').2
      cases htm : ctx.bs[p.1].term with
      | fallthrough _ => rw [htm] at hmt; cases hmt
      | jmp tgt =>
        rw [htm] at hmt hcl
        simp only [List.mem_singleton] at hmt
        rw [hmt] at hnoJmp
        exact hnoJmp tgt (ctx.hlaw.jmpOf_mkJmp tgt)
          ((collectLabels_mem_iff ctx.hlaw ctx.orig tgt).mp (ctx.hdef_eq ▸ hcl))
      | condFall cc tgt =>
        rw [htm] at hmt hcl
        simp only [List.mem_singleton] at hmt
        rw [hmt] at hnoCond
        exact hnoCond cc tgt (ctx.hlaw.condOf_mkCond cc tgt)
          ((collectLabels_mem_iff ctx.hlaw ctx.orig tgt).mp (ctx.hdef_eq ▸ hcl))
      | condJmp cc tgt fall =>
        rw [htm] at hmt hcl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmt
        rcases hmt with heq | heq
        · rw [heq] at hnoCond
          exact hnoCond cc tgt (ctx.hlaw.condOf_mkCond cc tgt)
            ((collectLabels_mem_iff ctx.hlaw ctx.orig tgt).mp (ctx.hdef_eq ▸ hcl.1))
        · rw [heq] at hnoJmp
          exact hnoJmp fall (ctx.hlaw.jmpOf_mkJmp fall)
            ((collectLabels_mem_iff ctx.hlaw ctx.orig fall).mp (ctx.hdef_eq ▸ hcl.2))
  have hboff_lt : p.2 - ctx.bs[p.1].lbls.length < ctx.bs[p.1].body.length := by omega
  have hd_eq : ctx.bs[p.1].body[p.2 - ctx.bs[p.1].lbls.length] = d := by
    unfold RawBlock.origDirs at hget_orig
    rw [List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (by simp; omega),
        List.length_map, List.getElem?_eq_getElem hboff_lt] at hget_orig
    exact Option.some.inj hget_orig.symm
  obtain ⟨hpos, hord, _, _, hrefs, _, _⟩ := ctx.newBlock_eq p.1 hbid'
  have hend := ctx.end_newCode_block p.1 hbid'
  have hnge : ¬(i ≥ ctx.orig.length) := by omega
  have hnotL : ¬(p.2 < ctx.bs[p.1].lbls.length) := by omega
  have hmap_i : ctx.mapIdx i = ctx.bodyStartNew p.1 + (p.2 - ctx.bs[p.1].lbls.length) := by
    simp [mapIdx, hnge, p, hbid', hnotL, hltLB]
  have htn : ctx.termStartNew p.1 = ctx.bodyStartNew p.1 + ctx.bs[p.1].body.length := by
    simp [termStartNew, hbid']
  have hget_new : ctx.newCode[ctx.mapIdx i]? = some d := by
    rw [hmap_i, ctx.get_newCode_body p.1 hbid' (p.2 - ctx.bs[p.1].lbls.length) hboff_lt, hd_eq]
  by_cases hmoreB : p.2 + 1 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length
  · have hlen_od : p.2 + 1 < (ctx.bs[p.1].origDirs ops).length := by
      simp only [RawBlock.origDirs, List.length_append, List.length_map]; omega
    have hi1_lt : i + 1 < ctx.orig.length := by
      rw [hi_eq, Nat.add_assoc]; exact ctx.orig_lt_of_off hbid' hlen_od
    have hfb1 : findBlock (RawBlock.origDirs ops) ctx.bs.toList (i + 1) = (p.1, p.2 + 1) := by
      rw [hi_eq, Nat.add_assoc]
      exact findBlock_of_prefixLen (RawBlock.origDirs ops) ctx.bs.toList p.1 hbid (p.2 + 1) hlen_od
    have hmap1 : ctx.mapIdx (i + 1) = ctx.mapIdx i + 1 := by
      rw [ctx.mapIdx_body hi1_lt hfb1 hbid' (by omega) hmoreB, hmap_i]; omega
    exact ⟨hget_new, Or.inr (Or.inl (hmap1 ▸ SameAddrByLabels.refl ops ctx.newCode _)),
      fun _ => hmap1 ▸ SameAddrByLabels.refl ops ctx.newCode _⟩
  · have hlast_off : p.2 + 1 = ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length := by omega
    have hmi1_eq : ctx.mapIdx i + 1 = ctx.termStartNew p.1 := by omega
    cases htm : ctx.bs[p.1].term with
    | fallthrough nf =>
      cases nf with
      | true =>
        have hcl := (ctx.hcleanBs p.1 hbid').2
        rw [htm] at hcl
        rcases hcl with ⟨dlast, hgl, hnf_d⟩
        have hdl : dlast = d := by
          rw [List.getLast?_eq_getElem?] at hgl
          have hidx : ctx.bs[p.1].body.length - 1 = p.2 - ctx.bs[p.1].lbls.length := by omega
          rw [hidx, List.getElem?_eq_getElem hboff_lt, hd_eq] at hgl
          exact Option.some.inj hgl.symm
        rw [hdl] at hnf_d
        exact ⟨hget_new, Or.inl hnf_d, fun hcall =>
          absurd hnf_d (by simp [ctx.hlaw.isNoFall_of_isCall d hcall])⟩
      | false =>
        have hlen_od : (ctx.bs[p.1].origDirs ops).length =
            ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length := by
          simp [RawBlock.origDirs, htm]
        have hi_p : i = prefixLen (RawBlock.origDirs ops) ctx.bs.toList p.1 + p.2 := hi_eq
        by_cases hnextBid : p.1 + 1 < ctx.bs.size
        · have hi1_eq : i + 1 = prefixLen (RawBlock.origDirs ops) ctx.bs.toList (p.1 + 1) := by
            have := ctx.orig_next_block_start hbid'
            omega
          have ⟨hlo1, hhi1⟩ := ctx.map_block_start (p.1 + 1) hnextBid
          let fl := ctx.bs[p.1 + 1].idLbl
          by_cases hcont : (ctx.nextLblsOf p.1).contains fl = true
          · have ⟨_, hent_eq⟩ := ctx.next_eq_entry p.1 hbid' (p.1 + 1) hnextBid fl
              (ctx.hhas_idLbl (p.1 + 1) hnextBid) hcont
            have hterm_nil :
                (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 = [] := by
              simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hnextBid, ↓reduceDIte, fl,
                hcont, ↓reduceIte]
            rw [hterm_nil, List.length_nil, Nat.add_zero] at hend
            have hts_eq : ctx.termStartNew p.1 = ctx.entryNew (p.1 + 1) := hend.trans hent_eq
            have hsame : SameAddrByLabels ops ctx.newCode (ctx.mapIdx i + 1) (ctx.mapIdx (i + 1)) :=
              by
              rw [hmi1_eq, hi1_eq, hts_eq]
              exact ctx.sameAddr_block (p.1 + 1) hnextBid _ _ (Nat.le_refl _)
                (by simp only [bodyStartNew, hnextBid, ↓reduceDIte]; omega) hlo1 hhi1
            exact ⟨hget_new, Or.inr (Or.inl hsame), fun _ => hsame⟩
          · have hcf : (ctx.nextLblsOf p.1).contains ctx.bs[p.1 + 1].idLbl = false :=
              Bool.eq_false_iff.mpr hcont
            have hterm_jmp :
                (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 =
                [ops.mkJmp fl] := by
              simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hnextBid, ↓reduceDIte,
                hcf, Bool.false_eq_true, ↓reduceIte, fl]
            have href_fl : fl ∈ ctx.ct.2 := by
              apply hrefs
              simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hnextBid, ↓reduceDIte,
                hcf, Bool.false_eq_true, ↓reduceIte, fl, List.mem_singleton]
            obtain ⟨jl, hjl_lo, hjl_hi, hjl_get⟩ :=
              ctx.label_at_block (p.1 + 1) hnextBid fl (ctx.idLbl_pres (p.1 + 1) hnextBid href_fl)
            refine ⟨hget_new, Or.inr (Or.inr ⟨ctx.termStartNew p.1, fl,
              hmi1_eq ▸ SameAddrByLabels.refl ops ctx.newCode _, ?_, jl, hjl_get, ?_⟩), ?_⟩
            · have hgt := ctx.get_newCode_term p.1 hbid' 0 (by rw [hterm_jmp]; simp)
              rw [Nat.add_zero, hterm_jmp] at hgt; exact hgt
            · rw [hi1_eq]
              exact ctx.sameAddr_block (p.1 + 1) hnextBid jl _ hjl_lo (Nat.le_of_lt hjl_hi) hlo1
                hhi1
            · intro hcall
              have hEC : blockEndsInCall ops ctx.bs[p.1] = true := by
                unfold blockEndsInCall
                rw [List.getLast?_eq_getElem?]
                have hidx : ctx.bs[p.1].body.length - 1 = p.2 - ctx.bs[p.1].lbls.length := by omega
                rw [hidx, List.getElem?_eq_getElem hboff_lt, hd_eq]
                exact hcall
              have ⟨_, hcp_pos⟩ :=
                checkPermAux_at ctx.order ctx.hcpAux (posInOrder ctx.order p.1) hpos
              simp only [hord, htm, hnextBid, ↓reduceIte] at hcp_pos
              have hord_nxt := hcp_pos hEC
              have hcont' : (ctx.nextLblsOf p.1).contains fl = true := by
                simp only [nextLblsOf, hord_nxt, hnextBid, ↓reduceDIte, List.contains_eq_mem,
                  decide_eq_true_eq]
                exact ctx.hhas_idLbl (p.1 + 1) hnextBid
              exact absurd hcont' hcont
        · have hi1_eq : i + 1 = ctx.orig.length := by
            have := ctx.orig_eq_len_of_last hbid' (by omega)
            omega
          have hmap1 : ctx.mapIdx (i + 1) = ctx.newCode.length := by simp [mapIdx, hi1_eq]
          have ⟨_, hcp_pos⟩ := checkPermAux_at ctx.order ctx.hcpAux (posInOrder ctx.order p.1) hpos
          simp only [hord, htm, hnextBid, ↓reduceIte] at hcp_pos
          have hct_end : prefixLen ctx.emitFn ctx.ct.1 (posInOrder ctx.order p.1 + 1) =
            ctx.newCode.length := by
            rw [hcp_pos, ← collectTerms_length ops ctx.bs ctx.flipMask ctx.order]
            exact prefixLen_length ctx.emitFn ctx.ct.1
          have hterm_nil :
              (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 = [] := by
            simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hnextBid, ↓reduceDIte]
          rw [hterm_nil, hct_end, List.length_nil, Nat.add_zero] at hend
          have hsame : SameAddrByLabels ops ctx.newCode (ctx.mapIdx i + 1) (ctx.mapIdx (i + 1)) :=
            by
            rw [hmi1_eq, hmap1, hend]; exact SameAddrByLabels.refl ops ctx.newCode _
          exact ⟨hget_new, Or.inr (Or.inl hsame), fun _ => hsame⟩
    | jmp _ | condFall _ _ | condJmp _ _ _ =>
      have hlen_od : p.2 + 1 < (ctx.bs[p.1].origDirs ops).length := by
        simp only [RawBlock.origDirs, htm, List.length_append, List.length_map, List.length_cons,
          List.length_nil]
        omega
      have hi1_lt : i + 1 < ctx.orig.length := by
        rw [hi_eq, Nat.add_assoc]; exact ctx.orig_lt_of_off hbid' hlen_od
      have hfb1 : findBlock (RawBlock.origDirs ops) ctx.bs.toList (i + 1) = (p.1, p.2 + 1) := by
        rw [hi_eq, Nat.add_assoc]
        exact findBlock_of_prefixLen (RawBlock.origDirs ops) ctx.bs.toList p.1 hbid (p.2 + 1)
          hlen_od
      have hmap1 : ctx.mapIdx (i + 1) = ctx.termStartNew p.1 :=
        ctx.mapIdx_term0 hi1_lt hfb1 hbid' hlast_off
      have hsame : SameAddrByLabels ops ctx.newCode (ctx.mapIdx i + 1) (ctx.mapIdx (i + 1)) := by
        rw [hmi1_eq, hmap1]; exact SameAddrByLabels.refl ops ctx.newCode _
      exact ⟨hget_new, Or.inr (Or.inl hsame), fun _ => hsame⟩

private theorem p3_jmp (i : Nat) (l : Sym) (hi : ctx.orig[i]? = some (ops.mkJmp l))
    (hmem_orig : ops.mkLabel l ∈ ctx.orig) :
    (∃ jl, ctx.newCode[jl]? = some (ops.mkLabel l) ∧ SameAddrByLabels ops ctx.newCode (ctx.mapIdx i)
      jl) ∨
    ctx.newCode[ctx.mapIdx i]? = some (ops.mkJmp l) := by
  have hlt : i < ctx.orig.length := by
    cases Nat.lt_or_ge i ctx.orig.length with
    | inl h => exact h
    | inr h => rw [List.getElem?_eq_none h] at hi; cases hi
  have ⟨hbid, hoff, hi_eq⟩ :=
    findBlock_spec (RawBlock.origDirs ops) ctx.bs.toList i (by rw [ctx.hrec]; exact hlt)
  let p := findBlock (RawBlock.origDirs ops) ctx.bs.toList i
  have hbid' : p.1 < ctx.bs.size := by simpa [p] using hbid
  have hoff' : p.2 < (ctx.bs[p.1].origDirs ops).length := hoff
  have hget_orig : ctx.orig[i]? = (ctx.bs[p.1].origDirs ops)[p.2]? := by
    rw [← ctx.hrec, hi_eq]
    exact flatMap_getElem?_of_block (RawBlock.origDirs ops) ctx.bs.toList p.1 hbid p.2 hoff
  rw [hi] at hget_orig
  have hdef_l : l ∈ ctx.defined :=
    ctx.hdef_eq ▸ (collectLabels_mem_iff ctx.hlaw ctx.orig l).mpr hmem_orig
  have hgeLB : ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length ≤ p.2 := by
    by_cases hge : ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length ≤ p.2
    · exact hge
    · exfalso
      have hltLB' : p.2 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length := Nat.lt_of_not_ge hge
      unfold RawBlock.origDirs at hget_orig
      rw [List.getElem?_append_left (by simp; omega)] at hget_orig
      have hmem := List.mem_of_getElem? hget_orig.symm
      rcases List.mem_append.mp hmem with hml | hmb
      · rcases List.mem_map.mp hml with ⟨l', _, heq⟩
        have := congrArg ops.labelOf? heq
        rw [ctx.hlaw.labelOf_mkLabel, ctx.hlaw.labelOf_mkJmp] at this; cases this
      · have hnj := ((ctx.hcleanBs p.1 hbid').1 (ops.mkJmp l) hmb).2.1
        unfold localJmpOf? at hnj
        rw [ctx.hlaw.jmpOf_mkJmp] at hnj
        have hc : ctx.defined.contains l = true := by simpa [List.contains_eq_mem] using hdef_l
        simp only [hc, ↓reduceIte] at hnj; cases hnj
  have hend := ctx.end_newCode_block p.1 hbid'
  have hnge : ¬(i ≥ ctx.orig.length) := by omega
  have hnotL : ¬(p.2 < ctx.bs[p.1].lbls.length) := by omega
  have hnotLB : ¬(p.2 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length) := by omega
  obtain ⟨tgtBid, htgtBid, hl_tgt⟩ := ctx.def_in_bs l hdef_l
  have hl_all : l ∈ ctx.bs[tgtBid].allLbls := by
    unfold RawBlock.allLbls; cases ctx.bs[tgtBid].synLbl? <;> simp [hl_tgt]
  unfold RawBlock.origDirs at hget_orig
  rw [List.getElem?_append_right (by simp; omega)] at hget_orig
  cases htm : ctx.bs[p.1].term with
  | fallthrough _ => rw [htm] at hget_orig; simp at hget_orig
  | condFall cc tgt =>
    rw [htm] at hget_orig
    have hmem := List.mem_of_getElem? hget_orig.symm
    simp only [List.mem_singleton] at hmem
    have := congrArg ops.jmpOf? hmem
    rw [ctx.hlaw.jmpOf_mkJmp, ctx.hlaw.jmpOf_mkCond] at this; cases this
  | jmp tgt =>
    rw [htm] at hget_orig
    have hmem := List.mem_of_getElem? hget_orig.symm
    simp only [List.mem_singleton] at hmem
    have htgt_eq : tgt = l := by
      have := congrArg ops.jmpOf? hmem
      rw [ctx.hlaw.jmpOf_mkJmp, ctx.hlaw.jmpOf_mkJmp] at this; exact Option.some.inj this.symm
    subst htgt_eq
    have hmap_i : ctx.mapIdx i = ctx.termStartNew p.1 := by
      simp [mapIdx, hnge, p, hbid', hnotL, hnotLB, htm]
    by_cases hcont : (ctx.nextLblsOf p.1).contains tgt = true
    · left
      have ⟨_, hent_eq⟩ := ctx.next_eq_entry p.1 hbid' tgtBid htgtBid tgt hl_all hcont
      have hterm_nil :
          (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 = [] := by
        simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hcont, ↓reduceIte]
      rw [hterm_nil, List.length_nil, Nat.add_zero] at hend
      have hts_eq : ctx.termStartNew p.1 = ctx.entryNew tgtBid := hend.trans hent_eq
      obtain ⟨jl, hjl_lo, hjl_hi, hjl_get⟩ := ctx.label_at_block tgtBid htgtBid tgt (Or.inl hl_tgt)
      exact ⟨jl, hjl_get,
        Or.inl (hmap_i ▸ hts_eq ▸ ctx.allLbls_block tgtBid htgtBid _ _ (Nat.le_refl _) hjl_lo
          (Nat.le_of_lt hjl_hi))⟩
    · right
      have hcf : (ctx.nextLblsOf p.1).contains tgt = false := Bool.eq_false_iff.mpr hcont
      have hterm_jmp :
          (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 =
          [ops.mkJmp tgt] := by
        simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hcf, Bool.false_eq_true, ↓reduceIte]
      have hgt := ctx.get_newCode_term p.1 hbid' 0 (by rw [hterm_jmp]; simp)
      rw [Nat.add_zero, hterm_jmp] at hgt
      rw [hmap_i]; exact hgt
  | condJmp cc tgt fall =>
    rw [htm] at hget_orig
    have htoff_ne0 : p.2 - (ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length) ≠ 0 := by
      intro h0
      rw [List.length_append, List.length_map, h0] at hget_orig
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget_orig
      have := congrArg ops.jmpOf? hget_orig
      rw [ctx.hlaw.jmpOf_mkJmp, ctx.hlaw.jmpOf_mkCond] at this; cases this
    have htoff_eq1 : p.2 - (ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length) = 1 := by
      have hoff2 : p.2 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length + 2 := by
        simpa only [RawBlock.origDirs, htm, List.length_append, List.length_map, List.length_cons,
          List.length_nil] using hoff'
      omega
    have hfall_eq : fall = l := by
      rw [List.length_append, List.length_map, htoff_eq1] at hget_orig
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget_orig
      have := congrArg ops.jmpOf? hget_orig
      rw [ctx.hlaw.jmpOf_mkJmp, ctx.hlaw.jmpOf_mkJmp] at this; exact Option.some.inj this.symm
    subst hfall_eq
    have hfb : findBlock (RawBlock.origDirs ops) ctx.bs.toList i = (p.1, p.2) := rfl
    have hmap_cj := ctx.mapIdx_condJmp1 hlt hfb hbid' htm (by omega)
    by_cases hcf : (ctx.nextLblsOf p.1).contains fall = true
    · left
      have hmap_i : ctx.mapIdx i = ctx.termStartNew p.1 + 1 := by
        rw [hmap_cj]; simp only [hcf, ↓reduceIte]
      have ⟨_, hent_eq⟩ := ctx.next_eq_entry p.1 hbid' tgtBid htgtBid fall hl_all hcf
      have hterm_c :
          (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 =
          [ops.mkCond cc tgt] := by
        simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hcf, ↓reduceIte]
      rw [hterm_c, List.length_singleton] at hend
      have hts1_eq : ctx.termStartNew p.1 + 1 = ctx.entryNew tgtBid := hend.trans hent_eq
      obtain ⟨jl, hjl_lo, hjl_hi, hjl_get⟩ := ctx.label_at_block tgtBid htgtBid fall (Or.inl hl_tgt)
      exact ⟨jl, hjl_get,
        Or.inl (hmap_i ▸ hts1_eq ▸ ctx.allLbls_block tgtBid htgtBid _ _ (Nat.le_refl _) hjl_lo
          (Nat.le_of_lt hjl_hi))⟩
    · have hcff : (ctx.nextLblsOf p.1).contains fall = false := Bool.eq_false_iff.mpr hcf
      by_cases hct : (ctx.nextLblsOf p.1).contains tgt = true
      · left
        have hbid_fall : findBidOfLabel ctx.bs fall = tgtBid :=
          findBidOfLabel_eq_of_disj ctx.hdisj_allLbls htgtBid hl_all
        have hmap_i : ctx.mapIdx i = ctx.entryNew tgtBid := by
          rw [hmap_cj]; simp only [hcff, hct, Bool.false_eq_true, ↓reduceIte, hbid_fall]
        obtain ⟨jl, hjl_lo, hjl_hi, hjl_get⟩ :=
          ctx.label_at_block tgtBid htgtBid fall (Or.inl hl_tgt)
        exact ⟨jl, hjl_get,
          Or.inl (hmap_i ▸ ctx.allLbls_block tgtBid htgtBid _ _ (Nat.le_refl _) hjl_lo (Nat.le_of_lt
            hjl_hi))⟩
      · have hctf : (ctx.nextLblsOf p.1).contains tgt = false := Bool.eq_false_iff.mpr hct
        by_cases hflp : ctx.flipOf p.1 = true
        · left
          have hbid_fall : findBidOfLabel ctx.bs fall = tgtBid :=
            findBidOfLabel_eq_of_disj ctx.hdisj_allLbls htgtBid hl_all
          have hmap_i : ctx.mapIdx i = ctx.entryNew tgtBid := by
            rw [hmap_cj]
            simp only [hcff, hctf, hflp, Bool.false_eq_true, ↓reduceIte, hbid_fall]
          obtain ⟨jl, hjl_lo, hjl_hi, hjl_get⟩ :=
            ctx.label_at_block tgtBid htgtBid fall (Or.inl hl_tgt)
          exact ⟨jl, hjl_get,
            Or.inl (hmap_i ▸ ctx.allLbls_block tgtBid htgtBid _ _ (Nat.le_refl _) hjl_lo
              (Nat.le_of_lt hjl_hi))⟩
        · right
          have hflpf : ctx.flipOf p.1 = false := Bool.eq_false_iff.mpr hflp
          have hmap_i : ctx.mapIdx i = ctx.termStartNew p.1 + 1 := by
            rw [hmap_cj]; simp only [hcff, hctf, hflpf, Bool.false_eq_true, ↓reduceIte]
          have hterm_cj :
              (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 =
              [ops.mkCond cc tgt, ops.mkJmp fall] := by
            simp only [flipOf] at hflpf
            simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hcff, hctf, hflpf,
              Bool.false_eq_true, ↓reduceIte]
          have hgt := ctx.get_newCode_term p.1 hbid' 1 (by rw [hterm_cj]; simp)
          rw [hterm_cj] at hgt
          rw [hmap_i]; exact hgt

private theorem p4_cond (i : Nat) (c : C) (l1 : Sym) (hi : ctx.orig[i]? = some (ops.mkCond c l1))
    (hmem_orig : ops.mkLabel l1 ∈ ctx.orig) :
    (ctx.newCode[ctx.mapIdx i]? = some (ops.mkCond c l1) ∧
      ReachesByLabelsOrJmp ops ctx.newCode (ctx.mapIdx i + 1) (ctx.mapIdx (i + 1))) ∨
    (∃ l2 jl2, ctx.newCode[ctx.mapIdx i]? = some (ops.mkCond (ops.negCond c) l2) ∧
      ctx.newCode[jl2]? = some (ops.mkLabel l2) ∧
      SameAddrByLabels ops ctx.newCode jl2 (ctx.mapIdx (i + 1)) ∧
      ((∃ jl1, ctx.newCode[jl1]? = some (ops.mkLabel l1) ∧
          SameAddrByLabels ops ctx.newCode (ctx.mapIdx i + 1) jl1) ∨
       ctx.newCode[ctx.mapIdx i + 1]? = some (ops.mkJmp l1))) := by
  have hlt : i < ctx.orig.length := by
    cases Nat.lt_or_ge i ctx.orig.length with
    | inl h => exact h
    | inr h => rw [List.getElem?_eq_none h] at hi; cases hi
  have ⟨hbid, hoff, hi_eq⟩ :=
    findBlock_spec (RawBlock.origDirs ops) ctx.bs.toList i (by rw [ctx.hrec]; exact hlt)
  let p := findBlock (RawBlock.origDirs ops) ctx.bs.toList i
  have hbid' : p.1 < ctx.bs.size := by simpa [p] using hbid
  have hoff' : p.2 < (ctx.bs[p.1].origDirs ops).length := hoff
  have hget_orig : ctx.orig[i]? = (ctx.bs[p.1].origDirs ops)[p.2]? := by
    rw [← ctx.hrec, hi_eq]
    exact flatMap_getElem?_of_block (RawBlock.origDirs ops) ctx.bs.toList p.1 hbid p.2 hoff
  rw [hi] at hget_orig
  have hdef_l1 : l1 ∈ ctx.defined :=
    ctx.hdef_eq ▸ (collectLabels_mem_iff ctx.hlaw ctx.orig l1).mpr hmem_orig
  have hgeLB : ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length ≤ p.2 := by
    by_cases hge : ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length ≤ p.2
    · exact hge
    · exfalso
      have hltLB' : p.2 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length := Nat.lt_of_not_ge hge
      unfold RawBlock.origDirs at hget_orig
      rw [List.getElem?_append_left (by simp; omega)] at hget_orig
      have hmem := List.mem_of_getElem? hget_orig.symm
      rcases List.mem_append.mp hmem with hml | hmb
      · rcases List.mem_map.mp hml with ⟨l', _, heq⟩
        have := congrArg ops.labelOf? heq
        rw [ctx.hlaw.labelOf_mkLabel, ctx.hlaw.labelOf_mkCond] at this; cases this
      · have hnc := ((ctx.hcleanBs p.1 hbid').1 (ops.mkCond c l1) hmb).2.2
        unfold localCondOf? at hnc
        rw [ctx.hlaw.condOf_mkCond] at hnc
        have hc : ctx.defined.contains l1 = true := by simpa [List.contains_eq_mem] using hdef_l1
        simp only [hc, ↓reduceIte] at hnc; cases hnc
  obtain ⟨hpos, hord, _, _, hrefs, _, _⟩ := ctx.newBlock_eq p.1 hbid'
  have hend := ctx.end_newCode_block p.1 hbid'
  have hnge : ¬(i ≥ ctx.orig.length) := by omega
  have hnotL : ¬(p.2 < ctx.bs[p.1].lbls.length) := by omega
  have hnotLB : ¬(p.2 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length) := by omega
  obtain ⟨tgtBid, htgtBid, hl1_tgt⟩ := ctx.def_in_bs l1 hdef_l1
  have hl1_all : l1 ∈ ctx.bs[tgtBid].allLbls := by
    unfold RawBlock.allLbls; cases ctx.bs[tgtBid].synLbl? <;> simp [hl1_tgt]
  unfold RawBlock.origDirs at hget_orig
  rw [List.getElem?_append_right (by simp; omega)] at hget_orig
  cases htm : ctx.bs[p.1].term with
  | fallthrough _ => rw [htm] at hget_orig; simp at hget_orig
  | jmp tgt =>
    rw [htm] at hget_orig
    have hmem := List.mem_of_getElem? hget_orig.symm
    simp only [List.mem_singleton] at hmem
    have := congrArg ops.condOf? hmem
    rw [ctx.hlaw.condOf_mkCond, ctx.hlaw.condOf_mkJmp] at this; cases this
  | condFall cc tgt =>
    rw [htm] at hget_orig
    have hmem := List.mem_of_getElem? hget_orig.symm
    simp only [List.mem_singleton] at hmem
    have hcc_eq : cc = c ∧ tgt = l1 := by
      have := congrArg ops.condOf? hmem
      rw [ctx.hlaw.condOf_mkCond, ctx.hlaw.condOf_mkCond] at this
      exact Prod.mk.inj (Option.some.inj this.symm)
    rcases hcc_eq with ⟨rfl, rfl⟩
    have hnextBid : p.1 + 1 < ctx.bs.size := by
      have ⟨_, hcp_pos⟩ := checkPermAux_at ctx.order ctx.hcpAux (posInOrder ctx.order p.1) hpos
      simp only [hord, htm] at hcp_pos; exact hcp_pos
    have hmap_i : ctx.mapIdx i = ctx.termStartNew p.1 := by
      simp [mapIdx, hnge, p, hbid', hnotL, hnotLB, htm]
    have htoff0 : p.2 = ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length := by
      have hoff1 : p.2 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length + 1 := by
        simpa only [RawBlock.origDirs, htm, List.length_append, List.length_map,
          List.length_singleton] using hoff'
      omega
    have hlen_od : (ctx.bs[p.1].origDirs ops).length =
        ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length + 1 := by
      simp only [RawBlock.origDirs, htm, List.length_append, List.length_map, List.length_singleton]
    have hi_p : i = prefixLen (RawBlock.origDirs ops) ctx.bs.toList p.1 + p.2 := hi_eq
    have hi1_eq : i + 1 = prefixLen (RawBlock.origDirs ops) ctx.bs.toList (p.1 + 1) := by
      have := ctx.orig_next_block_start hbid'
      omega
    have ⟨hlo1, hhi1⟩ := ctx.map_block_start (p.1 + 1) hnextBid
    let fl := ctx.bs[p.1 + 1].idLbl
    by_cases hcf : (ctx.nextLblsOf p.1).contains fl = true
    · left
      have hterm_c :
          (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 =
          [ops.mkCond cc tgt] := by
        simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hnextBid, ↓reduceDIte, fl, hcf,
          ↓reduceIte]
      have ⟨_, hent_eq⟩ := ctx.next_eq_entry p.1 hbid' (p.1 + 1) hnextBid fl
        (ctx.hhas_idLbl (p.1 + 1) hnextBid) hcf
      rw [hterm_c, List.length_singleton] at hend
      have hts1_eq : ctx.termStartNew p.1 + 1 = ctx.entryNew (p.1 + 1) := hend.trans hent_eq
      refine ⟨?_, Or.inl ?_⟩
      · have hgt := ctx.get_newCode_term p.1 hbid' 0 (by rw [hterm_c]; simp)
        rw [Nat.add_zero, hterm_c] at hgt; rw [hmap_i]; exact hgt
      · rw [hmap_i, hts1_eq, hi1_eq]
        exact Or.inl (ctx.allLbls_block (p.1 + 1) hnextBid _ _ (Nat.le_refl _) hlo1 hhi1)
    · have hcff : (ctx.nextLblsOf p.1).contains ctx.bs[p.1 + 1].idLbl = false :=
        Bool.eq_false_iff.mpr hcf
      by_cases hct : (ctx.nextLblsOf p.1).contains tgt = true
      · right
        have hterm_nc :
            (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 =
            [ops.mkCond (ops.negCond cc) fl] := by
          simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hnextBid, ↓reduceDIte,
            hcff, hct, Bool.false_eq_true, ↓reduceIte, fl]
        have href_fl : fl ∈ ctx.ct.2 := by
          apply hrefs
          simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hnextBid, ↓reduceDIte,
            hcff, hct, Bool.false_eq_true, ↓reduceIte, fl, List.mem_singleton]
        have ⟨_, hent_eq⟩ := ctx.next_eq_entry p.1 hbid' tgtBid htgtBid tgt hl1_all hct
        rw [hterm_nc, List.length_singleton] at hend
        have hts1_eq : ctx.termStartNew p.1 + 1 = ctx.entryNew tgtBid := hend.trans hent_eq
        obtain ⟨jl2, hjl2_lo, hjl2_hi, hjl2_get⟩ :=
          ctx.label_at_block (p.1 + 1) hnextBid fl (ctx.idLbl_pres (p.1 + 1) hnextBid href_fl)
        obtain ⟨jl1, hjl1_lo, hjl1_hi, hjl1_get⟩ :=
          ctx.label_at_block tgtBid htgtBid tgt (Or.inl hl1_tgt)
        refine ⟨fl, jl2, ?_, hjl2_get, ?_, Or.inl ⟨jl1, hjl1_get, ?_⟩⟩
        · have hgt := ctx.get_newCode_term p.1 hbid' 0 (by rw [hterm_nc]; simp)
          rw [Nat.add_zero, hterm_nc] at hgt; rw [hmap_i]; exact hgt
        · rw [hi1_eq]
          exact ctx.sameAddr_block (p.1 + 1) hnextBid jl2 _ hjl2_lo (Nat.le_of_lt hjl2_hi) hlo1 hhi1
        · rw [hmap_i, hts1_eq]
          exact Or.inl
            (ctx.allLbls_block tgtBid htgtBid _ _ (Nat.le_refl _) hjl1_lo (Nat.le_of_lt hjl1_hi))
      · have hctf : (ctx.nextLblsOf p.1).contains tgt = false := Bool.eq_false_iff.mpr hct
        by_cases hflp : ctx.flipOf p.1 = true
        · right
          have hterm_inv :
              (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 =
              [ops.mkCond (ops.negCond cc) fl, ops.mkJmp tgt] := by
            simp only [flipOf] at hflp
            simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hnextBid, ↓reduceDIte,
              hcff, hctf, hflp, Bool.false_eq_true, ↓reduceIte, fl]
          have href_fl : fl ∈ ctx.ct.2 := by
            apply hrefs
            simp only [flipOf] at hflp
            simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hnextBid, ↓reduceDIte,
              hcff, hctf, hflp, Bool.false_eq_true, ↓reduceIte, fl]
            exact List.mem_cons_self
          obtain ⟨jl2, hjl2_lo, hjl2_hi, hjl2_get⟩ :=
            ctx.label_at_block (p.1 + 1) hnextBid fl (ctx.idLbl_pres (p.1 + 1) hnextBid href_fl)
          refine ⟨fl, jl2, ?_, hjl2_get, ?_, Or.inr ?_⟩
          · have hgt := ctx.get_newCode_term p.1 hbid' 0 (by rw [hterm_inv]; simp)
            rw [Nat.add_zero, hterm_inv] at hgt; rw [hmap_i]; exact hgt
          · rw [hi1_eq]
            exact ctx.sameAddr_block (p.1 + 1) hnextBid jl2 _ hjl2_lo (Nat.le_of_lt hjl2_hi)
              hlo1 hhi1
          · have hgt := ctx.get_newCode_term p.1 hbid' 1 (by rw [hterm_inv]; simp)
            rw [hterm_inv] at hgt; rw [hmap_i]; exact hgt
        · left
          have hflpf : ctx.flipOf p.1 = false := Bool.eq_false_iff.mpr hflp
          have hterm_cj :
              (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 =
              [ops.mkCond cc tgt, ops.mkJmp fl] := by
            simp only [flipOf] at hflpf
            simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hnextBid, ↓reduceDIte,
              hcff, hctf, hflpf, Bool.false_eq_true, ↓reduceIte, fl]
          have href_fl : fl ∈ ctx.ct.2 := by
            apply hrefs
            simp only [flipOf] at hflpf
            simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hnextBid, ↓reduceDIte,
              hcff, hctf, hflpf, Bool.false_eq_true, ↓reduceIte, fl]
            exact List.mem_cons_of_mem _ List.mem_cons_self
          obtain ⟨jl2, hjl2_lo, hjl2_hi, hjl2_get⟩ :=
            ctx.label_at_block (p.1 + 1) hnextBid fl (ctx.idLbl_pres (p.1 + 1) hnextBid href_fl)
          refine ⟨?_, Or.inr ⟨ctx.termStartNew p.1 + 1, fl,
            hmap_i ▸ SameAddrByLabels.refl ops ctx.newCode _,
            ?_, jl2, hjl2_get, ?_⟩⟩
          · have hgt := ctx.get_newCode_term p.1 hbid' 0 (by rw [hterm_cj]; simp)
            rw [Nat.add_zero, hterm_cj] at hgt; rw [hmap_i]; exact hgt
          · have hgt := ctx.get_newCode_term p.1 hbid' 1 (by rw [hterm_cj]; simp)
            rw [hterm_cj] at hgt; exact hgt
          · rw [hi1_eq]
            exact ctx.sameAddr_block (p.1 + 1) hnextBid jl2 _ hjl2_lo (Nat.le_of_lt hjl2_hi)
              hlo1 hhi1
  | condJmp cc tgt fall =>
    rw [htm] at hget_orig
    have htoff0 : p.2 = ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length := by
      have hoff2 : p.2 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length + 2 := by
        simpa only [RawBlock.origDirs, htm, List.length_append, List.length_map, List.length_cons,
          List.length_nil] using hoff'
      by_cases he : p.2 = ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length
      · exact he
      · exfalso
        have h1 : p.2 - (ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length) = 1 := by omega
        rw [List.length_append, List.length_map, h1] at hget_orig
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget_orig
        have := congrArg ops.condOf? hget_orig
        rw [ctx.hlaw.condOf_mkCond, ctx.hlaw.condOf_mkJmp] at this; cases this
    have hcc_eq : cc = c ∧ tgt = l1 := by
      rw [List.length_append, List.length_map,
        show p.2 - (ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length) = 0 by omega] at hget_orig
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget_orig
      have := congrArg ops.condOf? hget_orig
      rw [ctx.hlaw.condOf_mkCond, ctx.hlaw.condOf_mkCond] at this
      exact Prod.mk.inj (Option.some.inj this.symm)
    rcases hcc_eq with ⟨rfl, rfl⟩
    have hfb : findBlock (RawBlock.origDirs ops) ctx.bs.toList i = (p.1, p.2) := rfl
    have hmap_i : ctx.mapIdx i = ctx.termStartNew p.1 := ctx.mapIdx_term0 hlt hfb hbid' htoff0
    have hlen_od : p.2 + 1 < (ctx.bs[p.1].origDirs ops).length := by
      simp only [RawBlock.origDirs, htm, List.length_append, List.length_map, List.length_cons,
        List.length_nil]
      omega
    have hi1_lt : i + 1 < ctx.orig.length := by
      rw [hi_eq, Nat.add_assoc]; exact ctx.orig_lt_of_off hbid' hlen_od
    have hfb1 : findBlock (RawBlock.origDirs ops) ctx.bs.toList (i + 1) = (p.1, p.2 + 1) := by
      rw [hi_eq, Nat.add_assoc]
      exact findBlock_of_prefixLen (RawBlock.origDirs ops) ctx.bs.toList p.1 hbid (p.2 + 1) hlen_od
    have htoff1 : p.2 + 1 - (ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length) = 1 := by omega
    have hfall_def : fall ∈ ctx.defined := by
      have hcl := (ctx.hcleanBs p.1 hbid').2; rw [htm] at hcl; exact hcl.2
    obtain ⟨fallBid, hfallBid, hfall_lbl⟩ := ctx.def_in_bs fall hfall_def
    have hfall_all : fall ∈ ctx.bs[fallBid].allLbls := by
      unfold RawBlock.allLbls; cases ctx.bs[fallBid].synLbl? <;> simp [hfall_lbl]
    by_cases hcf : (ctx.nextLblsOf p.1).contains fall = true
    · left
      have hterm_c :
          (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 =
          [ops.mkCond cc tgt] := by
        simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hcf, ↓reduceIte]
      have hmap1 : ctx.mapIdx (i + 1) = ctx.termStartNew p.1 + 1 := by
        have hnge1 : ¬(i + 1 ≥ ctx.orig.length) := by omega
        have hnotL1 : ¬(p.2 + 1 < ctx.bs[p.1].lbls.length) := by omega
        have hnotLB1 : ¬(p.2 + 1 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length) := by omega
        simp only [mapIdx, hnge1, ↓reduceIte, hfb1, hbid', ↓reduceDIte, hnotL1, hnotLB1,
          htm, htoff1, hcf, ↓reduceIte]; rfl
      refine ⟨?_, Or.inl (by rw [hmap_i, hmap1]; exact SameAddrByLabels.refl ops ctx.newCode _)⟩
      have hgt := ctx.get_newCode_term p.1 hbid' 0 (by rw [hterm_c]; simp)
      rw [Nat.add_zero, hterm_c] at hgt; rw [hmap_i]; exact hgt
    · have hcff : (ctx.nextLblsOf p.1).contains fall = false := Bool.eq_false_iff.mpr hcf
      by_cases hct : (ctx.nextLblsOf p.1).contains tgt = true
      · right
        have hterm_nc :
            (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 =
            [ops.mkCond (ops.negCond cc) fall] := by
          simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hcff, hct, Bool.false_eq_true,
            ↓reduceIte]
        have hbid_fall : findBidOfLabel ctx.bs fall = fallBid :=
          findBidOfLabel_eq_of_disj ctx.hdisj_allLbls hfallBid hfall_all
        have hmap1 : ctx.mapIdx (i + 1) = ctx.entryNew fallBid := by
          have hnge1 : ¬(i + 1 ≥ ctx.orig.length) := by omega
          have hnotL1 : ¬(p.2 + 1 < ctx.bs[p.1].lbls.length) := by omega
          have hnotLB1 : ¬(p.2 + 1 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length) := by omega
          simp only [mapIdx, hnge1, ↓reduceIte, hfb1, hbid', ↓reduceDIte, hnotL1, hnotLB1,
            htm, htoff1, hcff, hct, Bool.false_eq_true, ↓reduceIte, hbid_fall]; rfl
        have ⟨_, hent_eq⟩ := ctx.next_eq_entry p.1 hbid' tgtBid htgtBid tgt hl1_all hct
        rw [hterm_nc, List.length_singleton] at hend
        have hts1_eq : ctx.termStartNew p.1 + 1 = ctx.entryNew tgtBid := hend.trans hent_eq
        obtain ⟨jl1, hjl1_lo, hjl1_hi, hjl1_get⟩ :=
          ctx.label_at_block tgtBid htgtBid tgt (Or.inl hl1_tgt)
        obtain ⟨jl2, hjl2_lo, hjl2_hi, hjl2_get⟩ :=
          ctx.label_at_block fallBid hfallBid fall (Or.inl hfall_lbl)
        refine ⟨fall, jl2, ?_, hjl2_get, ?_, Or.inl ⟨jl1, hjl1_get, ?_⟩⟩
        · have hgt := ctx.get_newCode_term p.1 hbid' 0 (by rw [hterm_nc]; simp)
          rw [Nat.add_zero, hterm_nc] at hgt; rw [hmap_i]; exact hgt
        · rw [hmap1]
          exact Or.inr
            (ctx.allLbls_block fallBid hfallBid _ _ (Nat.le_refl _) hjl2_lo (Nat.le_of_lt hjl2_hi))
        · rw [hmap_i, hts1_eq]
          exact Or.inl
            (ctx.allLbls_block tgtBid htgtBid _ _ (Nat.le_refl _) hjl1_lo (Nat.le_of_lt hjl1_hi))
      · have hctf : (ctx.nextLblsOf p.1).contains tgt = false := Bool.eq_false_iff.mpr hct
        by_cases hflp : ctx.flipOf p.1 = true
        · right
          have hterm_inv :
              (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 =
              [ops.mkCond (ops.negCond cc) fall, ops.mkJmp tgt] := by
            simp only [flipOf] at hflp
            simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hcff, hctf, hflp,
              Bool.false_eq_true, ↓reduceIte]
          have hbid_fall : findBidOfLabel ctx.bs fall = fallBid :=
            findBidOfLabel_eq_of_disj ctx.hdisj_allLbls hfallBid hfall_all
          have hmap1 : ctx.mapIdx (i + 1) = ctx.entryNew fallBid := by
            have hnge1 : ¬(i + 1 ≥ ctx.orig.length) := by omega
            have hnotL1 : ¬(p.2 + 1 < ctx.bs[p.1].lbls.length) := by omega
            have hnotLB1 :
                ¬(p.2 + 1 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length) := by omega
            simp only [mapIdx, hnge1, ↓reduceIte, hfb1, hbid', ↓reduceDIte, hnotL1, hnotLB1,
              htm, htoff1, hcff, hctf, hflp, Bool.false_eq_true, ↓reduceIte, hbid_fall]; rfl
          obtain ⟨jl2, hjl2_lo, hjl2_hi, hjl2_get⟩ :=
            ctx.label_at_block fallBid hfallBid fall (Or.inl hfall_lbl)
          refine ⟨fall, jl2, ?_, hjl2_get, ?_, Or.inr ?_⟩
          · have hgt := ctx.get_newCode_term p.1 hbid' 0 (by rw [hterm_inv]; simp)
            rw [Nat.add_zero, hterm_inv] at hgt; rw [hmap_i]; exact hgt
          · rw [hmap1]
            exact Or.inr
              (ctx.allLbls_block fallBid hfallBid _ _ (Nat.le_refl _) hjl2_lo
                (Nat.le_of_lt hjl2_hi))
          · have hgt := ctx.get_newCode_term p.1 hbid' 1 (by rw [hterm_inv]; simp)
            rw [hterm_inv] at hgt; rw [hmap_i]; exact hgt
        · left
          have hflpf : ctx.flipOf p.1 = false := Bool.eq_false_iff.mpr hflp
          have hterm_cj :
              (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 =
              [ops.mkCond cc tgt, ops.mkJmp fall] := by
            simp only [flipOf] at hflpf
            simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hcff, hctf, hflpf,
              Bool.false_eq_true, ↓reduceIte]
          have hmap1 : ctx.mapIdx (i + 1) = ctx.termStartNew p.1 + 1 := by
            have hnge1 : ¬(i + 1 ≥ ctx.orig.length) := by omega
            have hnotL1 : ¬(p.2 + 1 < ctx.bs[p.1].lbls.length) := by omega
            have hnotLB1 :
                ¬(p.2 + 1 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length) := by omega
            simp only [mapIdx, hnge1, ↓reduceIte, hfb1, hbid', ↓reduceDIte, hnotL1, hnotLB1,
              htm, htoff1, hcff, hctf, hflpf, Bool.false_eq_true, ↓reduceIte]; rfl
          refine ⟨?_, Or.inl (by rw [hmap_i, hmap1]; exact SameAddrByLabels.refl ops ctx.newCode _)⟩
          have hgt := ctx.get_newCode_term p.1 hbid' 0 (by rw [hterm_cj]; simp)
          rw [Nat.add_zero, hterm_cj] at hgt; rw [hmap_i]; exact hgt

end
end ActiveCtx

private theorem eq_true_of_not_bang {b : Bool} (h : ¬((!b) = true)) : b = true := by
  cases b <;> simp_all

private theorem lbls_disj_of_flatMap_nodup {D C : Type} :
    ∀ (ls : List (RawBlock D C)), (ls.flatMap (·.lbls)).Nodup →
      ∀ i j (hi : i < ls.length) (hj : j < ls.length), i ≠ j →
        ∀ l ∈ ls[i].lbls, l ∉ ls[j].lbls
  | [], _, _, _, hi, _, _, _, _, _ => by simp at hi
  | a :: rest, h, i, j, hi, hj, hne, l, hli, hlj => by
    simp only [List.flatMap_cons, List.nodup_append] at h
    cases i with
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
        exact lbls_disj_of_flatMap_nodup rest h.2.1 i' j' (by simpa using hi) (by simpa using hj)
          (fun he => hne (congrArg Nat.succ he)) l hli hlj

/-- Constructive `LayoutIndexMap` for `layoutDirs ops origCode`. -/
theorem layoutDirs_indexMap {D C : Type} {ops : LayoutOps D C} (hlaw : LayoutOpsLaw ops)
    (origCode : List D) :
    LayoutIndexMap ops origCode (layoutDirs ops origCode) := by
  constructor
  unfold layoutDirs
  by_cases hlen_big : origCode.length ≥ 2 ^ 30
  · simp [hlen_big]
  simp only [hlen_big, ↓reduceIte]
  cases origCode with
  | nil => exact Or.inl rfl
  | cons d0 rest =>
    dsimp only
    cases h0 : ops.labelOf? d0 with
    | none => exact Or.inl rfl
    | some fn =>
      dsimp only
      let orig := d0 :: rest
      let defined := collectLabels ops orig
      let rawBlocks := parseBlocksAux ops defined [] [] [] orig
      let base := freshLabelBase fn defined
      let blocksList := assignSynLabels fn base 0 rawBlocks
      let bs := blocksList.toArray
      rcases hpf : planOrderAndFlips ops bs with ⟨order, flipMask⟩
      change ((if (!orig.all ops.isRelocatable) = true then orig
               else if (!symsNodup defined) = true then orig
               else if rawBlocks.length ≤ 2 then orig
               else if (!synLabelsFresh defined blocksList) = true then orig
               else if (!blocksTermsValid bs) = true then orig
               else if (!checkPerm ops bs order) = true then orig
               else emitPerm ops bs order flipMask) = orig) ∨ _
      by_cases hrel_neg : (!orig.all ops.isRelocatable) = true
      · exact Or.inl (by simp only [hrel_neg, ↓reduceIte])
      by_cases hnd_neg : (!symsNodup defined) = true
      · exact Or.inl
          (by simp only [Bool.eq_false_iff.mpr hrel_neg, hnd_neg, Bool.false_eq_true, ↓reduceIte])
      by_cases hgt_neg : rawBlocks.length ≤ 2
      · exact Or.inl (by simp only [Bool.eq_false_iff.mpr hrel_neg, Bool.eq_false_iff.mpr hnd_neg,
          hgt_neg, Bool.false_eq_true, ↓reduceIte])
      by_cases hfresh_neg : (!synLabelsFresh defined blocksList) = true
      · exact Or.inl (by simp only [Bool.eq_false_iff.mpr hrel_neg, Bool.eq_false_iff.mpr hnd_neg,
          hgt_neg, hfresh_neg, Bool.false_eq_true, ↓reduceIte])
      by_cases htv_neg : (!blocksTermsValid bs) = true
      · exact Or.inl (by simp only [Bool.eq_false_iff.mpr hrel_neg, Bool.eq_false_iff.mpr hnd_neg,
          hgt_neg, Bool.eq_false_iff.mpr hfresh_neg, htv_neg, Bool.false_eq_true, ↓reduceIte])
      by_cases hcp_neg : (!checkPerm ops bs order) = true
      · exact Or.inl (by simp only [Bool.eq_false_iff.mpr hrel_neg, Bool.eq_false_iff.mpr hnd_neg,
          hgt_neg, Bool.eq_false_iff.mpr hfresh_neg, Bool.eq_false_iff.mpr htv_neg,
          hcp_neg, Bool.false_eq_true, ↓reduceIte])
      have hout_eq :
          (if (!orig.all ops.isRelocatable) = true then orig
           else if (!symsNodup defined) = true then orig
           else if rawBlocks.length ≤ 2 then orig
           else if (!synLabelsFresh defined blocksList) = true then orig
           else if (!blocksTermsValid bs) = true then orig
           else if (!checkPerm ops bs order) = true then orig
           else emitPerm ops bs order flipMask) = emitPerm ops bs order flipMask := by
        simp only [Bool.eq_false_iff.mpr hrel_neg, Bool.eq_false_iff.mpr hnd_neg, hgt_neg,
          Bool.eq_false_iff.mpr hfresh_neg, Bool.eq_false_iff.mpr htv_neg,
          Bool.eq_false_iff.mpr hcp_neg, Bool.false_eq_true, ↓reduceIte]
      rw [hout_eq]
      right
      have hlen_lt : orig.length < 2 ^ 30 := Nat.lt_of_not_le hlen_big
      have hrel := eq_true_of_not_bang hrel_neg
      have hnd_b := eq_true_of_not_bang hnd_neg
      have hfresh := eq_true_of_not_bang hfresh_neg
      have hcp := eq_true_of_not_bang hcp_neg
      have ⟨hrecRaw, hcleanRaw, hnfRaw, hsynNoneRaw⟩ :=
        parseBlocksAux_props hlaw defined orig.length orig (Nat.le_refl _)
          [] [] [] (by simp) (by simp) (by simp) (by simp)
      simp only [List.reverse_nil, List.flatMap_nil, List.map_nil, List.nil_append] at hrecRaw
      have hposRaw : ∀ b ∈ rawBlocks, 0 < (b.origDirs ops).length :=
        parseBlocksAux_origDirs_pos defined orig.length orig (Nat.le_refl _) [] [] [] (by simp)
      have hrec : bs.toList.flatMap (RawBlock.origDirs ops) = orig := by
        change blocksList.flatMap (RawBlock.origDirs ops) = orig
        rw [assignSynLabels_origDirs, hrecRaw]
      have hlbls_eq : bs.toList.flatMap (·.lbls) = defined := by
        have h1 := collectLabels_flatMap_origDirs hlaw rawBlocks hcleanRaw
        rw [hrecRaw] at h1
        simpa [bs, blocksList, assignSynLabels_lbls] using h1.symm
      have hsyn_info : ∀ i (hi : i < bs.size) (s : Sym), bs[i].synLbl? = some s →
          s = Rega.lname fn (base + 0 + i) ∧ s ∉ defined ∧ bs[i].lbls = [] := by
        intro i hi s hs
        have hi' : i < rawBlocks.length :=
          by simpa [bs, blocksList, assignSynLabels_length] using hi
        have hfresh_i :=
          List.all_eq_true.mp hfresh bs[i] (List.getElem_mem (by simpa [bs] using hi))
        rw [hs] at hfresh_i
        simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hfresh_i
        have hget : bs[i] = blocksList[i]'(by simpa [bs] using hi) := rfl
        rw [hget, assignSynLabels_getElem fn base 0 rawBlocks i hi'] at hs ⊢
        by_cases hemp : rawBlocks[i].lbls.isEmpty = true
        · simp only [hemp, ↓reduceIte, Option.some.injEq] at hs ⊢
          exact ⟨hs.symm, hfresh_i, List.isEmpty_iff.mp hemp⟩
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hs
          rw [hsynNoneRaw rawBlocks[i] (List.getElem_mem hi')] at hs; cases hs
      simp only [checkPerm, Bool.and_eq_true, beq_iff_eq] at hcp
      rcases hcp with ⟨⟨⟨holen, _⟩, hperm⟩, hcpAux⟩
      have ⟨hlt_ord, hnd_ord, hall_ord⟩ := isPermAux_complete holen hperm
      let ctx : ActiveCtx ops := {
        hlaw, orig, defined, bs, order, flipMask, hdef_eq := rfl, hrec, hlbls_eq, holen, hlt_ord,
        hnd_ord, hall_ord, hcpAux
        hposBs := fun i hi => by
          have hi' : i < rawBlocks.length :=
            by simpa [bs, blocksList, assignSynLabels_length] using hi
          have hget : bs[i] = blocksList[i]'(by simpa [bs] using hi) := rfl
          rw [hget, assignSynLabels_getElem fn base 0 rawBlocks i hi']
          have hp := hposRaw rawBlocks[i] (List.getElem_mem hi')
          split <;> exact hp
        hcleanBs := fun i hi => by
          have hi' : i < rawBlocks.length :=
            by simpa [bs, blocksList, assignSynLabels_length] using hi
          have hget : bs[i] = blocksList[i]'(by simpa [bs] using hi) := rfl
          rw [hget, assignSynLabels_getElem fn base 0 rawBlocks i hi']
          have hci := hcleanRaw rawBlocks[i] (List.getElem_mem hi')
          split <;> exact hci
        hnfBs := fun i hi ht => by
          have hi' : i + 1 < rawBlocks.length :=
            by simpa [bs, blocksList, assignSynLabels_length] using hi
          have hi0 : i < rawBlocks.length := by omega
          have hget : bs[i] = blocksList[i]'(by simpa [bs] using Nat.lt_of_succ_lt hi) := rfl
          rw [hget, assignSynLabels_getElem fn base 0 rawBlocks i hi0] at ht ⊢
          split at ht
          · rename_i hemp; simp only [hemp, ↓reduceIte]; exact hnfRaw i hi' ht
          · rename_i hemp; simp only [hemp]; exact hnfRaw i hi' ht
        hhas_idLbl := fun i hi => by
          unfold RawBlock.idLbl RawBlock.allLbls
          cases hlb : bs[i].lbls with
          | cons l ls => cases bs[i].synLbl? <;> simp
          | nil =>
            have hi' : i < rawBlocks.length :=
              by simpa [bs, blocksList, assignSynLabels_length] using hi
            have hget : bs[i] = blocksList[i]'(by simpa [bs] using hi) := rfl
            have hrawNil : rawBlocks[i].lbls = [] := by
              rw [hget, assignSynLabels_getElem fn base 0 rawBlocks i hi'] at hlb
              split at hlb <;> exact hlb
            have hsyn : bs[i].synLbl? = some (Rega.lname fn (base + 0 + i)) := by
              rw [hget, assignSynLabels_getElem fn base 0 rawBlocks i hi']
              simp [hrawNil]
            simp [hsyn]
        hdisj_allLbls := fun i j hi hj hne l hli hlj => by
          have hdisj_lbls := lbls_disj_of_flatMap_nodup bs.toList
            (by rw [hlbls_eq]; exact (symsNodup_iff_nodup defined).mp hnd_b)
          unfold RawBlock.allLbls at hli hlj
          cases hsi : bs[i].synLbl? with
          | none =>
            rw [hsi] at hli
            cases hsj : bs[j].synLbl? with
            | none => rw [hsj] at hlj; exact hdisj_lbls i j hi hj hne l hli hlj
            | some sj =>
              rw [hsj] at hlj
              rcases List.mem_append.mp hlj with hlj1 | hlj2
              · exact hdisj_lbls i j hi hj hne l hli hlj1
              · simp only [List.mem_singleton] at hlj2
                have ⟨_, hnot, _⟩ := hsyn_info j hj sj hsj
                exact hnot (by
                  rw [← hlbls_eq, ← hlj2]
                  exact List.mem_flatMap.mpr ⟨bs[i], List.getElem_mem (by simpa using hi), hli⟩)
          | some si =>
            rw [hsi] at hli
            rcases List.mem_append.mp hli with hli1 | hli2
            · have ⟨_, _, hnil⟩ := hsyn_info i hi si hsi
              rw [hnil] at hli1; cases hli1
            · simp only [List.mem_singleton] at hli2
              cases hsj : bs[j].synLbl? with
              | none =>
                rw [hsj] at hlj
                have ⟨_, hnot, _⟩ := hsyn_info i hi si hsi
                exact hnot (by
                  rw [← hlbls_eq, ← hli2]
                  exact List.mem_flatMap.mpr ⟨bs[j], List.getElem_mem (by simpa using hj), hlj⟩)
              | some sj =>
                rw [hsj] at hlj
                rcases List.mem_append.mp hlj with hlj1 | hlj2
                · have ⟨_, _, hnil⟩ := hsyn_info j hj sj hsj
                  rw [hnil] at hlj1; cases hlj1
                · simp only [List.mem_singleton] at hlj2
                  have ⟨h1, _, _⟩ := hsyn_info i hi si hsi
                  have ⟨h2, _, _⟩ := hsyn_info j hj sj hsj
                  have hss : si = sj := hli2.symm.trans hlj2
                  rw [← hss] at h2
                  exact hne (by have := Rega.lname_inj (h1.symm.trans h2); omega)
      }
      have hnc : emitPerm ops bs order flipMask = ctx.newCode := rfl
      rw [hnc]
      exact ⟨ctx.mapIdx, ctx.mapIdx_le, ctx.mapIdx_end,
        ctx.p1_label, ctx.p2_body, ctx.p3_jmp, ctx.p4_cond,
        fun d hd => List.all_eq_true.mp hrel d hd, hlen_lt⟩

end BlockLayout
end LeanQbe.T
