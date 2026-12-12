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
      rw [parseBlocksAux_nil] at hb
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
      rw [parseBlocksAux_cons] at hb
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

/-- Bundled invariants of an active `layoutDirs` invocation (generalized over `DedupValid`). -/
structure ActiveCtx {D C : Type} (ops : LayoutOps D C) where
  hlaw : LayoutOpsLaw ops
  orig : List D
  defined : List Sym
  bs : Array (RawBlock D C)
  rep : Array Nat
  keptOrder : List Nat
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
  hdv : DedupValid ops bs rep keptOrder

namespace ActiveCtx

section
variable {D C : Type} {ops : LayoutOps D C} (ctx : ActiveCtx ops)
include ctx

private def repOf (bid : Nat) : Nat :=
  repAt ctx.rep bid

private def mla : Array (List Sym) × Array (List Sym) × Array (List Sym) :=
  buildMergedLabelArrays ctx.bs ctx.rep

private def ct : List (Nat × List D) × List Sym :=
  collectTermsDedup ops ctx.bs ctx.mla.2.2 ctx.flipMask ctx.keptOrder

private def flipOf (bid : Nat) : Bool :=
  ctx.flipMask != 0 && inBitMask ctx.flipMask bid

private def emitFn : Nat × List D → List D :=
  fun (c, td) => emitOneBlockDedup ops ctx.bs ctx.mla.1 ctx.mla.2.1 ctx.ct.2 c td

private def newCode : List D :=
  ctx.ct.1.flatMap ctx.emitFn

private def hdrLbls (c : Nat) : List Sym :=
  ctx.mla.1[c]! ++ (ctx.mla.2.1[c]!).filter (ctx.ct.2.contains ·)

private def entryNew (c : Nat) : Nat :=
  prefixLen ctx.emitFn ctx.ct.1 (posInOrder ctx.keptOrder c)

private def bodyStartNew (c : Nat) : Nat :=
  ctx.entryNew c + (ctx.hdrLbls c).length

private def termStartNew (c : Nat) : Nat :=
  ctx.bodyStartNew c + ctx.bs[c]!.body.length

private def nextLblsOf (c : Nat) : List Sym :=
  match ctx.keptOrder[posInOrder ctx.keptOrder c + 1]? with
  | some nxt => if h : nxt < ctx.mla.2.2.size then ctx.mla.2.2[nxt] else []
  | none => []

private def mapIdx (i : Nat) : Nat :=
  if i ≥ ctx.orig.length then ctx.newCode.length
  else
    let p := findBlock (RawBlock.origDirs ops) ctx.bs.toList i
    if hbid : p.1 < ctx.bs.size then
      let b := ctx.bs[p.1]
      let c := ctx.repOf p.1
      let L := b.lbls.length
      let B := b.body.length
      if hL : p.2 < L then
        ctx.entryNew c + (ctx.mla.1[c]!).idxOf b.lbls[p.2]
      else if p.2 < L + B then
        ctx.bodyStartNew c + (p.2 - L)
      else
        let toff := p.2 - (L + B)
        if p.1 == c then
          match b.term with
          | .condJmp _ tgt fall =>
            if toff == 0 then ctx.termStartNew c
            else
              let nextLbls := ctx.nextLblsOf c
              if nextLbls.contains fall then ctx.termStartNew c + 1
              else if nextLbls.contains tgt then
                ctx.entryNew (ctx.repOf (findBidOfLabel ctx.bs fall))
              else if ctx.flipOf c then
                ctx.entryNew (ctx.repOf (findBidOfLabel ctx.bs fall))
              else ctx.termStartNew c + 1
          | _ => ctx.termStartNew c
        else
          match b.term with
          | .jmp t1 =>
            match ctx.bs[c]!.term with
            | .jmp t2 =>
              if t1 == t2 then ctx.termStartNew c
              else ctx.entryNew (ctx.repOf (findBidOfLabel ctx.bs t1))
            | _ => ctx.entryNew (ctx.repOf (findBidOfLabel ctx.bs t1))
          | _ => ctx.termStartNew c
    else ctx.newCode.length

private theorem repOf_lt {bid : Nat} (hbid : bid < ctx.bs.size) :
    ctx.repOf bid < ctx.bs.size :=
  ctx.hdv.rep_lt bid hbid

private theorem repOf_can {bid : Nat} (hbid : bid < ctx.bs.size) :
    ctx.repOf (ctx.repOf bid) = ctx.repOf bid :=
  ctx.hdv.rep_idem bid hbid

private theorem body_eq_rep {bid : Nat} (hbid : bid < ctx.bs.size) :
    ctx.bs[bid].body = (ctx.bs[ctx.repOf bid]'(ctx.repOf_lt hbid)).body := by
  by_cases heq : ctx.repOf bid = bid
  · congr 1; simp [heq]
  · exact (ctx.hdv.merged bid hbid heq).2.2.2.2.1

private theorem newBlock_eq (c : Nat) (hc : c < ctx.bs.size) (hcan : ctx.repOf c = c) :
    let pos := posInOrder ctx.keptOrder c
    ∃ hpos : pos < ctx.keptOrder.length,
      ctx.keptOrder[pos] = c ∧
      let er := emitTermWithRefs ops ctx.bs c (ctx.nextLblsOf c) ctx.flipMask
      let blkDirs := (ctx.hdrLbls c).map ops.mkLabel ++ ctx.bs[c].body ++ er.1
      ctx.emitFn (ctx.ct.1[pos]'(by rw [ct, collectTermsDedup_length]; exact hpos)) = blkDirs ∧
      (∀ r ∈ er.2, r ∈ ctx.ct.2) ∧
      (∀ off < blkDirs.length, ctx.newCode[ctx.entryNew c + off]? = blkDirs[off]?) ∧
      ctx.entryNew c + blkDirs.length = prefixLen ctx.emitFn ctx.ct.1 (pos + 1) := by
  have ⟨hpos, hord⟩ := posInOrder_spec (ctx.hdv.canon_in_kept c hc hcan)
  have ⟨hct_get, hrefs⟩ :=
    collectTermsDedup_getElem ops ctx.bs ctx.mla.2.2 ctx.flipMask ctx.keptOrder
      (posInOrder ctx.keptOrder c) hpos
  rw [hord] at hct_get hrefs
  have hpos_ct : posInOrder ctx.keptOrder c < ctx.ct.1.length := by
    rw [ct, collectTermsDedup_length]; exact hpos
  have ho : c < ctx.mla.1.size := by rw [mla, mergedOrigArr_size]; exact hc
  have hs : c < ctx.mla.2.1.size := by rw [mla, mergedSynArr_size]; exact hc
  have heq_em : ctx.emitFn (ctx.ct.1[posInOrder ctx.keptOrder c]'hpos_ct) =
      (ctx.hdrLbls c).map ops.mkLabel ++ ctx.bs[c].body ++
        (emitTermWithRefs ops ctx.bs c (ctx.nextLblsOf c) ctx.flipMask).1 := by
    have hct_eq : ctx.ct.1[posInOrder ctx.keptOrder c]'hpos_ct =
        (c, (emitTermWithRefs ops ctx.bs c (ctx.nextLblsOf c) ctx.flipMask).1) := hct_get
    rw [hct_eq]
    unfold emitFn emitOneBlockDedup hdrLbls
    simp only [hc, ho, hs, ↓reduceDIte]
    rw [getElem!_pos ctx.mla.1 c ho, getElem!_pos ctx.mla.2.1 c hs]
  refine ⟨hpos, hord, heq_em, ?_, ?_, ?_⟩
  · intro r hr; exact hrefs r hr
  · intro off hoff
    have hf := flatMap_getElem?_of_block ctx.emitFn ctx.ct.1 (posInOrder ctx.keptOrder c) hpos_ct
      off (by rw [heq_em]; exact hoff)
    rwa [heq_em] at hf
  · have hps := prefixLen_succ ctx.emitFn ctx.ct.1 (posInOrder ctx.keptOrder c) hpos_ct
    rw [heq_em] at hps; exact hps.symm

private theorem get_newCode_hdr (c : Nat) (hc : c < ctx.bs.size) (hcan : ctx.repOf c = c)
    (off : Nat) (hoff : off < (ctx.hdrLbls c).length) :
    ctx.newCode[ctx.entryNew c + off]? = some (ops.mkLabel (ctx.hdrLbls c)[off]) := by
  obtain ⟨_, _, _, _, hgetN, _⟩ := ctx.newBlock_eq c hc hcan
  rw [hgetN off (by simp only [List.length_append, List.length_map]; omega),
      List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
      List.getElem?_append_left (by simp only [List.length_map]; omega),
      List.getElem?_map, List.getElem?_eq_getElem hoff]
  rfl

private theorem get_newCode_body (c : Nat) (hc : c < ctx.bs.size) (hcan : ctx.repOf c = c)
    (off : Nat) (hoff : off < ctx.bs[c].body.length) :
    ctx.newCode[ctx.bodyStartNew c + off]? = some ctx.bs[c].body[off] := by
  obtain ⟨_, _, _, _, hgetN, _⟩ := ctx.newBlock_eq c hc hcan
  let offN := (ctx.hdrLbls c).length + off
  rw [show ctx.bodyStartNew c + off = ctx.entryNew c + offN by simp [bodyStartNew, offN]; omega,
      hgetN offN (by simp only [List.length_append, List.length_map, offN]; omega),
      List.getElem?_append_left (by simp only [List.length_append, List.length_map, offN]; omega),
      List.getElem?_append_right (by simp only [List.length_map, offN]; omega)]
  have hsub : offN - (ctx.hdrLbls c).length = off := by omega
  simp only [List.length_map, hsub, List.getElem?_eq_getElem hoff]

private theorem get_newCode_term (c : Nat) (hc : c < ctx.bs.size) (hcan : ctx.repOf c = c)
    (off : Nat)
    (hoff : off < (emitTermWithRefs ops ctx.bs c (ctx.nextLblsOf c) ctx.flipMask).1.length) :
    ctx.newCode[ctx.termStartNew c + off]? =
      (emitTermWithRefs ops ctx.bs c (ctx.nextLblsOf c) ctx.flipMask).1[off]? := by
  obtain ⟨_, _, _, _, hgetN, _⟩ := ctx.newBlock_eq c hc hcan
  have htn : ctx.termStartNew c = ctx.bodyStartNew c + ctx.bs[c].body.length := by
    simp [termStartNew, getElem!_pos ctx.bs c hc]
  let offN := (ctx.hdrLbls c).length + ctx.bs[c].body.length + off
  rw [show ctx.termStartNew c + off = ctx.entryNew c + offN by
        simp [htn, bodyStartNew, offN]; omega,
      hgetN offN (by simp only [List.length_append, List.length_map, offN]; omega),
      List.getElem?_append_right (by
        simp only [List.length_append, List.length_map, offN]; omega)]
  have hsub : offN - ((ctx.hdrLbls c).length + ctx.bs[c].body.length) = off := by omega
  simp only [List.length_append, List.length_map, hsub]

private theorem end_newCode_block (c : Nat) (hc : c < ctx.bs.size) (hcan : ctx.repOf c = c) :
    ctx.termStartNew c +
        (emitTermWithRefs ops ctx.bs c (ctx.nextLblsOf c) ctx.flipMask).1.length =
      prefixLen ctx.emitFn ctx.ct.1 (posInOrder ctx.keptOrder c + 1) := by
  obtain ⟨_, _, _, _, _, hend⟩ := ctx.newBlock_eq c hc hcan
  have htn : ctx.termStartNew c = ctx.bodyStartNew c + ctx.bs[c].body.length := by
    simp [termStartNew, getElem!_pos ctx.bs c hc]
  simp only [List.length_append, List.length_map] at hend
  simp only [htn, bodyStartNew]
  omega

private theorem allLbls_block (c : Nat) (hc : c < ctx.bs.size) (hcan : ctx.repOf c = c)
    (a b : Nat) (ha : ctx.entryNew c ≤ a) (hab : a ≤ b) (hb : b ≤ ctx.bodyStartNew c) :
    AllLabelsBetween ops ctx.newCode a b := by
  refine ⟨hab, fun j hja hjb => ?_⟩
  let off := j - ctx.entryNew c
  have hj_eq : j = ctx.entryNew c + off := by omega
  have hoff_lt : off < (ctx.hdrLbls c).length := by simp only [bodyStartNew] at hb; omega
  rw [hj_eq, ctx.get_newCode_hdr c hc hcan off hoff_lt]
  exact ⟨(ctx.hdrLbls c)[off], rfl⟩

private theorem sameAddr_block (c : Nat) (hc : c < ctx.bs.size) (hcan : ctx.repOf c = c)
    (a b : Nat) (ha1 : ctx.entryNew c ≤ a) (ha2 : a ≤ ctx.bodyStartNew c)
    (hb1 : ctx.entryNew c ≤ b) (hb2 : b ≤ ctx.bodyStartNew c) :
    SameAddrByLabels ops ctx.newCode a b :=
  if hab : a ≤ b then Or.inl (ctx.allLbls_block c hc hcan a b ha1 hab hb2)
  else Or.inr (ctx.allLbls_block c hc hcan b a hb1 (Nat.le_of_lt (Nat.lt_of_not_le hab)) ha2)

private theorem orig_lbl_mem_mla (bid : Nat) (hbid : bid < ctx.bs.size) (l : Sym)
    (hl : l ∈ ctx.bs[bid].lbls) :
    l ∈ ctx.mla.1[ctx.repOf bid]! := by
  let c := ctx.repOf bid
  have hc : c < ctx.bs.size := ctx.repOf_lt hbid
  have hcan : ctx.repOf c = c := ctx.repOf_can hbid
  have ho : c < ctx.mla.1.size := by rw [mla, mergedOrigArr_size]; exact hc
  rw [getElem!_pos ctx.mla.1 c ho]
  exact (mergedOrigArr_mem_iff ctx.hdv.rep_size hc hcan l).mpr ⟨bid, hbid, rfl, hl⟩

private theorem label_at_rep (bid : Nat) (hbid : bid < ctx.bs.size) (l : Sym)
    (hl : l ∈ ctx.bs[bid].lbls ∨ (ctx.bs[bid].synLbl? = some l ∧ l ∈ ctx.ct.2)) :
    ∃ jl, ctx.entryNew (ctx.repOf bid) ≤ jl ∧ jl < ctx.bodyStartNew (ctx.repOf bid) ∧
      ctx.newCode[jl]? = some (ops.mkLabel l) := by
  let c := ctx.repOf bid
  have hc : c < ctx.bs.size := ctx.repOf_lt hbid
  have hcan : ctx.repOf c = c := ctx.repOf_can hbid
  have hmem_hdr : l ∈ ctx.hdrLbls c := by
    unfold hdrLbls
    rw [List.mem_append]
    rcases hl with hl_orig | ⟨hsyn, href⟩
    · exact Or.inl (ctx.orig_lbl_mem_mla bid hbid l hl_orig)
    · right
      rw [List.mem_filter]
      have hs : c < ctx.mla.2.1.size := by rw [mla, mergedSynArr_size]; exact hc
      rw [getElem!_pos ctx.mla.2.1 c hs]
      exact ⟨(mergedSynArr_mem_iff ctx.hdv.rep_size hc hcan l).mpr ⟨bid, hbid, rfl, hsyn⟩,
        by simpa [List.contains_eq_mem] using href⟩
  obtain ⟨off, hoff, hget⟩ := List.getElem_of_mem hmem_hdr
  have hlt_bn : ctx.entryNew c + off < ctx.bodyStartNew c := by
    unfold bodyStartNew; omega
  refine ⟨ctx.entryNew c + off, Nat.le_add_right _ _, hlt_bn, ?_⟩
  rw [ctx.get_newCode_hdr c hc hcan off hoff, hget]

private theorem mapIdx_lbl {i bid off : Nat} (hlt : i < ctx.orig.length)
    (hfb : findBlock (RawBlock.origDirs ops) ctx.bs.toList i = (bid, off))
    (hbid : bid < ctx.bs.size) (hL : off < ctx.bs[bid].lbls.length) :
    ctx.mapIdx i =
      ctx.entryNew (ctx.repOf bid) + (ctx.mla.1[ctx.repOf bid]!).idxOf ctx.bs[bid].lbls[off] := by
  have hnge : ¬(i ≥ ctx.orig.length) := by omega
  unfold mapIdx
  simp only [hnge, ↓reduceIte, hfb, hbid, hL, ↓reduceDIte]

private theorem mapIdx_body {i bid off : Nat} (hlt : i < ctx.orig.length)
    (hfb : findBlock (RawBlock.origDirs ops) ctx.bs.toList i = (bid, off))
    (hbid : bid < ctx.bs.size) (hgeL : ctx.bs[bid].lbls.length ≤ off)
    (hB : off < ctx.bs[bid].lbls.length + ctx.bs[bid].body.length) :
    ctx.mapIdx i = ctx.bodyStartNew (ctx.repOf bid) + (off - ctx.bs[bid].lbls.length) := by
  have hnge : ¬(i ≥ ctx.orig.length) := by omega
  have hnotL : ¬(off < ctx.bs[bid].lbls.length) := by omega
  unfold mapIdx
  simp only [hnge, ↓reduceIte, hfb, hbid, hnotL, ↓reduceDIte, hB]

private theorem mapIdx_term0_kept {i c off : Nat} (hlt : i < ctx.orig.length)
    (hfb : findBlock (RawBlock.origDirs ops) ctx.bs.toList i = (c, off))
    (hc : c < ctx.bs.size) (hcan : ctx.repOf c = c)
    (hoff : off = ctx.bs[c].lbls.length + ctx.bs[c].body.length) :
    ctx.mapIdx i = ctx.termStartNew c := by
  have hnge : ¬(i ≥ ctx.orig.length) := by omega
  have hnotL : ¬(off < ctx.bs[c].lbls.length) := by omega
  have hnotLB : ¬(off < ctx.bs[c].lbls.length + ctx.bs[c].body.length) := by omega
  unfold mapIdx
  simp only [hnge, ↓reduceIte, hfb, hc, hnotL, ↓reduceDIte, hnotLB, hcan]
  cases ctx.bs[c].term <;> simp only [hoff, Nat.sub_self, beq_self_eq_true, ↓reduceIte]

private theorem mapIdx_condJmp1_kept {i c off : Nat} {cc : C} {tgt fall : Sym}
    (hlt : i < ctx.orig.length)
    (hfb : findBlock (RawBlock.origDirs ops) ctx.bs.toList i = (c, off))
    (hc : c < ctx.bs.size) (hcan : ctx.repOf c = c)
    (htm : ctx.bs[c].term = .condJmp cc tgt fall)
    (hoff : off = ctx.bs[c].lbls.length + ctx.bs[c].body.length + 1) :
    ctx.mapIdx i =
      if (ctx.nextLblsOf c).contains fall then ctx.termStartNew c + 1
      else if (ctx.nextLblsOf c).contains tgt then
        ctx.entryNew (ctx.repOf (findBidOfLabel ctx.bs fall))
      else if ctx.flipOf c then
        ctx.entryNew (ctx.repOf (findBidOfLabel ctx.bs fall))
      else ctx.termStartNew c + 1 := by
  have hnge : ¬(i ≥ ctx.orig.length) := by omega
  have hnotL : ¬(off < ctx.bs[c].lbls.length) := by omega
  have hnotLB : ¬(off < ctx.bs[c].lbls.length + ctx.bs[c].body.length) := by omega
  have hsub : off - (ctx.bs[c].lbls.length + ctx.bs[c].body.length) = 1 := by omega
  unfold mapIdx
  have h10 : (1 == 0) = false := rfl
  simp only [hnge, ↓reduceIte, hfb, hc, hnotL, ↓reduceDIte, hnotLB, hcan, htm, hsub,
    beq_self_eq_true, h10, Bool.false_eq_true]

private theorem mapIdx_end : ctx.mapIdx ctx.orig.length = ctx.newCode.length := by
  unfold mapIdx; simp

private theorem map_block_start (bid : Nat) (hbid : bid < ctx.bs.size) :
    ctx.entryNew (ctx.repOf bid) ≤
      ctx.mapIdx (prefixLen (RawBlock.origDirs ops) ctx.bs.toList bid) ∧
    ctx.mapIdx (prefixLen (RawBlock.origDirs ops) ctx.bs.toList bid) ≤
      ctx.bodyStartNew (ctx.repOf bid) := by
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
  have hc : ctx.repOf bid < ctx.bs.size := ctx.repOf_lt hbid
  by_cases hL : 0 < ctx.bs[bid].lbls.length
  · rw [ctx.mapIdx_lbl hlt_orig hfb hbid hL]
    have hmem := ctx.orig_lbl_mem_mla bid hbid ctx.bs[bid].lbls[0] (List.getElem_mem hL)
    have hidx_lt :
        (ctx.mla.1[ctx.repOf bid]!).idxOf ctx.bs[bid].lbls[0] <
          (ctx.mla.1[ctx.repOf bid]!).length :=
      List.idxOf_lt_length_of_mem hmem
    unfold bodyStartNew hdrLbls
    rw [List.length_append]
    omega
  · have hL0 : ctx.bs[bid].lbls.length = 0 := by omega
    by_cases hB : 0 < ctx.bs[bid].body.length
    · rw [ctx.mapIdx_body hlt_orig hfb hbid (by omega) (by omega)]
      simp only [Nat.zero_sub, Nat.add_zero, bodyStartNew]
      omega
    · have hB0 : ctx.bs[bid].body.length = 0 := by omega
      have hkept : ctx.repOf bid = bid := by
        by_cases heq : ctx.repOf bid = bid
        · exact heq
        · have hpos := (ctx.hdv.merged bid hbid heq).2.2.2.1
          omega
      rw [hkept, ctx.mapIdx_term0_kept hlt_orig hfb hbid hkept (by omega)]
      simp only [termStartNew, getElem!_pos ctx.bs bid hbid, hB0, Nat.add_zero, bodyStartNew]
      omega

private theorem next_eq_entry (c : Nat) (_hc : c < ctx.bs.size)
    (tgtBid : Nat) (htgt : tgtBid < ctx.bs.size) (l : Sym)
    (hl : l ∈ ctx.bs[tgtBid].allLbls) (hcont : (ctx.nextLblsOf c).contains l = true) :
    ctx.keptOrder[posInOrder ctx.keptOrder c + 1]? = some (ctx.repOf tgtBid) ∧
    prefixLen ctx.emitFn ctx.ct.1 (posInOrder ctx.keptOrder c + 1) =
      ctx.entryNew (ctx.repOf tgtBid) := by
  unfold nextLblsOf at hcont
  cases hnxt : ctx.keptOrder[posInOrder ctx.keptOrder c + 1]? with
  | none => simp [hnxt] at hcont
  | some nxt =>
    simp only [hnxt] at hcont
    have hnxt_mem : nxt ∈ ctx.keptOrder := List.mem_of_getElem? hnxt
    have hnxt_lt : nxt < ctx.bs.size := ctx.hdv.kept_lt nxt hnxt_mem
    have hnxt_can : ctx.repOf nxt = nxt := ctx.hdv.kept_canon nxt hnxt_mem
    have hnxt_all : nxt < ctx.mla.2.2.size := by rw [mla, mergedAllArr_size]; exact hnxt_lt
    simp only [hnxt_all, ↓reduceDIte, List.contains_eq_mem, decide_eq_true_eq] at hcont
    obtain ⟨m, hm, hrm, hlm⟩ :=
      (mergedAllArr_mem_iff ctx.hdv.rep_size hnxt_lt hnxt_can l).mp hcont
    have hm_eq : m = tgtBid := by
      by_cases he : m = tgtBid
      · exact he
      · exact absurd hlm (fun h => ctx.hdisj_allLbls m tgtBid hm htgt he l h hl)
    subst hm_eq
    have heq : nxt = ctx.repOf m := hrm.symm
    have hnxt' : ctx.keptOrder[posInOrder ctx.keptOrder c + 1]? = some (ctx.repOf m) := by
      rwa [← heq]
    refine ⟨congrArg some heq, ?_⟩
    have hpos_lt : posInOrder ctx.keptOrder c + 1 < ctx.keptOrder.length := by
      cases Nat.lt_or_ge (posInOrder ctx.keptOrder c + 1) ctx.keptOrder.length with
      | inl h => exact h
      | inr h => rw [List.getElem?_eq_none h] at hnxt'; cases hnxt'
    have hord_eq : ctx.keptOrder[posInOrder ctx.keptOrder c + 1] = ctx.repOf m := by
      rw [List.getElem?_eq_getElem hpos_lt] at hnxt'; exact Option.some.inj hnxt'
    have hpos_nxt : posInOrder ctx.keptOrder (ctx.repOf m) = posInOrder ctx.keptOrder c + 1 := by
      rw [← hord_eq, posInOrder_unique ctx.hdv.kept_nodup hpos_lt]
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

private theorem canon_uncond_reaches (c : Nat) (hc : c < ctx.bs.size) (hcan : ctx.repOf c = c)
    (tc : Nat) (hsp : UncondTargetSpec ctx.bs c hc tc)
    (dest : Nat) (hd1 : ctx.entryNew (ctx.repOf tc) ≤ dest)
    (hd2 : dest ≤ ctx.bodyStartNew (ctx.repOf tc)) :
    ReachesByLabelsOrJmp ops ctx.newCode (ctx.termStartNew c) dest := by
  obtain ⟨_, _, _, hrefs, _, _⟩ := ctx.newBlock_eq c hc hcan
  have hend := ctx.end_newCode_block c hc hcan
  rcases hsp with ⟨htc, hkind⟩
  have hrt_lt : ctx.repOf tc < ctx.bs.size := ctx.repOf_lt htc
  have hrt_can : ctx.repOf (ctx.repOf tc) = ctx.repOf tc := ctx.repOf_can htc
  rcases hkind with ⟨lbl, htm, hlbl_all⟩ | ⟨htm, htc_eq⟩
  · have hlbl_def : lbl ∈ ctx.defined := by
      have hcl := (ctx.hcleanBs c hc).2; rw [htm] at hcl; exact hcl
    obtain ⟨t', ht', hlbl_t'⟩ := ctx.def_in_bs lbl hlbl_def
    have ht'_eq : t' = tc := by
      by_cases he : t' = tc
      · exact he
      · have hall' : lbl ∈ ctx.bs[t'].allLbls := by
          unfold RawBlock.allLbls; cases ctx.bs[t'].synLbl? <;> simp [hlbl_t']
        exact absurd hall' (fun h => ctx.hdisj_allLbls t' tc ht' htc he lbl h hlbl_all)
    subst ht'_eq
    by_cases hcont : (ctx.nextLblsOf c).contains lbl = true
    · have ⟨_, hent_eq⟩ := ctx.next_eq_entry c hc t' ht' lbl hlbl_all hcont
      have hterm_nil :
          (emitTermWithRefs ops ctx.bs c (ctx.nextLblsOf c) ctx.flipMask).1 = [] := by
        simp only [emitTermWithRefs, hc, ↓reduceDIte, htm, hcont, ↓reduceIte]
      rw [hterm_nil, List.length_nil, Nat.add_zero] at hend
      have hts_eq : ctx.termStartNew c = ctx.entryNew (ctx.repOf t') := hend.trans hent_eq
      exact Or.inl (hts_eq ▸ ctx.sameAddr_block (ctx.repOf t') hrt_lt hrt_can _ _ (Nat.le_refl _)
        (by simp [bodyStartNew]) hd1 hd2)
    · have hcf : (ctx.nextLblsOf c).contains lbl = false := Bool.eq_false_iff.mpr hcont
      have hterm_jmp :
          (emitTermWithRefs ops ctx.bs c (ctx.nextLblsOf c) ctx.flipMask).1 = [ops.mkJmp lbl] := by
        simp only [emitTermWithRefs, hc, ↓reduceDIte, htm, hcf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨jl, hjl_lo, hjl_hi, hjl_get⟩ := ctx.label_at_rep t' ht' lbl (Or.inl hlbl_t')
      refine Or.inr ⟨ctx.termStartNew c, lbl, SameAddrByLabels.refl ops ctx.newCode _, ?_,
        jl, hjl_get, ctx.sameAddr_block (ctx.repOf t') hrt_lt hrt_can jl dest hjl_lo
          (Nat.le_of_lt hjl_hi) hd1 hd2⟩
      have hgt := ctx.get_newCode_term c hc hcan 0 (by rw [hterm_jmp]; simp)
      rwa [Nat.add_zero, hterm_jmp] at hgt
  · subst htc_eq
    let fl := ctx.bs[c + 1].idLbl
    by_cases hcont : (ctx.nextLblsOf c).contains fl = true
    · have ⟨_, hent_eq⟩ :=
        ctx.next_eq_entry c hc (c + 1) htc fl (ctx.hhas_idLbl (c + 1) htc) hcont
      have hterm_nil :
          (emitTermWithRefs ops ctx.bs c (ctx.nextLblsOf c) ctx.flipMask).1 = [] := by
        simp only [emitTermWithRefs, hc, ↓reduceDIte, htm, htc, fl, hcont, ↓reduceIte]
      rw [hterm_nil, List.length_nil, Nat.add_zero] at hend
      have hts_eq : ctx.termStartNew c = ctx.entryNew (ctx.repOf (c + 1)) := hend.trans hent_eq
      exact Or.inl (hts_eq ▸ ctx.sameAddr_block (ctx.repOf (c + 1)) hrt_lt hrt_can _ _
        (Nat.le_refl _) (by simp [bodyStartNew]) hd1 hd2)
    · have hcf : (ctx.nextLblsOf c).contains ctx.bs[c + 1].idLbl = false :=
        Bool.eq_false_iff.mpr hcont
      have hterm_jmp :
          (emitTermWithRefs ops ctx.bs c (ctx.nextLblsOf c) ctx.flipMask).1 = [ops.mkJmp fl] := by
        simp only [emitTermWithRefs, hc, ↓reduceDIte, htm, htc, hcf, Bool.false_eq_true,
          ↓reduceIte, fl]
      have href_fl : fl ∈ ctx.ct.2 := by
        apply hrefs
        simp only [emitTermWithRefs, hc, ↓reduceDIte, htm, htc, hcf, Bool.false_eq_true,
          ↓reduceIte, fl, List.mem_singleton]
      obtain ⟨jl, hjl_lo, hjl_hi, hjl_get⟩ :=
        ctx.label_at_rep (c + 1) htc fl (ctx.idLbl_pres (c + 1) htc href_fl)
      refine Or.inr ⟨ctx.termStartNew c, fl, SameAddrByLabels.refl ops ctx.newCode _, ?_,
        jl, hjl_get, ctx.sameAddr_block (ctx.repOf (c + 1)) hrt_lt hrt_can jl dest hjl_lo
          (Nat.le_of_lt hjl_hi) hd1 hd2⟩
      have hgt := ctx.get_newCode_term c hc hcan 0 (by rw [hterm_jmp]; simp)
      rwa [Nat.add_zero, hterm_jmp] at hgt

private theorem mapIdx_le (i : Nat) (_hi : i ≤ ctx.orig.length) :
    ctx.mapIdx i ≤ ctx.newCode.length := by
  by_cases hge : i ≥ ctx.orig.length
  · simp [mapIdx, hge]
  · have hlt : i < ctx.orig.length := by omega
    have ⟨hbid, hoff, _⟩ :=
      findBlock_spec (RawBlock.origDirs ops) ctx.bs.toList i (by rw [ctx.hrec]; exact hlt)
    let p := findBlock (RawBlock.origDirs ops) ctx.bs.toList i
    have hbid' : p.1 < ctx.bs.size := by simpa [p] using hbid
    have hc : ctx.repOf p.1 < ctx.bs.size := ctx.repOf_lt hbid'
    have hcan : ctx.repOf (ctx.repOf p.1) = ctx.repOf p.1 := ctx.repOf_can hbid'
    have hend := ctx.end_newCode_block (ctx.repOf p.1) hc hcan
    have hle_end :
        prefixLen ctx.emitFn ctx.ct.1 (posInOrder ctx.keptOrder (ctx.repOf p.1) + 1) ≤
          ctx.newCode.length :=
      prefixLen_le ctx.emitFn ctx.ct.1 _
    have htn :
        ctx.termStartNew (ctx.repOf p.1) =
          ctx.bodyStartNew (ctx.repOf p.1) + ctx.bs[ctx.repOf p.1].body.length := by
      simp [termStartNew, getElem!_pos ctx.bs (ctx.repOf p.1) hc]
    have hbody_len : ctx.bs[p.1].body.length = ctx.bs[ctx.repOf p.1].body.length :=
      congrArg List.length (ctx.body_eq_rep hbid')
    have hfb : findBlock (RawBlock.origDirs ops) ctx.bs.toList i = (p.1, p.2) := rfl
    by_cases hL : p.2 < ctx.bs[p.1].lbls.length
    · rw [ctx.mapIdx_lbl hlt hfb hbid' hL]
      have hmem := ctx.orig_lbl_mem_mla p.1 hbid' ctx.bs[p.1].lbls[p.2] (List.getElem_mem hL)
      have hidx_lt :
          (ctx.mla.1[ctx.repOf p.1]!).idxOf ctx.bs[p.1].lbls[p.2] <
            (ctx.mla.1[ctx.repOf p.1]!).length :=
        List.idxOf_lt_length_of_mem hmem
      unfold bodyStartNew hdrLbls at htn
      rw [List.length_append] at htn
      omega
    · by_cases hB : p.2 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length
      · rw [ctx.mapIdx_body hlt hfb hbid' (by omega) hB]; omega
      · by_cases hkept : ctx.repOf p.1 = p.1
        · rw [hkept] at hend hle_end
          have htn_p : ctx.termStartNew p.1 = ctx.bodyStartNew p.1 + ctx.bs[p.1].body.length := by
            simp [termStartNew, getElem!_pos ctx.bs p.1 hbid']
          by_cases h0 : p.2 = ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length
          · rw [ctx.mapIdx_term0_kept hlt hfb hbid' hkept h0]; omega
          · cases htm : ctx.bs[p.1].term with
            | fallthrough _ | jmp _ | condFall _ _ =>
              have hnge : ¬(i ≥ ctx.orig.length) := by omega
              have hnotL : ¬(p.2 < ctx.bs[p.1].lbls.length) := by omega
              have hnotLB : ¬(p.2 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length) := by omega
              unfold mapIdx
              simp only [hnge, ↓reduceIte, hfb, hbid', hnotL, ↓reduceDIte, hnotLB, hkept, htm,
                beq_self_eq_true]
              omega
            | condJmp cc tgt fall =>
              have hoff2 : p.2 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length + 2 := by
                have hoff' : p.2 < (ctx.bs[p.1].origDirs ops).length := hoff
                simpa only [RawBlock.origDirs, htm, List.length_append, List.length_map,
                  List.length_cons, List.length_nil] using hoff'
              rw [ctx.mapIdx_condJmp1_kept hlt hfb hbid' hkept htm (by omega)]
              by_cases hcf : (ctx.nextLblsOf p.1).contains fall = true
              · simp only [hcf, ↓reduceIte]
                simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hcf, ↓reduceIte,
                  List.length_singleton] at hend
                omega
              · have hcff : (ctx.nextLblsOf p.1).contains fall = false := Bool.eq_false_iff.mpr hcf
                simp only [hcff, Bool.false_eq_true, ↓reduceIte]
                by_cases hct : (ctx.nextLblsOf p.1).contains tgt = true
                · simp only [hct, ↓reduceIte]; exact prefixLen_le ctx.emitFn ctx.ct.1 _
                · have hctf : (ctx.nextLblsOf p.1).contains tgt = false := Bool.eq_false_iff.mpr hct
                  simp only [hctf, Bool.false_eq_true, ↓reduceIte]
                  by_cases hflp : ctx.flipOf p.1 = true
                  · simp only [hflp, ↓reduceIte]; exact prefixLen_le ctx.emitFn ctx.ct.1 _
                  · have hflpf : ctx.flipOf p.1 = false := Bool.eq_false_iff.mpr hflp
                    simp only [hflpf, Bool.false_eq_true, ↓reduceIte]
                    simp only [flipOf] at hflpf
                    simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm,
                      hcff, hctf, hflpf, Bool.false_eq_true, ↓reduceIte, List.length_cons,
                      List.length_nil] at hend
                    omega
        · have hnge : ¬(i ≥ ctx.orig.length) := by omega
          have hnotL : ¬(p.2 < ctx.bs[p.1].lbls.length) := by omega
          have hnotLB : ¬(p.2 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length) := by omega
          have hbeq_f : (p.1 == ctx.repOf p.1) = false := beq_eq_false_iff_ne.mpr (Ne.symm hkept)
          have hts_le : ctx.termStartNew (ctx.repOf p.1) ≤ ctx.newCode.length :=
            Nat.le_trans (hend ▸ Nat.le_add_right _ _) hle_end
          unfold mapIdx
          simp only [hnge, ↓reduceIte, hfb, hbid', hnotL, ↓reduceDIte, hnotLB, hbeq_f,
            Bool.false_eq_true]
          cases ctx.bs[p.1].term with
          | jmp t1 =>
            cases (ctx.bs[ctx.repOf p.1]!).term with
            | jmp t2 =>
              dsimp only
              split
              · exact hts_le
              · exact prefixLen_le ctx.emitFn ctx.ct.1 _
            | _ => exact prefixLen_le ctx.emitFn ctx.ct.1 _
          | _ => exact hts_le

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
  have hi_p : i = prefixLen (RawBlock.origDirs ops) ctx.bs.toList p.1 + p.2 := hi_eq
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
  have hc : ctx.repOf p.1 < ctx.bs.size := ctx.repOf_lt hbid'
  have hcan : ctx.repOf (ctx.repOf p.1) = ctx.repOf p.1 := ctx.repOf_can hbid'
  have hfb : findBlock (RawBlock.origDirs ops) ctx.bs.toList i = (p.1, p.2) := rfl
  have hmap_i :
      ctx.mapIdx i = ctx.entryNew (ctx.repOf p.1) + (ctx.mla.1[ctx.repOf p.1]!).idxOf l := by
    rw [ctx.mapIdx_lbl hlt hfb hbid' hL_lt, hlbl_eq]
  have hmem_l : l ∈ ctx.mla.1[ctx.repOf p.1]! :=
    hlbl_eq ▸ ctx.orig_lbl_mem_mla p.1 hbid' _ (List.getElem_mem hL_lt)
  have hidx_lt : (ctx.mla.1[ctx.repOf p.1]!).idxOf l < (ctx.mla.1[ctx.repOf p.1]!).length :=
    List.idxOf_lt_length_of_mem hmem_l
  have hhdr_lt : (ctx.mla.1[ctx.repOf p.1]!).idxOf l < (ctx.hdrLbls (ctx.repOf p.1)).length := by
    unfold hdrLbls; rw [List.length_append]; omega
  refine ⟨?_, ?_⟩
  · rw [hmap_i, ctx.get_newCode_hdr (ctx.repOf p.1) hc hcan _ hhdr_lt]
    simp only [hdrLbls, List.getElem_append_left hidx_lt, List.getElem_idxOf hidx_lt]
  · rw [hmap_i]
    have ha2 :
        ctx.entryNew (ctx.repOf p.1) + (ctx.mla.1[ctx.repOf p.1]!).idxOf l ≤
          ctx.bodyStartNew (ctx.repOf p.1) := by
      unfold bodyStartNew; omega
    by_cases hL1 : p.2 + 1 < ctx.bs[p.1].lbls.length
    · have hlen_od : p.2 + 1 < (ctx.bs[p.1].origDirs ops).length := by
        simp only [RawBlock.origDirs, List.length_append, List.length_map]; omega
      have hi1_lt : i + 1 < ctx.orig.length := by
        rw [hi_eq, Nat.add_assoc]; exact ctx.orig_lt_of_off hbid' hlen_od
      have hfb1 : findBlock (RawBlock.origDirs ops) ctx.bs.toList (i + 1) = (p.1, p.2 + 1) := by
        rw [hi_eq, Nat.add_assoc]
        exact findBlock_of_prefixLen (RawBlock.origDirs ops) ctx.bs.toList p.1 hbid (p.2 + 1)
          hlen_od
      rw [ctx.mapIdx_lbl hi1_lt hfb1 hbid' hL1]
      have hmem1 := ctx.orig_lbl_mem_mla p.1 hbid' ctx.bs[p.1].lbls[p.2 + 1] (List.getElem_mem hL1)
      have hidx1_lt :
          (ctx.mla.1[ctx.repOf p.1]!).idxOf ctx.bs[p.1].lbls[p.2 + 1] <
            (ctx.mla.1[ctx.repOf p.1]!).length :=
        List.idxOf_lt_length_of_mem hmem1
      exact ctx.sameAddr_block (ctx.repOf p.1) hc hcan _ _ (Nat.le_add_right _ _) ha2
        (Nat.le_add_right _ _) (by unfold bodyStartNew hdrLbls; rw [List.length_append]; omega)
    · have hp2_last : p.2 + 1 = ctx.bs[p.1].lbls.length := by omega
      by_cases hmore : p.2 + 1 < (ctx.bs[p.1].origDirs ops).length
      · have hi1_lt : i + 1 < ctx.orig.length := by
          rw [hi_eq, Nat.add_assoc]; exact ctx.orig_lt_of_off hbid' hmore
        have hfb1 : findBlock (RawBlock.origDirs ops) ctx.bs.toList (i + 1) = (p.1, p.2 + 1) := by
          rw [hi_eq, Nat.add_assoc]
          exact findBlock_of_prefixLen (RawBlock.origDirs ops) ctx.bs.toList p.1 hbid (p.2 + 1)
            hmore
        have hmap_i1 : ctx.mapIdx (i + 1) = ctx.bodyStartNew (ctx.repOf p.1) := by
          by_cases hB : p.2 + 1 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length
          · rw [ctx.mapIdx_body hi1_lt hfb1 hbid' (by omega) hB, hp2_last, Nat.sub_self,
              Nat.add_zero]
          · have hB0 : ctx.bs[p.1].body.length = 0 := by omega
            have hkept : ctx.repOf p.1 = p.1 := by
              by_cases heq : ctx.repOf p.1 = p.1
              · exact heq
              · have := (ctx.hdv.merged p.1 hbid' heq).2.2.2.1; omega
            rw [hkept, ctx.mapIdx_term0_kept hi1_lt hfb1 hbid' hkept (by omega)]
            simp [termStartNew, getElem!_pos ctx.bs p.1 hbid', hB0]
        rw [hmap_i1]
        exact ctx.sameAddr_block (ctx.repOf p.1) hc hcan _ _ (Nat.le_add_right _ _) ha2
          (by unfold bodyStartNew; omega) (Nat.le_refl _)
      · have hB0 : ctx.bs[p.1].body = [] := by
          unfold RawBlock.origDirs at hmore
          cases hbd : ctx.bs[p.1].body with
          | nil => rfl
          | cons _ _ => simp [hbd] at hmore; omega
        have hkept : ctx.repOf p.1 = p.1 := by
          by_cases heq : ctx.repOf p.1 = p.1
          · exact heq
          · have hpos := (ctx.hdv.merged p.1 hbid' heq).2.2.2.1
            rw [hB0] at hpos; simp at hpos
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
        have hlen_od : (ctx.bs[p.1].origDirs ops).length = p.2 + 1 := by
          simp only [RawBlock.origDirs, hB0, htm_fall, List.length_append, List.length_map,
            List.length_nil]; omega
        have hi_p : i = prefixLen (RawBlock.origDirs ops) ctx.bs.toList p.1 + p.2 := hi_eq
        have hi1_eq : i + 1 = ctx.orig.length := by
          have := ctx.orig_eq_len_of_last hbid' hlast_bid; omega
        have hmap_i1 : ctx.mapIdx (i + 1) = ctx.newCode.length := by simp [mapIdx, hi1_eq]
        obtain ⟨hpos, hord, _, _, _, _⟩ := ctx.newBlock_eq p.1 hbid' hkept
        have hend := ctx.end_newCode_block p.1 hbid' hkept
        have ⟨_, hcp_pos⟩ :=
          checkPermAux_at ctx.keptOrder ctx.hdv.cpAux (posInOrder ctx.keptOrder p.1) hpos
        simp only [hord, htm_fall] at hcp_pos
        have hnot_lt : ¬(p.1 + 1 < ctx.bs.size) := by omega
        simp only [hnot_lt, ↓reduceIte] at hcp_pos
        have hct_end : prefixLen ctx.emitFn ctx.ct.1 (posInOrder ctx.keptOrder p.1 + 1) =
            ctx.newCode.length := by
          rw [hcp_pos, ← collectTermsDedup_length ops ctx.bs ctx.mla.2.2 ctx.flipMask ctx.keptOrder]
          exact prefixLen_length ctx.emitFn ctx.ct.1
        have hterm_nil :
            (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 = [] := by
          simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm_fall, hnot_lt]
        have htn : ctx.termStartNew p.1 = ctx.bodyStartNew p.1 := by
          simp [termStartNew, getElem!_pos ctx.bs p.1 hbid', hB0]
        rw [hterm_nil, hct_end, htn, List.length_nil, Nat.add_zero] at hend
        rw [hkept] at ha2 ⊢
        rw [hmap_i1, ← hend]
        exact ctx.sameAddr_block p.1 hbid' hkept _ _ (Nat.le_add_right _ _)
          ha2 (by unfold bodyStartNew; omega) (Nat.le_refl _)

private theorem p2_body (i : Nat) (d : D) (hi : ctx.orig[i]? = some d)
    (hnoLab : ops.labelOf? d = none)
    (hnoJmp : ∀ l, ops.jmpOf? d = some l → ops.mkLabel l ∉ ctx.orig)
    (hnoCond : ∀ c l, ops.condOf? d = some (c, l) → ops.mkLabel l ∉ ctx.orig) :
    ctx.newCode[ctx.mapIdx i]? = some d ∧
    (ops.isNoFall d = true ∨
      ReachesByLabelsOrJmp ops ctx.newCode (ctx.mapIdx i + 1) (ctx.mapIdx (i + 1))) ∧
    (ops.isCall d = true →
      SameAddrByLabels ops ctx.newCode (ctx.mapIdx i + 1) (ctx.mapIdx (i + 1))) := by
  have hlt : i < ctx.orig.length := by
    cases Nat.lt_or_ge i ctx.orig.length with
    | inl h => exact h
    | inr h => rw [List.getElem?_eq_none h] at hi; cases hi
  have ⟨hbid, hoff, hi_eq⟩ :=
    findBlock_spec (RawBlock.origDirs ops) ctx.bs.toList i (by rw [ctx.hrec]; exact hlt)
  let p := findBlock (RawBlock.origDirs ops) ctx.bs.toList i
  have hbid' : p.1 < ctx.bs.size := by simpa [p] using hbid
  have hi_p : i = prefixLen (RawBlock.origDirs ops) ctx.bs.toList p.1 + p.2 := hi_eq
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
        rw [htm] at hmt hcl; simp only [List.mem_singleton] at hmt; rw [hmt] at hnoJmp
        exact hnoJmp tgt (ctx.hlaw.jmpOf_mkJmp tgt)
          ((collectLabels_mem_iff ctx.hlaw ctx.orig tgt).mp (ctx.hdef_eq ▸ hcl))
      | condFall cc tgt =>
        rw [htm] at hmt hcl; simp only [List.mem_singleton] at hmt; rw [hmt] at hnoCond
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
  have hc : ctx.repOf p.1 < ctx.bs.size := ctx.repOf_lt hbid'
  have hcan : ctx.repOf (ctx.repOf p.1) = ctx.repOf p.1 := ctx.repOf_can hbid'
  have hbody_eq : ctx.bs[p.1].body = ctx.bs[ctx.repOf p.1].body := ctx.body_eq_rep hbid'
  have hboff_c : p.2 - ctx.bs[p.1].lbls.length < ctx.bs[ctx.repOf p.1].body.length := by
    rw [← hbody_eq]; exact hboff_lt
  have hfb : findBlock (RawBlock.origDirs ops) ctx.bs.toList i = (p.1, p.2) := rfl
  have hmap_i :
      ctx.mapIdx i = ctx.bodyStartNew (ctx.repOf p.1) + (p.2 - ctx.bs[p.1].lbls.length) :=
    ctx.mapIdx_body hlt hfb hbid' hgeL hltLB
  have htn :
      ctx.termStartNew (ctx.repOf p.1) =
        ctx.bodyStartNew (ctx.repOf p.1) + ctx.bs[ctx.repOf p.1].body.length := by
    simp [termStartNew, getElem!_pos ctx.bs (ctx.repOf p.1) hc]
  have hget_new : ctx.newCode[ctx.mapIdx i]? = some d := by
    rw [hmap_i, ctx.get_newCode_body (ctx.repOf p.1) hc hcan _ hboff_c]
    congr 1; rw [← hd_eq]; simp [hbody_eq]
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
    have hmi1_eq : ctx.mapIdx i + 1 = ctx.termStartNew (ctx.repOf p.1) := by
      have hlen_eq : ctx.bs[p.1].body.length = ctx.bs[ctx.repOf p.1].body.length :=
        congrArg List.length hbody_eq
      omega
    have hEC_of_call :
        ops.isCall d = true → blockEndsInCall ops ctx.bs[p.1] = true := fun hcall => by
      unfold blockEndsInCall
      rw [List.getLast?_eq_getElem?]
      have hidx : ctx.bs[p.1].body.length - 1 = p.2 - ctx.bs[p.1].lbls.length := by omega
      rw [hidx, List.getElem?_eq_getElem hboff_lt, hd_eq]; exact hcall
    by_cases hkept : ctx.repOf p.1 = p.1
    · rw [hkept] at hmi1_eq
      obtain ⟨hpos, hord, _, _, _, _⟩ := ctx.newBlock_eq p.1 hbid' hkept
      have hend := ctx.end_newCode_block p.1 hbid' hkept
      cases htm : ctx.bs[p.1].term with
      | fallthrough nf =>
        cases nf with
        | true =>
          have hcl := (ctx.hcleanBs p.1 hbid').2; rw [htm] at hcl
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
              ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length := by simp [RawBlock.origDirs, htm]
          by_cases hnextBid : p.1 + 1 < ctx.bs.size
          · have hi1_eq : i + 1 = prefixLen (RawBlock.origDirs ops) ctx.bs.toList (p.1 + 1) := by
              have := ctx.orig_next_block_start hbid'; omega
            have ⟨hlo1, hhi1⟩ := ctx.map_block_start (p.1 + 1) hnextBid
            refine ⟨hget_new, Or.inr (hmi1_eq ▸ hi1_eq ▸ ctx.canon_uncond_reaches p.1 hbid' hkept
              (p.1 + 1) ⟨hnextBid, Or.inr ⟨htm, rfl⟩⟩ _ hlo1 hhi1), fun hcall => ?_⟩
            have hEC := hEC_of_call hcall
            have ⟨_, hcp_pos⟩ :=
              checkPermAux_at ctx.keptOrder ctx.hdv.cpAux (posInOrder ctx.keptOrder p.1) hpos
            simp only [hord, htm, hnextBid, ↓reduceIte] at hcp_pos
            have hord_nxt := hcp_pos hEC
            have hnxt_mem : p.1 + 1 ∈ ctx.keptOrder := List.mem_of_getElem? hord_nxt
            have hnxt_can : ctx.repOf (p.1 + 1) = p.1 + 1 := ctx.hdv.kept_canon (p.1 + 1) hnxt_mem
            let fl := ctx.bs[p.1 + 1].idLbl
            have hcont : (ctx.nextLblsOf p.1).contains fl = true := by
              have hall_sz : p.1 + 1 < ctx.mla.2.2.size := by
                rw [mla, mergedAllArr_size]; exact hnextBid
              simp only [nextLblsOf, hord_nxt, hall_sz, ↓reduceDIte, List.contains_eq_mem,
                decide_eq_true_eq]
              exact (mergedAllArr_mem_iff ctx.hdv.rep_size hnextBid hnxt_can fl).mpr
                ⟨p.1 + 1, hnextBid, hnxt_can, ctx.hhas_idLbl (p.1 + 1) hnextBid⟩
            have ⟨_, hent_eq⟩ := ctx.next_eq_entry p.1 hbid' (p.1 + 1) hnextBid fl
              (ctx.hhas_idLbl (p.1 + 1) hnextBid) hcont
            have hterm_nil :
                (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 = [] := by
              simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hnextBid, fl, hcont, ↓reduceIte]
            rw [hterm_nil, List.length_nil, Nat.add_zero] at hend
            have hts_eq : ctx.termStartNew p.1 = ctx.entryNew (ctx.repOf (p.1 + 1)) :=
              hend.trans hent_eq
            rw [hmi1_eq, hi1_eq, hts_eq]
            exact ctx.sameAddr_block (ctx.repOf (p.1 + 1)) (ctx.repOf_lt hnextBid)
              (ctx.repOf_can hnextBid) _ _ (Nat.le_refl _) (by simp [bodyStartNew]) hlo1 hhi1
          · have hi1_eq : i + 1 = ctx.orig.length := by
              have := ctx.orig_eq_len_of_last hbid' (by omega); omega
            have hmap1 : ctx.mapIdx (i + 1) = ctx.newCode.length := by simp [mapIdx, hi1_eq]
            have ⟨_, hcp_pos⟩ :=
              checkPermAux_at ctx.keptOrder ctx.hdv.cpAux (posInOrder ctx.keptOrder p.1) hpos
            simp only [hord, htm, hnextBid, ↓reduceIte] at hcp_pos
            have hct_end : prefixLen ctx.emitFn ctx.ct.1 (posInOrder ctx.keptOrder p.1 + 1) =
                ctx.newCode.length := by
              rw [hcp_pos,
                ← collectTermsDedup_length ops ctx.bs ctx.mla.2.2 ctx.flipMask ctx.keptOrder]
              exact prefixLen_length ctx.emitFn ctx.ct.1
            have hterm_nil :
                (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 = [] := by
              simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hnextBid]
            rw [hterm_nil, hct_end, List.length_nil, Nat.add_zero] at hend
            have hsame : SameAddrByLabels ops ctx.newCode (ctx.mapIdx i + 1) (ctx.mapIdx (i + 1)) :=
              by rw [hmi1_eq, hmap1, hend]; exact SameAddrByLabels.refl ops ctx.newCode _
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
          ctx.mapIdx_term0_kept hi1_lt hfb1 hbid' hkept hlast_off
        have hsame : SameAddrByLabels ops ctx.newCode (ctx.mapIdx i + 1) (ctx.mapIdx (i + 1)) := by
          rw [hmi1_eq, hmap1]; exact SameAddrByLabels.refl ops ctx.newCode _
        exact ⟨hget_new, Or.inr (Or.inl hsame), fun _ => hsame⟩
    · obtain ⟨_, _, _, _, _, hcases⟩ := ctx.hdv.merged p.1 hbid' hkept
      rcases hcases with ⟨htm_b, _⟩ | ⟨t, htm_b, htm_c⟩ | ⟨hnoEC, _, tb, tc, hspb, hspc, hrep_t⟩
      · have hcl := (ctx.hcleanBs p.1 hbid').2; rw [htm_b] at hcl
        rcases hcl with ⟨dlast, hgl, hnf_d⟩
        have hdl : dlast = d := by
          rw [List.getLast?_eq_getElem?] at hgl
          have hidx : ctx.bs[p.1].body.length - 1 = p.2 - ctx.bs[p.1].lbls.length := by omega
          rw [hidx, List.getElem?_eq_getElem hboff_lt, hd_eq] at hgl
          exact Option.some.inj hgl.symm
        rw [hdl] at hnf_d
        exact ⟨hget_new, Or.inl hnf_d, fun hcall =>
          absurd hnf_d (by simp [ctx.hlaw.isNoFall_of_isCall d hcall])⟩
      · have hlen_od : p.2 + 1 < (ctx.bs[p.1].origDirs ops).length := by
          simp only [RawBlock.origDirs, htm_b, List.length_append, List.length_map,
            List.length_singleton]; omega
        have hi1_lt : i + 1 < ctx.orig.length := by
          rw [hi_eq, Nat.add_assoc]; exact ctx.orig_lt_of_off hbid' hlen_od
        have hfb1 : findBlock (RawBlock.origDirs ops) ctx.bs.toList (i + 1) = (p.1, p.2 + 1) := by
          rw [hi_eq, Nat.add_assoc]
          exact findBlock_of_prefixLen (RawBlock.origDirs ops) ctx.bs.toList p.1 hbid (p.2 + 1)
            hlen_od
        have hmap1 : ctx.mapIdx (i + 1) = ctx.termStartNew (ctx.repOf p.1) := by
          have hnge1 : ¬(i + 1 ≥ ctx.orig.length) := by omega
          have hnotL1 : ¬(p.2 + 1 < ctx.bs[p.1].lbls.length) := by omega
          have hnotLB1 : ¬(p.2 + 1 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length) := by omega
          have hbeq_f : (p.1 == ctx.repOf p.1) = false := beq_eq_false_iff_ne.mpr (Ne.symm hkept)
          unfold mapIdx
          simp only [hnge1, ↓reduceIte, hfb1, hbid', hnotL1, ↓reduceDIte, hnotLB1, hbeq_f,
            Bool.false_eq_true, htm_b]
          change (match (ctx.bs[ctx.repOf p.1]!).term with
            | .jmp t2 =>
              if t == t2 then ctx.termStartNew (ctx.repOf p.1)
              else ctx.entryNew (ctx.repOf (findBidOfLabel ctx.bs t))
            | _ => ctx.entryNew (ctx.repOf (findBidOfLabel ctx.bs t))) =
            ctx.termStartNew (ctx.repOf p.1)
          have htm_c' : (ctx.bs[ctx.repOf p.1]!).term = .jmp t := by
            rw [getElem!_pos ctx.bs (ctx.repOf p.1) hc]; exact htm_c
          simp [htm_c']
        have hsame : SameAddrByLabels ops ctx.newCode (ctx.mapIdx i + 1) (ctx.mapIdx (i + 1)) := by
          rw [hmi1_eq, hmap1]; exact SameAddrByLabels.refl ops ctx.newCode _
        exact ⟨hget_new, Or.inr (Or.inl hsame), fun _ => hsame⟩
      · refine ⟨hget_new, Or.inr ?_, fun hcall =>
          absurd (hEC_of_call hcall) (by rw [hnoEC]; decide)⟩
        rcases hspb with ⟨htb, ⟨lbl, htm_b, hlbl_tb⟩ | ⟨htm_b, htb_eq⟩⟩
        · have hlen_od : p.2 + 1 < (ctx.bs[p.1].origDirs ops).length := by
            simp only [RawBlock.origDirs, htm_b, List.length_append, List.length_map,
              List.length_singleton]; omega
          have hi1_lt : i + 1 < ctx.orig.length := by
            rw [hi_eq, Nat.add_assoc]; exact ctx.orig_lt_of_off hbid' hlen_od
          have hfb1 : findBlock (RawBlock.origDirs ops) ctx.bs.toList (i + 1) = (p.1, p.2 + 1) := by
            rw [hi_eq, Nat.add_assoc]
            exact findBlock_of_prefixLen (RawBlock.origDirs ops) ctx.bs.toList p.1 hbid (p.2 + 1)
              hlen_od
          have hnge1 : ¬(i + 1 ≥ ctx.orig.length) := by omega
          have hnotL1 : ¬(p.2 + 1 < ctx.bs[p.1].lbls.length) := by omega
          have hnotLB1 : ¬(p.2 + 1 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length) := by omega
          have hbeq_f : (p.1 == ctx.repOf p.1) = false := beq_eq_false_iff_ne.mpr (Ne.symm hkept)
          have hfind_tb : findBidOfLabel ctx.bs lbl = tb :=
            findBidOfLabel_eq_of_disj ctx.hdisj_allLbls htb hlbl_tb
          rw [hmi1_eq]
          have hmap1_val :
              ctx.mapIdx (i + 1) = ctx.termStartNew (ctx.repOf p.1) ∨
              ctx.mapIdx (i + 1) = ctx.entryNew (ctx.repOf tb) := by
            unfold mapIdx
            simp only [hnge1, ↓reduceIte, hfb1, hbid', hnotL1, ↓reduceDIte, hnotLB1, hbeq_f,
              Bool.false_eq_true, htm_b, hfind_tb]
            cases (ctx.bs[ctx.repOf p.1]!).term with
            | jmp t2 =>
              dsimp only
              split
              · exact Or.inl rfl
              · exact Or.inr rfl
            | _ => exact Or.inr rfl
          rcases hmap1_val with hmap1 | hmap1
          · rw [hmap1]; exact Or.inl (SameAddrByLabels.refl ops ctx.newCode _)
          · rw [hmap1, show ctx.repOf tb = ctx.repOf tc from hrep_t]
            exact ctx.canon_uncond_reaches (ctx.repOf p.1) hc hcan tc hspc _ (Nat.le_refl _)
              (by unfold bodyStartNew; omega)
        · subst htb_eq
          have hlen_od : (ctx.bs[p.1].origDirs ops).length =
              ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length := by
            simp [RawBlock.origDirs, htm_b]
          have hi1_eq : i + 1 = prefixLen (RawBlock.origDirs ops) ctx.bs.toList (p.1 + 1) := by
            have := ctx.orig_next_block_start hbid'; omega
          have ⟨hlo1, hhi1⟩ := ctx.map_block_start (p.1 + 1) htb
          rw [hmi1_eq, hi1_eq]
          have hrep_t' : ctx.repOf (p.1 + 1) = ctx.repOf tc := hrep_t
          rw [hrep_t'] at hlo1 hhi1
          exact ctx.canon_uncond_reaches (ctx.repOf p.1) hc hcan tc hspc _ hlo1 hhi1

private theorem p3_jmp (i : Nat) (l : Sym) (hi : ctx.orig[i]? = some (ops.mkJmp l))
    (hmem_orig : ops.mkLabel l ∈ ctx.orig) :
    (∃ jl, ctx.newCode[jl]? = some (ops.mkLabel l) ∧
      SameAddrByLabels ops ctx.newCode (ctx.mapIdx i) jl) ∨
    ctx.newCode[ctx.mapIdx i]? = some (ops.mkJmp l) := by
  have hlt : i < ctx.orig.length := by
    cases Nat.lt_or_ge i ctx.orig.length with
    | inl h => exact h
    | inr h => rw [List.getElem?_eq_none h] at hi; cases hi
  have ⟨hbid, hoff, _⟩ :=
    findBlock_spec (RawBlock.origDirs ops) ctx.bs.toList i (by rw [ctx.hrec]; exact hlt)
  let p := findBlock (RawBlock.origDirs ops) ctx.bs.toList i
  have hbid' : p.1 < ctx.bs.size := by simpa [p] using hbid
  have hoff' : p.2 < (ctx.bs[p.1].origDirs ops).length := hoff
  have hget_orig : ctx.orig[i]? = (ctx.bs[p.1].origDirs ops)[p.2]? := by
    have ⟨_, _, hi_eq⟩ :=
      findBlock_spec (RawBlock.origDirs ops) ctx.bs.toList i (by rw [ctx.hrec]; exact hlt)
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
        unfold localJmpOf? at hnj; rw [ctx.hlaw.jmpOf_mkJmp] at hnj
        have hc : ctx.defined.contains l = true := by simpa [List.contains_eq_mem] using hdef_l
        simp only [hc, ↓reduceIte] at hnj; cases hnj
  have hnge : ¬(i ≥ ctx.orig.length) := by omega
  have hnotL : ¬(p.2 < ctx.bs[p.1].lbls.length) := by omega
  have hnotLB : ¬(p.2 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length) := by omega
  obtain ⟨tgtBid, htgtBid, hl_tgt⟩ := ctx.def_in_bs l hdef_l
  have hl_all : l ∈ ctx.bs[tgtBid].allLbls := by
    unfold RawBlock.allLbls; cases ctx.bs[tgtBid].synLbl? <;> simp [hl_tgt]
  have hrt_lt : ctx.repOf tgtBid < ctx.bs.size := ctx.repOf_lt htgtBid
  have hrt_can : ctx.repOf (ctx.repOf tgtBid) = ctx.repOf tgtBid := ctx.repOf_can htgtBid
  have hc : ctx.repOf p.1 < ctx.bs.size := ctx.repOf_lt hbid'
  have hcan : ctx.repOf (ctx.repOf p.1) = ctx.repOf p.1 := ctx.repOf_can hbid'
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
    have hjmp_at_c : (ctx.bs[ctx.repOf p.1]!).term = .jmp tgt →
        (∃ jl, ctx.newCode[jl]? = some (ops.mkLabel tgt) ∧
          SameAddrByLabels ops ctx.newCode (ctx.termStartNew (ctx.repOf p.1)) jl) ∨
        ctx.newCode[ctx.termStartNew (ctx.repOf p.1)]? = some (ops.mkJmp tgt) := fun htm_c => by
      have htm_c' : ctx.bs[ctx.repOf p.1].term = .jmp tgt := by
        rwa [getElem!_pos ctx.bs (ctx.repOf p.1) hc] at htm_c
      have hend := ctx.end_newCode_block (ctx.repOf p.1) hc hcan
      by_cases hcont : (ctx.nextLblsOf (ctx.repOf p.1)).contains tgt = true
      · left
        have ⟨_, hent_eq⟩ := ctx.next_eq_entry (ctx.repOf p.1) hc tgtBid htgtBid tgt hl_all hcont
        have hterm_nil :
            (emitTermWithRefs ops ctx.bs (ctx.repOf p.1) (ctx.nextLblsOf (ctx.repOf p.1))
              ctx.flipMask).1 = [] := by
          simp only [emitTermWithRefs, hc, ↓reduceDIte, htm_c', hcont, ↓reduceIte]
        rw [hterm_nil, List.length_nil, Nat.add_zero] at hend
        have hts_eq :
            ctx.termStartNew (ctx.repOf p.1) = ctx.entryNew (ctx.repOf tgtBid) := hend.trans hent_eq
        obtain ⟨jl, hjl_lo, hjl_hi, hjl_get⟩ := ctx.label_at_rep tgtBid htgtBid tgt (Or.inl hl_tgt)
        exact ⟨jl, hjl_get,
          Or.inl (hts_eq ▸ ctx.allLbls_block (ctx.repOf tgtBid) hrt_lt hrt_can _ _ (Nat.le_refl _)
            hjl_lo (Nat.le_of_lt hjl_hi))⟩
      · right
        have hcf : (ctx.nextLblsOf (ctx.repOf p.1)).contains tgt = false :=
          Bool.eq_false_iff.mpr hcont
        have hterm_jmp :
            (emitTermWithRefs ops ctx.bs (ctx.repOf p.1) (ctx.nextLblsOf (ctx.repOf p.1))
              ctx.flipMask).1 = [ops.mkJmp tgt] := by
          simp only [emitTermWithRefs, hc, ↓reduceDIte, htm_c', hcf, Bool.false_eq_true, ↓reduceIte]
        have hgt := ctx.get_newCode_term (ctx.repOf p.1) hc hcan 0 (by rw [hterm_jmp]; simp)
        rwa [Nat.add_zero, hterm_jmp] at hgt
    by_cases hkept : ctx.repOf p.1 = p.1
    · have hbeq : (p.1 == ctx.repOf p.1) = true := beq_iff_eq.mpr hkept.symm
      have hmap_i : ctx.mapIdx i = ctx.termStartNew (ctx.repOf p.1) := by
        unfold mapIdx
        simp only [hnge, ↓reduceIte, p, hbid', hnotL, ↓reduceDIte, hnotLB, hbeq, htm]
      rw [hmap_i]
      refine hjmp_at_c ?_
      rw [hkept, getElem!_pos ctx.bs p.1 hbid', htm]
    · have hbeq_f : (p.1 == ctx.repOf p.1) = false := beq_eq_false_iff_ne.mpr (Ne.symm hkept)
      have hfind_t : findBidOfLabel ctx.bs tgt = tgtBid :=
        findBidOfLabel_eq_of_disj ctx.hdisj_allLbls htgtBid hl_all
      have hfb : findBlock (RawBlock.origDirs ops) ctx.bs.toList i = (p.1, p.2) := rfl
      have hmap_eq :
          ctx.mapIdx i =
            match (ctx.bs[ctx.repOf p.1]!).term with
            | .jmp t2 =>
              if tgt == t2 then ctx.termStartNew (ctx.repOf p.1)
              else ctx.entryNew (ctx.repOf tgtBid)
            | _ => ctx.entryNew (ctx.repOf tgtBid) := by
        unfold mapIdx
        simp only [hnge, ↓reduceIte, hfb, hbid', hnotL, ↓reduceDIte, hnotLB, hbeq_f,
          Bool.false_eq_true, htm, hfind_t]
      rw [hmap_eq]
      cases htm_c : (ctx.bs[ctx.repOf p.1]!).term with
      | jmp t2 =>
        dsimp only
        by_cases htt : (tgt == t2) = true
        · simp only [htt, ↓reduceIte]
          exact hjmp_at_c ((beq_iff_eq.mp htt) ▸ htm_c)
        · simp only [htt, Bool.false_eq_true, ↓reduceIte]
          left
          obtain ⟨jl, hjl_lo, hjl_hi, hjl_get⟩ :=
            ctx.label_at_rep tgtBid htgtBid tgt (Or.inl hl_tgt)
          exact ⟨jl, hjl_get,
            Or.inl (ctx.allLbls_block (ctx.repOf tgtBid) hrt_lt hrt_can _ _ (Nat.le_refl _)
              hjl_lo (Nat.le_of_lt hjl_hi))⟩
      | _ =>
        left
        obtain ⟨jl, hjl_lo, hjl_hi, hjl_get⟩ := ctx.label_at_rep tgtBid htgtBid tgt (Or.inl hl_tgt)
        exact ⟨jl, hjl_get,
          Or.inl (ctx.allLbls_block (ctx.repOf tgtBid) hrt_lt hrt_can _ _ (Nat.le_refl _)
            hjl_lo (Nat.le_of_lt hjl_hi))⟩
  | condJmp cc tgt fall =>
    have hkept : ctx.repOf p.1 = p.1 := by
      by_cases heq : ctx.repOf p.1 = p.1
      · exact heq
      · obtain ⟨_, _, _, _, _, hcases⟩ := ctx.hdv.merged p.1 hbid' heq
        rcases hcases with ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, tb, _, ⟨_, ⟨_, h1, _⟩ | ⟨h1, _⟩⟩, _, _⟩ <;>
          rw [htm] at h1 <;> cases h1
    have hend := ctx.end_newCode_block p.1 hbid' hkept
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
    have hmap_cj := ctx.mapIdx_condJmp1_kept hlt hfb hbid' hkept htm (by omega)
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
      have hts1_eq : ctx.termStartNew p.1 + 1 = ctx.entryNew (ctx.repOf tgtBid) :=
        hend.trans hent_eq
      obtain ⟨jl, hjl_lo, hjl_hi, hjl_get⟩ := ctx.label_at_rep tgtBid htgtBid fall (Or.inl hl_tgt)
      exact ⟨jl, hjl_get,
        Or.inl (hmap_i ▸ hts1_eq ▸ ctx.allLbls_block (ctx.repOf tgtBid) hrt_lt hrt_can _ _
          (Nat.le_refl _) hjl_lo (Nat.le_of_lt hjl_hi))⟩
    · have hcff : (ctx.nextLblsOf p.1).contains fall = false := Bool.eq_false_iff.mpr hcf
      have hbid_fall : findBidOfLabel ctx.bs fall = tgtBid :=
        findBidOfLabel_eq_of_disj ctx.hdisj_allLbls htgtBid hl_all
      by_cases hct : (ctx.nextLblsOf p.1).contains tgt = true
      · left
        have hmap_i : ctx.mapIdx i = ctx.entryNew (ctx.repOf tgtBid) := by
          rw [hmap_cj]; simp only [hcff, hct, Bool.false_eq_true, ↓reduceIte, hbid_fall]
        obtain ⟨jl, hjl_lo, hjl_hi, hjl_get⟩ := ctx.label_at_rep tgtBid htgtBid fall (Or.inl hl_tgt)
        exact ⟨jl, hjl_get,
          Or.inl (hmap_i ▸ ctx.allLbls_block (ctx.repOf tgtBid) hrt_lt hrt_can _ _ (Nat.le_refl _)
            hjl_lo (Nat.le_of_lt hjl_hi))⟩
      · have hctf : (ctx.nextLblsOf p.1).contains tgt = false := Bool.eq_false_iff.mpr hct
        by_cases hflp : ctx.flipOf p.1 = true
        · left
          have hmap_i : ctx.mapIdx i = ctx.entryNew (ctx.repOf tgtBid) := by
            rw [hmap_cj]; simp only [hcff, hctf, hflp, Bool.false_eq_true, ↓reduceIte, hbid_fall]
          obtain ⟨jl, hjl_lo, hjl_hi, hjl_get⟩ :=
            ctx.label_at_rep tgtBid htgtBid fall (Or.inl hl_tgt)
          exact ⟨jl, hjl_get,
            Or.inl (hmap_i ▸ ctx.allLbls_block (ctx.repOf tgtBid) hrt_lt hrt_can _ _ (Nat.le_refl _)
              hjl_lo (Nat.le_of_lt hjl_hi))⟩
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
          have hgt := ctx.get_newCode_term p.1 hbid' hkept 1 (by rw [hterm_cj]; simp)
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
  have hi_p : i = prefixLen (RawBlock.origDirs ops) ctx.bs.toList p.1 + p.2 := hi_eq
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
        unfold localCondOf? at hnc; rw [ctx.hlaw.condOf_mkCond] at hnc
        have hc : ctx.defined.contains l1 = true := by simpa [List.contains_eq_mem] using hdef_l1
        simp only [hc, ↓reduceIte] at hnc; cases hnc
  obtain ⟨tgtBid, htgtBid, hl1_tgt⟩ := ctx.def_in_bs l1 hdef_l1
  have hl1_all : l1 ∈ ctx.bs[tgtBid].allLbls := by
    unfold RawBlock.allLbls; cases ctx.bs[tgtBid].synLbl? <;> simp [hl1_tgt]
  have hrt_lt : ctx.repOf tgtBid < ctx.bs.size := ctx.repOf_lt htgtBid
  have hrt_can : ctx.repOf (ctx.repOf tgtBid) = ctx.repOf tgtBid := ctx.repOf_can htgtBid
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
    have hkept : ctx.repOf p.1 = p.1 := by
      by_cases heq : ctx.repOf p.1 = p.1
      · exact heq
      · obtain ⟨_, _, _, _, _, hcases⟩ := ctx.hdv.merged p.1 hbid' heq
        rcases hcases with ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, tb, _, ⟨_, ⟨_, h1, _⟩ | ⟨h1, _⟩⟩, _, _⟩ <;>
          rw [htm] at h1 <;> cases h1
    obtain ⟨hpos, hord, _, hrefs, _, _⟩ := ctx.newBlock_eq p.1 hbid' hkept
    have hend := ctx.end_newCode_block p.1 hbid' hkept
    rw [htm] at hget_orig
    have hmem := List.mem_of_getElem? hget_orig.symm
    simp only [List.mem_singleton] at hmem
    have hcc_eq : cc = c ∧ tgt = l1 := by
      have := congrArg ops.condOf? hmem
      rw [ctx.hlaw.condOf_mkCond, ctx.hlaw.condOf_mkCond] at this
      exact Prod.mk.inj (Option.some.inj this.symm)
    rcases hcc_eq with ⟨rfl, rfl⟩
    have hnextBid : p.1 + 1 < ctx.bs.size := by
      have ⟨_, hcp_pos⟩ :=
        checkPermAux_at ctx.keptOrder ctx.hdv.cpAux (posInOrder ctx.keptOrder p.1) hpos
      simp only [hord, htm] at hcp_pos; exact hcp_pos
    have hrn_lt : ctx.repOf (p.1 + 1) < ctx.bs.size := ctx.repOf_lt hnextBid
    have hrn_can : ctx.repOf (ctx.repOf (p.1 + 1)) = ctx.repOf (p.1 + 1) := ctx.repOf_can hnextBid
    have htoff0 : p.2 = ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length := by
      have hoff1 : p.2 < ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length + 1 := by
        simpa only [RawBlock.origDirs, htm, List.length_append, List.length_map,
          List.length_singleton] using hoff'
      omega
    have hfb : findBlock (RawBlock.origDirs ops) ctx.bs.toList i = (p.1, p.2) := rfl
    have hmap_i : ctx.mapIdx i = ctx.termStartNew p.1 :=
      ctx.mapIdx_term0_kept hlt hfb hbid' hkept htoff0
    have hlen_od : (ctx.bs[p.1].origDirs ops).length =
        ctx.bs[p.1].lbls.length + ctx.bs[p.1].body.length + 1 := by
      simp only [RawBlock.origDirs, htm, List.length_append, List.length_map, List.length_singleton]
    have hi1_eq : i + 1 = prefixLen (RawBlock.origDirs ops) ctx.bs.toList (p.1 + 1) := by
      have := ctx.orig_next_block_start hbid'; omega
    have ⟨hlo1, hhi1⟩ := ctx.map_block_start (p.1 + 1) hnextBid
    let fl := ctx.bs[p.1 + 1].idLbl
    by_cases hcf : (ctx.nextLblsOf p.1).contains fl = true
    · left
      have hterm_c :
          (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 =
          [ops.mkCond cc tgt] := by
        simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hnextBid, fl, hcf, ↓reduceIte]
      have ⟨_, hent_eq⟩ := ctx.next_eq_entry p.1 hbid' (p.1 + 1) hnextBid fl
        (ctx.hhas_idLbl (p.1 + 1) hnextBid) hcf
      rw [hterm_c, List.length_singleton] at hend
      have hts1_eq : ctx.termStartNew p.1 + 1 = ctx.entryNew (ctx.repOf (p.1 + 1)) :=
        hend.trans hent_eq
      refine ⟨?_, Or.inl ?_⟩
      · have hgt := ctx.get_newCode_term p.1 hbid' hkept 0 (by rw [hterm_c]; simp)
        rw [Nat.add_zero, hterm_c] at hgt; rw [hmap_i]; exact hgt
      · rw [hmap_i, hts1_eq, hi1_eq]
        exact Or.inl (ctx.allLbls_block (ctx.repOf (p.1 + 1)) hrn_lt hrn_can _ _
          (Nat.le_refl _) hlo1 hhi1)
    · have hcff : (ctx.nextLblsOf p.1).contains ctx.bs[p.1 + 1].idLbl = false :=
        Bool.eq_false_iff.mpr hcf
      by_cases hct : (ctx.nextLblsOf p.1).contains tgt = true
      · right
        have hterm_nc :
            (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 =
            [ops.mkCond (ops.negCond cc) fl] := by
          simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hnextBid,
            hcff, hct, Bool.false_eq_true, ↓reduceIte, fl]
        have href_fl : fl ∈ ctx.ct.2 := by
          apply hrefs
          simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hnextBid,
            hcff, hct, Bool.false_eq_true, ↓reduceIte, fl, List.mem_singleton]
        have ⟨_, hent_eq⟩ := ctx.next_eq_entry p.1 hbid' tgtBid htgtBid tgt hl1_all hct
        rw [hterm_nc, List.length_singleton] at hend
        have hts1_eq : ctx.termStartNew p.1 + 1 = ctx.entryNew (ctx.repOf tgtBid) :=
          hend.trans hent_eq
        obtain ⟨jl2, hjl2_lo, hjl2_hi, hjl2_get⟩ :=
          ctx.label_at_rep (p.1 + 1) hnextBid fl (ctx.idLbl_pres (p.1 + 1) hnextBid href_fl)
        obtain ⟨jl1, hjl1_lo, hjl1_hi, hjl1_get⟩ :=
          ctx.label_at_rep tgtBid htgtBid tgt (Or.inl hl1_tgt)
        refine ⟨fl, jl2, ?_, hjl2_get, ?_, Or.inl ⟨jl1, hjl1_get, ?_⟩⟩
        · have hgt := ctx.get_newCode_term p.1 hbid' hkept 0 (by rw [hterm_nc]; simp)
          rw [Nat.add_zero, hterm_nc] at hgt; rw [hmap_i]; exact hgt
        · rw [hi1_eq]
          exact ctx.sameAddr_block (ctx.repOf (p.1 + 1)) hrn_lt hrn_can jl2 _ hjl2_lo
            (Nat.le_of_lt hjl2_hi) hlo1 hhi1
        · rw [hmap_i, hts1_eq]
          exact Or.inl (ctx.allLbls_block (ctx.repOf tgtBid) hrt_lt hrt_can _ _
            (Nat.le_refl _) hjl1_lo (Nat.le_of_lt hjl1_hi))
      · have hctf : (ctx.nextLblsOf p.1).contains tgt = false := Bool.eq_false_iff.mpr hct
        by_cases hflp : ctx.flipOf p.1 = true
        · right
          have hterm_inv :
              (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 =
              [ops.mkCond (ops.negCond cc) fl, ops.mkJmp tgt] := by
            simp only [flipOf] at hflp
            simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hnextBid,
              hcff, hctf, hflp, Bool.false_eq_true, ↓reduceIte, fl]
          have href_fl : fl ∈ ctx.ct.2 := by
            apply hrefs
            simp only [flipOf] at hflp
            simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hnextBid,
              hcff, hctf, hflp, Bool.false_eq_true, ↓reduceIte, fl]
            exact List.mem_cons_self
          obtain ⟨jl2, hjl2_lo, hjl2_hi, hjl2_get⟩ :=
            ctx.label_at_rep (p.1 + 1) hnextBid fl (ctx.idLbl_pres (p.1 + 1) hnextBid href_fl)
          refine ⟨fl, jl2, ?_, hjl2_get, ?_, Or.inr ?_⟩
          · have hgt := ctx.get_newCode_term p.1 hbid' hkept 0 (by rw [hterm_inv]; simp)
            rw [Nat.add_zero, hterm_inv] at hgt; rw [hmap_i]; exact hgt
          · rw [hi1_eq]
            exact ctx.sameAddr_block (ctx.repOf (p.1 + 1)) hrn_lt hrn_can jl2 _ hjl2_lo
              (Nat.le_of_lt hjl2_hi) hlo1 hhi1
          · have hgt := ctx.get_newCode_term p.1 hbid' hkept 1 (by rw [hterm_inv]; simp)
            rw [hterm_inv] at hgt; rw [hmap_i]; exact hgt
        · left
          have hflpf : ctx.flipOf p.1 = false := Bool.eq_false_iff.mpr hflp
          have hterm_cj :
              (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 =
              [ops.mkCond cc tgt, ops.mkJmp fl] := by
            simp only [flipOf] at hflpf
            simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hnextBid,
              hcff, hctf, hflpf, Bool.false_eq_true, ↓reduceIte, fl]
          have href_fl : fl ∈ ctx.ct.2 := by
            apply hrefs
            simp only [flipOf] at hflpf
            simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hnextBid,
              hcff, hctf, hflpf, Bool.false_eq_true, ↓reduceIte, fl]
            exact List.mem_cons_of_mem _ List.mem_cons_self
          obtain ⟨jl2, hjl2_lo, hjl2_hi, hjl2_get⟩ :=
            ctx.label_at_rep (p.1 + 1) hnextBid fl (ctx.idLbl_pres (p.1 + 1) hnextBid href_fl)
          refine ⟨?_, Or.inr ⟨ctx.termStartNew p.1 + 1, fl,
            hmap_i ▸ SameAddrByLabels.refl ops ctx.newCode _, ?_, jl2, hjl2_get, ?_⟩⟩
          · have hgt := ctx.get_newCode_term p.1 hbid' hkept 0 (by rw [hterm_cj]; simp)
            rw [Nat.add_zero, hterm_cj] at hgt; rw [hmap_i]; exact hgt
          · have hgt := ctx.get_newCode_term p.1 hbid' hkept 1 (by rw [hterm_cj]; simp)
            rw [hterm_cj] at hgt; exact hgt
          · rw [hi1_eq]
            exact ctx.sameAddr_block (ctx.repOf (p.1 + 1)) hrn_lt hrn_can jl2 _ hjl2_lo
              (Nat.le_of_lt hjl2_hi) hlo1 hhi1
  | condJmp cc tgt fall =>
    have hkept : ctx.repOf p.1 = p.1 := by
      by_cases heq : ctx.repOf p.1 = p.1
      · exact heq
      · obtain ⟨_, _, _, _, _, hcases⟩ := ctx.hdv.merged p.1 hbid' heq
        rcases hcases with ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, tb, _, ⟨_, ⟨_, h1, _⟩ | ⟨h1, _⟩⟩, _, _⟩ <;>
          rw [htm] at h1 <;> cases h1
    have hend := ctx.end_newCode_block p.1 hbid' hkept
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
    have hmap_i : ctx.mapIdx i = ctx.termStartNew p.1 :=
      ctx.mapIdx_term0_kept hlt hfb hbid' hkept htoff0
    have hlen_od : p.2 + 1 < (ctx.bs[p.1].origDirs ops).length := by
      simp only [RawBlock.origDirs, htm, List.length_append, List.length_map, List.length_cons,
        List.length_nil]
      omega
    have hi1_lt : i + 1 < ctx.orig.length := by
      rw [hi_eq, Nat.add_assoc]; exact ctx.orig_lt_of_off hbid' hlen_od
    have hfb1 : findBlock (RawBlock.origDirs ops) ctx.bs.toList (i + 1) = (p.1, p.2 + 1) := by
      rw [hi_eq, Nat.add_assoc]
      exact findBlock_of_prefixLen (RawBlock.origDirs ops) ctx.bs.toList p.1 hbid (p.2 + 1) hlen_od
    have hfall_def : fall ∈ ctx.defined := by
      have hcl := (ctx.hcleanBs p.1 hbid').2; rw [htm] at hcl; exact hcl.2
    obtain ⟨fallBid, hfallBid, hfall_lbl⟩ := ctx.def_in_bs fall hfall_def
    have hfall_all : fall ∈ ctx.bs[fallBid].allLbls := by
      unfold RawBlock.allLbls; cases ctx.bs[fallBid].synLbl? <;> simp [hfall_lbl]
    have hrf_lt : ctx.repOf fallBid < ctx.bs.size := ctx.repOf_lt hfallBid
    have hrf_can : ctx.repOf (ctx.repOf fallBid) = ctx.repOf fallBid := ctx.repOf_can hfallBid
    have hmap_cj1 := ctx.mapIdx_condJmp1_kept hi1_lt hfb1 hbid' hkept htm (by omega)
    by_cases hcf : (ctx.nextLblsOf p.1).contains fall = true
    · left
      have hterm_c :
          (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 =
          [ops.mkCond cc tgt] := by
        simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hcf, ↓reduceIte]
      have hmap1 : ctx.mapIdx (i + 1) = ctx.termStartNew p.1 + 1 := by
        rw [hmap_cj1]; simp only [hcf, ↓reduceIte]
      refine ⟨?_, Or.inl (by rw [hmap_i, hmap1]; exact SameAddrByLabels.refl ops ctx.newCode _)⟩
      have hgt := ctx.get_newCode_term p.1 hbid' hkept 0 (by rw [hterm_c]; simp)
      rw [Nat.add_zero, hterm_c] at hgt; rw [hmap_i]; exact hgt
    · have hcff : (ctx.nextLblsOf p.1).contains fall = false := Bool.eq_false_iff.mpr hcf
      have hbid_fall : findBidOfLabel ctx.bs fall = fallBid :=
        findBidOfLabel_eq_of_disj ctx.hdisj_allLbls hfallBid hfall_all
      by_cases hct : (ctx.nextLblsOf p.1).contains tgt = true
      · right
        have hterm_nc :
            (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 =
            [ops.mkCond (ops.negCond cc) fall] := by
          simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hcff, hct, Bool.false_eq_true,
            ↓reduceIte]
        have hmap1 : ctx.mapIdx (i + 1) = ctx.entryNew (ctx.repOf fallBid) := by
          rw [hmap_cj1]; simp only [hcff, hct, Bool.false_eq_true, ↓reduceIte, hbid_fall]
        have ⟨_, hent_eq⟩ := ctx.next_eq_entry p.1 hbid' tgtBid htgtBid tgt hl1_all hct
        rw [hterm_nc, List.length_singleton] at hend
        have hts1_eq : ctx.termStartNew p.1 + 1 = ctx.entryNew (ctx.repOf tgtBid) :=
          hend.trans hent_eq
        obtain ⟨jl1, hjl1_lo, hjl1_hi, hjl1_get⟩ :=
          ctx.label_at_rep tgtBid htgtBid tgt (Or.inl hl1_tgt)
        obtain ⟨jl2, hjl2_lo, hjl2_hi, hjl2_get⟩ :=
          ctx.label_at_rep fallBid hfallBid fall (Or.inl hfall_lbl)
        refine ⟨fall, jl2, ?_, hjl2_get, ?_, Or.inl ⟨jl1, hjl1_get, ?_⟩⟩
        · have hgt := ctx.get_newCode_term p.1 hbid' hkept 0 (by rw [hterm_nc]; simp)
          rw [Nat.add_zero, hterm_nc] at hgt; rw [hmap_i]; exact hgt
        · rw [hmap1]
          exact Or.inr (ctx.allLbls_block (ctx.repOf fallBid) hrf_lt hrf_can _ _
            (Nat.le_refl _) hjl2_lo (Nat.le_of_lt hjl2_hi))
        · rw [hmap_i, hts1_eq]
          exact Or.inl (ctx.allLbls_block (ctx.repOf tgtBid) hrt_lt hrt_can _ _
            (Nat.le_refl _) hjl1_lo (Nat.le_of_lt hjl1_hi))
      · have hctf : (ctx.nextLblsOf p.1).contains tgt = false := Bool.eq_false_iff.mpr hct
        by_cases hflp : ctx.flipOf p.1 = true
        · right
          have hterm_inv :
              (emitTermWithRefs ops ctx.bs p.1 (ctx.nextLblsOf p.1) ctx.flipMask).1 =
              [ops.mkCond (ops.negCond cc) fall, ops.mkJmp tgt] := by
            simp only [flipOf] at hflp
            simp only [emitTermWithRefs, hbid', ↓reduceDIte, htm, hcff, hctf, hflp,
              Bool.false_eq_true, ↓reduceIte]
          have hmap1 : ctx.mapIdx (i + 1) = ctx.entryNew (ctx.repOf fallBid) := by
            rw [hmap_cj1]; simp only [hcff, hctf, hflp, Bool.false_eq_true, ↓reduceIte, hbid_fall]
          obtain ⟨jl2, hjl2_lo, hjl2_hi, hjl2_get⟩ :=
            ctx.label_at_rep fallBid hfallBid fall (Or.inl hfall_lbl)
          refine ⟨fall, jl2, ?_, hjl2_get, ?_, Or.inr ?_⟩
          · have hgt := ctx.get_newCode_term p.1 hbid' hkept 0 (by rw [hterm_inv]; simp)
            rw [Nat.add_zero, hterm_inv] at hgt; rw [hmap_i]; exact hgt
          · rw [hmap1]
            exact Or.inr (ctx.allLbls_block (ctx.repOf fallBid) hrf_lt hrf_can _ _
              (Nat.le_refl _) hjl2_lo (Nat.le_of_lt hjl2_hi))
          · have hgt := ctx.get_newCode_term p.1 hbid' hkept 1 (by rw [hterm_inv]; simp)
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
            rw [hmap_cj1]; simp only [hcff, hctf, hflpf, Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, Or.inl (by rw [hmap_i, hmap1]; exact SameAddrByLabels.refl ops ctx.newCode _)⟩
          have hgt := ctx.get_newCode_term p.1 hbid' hkept 0 (by rw [hterm_cj]; simp)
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
      obtain ⟨rep, keptOrder, hdv, hemit⟩ :=
        emitPerm_exists_dedup (ops := ops) (bs := bs) (order := order) (flipMask := flipMask) hcp
      let ctx : ActiveCtx ops := {
        hlaw, orig, defined, bs, rep, keptOrder, flipMask, hdef_eq := rfl, hrec, hlbls_eq, hdv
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
      have hnc : emitPerm ops bs order flipMask = ctx.newCode := hemit
      rw [hnc]
      exact ⟨ctx.mapIdx, ctx.mapIdx_le, ctx.mapIdx_end,
        ctx.p1_label, ctx.p2_body, ctx.p3_jmp, ctx.p4_cond,
        fun d hd => List.all_eq_true.mp hrel d hd, hlen_lt⟩

end BlockLayout
end LeanQbe.T
