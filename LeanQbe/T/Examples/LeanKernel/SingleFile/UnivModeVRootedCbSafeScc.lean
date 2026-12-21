/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Scc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Symbolic Tarjan SCC Completeness (`SingleFile/UnivModeVRootedCbSafeScc`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`,
`0` `maxHeartbeats`) symbolic Tarjan SCC completeness + `O(N)` symbol-list disjointness:

1. **`mem_sccOrder_flatten_of_mem`:** every function `f ∈ fns` appears in `(sccOrder fns).flatten`
   with ZERO kernel reduction of `sccOrder`.
2. **`checkDisjSymTrie` & `disj_of_checkDisjSymTrie`:** `O(|xs| + |ys|)` `Trie`-based symbol-list
   disjointness checker and its soundness proof.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeScc

open LeanQbe.T LeanQbe.T.Native

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivModeVRootedCbSafeScc leaked arch imports: {arch.toList}"

/-! ## 1. `Trie.getD`, `enumList`, `nthOpt`, and `buildAdjTrie` Bounds -/

private theorem trie_getD_eq {α : Type} (t : Trie α) (k : Nat) (d : α) :
    t.getD k d = (t.find? k).getD d := rfl

private theorem trie_getD_insert_self {α : Type} (t : Trie α) (k : Nat) (v d : α) :
    (t.insert k v).getD k d = v := by
  simp [Trie.getD, Trie.find?_insert_self]

private theorem trie_getD_insert_ne {α : Type} (t : Trie α) {k j : Nat} (v d : α) (h : j ≠ k) :
    (t.insert k v).getD j d = t.getD j d := by
  simp [Trie.getD, Trie.find?_insert_ne t v h]

private theorem trie_getD_empty {α : Type} (k : Nat) (d : α) :
    (Trie.empty : Trie α).getD k d = d := by
  simp [Trie.getD]

private theorem nthOpt_of_mem {α : Type 1} :
    ∀ (xs : List α) {x : α}, x ∈ xs → ∃ i, i < xs.length ∧ nthOpt xs i = some x
  | [], _, h => by cases h
  | y :: ys, x, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
    · obtain ⟨i, hi, hnth⟩ := nthOpt_of_mem ys h'
      exact ⟨i + 1, Nat.succ_lt_succ hi, hnth⟩

private theorem mem_enumList_fst {α : Type 1} :
    ∀ (xs : List α) (s i : Nat), i ∈ (enumList xs s).map Prod.fst ↔ s ≤ i ∧ i < s + xs.length
  | [], s, i => by simp [enumList]
  | _ :: xs, s, i => by
    simp only [enumList, List.map_cons, List.mem_cons, mem_enumList_fst xs (s + 1) i,
      List.length_cons]
    omega

private theorem mem_enumList_lt {α : Type 1} :
    ∀ (xs : List α) (s : Nat) (p : Nat × α),
      p ∈ enumList xs s → s ≤ p.1 ∧ p.1 < s + xs.length
  | [], _, _, h => by cases h
  | _ :: xs, s, p, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · simp
    · have ⟨h1, h2⟩ := mem_enumList_lt xs (s + 1) p h'; simp; omega

private theorem adjOfCallees_lt (n : Nat) (sigs : List (Nat × SigEntry))
    (hs : ∀ p ∈ sigs, p.1 < n) (cs : List SigEntry) :
    ∀ v ∈ adjOfCallees sigs cs, v < n := by
  intro v hv
  obtain ⟨p, hp, hfm⟩ := List.mem_filterMap.mp hv
  dsimp only at hfm
  split at hfm
  · cases hfm; exact hs p hp
  · cases hfm

private def edgeSum (adj : Trie (List Nat)) : Nat → Nat
  | 0 => 0
  | k + 1 => edgeSum adj k + (adj.getD k []).length

private theorem edgeSum_insert_ge (adj : Trie (List Nat)) (k : Nat) (vs : List Nat) :
    ∀ m, m ≤ k → edgeSum (adj.insert k vs) m = edgeSum adj m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [edgeSum, trie_getD_insert_ne adj vs [] (by omega : m ≠ k)]
    rw [edgeSum_insert_ge adj k vs m (by omega)]

private theorem buildAdjTrie_props (fns : List Fn) :
    let r := buildAdjTrie fns
    (∀ u v, v ∈ r.1.getD u [] → v < fns.length) ∧
    edgeSum r.1 fns.length = r.2 := by
  let sigs := (enumList fns 0).map fun (i, fn) => (i, fn.sig)
  have hSigsLt : ∀ p ∈ sigs, p.1 < fns.length := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have := (mem_enumList_lt fns 0 q hq).2; simpa using this
  have hfold : ∀ (xs : List (Nat × Fn)) (s : Nat) (t : Trie (List Nat)) (ec : Nat),
      (xs.map Prod.fst) = List.range' s xs.length →
      (∀ u v, v ∈ t.getD u [] → v < fns.length) →
      edgeSum t s = ec →
      let r := xs.foldl (fun (t, eCount) (i, fn) =>
        let vs := adjOfCallees sigs fn.callees
        (t.insert i vs, eCount + vs.length)) (t, ec)
      (∀ u v, v ∈ r.1.getD u [] → v < fns.length) ∧ edgeSum r.1 (s + xs.length) = r.2 := by
    intro xs; induction xs with
    | nil => intro s t ec _ ht hs; exact ⟨ht, by simpa using hs⟩
    | cons p rest ih =>
      intro s t ec hrg ht hs
      simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at hrg
      have hp1 : p.1 = s := hrg.1
      have hrest : rest.map Prod.fst = List.range' (s + 1) rest.length := hrg.2
      let vs := adjOfCallees sigs p.2.callees
      have hvsLt : ∀ v ∈ vs, v < fns.length := adjOfCallees_lt fns.length sigs hSigsLt p.2.callees
      have ht' : ∀ u v, v ∈ (t.insert p.1 vs).getD u [] → v < fns.length := by
        intro u v hv
        by_cases hu : u = p.1
        · subst hu; rw [trie_getD_insert_self] at hv; exact hvsLt v hv
        · rw [trie_getD_insert_ne t vs [] hu] at hv; exact ht u v hv
      have hs' : edgeSum (t.insert p.1 vs) (s + 1) = ec + vs.length := by
        rw [hp1]; dsimp only [edgeSum]
        rw [edgeSum_insert_ge t s vs s (Nat.le_refl _), trie_getD_insert_self, hs]
      have hstep := ih (s + 1) (t.insert p.1 vs) (ec + vs.length) hrest ht' hs'
      simpa only [List.foldl_cons, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hstep
  have hrg0 : ∀ (ys : List Fn) (s : Nat),
      (enumList ys s).map Prod.fst = List.range' s ys.length := by
    intro ys; induction ys with
    | nil => intro s; rfl
    | cons _ ys ih =>
      intro s; simp only [enumList, List.map_cons, List.length_cons, List.range'_succ, ih]
  have hlen : (enumList fns 0).length = fns.length := by
    have := congrArg List.length (hrg0 fns 0); simpa using this
  have hres := hfold (enumList fns 0) 0 .empty 0
    (by rw [hrg0, hlen])
    (fun _ _ hv => by rw [trie_getD_empty] at hv; cases hv) rfl
  simpa only [buildAdjTrie, hlen, Nat.zero_add] using hres

/-! ## 2. Potential Function & Root-Completion Invariant for `tarjanRun` -/

private def unvisCost (adj : Trie (List Nat)) (idx : Trie Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      unvisCost adj idx k +
      match idx.find? k with
      | none => 3 + 2 * (adj.getD k []).length
      | some _ => 0

private theorem unvisCost_empty (adj : Trie (List Nat)) :
    ∀ n, unvisCost adj .empty n = 3 * n + 2 * edgeSum adj n
  | 0 => rfl
  | k + 1 => by
    have h0 : unvisCost adj .empty (k + 1) =
        unvisCost adj .empty k + (3 + 2 * (adj.getD k []).length) := by
      dsimp only [unvisCost]; rw [Trie.find?_empty]
    rw [h0, unvisCost_empty adj k]; dsimp only [edgeSum]; omega

private theorem unvisCost_le_empty (adj : Trie (List Nat)) (idx : Trie Nat) :
    ∀ n, unvisCost adj idx n ≤ unvisCost adj .empty n
  | 0 => Nat.le_refl 0
  | k + 1 => by
    have ih := unvisCost_le_empty adj idx k
    simp only [unvisCost, Trie.find?_empty]
    cases idx.find? k <;> (dsimp only; omega)

private theorem unvisCost_insert_none (adj : Trie (List Nat)) (idx : Trie Nat)
    {u v : Nat} (hnone : idx.find? u = none) :
    ∀ n, u < n →
      unvisCost adj idx n =
        unvisCost adj (idx.insert u v) n + (3 + 2 * (adj.getD u []).length)
  | 0, h => nomatch h
  | k + 1, h => by
    dsimp only [unvisCost]
    by_cases huk : u = k
    · subst huk
      have hrest : ∀ m, m ≤ u → unvisCost adj (idx.insert u v) m = unvisCost adj idx m := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ j ihj =>
          intro hle
          simp only [unvisCost, Trie.find?_insert_ne idx v (by omega : j ≠ u)]
          rw [ihj (by omega)]
      rw [hnone, Trie.find?_insert_self, hrest u (Nat.le_refl _)]; simp only; omega
    · have ih := unvisCost_insert_none adj idx (v := v) hnone k (by omega)
      rw [Trie.find?_insert_ne idx v (Ne.symm huk), ih]
      cases idx.find? k <;> (dsimp only; omega)

private def frameCost : DfsFrame → Nat
  | .enter _ => 0
  | .edge _ vs => 1 + 2 * vs.length
  | .finishEdge _ _ vs => 2 + 2 * vs.length
  | .exit _ => 1

private def framesCost : List DfsFrame → Nat
  | [] => 0
  | f :: fs => frameCost f + framesCost fs

private theorem popUntil_mem_spec (root : Nat) :
    ∀ (stk acc : List Nat) (onSt : Trie Bool),
      stk.Nodup → (∀ u, onSt.getD u false = true → u ∈ stk) →
      let r := popUntil root acc onSt stk
      r.2.1.Nodup ∧
      (∀ x, x ∈ acc ∨ x ∈ stk ↔ x ∈ r.1 ∨ x ∈ r.2.1) ∧
      (∀ u, r.2.2.getD u false = true → u ∈ r.2.1) ∧
      (∀ pfx, stk = pfx ++ [root] → r.2.1 = [] ∧ root ∈ r.1)
  | [], acc, onSt, _, hon =>
    ⟨List.nodup_nil, (fun _ => by simp [popUntil]),
     (fun u hu => absurd (hon u hu) (by simp)),
     (fun pfx hp => by cases pfx <;> simp at hp)⟩
  | v :: vs, acc, onSt, hnd, hon => by
    obtain ⟨hvVs, hvsNd⟩ := List.nodup_cons.mp hnd
    have hon' : ∀ u, (onSt.insert v false).getD u false = true → u ∈ vs := by
      intro u hu
      by_cases huv : u = v
      · subst huv; rw [trie_getD_insert_self] at hu; cases hu
      · rw [trie_getD_insert_ne onSt false false huv] at hu
        exact (List.mem_cons.mp (hon u hu)).resolve_left huv
    dsimp only [popUntil]
    by_cases hvr : (v == root) = true
    · rw [ite_eq_left hvr]
      have heq : v = root := beq_iff_eq.mp hvr
      refine ⟨hvsNd, fun x => ?_, hon', fun pfx hp => ?_⟩
      · simp only [List.mem_cons]
        constructor
        · rintro (h1 | rfl | h2)
          · exact Or.inl (Or.inr h1)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr h2
        · rintro ((rfl | h1) | h2)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
      · cases pfx with
        | nil => simp at hp; exact ⟨hp.2, heq ▸ List.mem_cons_self⟩
        | cons a as =>
          simp only [List.cons_append, List.cons.injEq] at hp
          have hmem : root ∈ vs := hp.2 ▸ List.mem_append_right as List.mem_cons_self
          exact absurd (heq ▸ hmem) hvVs
    · rw [ite_eq_right hvr]
      have hne : v ≠ root := fun h => hvr (beq_iff_eq.mpr h)
      have ih := popUntil_mem_spec root vs (v :: acc) (onSt.insert v false) hvsNd hon'
      refine ⟨ih.1, fun x => ?_, ih.2.2.1, fun pfx hp => ?_⟩
      · have h1 := ih.2.1 x; simp only [List.mem_cons] at h1 ⊢
        constructor
        · rintro (h2 | rfl | h3)
          · exact h1.mp (Or.inl (Or.inr h2))
          · exact h1.mp (Or.inl (Or.inl rfl))
          · exact h1.mp (Or.inr h3)
        · intro h2
          rcases h1.mpr h2 with (rfl | h3) | h4
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h3
          · exact Or.inr (Or.inr h4)
      · cases pfx with
        | nil => simp at hp; exact absurd hp.1 hne
        | cons a as =>
          simp only [List.cons_append, List.cons.injEq] at hp
          exact ih.2.2.2 as hp.2

private def frameNoEnter : DfsFrame → Prop
  | .enter _ => False
  | _ => True

private def frameRunOk (n rIdx : Nat) (st : TarjanState) : DfsFrame → Prop
  | .enter u => u < n ∧ st.idx.find? u = none
  | .edge u vs => (∀ w ∈ vs, w < n) ∧ ∃ i, st.idx.find? u = some i ∧ rIdx ≤ i
  | .finishEdge u v vs =>
      (∀ w ∈ vs, w < n) ∧ (∃ i, st.idx.find? u = some i ∧ rIdx ≤ i) ∧
      (∃ j, st.idx.find? v = some j ∧ rIdx ≤ j)
  | .exit u => ∃ i, st.idx.find? u = some i ∧ rIdx ≤ i

private def exitNodes : List DfsFrame → List Nat
  | [] => []
  | .exit u :: fs => u :: exitNodes fs
  | _ :: fs => exitNodes fs

private theorem popUntil_sublist_tail (u : Nat) :
    ∀ (stk acc : List Nat) (onSt : Trie Bool) (xs : List Nat),
      List.Sublist (u :: xs) stk →
      List.Sublist xs (popUntil u acc onSt stk).2.1
  | [], _, _, _, h => by cases h
  | b :: vs, acc, onSt, xs, h => by
    dsimp only [popUntil]
    by_cases hbu : (b == u) = true
    · rw [ite_eq_left hbu]
      have heq : b = u := beq_iff_eq.mp hbu
      subst heq
      cases h with
      | cons _ h' => exact List.Sublist.trans (List.sublist_cons_self b xs) h'
      | cons_cons _ h' => exact h'
    · rw [ite_eq_right hbu]
      have hne : b ≠ u := fun h' => hbu (beq_iff_eq.mpr h')
      cases h with
      | cons _ h' => exact popUntil_sublist_tail u vs (b :: acc) (onSt.insert b false) xs h'
      | cons_cons _ _ => exact absurd rfl hne

private theorem popUntil_pres_bot (u root : Nat) (hur : u ≠ root) :
    ∀ (stk acc : List Nat) (onSt : Trie Bool) (pfx : List Nat),
      stk = pfx ++ [root] → u ∈ stk →
      ∃ pfx2, (popUntil u acc onSt stk).2.1 = pfx2 ++ [root]
  | [], _, _, pfx, hp, _ => by cases pfx <;> simp at hp
  | b :: vs, acc, onSt, pfx, hp, huStk => by
    dsimp only [popUntil]
    cases pfx with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      simp only [List.mem_singleton] at huStk
      exact absurd huStk hur
    | cons c cs =>
      simp only [List.cons_append, List.cons.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      by_cases hbu : (b == u) = true
      · rw [ite_eq_left hbu]; exact ⟨cs, rfl⟩
      · rw [ite_eq_right hbu]
        have hne : b ≠ u := fun h => hbu (beq_iff_eq.mpr h)
        exact popUntil_pres_bot u root hur (cs ++ [root]) (b :: acc) (onSt.insert b false) cs rfl
          ((List.mem_cons.mp huStk).resolve_left (Ne.symm hne))

private structure TarjanCompInv (n rIdx root : Nat) (frames : List DfsFrame)
    (st : TarjanState) : Prop where
  stkNd : st.stack.Nodup
  stkIdx : ∀ u ∈ st.stack, ∃ i, st.idx.find? u = some i ∧ rIdx ≤ i
  onStk : ∀ u, st.onStack.getD u false = true → u ∈ st.stack
  idxLt : ∀ u i, st.idx.find? u = some i → i < st.nextIdx
  visIn : ∀ u, st.idx.find? u ≠ none → u ∈ st.stack ∨ u ∈ st.sccs.flatten
  lowGe : ∀ u i, st.idx.find? u = some i → rIdx ≤ i → rIdx ≤ st.low.getD u 0
  lowLe : ∀ u i, st.idx.find? u = some i → rIdx ≤ i → st.low.getD u i ≤ i
  rIdxLe : rIdx ≤ st.nextIdx
  framesOk : ∀ f ∈ frames, frameRunOk n rIdx st f
  noEnterTail : ∀ f ∈ frames.tail, frameNoEnter f
  exSub : List.Sublist (exitNodes frames) st.stack
  rootInv :
    (frames = [.enter root] ∧ st.stack = [] ∧ st.nextIdx = rIdx) ∨
    (frames = [] ∧ st.stack = [] ∧ root ∈ st.sccs.flatten) ∨
    (∃ pre, frames = pre ++ [.exit root] ∧
      (∃ pfx, st.stack = pfx ++ [root]) ∧
      st.idx.find? root = some rIdx ∧
      (∀ f ∈ pre, f ≠ .exit root))

private theorem tarjan_noEnterTail_cons {a : DfsFrame} {fs : List DfsFrame}
    (h : ∀ f ∈ (a :: fs).tail, frameNoEnter f) : ∀ f ∈ fs.tail, frameNoEnter f :=
  fun f hf => h f
    (by cases fs with | nil => cases hf | cons _ _ => exact List.mem_cons_of_mem _ hf)

private theorem tarjan_sccs_cons {u : Nat} {c : List Nat} {ss : List (List Nat)}
    (h : u ∈ ss.flatten) : u ∈ (c :: ss).flatten :=
  List.mem_flatten.mpr
    (let ⟨d, hd, hu⟩ := List.mem_flatten.mp h; ⟨d, List.mem_cons_of_mem _ hd, hu⟩)

private theorem tarjanRun_complete {n rIdx root : Nat} {adj : Trie (List Nat)}
    (hAdj : ∀ u v, v ∈ adj.getD u [] → v < n) :
    ∀ (fuel : Nat) (frames : List DfsFrame) (st : TarjanState),
      TarjanCompInv n rIdx root frames st →
      unvisCost adj st.idx n + framesCost frames ≤ fuel →
      let st' := tarjanRun adj fuel frames st
      st'.stack = [] ∧
      (∀ u, st'.onStack.getD u false = true → False) ∧
      (∀ u, st.idx.find? u ≠ none → st'.idx.find? u ≠ none) ∧
      (∀ u, st'.idx.find? u ≠ none → u ∈ st'.sccs.flatten) ∧
      (∀ u i, st'.idx.find? u = some i → i < st'.nextIdx) ∧
      (∀ u, u ∈ st.sccs.flatten → u ∈ st'.sccs.flatten) ∧
      root ∈ st'.sccs.flatten
  | 0, [], st, h, _ => by
    rcases h.rootInv with ⟨h1, _, _⟩ | ⟨_, hstk, hrm⟩ | ⟨pre, hp, _, _, _⟩
    · cases h1
    · exact ⟨hstk, (fun u hu => absurd (h.onStk u hu) (by rw [hstk]; simp)),
        fun _ hi => hi, fun u hu => (h.visIn u hu).resolve_left (by rw [hstk]; simp),
        h.idxLt, fun _ hu => hu, hrm⟩
    · cases pre <;> simp at hp
  | 0, f :: fs, st, h, hfuel => by
    cases f with
    | enter u =>
      have ⟨huLt, huNone⟩ := h.framesOk (.enter u) List.mem_cons_self
      have huc := unvisCost_insert_none adj st.idx (v := 0) huNone n huLt
      omega
    | edge _ _ => simp [framesCost, frameCost] at hfuel
    | finishEdge _ _ _ => simp [framesCost, frameCost] at hfuel
    | exit _ => simp [framesCost, frameCost] at hfuel
  | fuel + 1, [], st, h, _ => by
    rcases h.rootInv with ⟨h1, _, _⟩ | ⟨_, hstk, hrm⟩ | ⟨pre, hp, _, _, _⟩
    · cases h1
    · exact ⟨hstk, (fun u hu => absurd (h.onStk u hu) (by rw [hstk]; simp)),
        fun _ hi => hi, fun u hu => (h.visIn u hu).resolve_left (by rw [hstk]; simp),
        h.idxLt, fun _ hu => hu, hrm⟩
    · cases pre <;> simp at hp
  | fuel + 1, .enter u :: fs, st, h, hfuel => by
    have ⟨huLt, huNone⟩ := h.framesOk (.enter u) List.mem_cons_self
    dsimp only [tarjanRun]; rw [huNone]
    let uIdx := st.nextIdx
    let st' : TarjanState := {
      nextIdx := uIdx + 1, idx := st.idx.insert u uIdx, low := st.low.insert u uIdx,
      onStack := st.onStack.insert u true, stack := u :: st.stack, sccs := st.sccs }
    have huNotStk : u ∉ st.stack := fun hm => by
      obtain ⟨_, hi, _⟩ := h.stkIdx u hm; rw [huNone] at hi; cases hi
    have hCostEq := unvisCost_insert_none adj st.idx (v := uIdx) huNone n huLt
    have hfuel' : unvisCost adj st'.idx n + framesCost (.edge u (adj.getD u []) :: .exit u :: fs)
        ≤ fuel := by
      simp only [framesCost, frameCost] at hfuel ⊢; dsimp only [st']; omega
    have hInv' : TarjanCompInv n rIdx root (.edge u (adj.getD u []) :: .exit u :: fs) st' := by
      refine ⟨List.nodup_cons.mpr ⟨huNotStk, h.stkNd⟩, ?_, ?_, ?_, ?_, ?_, ?_,
        Nat.le_succ_of_le h.rIdxLe, ?_, ?_, ?_, ?_⟩
      · intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
        · exact ⟨uIdx, Trie.find?_insert_self _ _ _, h.rIdxLe⟩
        · obtain ⟨i, hi, hge⟩ := h.stkIdx w hw'
          have hwu : w ≠ u := fun heq => huNotStk (heq ▸ hw')
          exact ⟨i, by dsimp only [st']; rw [Trie.find?_insert_ne _ _ hwu]; exact hi, hge⟩
      · intro w hw; by_cases hwu : w = u
        · subst hwu; exact List.mem_cons_self
        · rw [trie_getD_insert_ne st.onStack true false hwu] at hw
          exact List.mem_cons_of_mem _ (h.onStk w hw)
      · intro w i hi; dsimp only [st'] at hi ⊢; rw [Trie.find?_insert] at hi
        by_cases hwu : w = u
        · simp only [hwu, ↓reduceIte, Option.some.injEq] at hi; subst hi; omega
        · simp only [hwu, ↓reduceIte] at hi; exact Nat.lt_succ_of_lt (h.idxLt w i hi)
      · intro w hw; dsimp only [st'] at hw; rw [Trie.find?_insert] at hw
        by_cases hwu : w = u
        · subst hwu; exact Or.inl List.mem_cons_self
        · simp only [hwu, ↓reduceIte] at hw
          exact (h.visIn w hw).elim (fun hm => Or.inl (List.mem_cons_of_mem _ hm)) Or.inr
      · intro w i hi hge; dsimp only [st'] at hi ⊢; rw [Trie.find?_insert] at hi
        by_cases hwu : w = u
        · subst hwu; rw [trie_getD_insert_self]; exact h.rIdxLe
        · simp only [hwu, ↓reduceIte] at hi
          rw [trie_getD_insert_ne st.low uIdx 0 hwu]; exact h.lowGe w i hi hge
      · intro w i hi hge; dsimp only [st'] at hi ⊢; rw [Trie.find?_insert] at hi
        by_cases hwu : w = u
        · subst hwu; simp only [↓reduceIte, Option.some.injEq] at hi; subst hi
          rw [trie_getD_insert_self]; exact Nat.le_refl _
        · simp only [hwu, ↓reduceIte] at hi
          rw [trie_getD_insert_ne st.low uIdx i hwu]; exact h.lowLe w i hi hge
      · intro f hf; rcases List.mem_cons.mp hf with rfl | hf1
        · exact ⟨fun w hw => hAdj u w hw, ⟨uIdx, Trie.find?_insert_self _ _ _, h.rIdxLe⟩⟩
        · rcases List.mem_cons.mp hf1 with rfl | hf2
          · exact ⟨uIdx, Trie.find?_insert_self _ _ _, h.rIdxLe⟩
          · have hfo := h.framesOk f (List.mem_cons_of_mem _ hf2)
            have hne := h.noEnterTail f hf2
            cases f with
            | enter _ => exact False.elim hne
            | edge a vs =>
              obtain ⟨hvs, i, hi, hge⟩ := hfo
              have hau : a ≠ u := fun heq => by rw [heq, huNone] at hi; cases hi
              exact ⟨hvs, i, by rw [Trie.find?_insert_ne _ _ hau]; exact hi, hge⟩
            | finishEdge a b vs =>
              obtain ⟨hvs, ⟨i, hi, hge⟩, ⟨j, hj, hge2⟩⟩ := hfo
              have hau : a ≠ u := fun heq => by rw [heq, huNone] at hi; cases hi
              have hbu : b ≠ u := fun heq => by rw [heq, huNone] at hj; cases hj
              exact ⟨hvs, ⟨i, by rw [Trie.find?_insert_ne _ _ hau]; exact hi, hge⟩,
                ⟨j, by rw [Trie.find?_insert_ne _ _ hbu]; exact hj, hge2⟩⟩
            | exit a =>
              obtain ⟨i, hi, hge⟩ := hfo
              have hau : a ≠ u := fun heq => by rw [heq, huNone] at hi; cases hi
              exact ⟨i, by rw [Trie.find?_insert_ne _ _ hau]; exact hi, hge⟩
      · intro f hf; rcases List.mem_cons.mp hf with rfl | hf1
        · trivial
        · exact h.noEnterTail f hf1
      · dsimp only [exitNodes, st']; exact List.Sublist.cons_cons u h.exSub
      · rcases h.rootInv with ⟨h1, hstk, hni⟩ | ⟨h1, _, _⟩ | ⟨pre, hp, ⟨pfx, hstk⟩, hrIdx, hpre⟩
        · simp only [List.cons.injEq] at h1
          obtain ⟨⟨rfl⟩, rfl⟩ := h1
          refine Or.inr (Or.inr ⟨[.edge root (adj.getD root [])], rfl,
            ⟨[], by simp [st', hstk]⟩, ?_, fun f hf => by simp at hf; subst hf; simp⟩)
          dsimp only [st', uIdx]; rw [hni, Trie.find?_insert_self]
        · cases h1
        · cases pre with
          | nil => simp at hp
          | cons a as =>
            simp only [List.cons_append, List.cons.injEq] at hp
            obtain ⟨rfl, rfl⟩ := hp
            have hru : root ≠ u := fun heq => by rw [heq, huNone] at hrIdx; cases hrIdx
            refine Or.inr (Or.inr ⟨.edge u (adj.getD u []) :: .exit u :: as, by simp,
              ⟨u :: pfx, by simp [st', hstk]⟩,
              by dsimp only [st']; rw [Trie.find?_insert_ne _ _ hru]; exact hrIdx,
              fun f hf => ?_⟩)
            rcases List.mem_cons.mp hf with rfl | hf1
            · simp
            · rcases List.mem_cons.mp hf1 with rfl | hf2
              · intro heq; injection heq with h1; exact hru h1.symm
              · exact hpre f (List.mem_cons_of_mem _ hf2)
    have hrec := tarjanRun_complete hAdj fuel _ st' hInv' hfuel'
    refine ⟨hrec.1, hrec.2.1, fun w hw => hrec.2.2.1 w ?_, hrec.2.2.2⟩
    dsimp only [st']; rw [Trie.find?_insert]; by_cases hwu : w = u <;> simp [hwu, hw]
  | fuel + 1, .edge u [] :: fs, st, h, hfuel => by
    dsimp only [tarjanRun]
    have hfuel' : unvisCost adj st.idx n + framesCost fs ≤ fuel := by
      simp only [framesCost, frameCost] at hfuel ⊢; omega
    have hInv' : TarjanCompInv n rIdx root fs st := by
      refine ⟨h.stkNd, h.stkIdx, h.onStk, h.idxLt, h.visIn, h.lowGe, h.lowLe, h.rIdxLe,
        fun f hf => h.framesOk f (List.mem_cons_of_mem _ hf),
        tarjan_noEnterTail_cons h.noEnterTail, h.exSub, ?_⟩
      rcases h.rootInv with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨pre, hp, hstk, hrIdx, hpre⟩
      · cases h1
      · cases h1
      · cases pre with
        | nil => simp at hp
        | cons a as =>
          simp only [List.cons_append, List.cons.injEq] at hp
          exact Or.inr (Or.inr ⟨as, hp.2, hstk, hrIdx,
            fun f hf => hpre f (List.mem_cons_of_mem _ hf)⟩)
    exact tarjanRun_complete hAdj fuel fs st hInv' hfuel'
  | fuel + 1, .edge u (v :: vs) :: fs, st, h, hfuel => by
    have ⟨hvsLt, huIdx⟩ := h.framesOk (.edge u (v :: vs)) List.mem_cons_self
    dsimp only [tarjanRun]
    cases hv : st.idx.find? v with
    | none =>
      have hvLt : v < n := hvsLt v List.mem_cons_self
      have hCostEq := unvisCost_insert_none adj st.idx (v := st.nextIdx) hv n hvLt
      cases fuel with
      | zero => simp only [framesCost, frameCost, List.length_cons] at hfuel; omega
      | succ fuel2 =>
        dsimp only [tarjanRun]; rw [hv]
        let vIdx := st.nextIdx
        let st' : TarjanState := {
          nextIdx := vIdx + 1, idx := st.idx.insert v vIdx, low := st.low.insert v vIdx,
          onStack := st.onStack.insert v true, stack := v :: st.stack, sccs := st.sccs }
        have hvNotStk : v ∉ st.stack := fun hm => by
          obtain ⟨_, hi, _⟩ := h.stkIdx v hm; rw [hv] at hi; cases hi
        have hfuel2 : unvisCost adj st'.idx n + framesCost
            (.edge v (adj.getD v []) :: .exit v :: .finishEdge u v vs :: fs) ≤ fuel2 := by
          simp only [framesCost, frameCost, List.length_cons] at hfuel ⊢
          dsimp only [st', vIdx] at *; omega
        have hInv2 : TarjanCompInv n rIdx root
            (.edge v (adj.getD v []) :: .exit v :: .finishEdge u v vs :: fs) st' := by
          refine ⟨List.nodup_cons.mpr ⟨hvNotStk, h.stkNd⟩, ?_, ?_, ?_, ?_, ?_, ?_,
            Nat.le_succ_of_le h.rIdxLe, ?_, ?_, ?_, ?_⟩
          · intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
            · exact ⟨vIdx, Trie.find?_insert_self _ _ _, h.rIdxLe⟩
            · obtain ⟨i, hi, hge⟩ := h.stkIdx w hw'
              have hwv : w ≠ v := fun heq => hvNotStk (heq ▸ hw')
              exact ⟨i, by dsimp only [st']; rw [Trie.find?_insert_ne _ _ hwv]; exact hi, hge⟩
          · intro w hw; by_cases hwv : w = v
            · subst hwv; exact List.mem_cons_self
            · rw [trie_getD_insert_ne st.onStack true false hwv] at hw
              exact List.mem_cons_of_mem _ (h.onStk w hw)
          · intro w i hi; dsimp only [st'] at hi ⊢; rw [Trie.find?_insert] at hi
            by_cases hwv : w = v
            · simp only [hwv, ↓reduceIte, Option.some.injEq] at hi; subst hi; omega
            · simp only [hwv, ↓reduceIte] at hi; exact Nat.lt_succ_of_lt (h.idxLt w i hi)
          · intro w hw; dsimp only [st'] at hw; rw [Trie.find?_insert] at hw
            by_cases hwv : w = v
            · subst hwv; exact Or.inl List.mem_cons_self
            · simp only [hwv, ↓reduceIte] at hw
              exact (h.visIn w hw).elim (fun hm => Or.inl (List.mem_cons_of_mem _ hm)) Or.inr
          · intro w i hi hge; dsimp only [st'] at hi ⊢; rw [Trie.find?_insert] at hi
            by_cases hwv : w = v
            · subst hwv; rw [trie_getD_insert_self]; exact h.rIdxLe
            · simp only [hwv, ↓reduceIte] at hi
              rw [trie_getD_insert_ne st.low vIdx 0 hwv]; exact h.lowGe w i hi hge
          · intro w i hi hge; dsimp only [st'] at hi ⊢; rw [Trie.find?_insert] at hi
            by_cases hwv : w = v
            · subst hwv; simp only [↓reduceIte, Option.some.injEq] at hi; subst hi
              rw [trie_getD_insert_self]; exact Nat.le_refl _
            · simp only [hwv, ↓reduceIte] at hi
              rw [trie_getD_insert_ne st.low vIdx i hwv]; exact h.lowLe w i hi hge
          · intro f hf
            rcases List.mem_cons.mp hf with rfl | hf1
            · exact ⟨fun w hw => hAdj v w hw, ⟨vIdx, Trie.find?_insert_self _ _ _, h.rIdxLe⟩⟩
            · rcases List.mem_cons.mp hf1 with rfl | hf2
              · exact ⟨vIdx, Trie.find?_insert_self _ _ _, h.rIdxLe⟩
              · rcases List.mem_cons.mp hf2 with rfl | hf3
                · obtain ⟨i, hi, hge⟩ := huIdx
                  have huv : u ≠ v := fun heq => by rw [heq, hv] at hi; cases hi
                  exact ⟨fun w hw => hvsLt w (List.mem_cons_of_mem _ hw),
                    ⟨i, by rw [Trie.find?_insert_ne _ _ huv]; exact hi, hge⟩,
                    ⟨vIdx, Trie.find?_insert_self _ _ _, h.rIdxLe⟩⟩
                · have hfo := h.framesOk f (List.mem_cons_of_mem _ hf3)
                  have hne := h.noEnterTail f hf3
                  cases f with
                  | enter _ => exact False.elim hne
                  | edge a as' =>
                    obtain ⟨hvs', i, hi, hge⟩ := hfo
                    have hav : a ≠ v := fun heq => by rw [heq, hv] at hi; cases hi
                    exact ⟨hvs', i, by rw [Trie.find?_insert_ne _ _ hav]; exact hi, hge⟩
                  | finishEdge a b as' =>
                    obtain ⟨hvs', ⟨i, hi, hge⟩, ⟨j, hj, hge2⟩⟩ := hfo
                    have hav : a ≠ v := fun heq => by rw [heq, hv] at hi; cases hi
                    have hbv : b ≠ v := fun heq => by rw [heq, hv] at hj; cases hj
                    exact ⟨hvs', ⟨i, by rw [Trie.find?_insert_ne _ _ hav]; exact hi, hge⟩,
                      ⟨j, by rw [Trie.find?_insert_ne _ _ hbv]; exact hj, hge2⟩⟩
                  | exit a =>
                    obtain ⟨i, hi, hge⟩ := hfo
                    have hav : a ≠ v := fun heq => by rw [heq, hv] at hi; cases hi
                    exact ⟨i, by rw [Trie.find?_insert_ne _ _ hav]; exact hi, hge⟩
          · intro f hf
            rcases List.mem_cons.mp hf with rfl | hf1
            · trivial
            · rcases List.mem_cons.mp hf1 with rfl | hf2
              · trivial
              · exact h.noEnterTail f hf2
          · dsimp only [exitNodes, st']; exact List.Sublist.cons_cons v h.exSub
          · rcases h.rootInv with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨pre, hp, ⟨pfx, hstk⟩, hrIdx, hpre⟩
            · cases h1
            · cases h1
            · cases pre with
              | nil => simp at hp
              | cons a as =>
                simp only [List.cons_append, List.cons.injEq] at hp
                have hrv : root ≠ v := fun heq => by rw [heq, hv] at hrIdx; cases hrIdx
                refine Or.inr (Or.inr
                  ⟨.edge v (adj.getD v []) :: .exit v :: .finishEdge u v vs :: as,
                  by simp [hp.2], ⟨v :: pfx, by simp [st', hstk]⟩,
                  by dsimp only [st']; rw [Trie.find?_insert_ne _ _ hrv]; exact hrIdx,
                  fun f hf => ?_⟩)
                rcases List.mem_cons.mp hf with rfl | hf1
                · simp
                · rcases List.mem_cons.mp hf1 with rfl | hf2
                  · intro heq; injection heq with h1; exact hrv h1.symm
                  · rcases List.mem_cons.mp hf2 with rfl | hf3
                    · simp
                    · exact hpre f (List.mem_cons_of_mem _ hf3)
        have hrec := tarjanRun_complete hAdj fuel2 _ st' hInv2 hfuel2
        refine ⟨hrec.1, hrec.2.1, fun w hw => hrec.2.2.1 w ?_, hrec.2.2.2⟩
        dsimp only [st']; rw [Trie.find?_insert]; by_cases hwv : w = v <;> simp [hwv, hw]
    | some vIdx =>
      have hfuel' : unvisCost adj st.idx n + framesCost (.edge u vs :: fs) ≤ fuel := by
        simp only [framesCost, frameCost, List.length_cons] at hfuel ⊢; omega
      have hLowUpd : ∀ (st1 : TarjanState),
          (st1 = st ∨ (st.onStack.getD v false = true ∧ vIdx < st.low.getD u vIdx ∧
            st1 = { st with low := st.low.insert u vIdx })) →
          TarjanCompInv n rIdx root (.edge u vs :: fs) st1 := by
        intro st1 hst1
        have hFrames : ∀ f ∈ (.edge u vs :: fs), frameRunOk n rIdx st f := fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hf1
          · exact ⟨fun w hw => hvsLt w (List.mem_cons_of_mem _ hw), huIdx⟩
          · exact h.framesOk f (List.mem_cons_of_mem _ hf1)
        have hRoot :
            (∃ pre, .edge u vs :: fs = pre ++ [.exit root] ∧ (∃ pfx, st.stack = pfx ++ [root]) ∧
              st.idx.find? root = some rIdx ∧ ∀ f ∈ pre, f ≠ .exit root) := by
          rcases h.rootInv with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨pre, hp, hstk, hrIdx, hpre⟩
          · cases h1
          · cases h1
          · cases pre with
            | nil => simp at hp
            | cons a as =>
              simp only [List.cons_append, List.cons.injEq] at hp
              exact ⟨.edge u vs :: as, by simp [hp.2], hstk, hrIdx, fun f hf =>
                (List.mem_cons.mp hf).elim (fun he => by subst he; simp)
                  (fun hm => hpre f (List.mem_cons_of_mem _ hm))⟩
        rcases hst1 with rfl | ⟨honV, hlt, rfl⟩
        · exact ⟨h.stkNd, h.stkIdx, h.onStk, h.idxLt, h.visIn, h.lowGe, h.lowLe, h.rIdxLe,
            hFrames, h.noEnterTail, h.exSub, Or.inr (Or.inr hRoot)⟩
        · obtain ⟨iv, hiv, hvGe⟩ := h.stkIdx v (h.onStk v honV)
          rw [hv] at hiv; injection hiv with hveq; subst hveq
          refine ⟨h.stkNd, h.stkIdx, h.onStk, h.idxLt, h.visIn, ?_, ?_, h.rIdxLe,
            hFrames, h.noEnterTail, h.exSub, Or.inr (Or.inr hRoot)⟩
          · intro w i hi hge; by_cases hwu : w = u
            · subst hwu; rw [trie_getD_insert_self]; exact hvGe
            · rw [trie_getD_insert_ne st.low vIdx 0 hwu]; exact h.lowGe w i hi hge
          · intro w i hi hge; by_cases hwu : w = u
            · subst hwu; rw [trie_getD_insert_self]
              have hle := h.lowLe w i hi hge
              dsimp only [Trie.getD] at hlt hle
              cases hlu : st.low.find? w <;> simp [hlu] at hlt hle <;> omega
            · rw [trie_getD_insert_ne st.low vIdx i hwu]; exact h.lowLe w i hi hge
      by_cases honV : st.onStack.getD v false = true
      · simp only [honV, ↓reduceIte]
        by_cases hlt : vIdx < st.low.getD u vIdx
        · simp only [hlt, ↓reduceIte]
          exact tarjanRun_complete hAdj fuel _ _ (hLowUpd _ (Or.inr ⟨honV, hlt, rfl⟩)) hfuel'
        · simp only [hlt, ↓reduceIte]
          exact tarjanRun_complete hAdj fuel _ _ (hLowUpd _ (Or.inl rfl)) hfuel'
      · simp only [honV]
        exact tarjanRun_complete hAdj fuel _ _ (hLowUpd _ (Or.inl rfl)) hfuel'
  | fuel + 1, .finishEdge u v vs :: fs, st, h, hfuel => by
    have ⟨hvsLt, huIdx, ⟨vj, hvj, hvGe⟩⟩ := h.framesOk (.finishEdge u v vs) List.mem_cons_self
    dsimp only [tarjanRun]
    have hfuel' : unvisCost adj st.idx n + framesCost (.edge u vs :: fs) ≤ fuel := by
      simp only [framesCost, frameCost] at hfuel ⊢; omega
    have hFrames : ∀ f ∈ (.edge u vs :: fs), frameRunOk n rIdx st f := fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hf1
      · exact ⟨hvsLt, huIdx⟩
      · exact h.framesOk f (List.mem_cons_of_mem _ hf1)
    have hRoot :
        (∃ pre, .edge u vs :: fs = pre ++ [.exit root] ∧ (∃ pfx, st.stack = pfx ++ [root]) ∧
          st.idx.find? root = some rIdx ∧ ∀ f ∈ pre, f ≠ .exit root) := by
      rcases h.rootInv with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨pre, hp, hstk, hrIdx, hpre⟩
      · cases h1
      · cases h1
      · cases pre with
        | nil => simp at hp
        | cons a as =>
          simp only [List.cons_append, List.cons.injEq] at hp
          exact ⟨.edge u vs :: as, by simp [hp.2], hstk, hrIdx, fun f hf =>
            (List.mem_cons.mp hf).elim (fun he => by subst he; simp)
              (fun hm => hpre f (List.mem_cons_of_mem _ hm))⟩
    by_cases hlt : st.low.getD v (st.low.getD u 0) < st.low.getD u 0
    · rw [ite_eq_left hlt]
      have hvLowGe : rIdx ≤ st.low.getD v (st.low.getD u 0) := by
        have h1 := h.lowGe v vj hvj hvGe
        obtain ⟨ui, hui, huGe⟩ := huIdx
        have h2 := h.lowGe u ui hui huGe
        dsimp only [Trie.getD] at h1 h2 ⊢
        cases hfv : st.low.find? v with
        | none => simp only [Option.getD_none]; exact h2
        | some lv => simp only [hfv, Option.getD_some] at h1 ⊢; exact h1
      have hInv' : TarjanCompInv n rIdx root (.edge u vs :: fs)
          { st with low := st.low.insert u (st.low.getD v (st.low.getD u 0)) } := by
        refine ⟨h.stkNd, h.stkIdx, h.onStk, h.idxLt, h.visIn, ?_, ?_, h.rIdxLe,
          hFrames, h.noEnterTail, h.exSub, Or.inr (Or.inr hRoot)⟩
        · intro w i hi hge; by_cases hwu : w = u
          · subst hwu; rw [trie_getD_insert_self]; exact hvLowGe
          · rw [trie_getD_insert_ne st.low _ 0 hwu]; exact h.lowGe w i hi hge
        · intro w i hi hge; by_cases hwu : w = u
          · subst hwu; rw [trie_getD_insert_self]
            have hle := h.lowLe w i hi hge
            dsimp only [Trie.getD] at hlt hle ⊢
            cases hlu : st.low.find? w with
            | none => simp only [hlu, Option.getD_none] at hlt; omega
            | some lw => simp only [hlu, Option.getD_some] at hlt hle ⊢; omega
          · rw [trie_getD_insert_ne st.low _ i hwu]; exact h.lowLe w i hi hge
      exact tarjanRun_complete hAdj fuel _ _ hInv' hfuel'
    · rw [ite_eq_right hlt]
      exact tarjanRun_complete hAdj fuel _ _
        ⟨h.stkNd, h.stkIdx, h.onStk, h.idxLt, h.visIn, h.lowGe, h.lowLe, h.rIdxLe,
         hFrames, h.noEnterTail, h.exSub, Or.inr (Or.inr hRoot)⟩ hfuel'
  | fuel + 1, .exit u :: fs, st, h, hfuel => by
    dsimp only [tarjanRun]
    have hfuel' : unvisCost adj st.idx n + framesCost fs ≤ fuel := by
      simp only [framesCost, frameCost] at hfuel ⊢; omega
    have hFrames' : ∀ f ∈ fs, frameRunOk n rIdx st f :=
      fun f hf => h.framesOk f (List.mem_cons_of_mem _ hf)
    have hNoEnt' : ∀ f ∈ fs.tail, frameNoEnter f := tarjan_noEnterTail_cons h.noEnterTail
    rcases h.rootInv with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨pre, hp, ⟨pfx, hstk⟩, hrIdx, hpre⟩
    · cases h1
    · cases h1
    · cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hp; obtain ⟨⟨rfl⟩, rfl⟩ := hp
        have hIdxEq : st.idx.getD root 0 = rIdx := by simp [Trie.getD, hrIdx]
        have hLe := h.lowLe root rIdx hrIdx (Nat.le_refl _)
        have hGe := h.lowGe root rIdx hrIdx (Nat.le_refl _)
        have hLowEq : st.low.getD root (st.idx.getD root 0) = st.idx.getD root 0 := by
          rw [hIdxEq]; dsimp only [Trie.getD] at hLe hGe ⊢
          cases hfl : st.low.find? root <;> simp [hfl] at hLe hGe ⊢ <;> omega
        rw [hLowEq, beq_self_eq_true]; simp only [↓reduceIte]
        have hpop := popUntil_mem_spec root st.stack [] st.onStack h.stkNd h.onStk
        have ⟨hstk0, hrm⟩ := hpop.2.2.2 pfx hstk
        have hInv' : TarjanCompInv n rIdx root []
            { st with
              stack := (popUntil root [] st.onStack st.stack).2.1,
              onStack := (popUntil root [] st.onStack st.stack).2.2,
              sccs := (popUntil root [] st.onStack st.stack).1 :: st.sccs } := by
          refine ⟨hpop.1, (fun w hw => by rw [hstk0] at hw; cases hw), hpop.2.2.1, h.idxLt, ?_,
            h.lowGe, h.lowLe, h.rIdxLe, (fun _ hf => by cases hf), (fun _ hf => by cases hf),
            List.nil_sublist _,
            Or.inr (Or.inl ⟨rfl, hstk0, List.mem_flatten.mpr ⟨_, List.mem_cons_self, hrm⟩⟩)⟩
          intro w hw; rcases h.visIn w hw with hws | hwc
          · rcases (hpop.2.1 w).mp (Or.inr hws) with h1 | h2
            · exact Or.inr (List.mem_flatten.mpr ⟨_, List.mem_cons_self, h1⟩)
            · exact Or.inl h2
          · exact Or.inr (tarjan_sccs_cons hwc)
        have hrec := tarjanRun_complete hAdj fuel [] _ hInv' hfuel'
        exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
          fun w hw => hrec.2.2.2.2.2.1 w (tarjan_sccs_cons hw), hrec.2.2.2.2.2.2⟩
      | cons a as =>
        simp only [List.cons_append, List.cons.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
        have hur : u ≠ root := fun heq => hpre (.exit u) List.mem_cons_self (by rw [heq])
        have hSubTail := popUntil_sublist_tail u st.stack [] st.onStack
          (exitNodes (as ++ [.exit root])) (by exact h.exSub)
        by_cases hcond : (st.low.getD u (st.idx.getD u 0) == st.idx.getD u 0) = true
        · rw [ite_eq_left hcond]
          have hpop := popUntil_mem_spec u st.stack [] st.onStack h.stkNd h.onStk
          obtain ⟨pfx2, hpfx2⟩ := popUntil_pres_bot u root hur st.stack [] st.onStack pfx hstk
            (h.exSub.subset List.mem_cons_self)
          have hInv' : TarjanCompInv n rIdx root (as ++ [.exit root])
              { st with
                stack := (popUntil u [] st.onStack st.stack).2.1,
                onStack := (popUntil u [] st.onStack st.stack).2.2,
                sccs := (popUntil u [] st.onStack st.stack).1 :: st.sccs } := by
            refine ⟨hpop.1, fun w hw => h.stkIdx w ((hpop.2.1 w).mpr (Or.inr hw) |>.resolve_left
                (by simp)), hpop.2.2.1, h.idxLt, ?_, h.lowGe, h.lowLe, h.rIdxLe, hFrames',
              hNoEnt', hSubTail, Or.inr (Or.inr ⟨as, rfl, ⟨pfx2, hpfx2⟩, hrIdx,
                fun f hf => hpre f (List.mem_cons_of_mem _ hf)⟩)⟩
            intro w hw; rcases h.visIn w hw with hws | hwc
            · rcases (hpop.2.1 w).mp (Or.inr hws) with h1 | h2
              · exact Or.inr (List.mem_flatten.mpr ⟨_, List.mem_cons_self, h1⟩)
              · exact Or.inl h2
            · exact Or.inr (tarjan_sccs_cons hwc)
          have hrec := tarjanRun_complete hAdj fuel _ _ hInv' hfuel'
          exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
            fun w hw => hrec.2.2.2.2.2.1 w (tarjan_sccs_cons hw), hrec.2.2.2.2.2.2⟩
        · rw [ite_eq_right hcond]
          exact tarjanRun_complete hAdj fuel _ _
            ⟨h.stkNd, h.stkIdx, h.onStk, h.idxLt, h.visIn, h.lowGe, h.lowLe, h.rIdxLe,
             hFrames', hNoEnt', List.Sublist.trans (List.sublist_cons_self u _) h.exSub,
             Or.inr (Or.inr ⟨as, rfl, ⟨pfx, hstk⟩, hrIdx,
               fun f hf => hpre f (List.mem_cons_of_mem _ hf)⟩)⟩ hfuel'

private theorem tarjanOuter_complete {n fuel : Nat} {adj : Trie (List Nat)}
    (hAdj : ∀ u v, v ∈ adj.getD u [] → v < n)
    (hFuel : unvisCost adj .empty n ≤ fuel) :
    ∀ (us : List Nat) (st : TarjanState),
      (∀ u ∈ us, u < n) →
      st.stack = [] →
      (∀ u, st.onStack.getD u false = true → False) →
      (∀ u, st.idx.find? u ≠ none → u ∈ st.sccs.flatten) →
      (∀ u i, st.idx.find? u = some i → i < st.nextIdx) →
      let st' := tarjanOuter adj fuel us st
      (∀ u, u ∈ st.sccs.flatten → u ∈ st'.sccs.flatten) ∧
      (∀ u ∈ us, u ∈ st'.sccs.flatten)
  | [], st, _, _, _, _, _ => ⟨fun _ hu => hu, fun _ h => by cases h⟩
  | u :: us, st, hus, hstk, hon, hvis, hilt => by
    dsimp only [tarjanOuter]
    cases hu : st.idx.find? u with
    | some _ =>
      have ih := tarjanOuter_complete hAdj hFuel us st
        (fun w hw => hus w (List.mem_cons_of_mem _ hw)) hstk hon hvis hilt
      exact ⟨ih.1, fun w hw => (List.mem_cons.mp hw).elim
        (fun heq => heq ▸ ih.1 u (hvis u (by rw [hu]; simp))) (ih.2 w)⟩
    | none =>
      have hInv0 : TarjanCompInv n st.nextIdx u [.enter u] st :=
        ⟨(by rw [hstk]; exact List.nodup_nil),
         (fun w hw => by rw [hstk] at hw; cases hw),
         fun w hw => False.elim (hon w hw),
         hilt,
         fun w hw => Or.inr (hvis w hw),
         fun w i hi hge => absurd (hilt w i hi) (by omega),
         fun w i hi hge => absurd (hilt w i hi) (by omega),
         Nat.le_refl _,
         (fun f hf => by
           simp only [List.mem_singleton] at hf; subst hf; exact ⟨hus u List.mem_cons_self, hu⟩),
         (fun _ hf => by cases hf),
         List.nil_sublist _,
         Or.inl ⟨rfl, hstk, rfl⟩⟩
      have hCost0 : unvisCost adj st.idx n + framesCost [.enter u] ≤ fuel := by
        simp only [framesCost, frameCost, Nat.add_zero]
        exact Nat.le_trans (unvisCost_le_empty adj st.idx n) hFuel
      have hrun := tarjanRun_complete hAdj fuel [.enter u] st hInv0 hCost0
      have ih := tarjanOuter_complete hAdj hFuel us (tarjanRun adj fuel [.enter u] st)
        (fun w hw => hus w (List.mem_cons_of_mem _ hw)) hrun.1 hrun.2.1 hrun.2.2.2.1 hrun.2.2.2.2.1
      refine ⟨fun w hw => ih.1 w (hrun.2.2.2.2.2.1 w hw), fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact ih.1 w hrun.2.2.2.2.2.2
      · exact ih.2 w hw'

private theorem sccFilterMap_flatten_eq (fns : List Fn) :
    ∀ (ss : List (List Nat)), (ss.filterMap fun is =>
      let scc := is.filterMap (nthOpt fns); if scc.isEmpty then none else some scc).flatten =
      ss.flatten.filterMap (nthOpt fns)
  | [] => rfl
  | is :: ss => by
    dsimp only [List.filterMap, List.flatten_cons]; rw [List.filterMap_append]
    cases he : (is.filterMap (nthOpt fns)).isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte, List.flatten_cons]
      rw [sccFilterMap_flatten_eq fns ss]
    · simp only [↓reduceIte]
      rw [List.isEmpty_iff.mp he, List.nil_append]; exact sccFilterMap_flatten_eq fns ss

public section

/-- **Symbolic Tarjan SCC Completeness (`mem_sccOrder_flatten_of_mem`):**
every function `f ∈ fns` belongs to `(sccOrder fns).flatten` (proved symbolically with ZERO
kernel reduction of `sccOrder`!). -/
theorem mem_sccOrder_flatten_of_mem {fns : List Fn} {f : Fn} (hf : f ∈ fns) :
    f ∈ (sccOrder fns).flatten := by
  obtain ⟨i, hi, hnth⟩ := nthOpt_of_mem fns hf
  have hAdjP := buildAdjTrie_props fns
  have hFuel : unvisCost (buildAdjTrie fns).1 .empty fns.length ≤
      3 * fns.length + 2 * (buildAdjTrie fns).2 + 4 := by
    rw [unvisCost_empty, hAdjP.2]; omega
  have hNodes : ∀ u ∈ (enumList fns 0).map Prod.fst, u < fns.length := fun u hu => by
    have := ((mem_enumList_fst fns 0 u).mp hu).2; simpa using this
  have hOut := tarjanOuter_complete hAdjP.1 hFuel ((enumList fns 0).map Prod.fst) {}
    hNodes rfl (fun u hu => by rw [trie_getD_empty] at hu; cases hu)
    (fun u hu => by simp [Trie.find?_empty] at hu)
    (fun u _ hu => by simp [Trie.find?_empty] at hu)
  have hiMem : i ∈ (enumList fns 0).map Prod.fst :=
    (mem_enumList_fst fns 0 i).mpr ⟨Nat.zero_le _, by simpa using hi⟩
  have hiScc : i ∈ (tarjanOuter (buildAdjTrie fns).1
      (3 * fns.length + 2 * (buildAdjTrie fns).2 + 4)
      ((enumList fns 0).map Prod.fst) {}).sccs.flatten :=
    hOut.2 i hiMem
  dsimp only [sccOrder]
  rw [sccFilterMap_flatten_eq]
  obtain ⟨c, hc, hic⟩ := List.mem_flatten.mp hiScc
  have hiRev : i ∈ (tarjanOuter (buildAdjTrie fns).1
      (3 * fns.length + 2 * (buildAdjTrie fns).2 + 4)
      ((enumList fns 0).map Prod.fst) {}).sccs.reverse.flatten :=
    List.mem_flatten.mpr ⟨c, List.mem_reverse.mpr hc, hic⟩
  exact List.mem_filterMap.mpr ⟨i, hiRev, hnth⟩

end

public section

/-! ## 3. `O(N)` Trie-Based Symbol-List Disjointness Checker -/

/-- 10-bit bucket hash for `Sym` (keeps `Trie` depth `≤ 10`). -/
@[expose] def sccSymHash (s : Sym) : Nat :=
  s.toByteArray.data.toList.foldl (fun h b => (h * 31 + b.toNat) % 1024) 0

/-- Insert a symbol into its 10-bit `Trie` bucket. -/
@[expose] def sccSymTrieInsert (t : Trie (List Sym)) (s : Sym) : Trie (List Sym) :=
  let h := sccSymHash s
  t.insert h (s :: (t.find? h).getD [])

/-- Membership lookup in a 10-bit `Trie (List Sym)` bucket table. -/
@[expose] def sccSymTrieContains (t : Trie (List Sym)) (s : Sym) : Bool :=
  ((t.find? (sccSymHash s)).getD []).any (· == s)

/-- `O(|xs| + |ys|)` `Trie`-based symbol-list disjointness checker (10-bit bucket hash). -/
@[expose] def checkDisjSymTrie (xs ys : List Sym) : Bool :=
  let t := ys.foldl sccSymTrieInsert Trie.empty
  xs.all fun x => !(sccSymTrieContains t x)

end

private theorem sccSymTrie_foldl_mem :
    ∀ (ys : List Sym) (t : Trie (List Sym)) (b : Sym),
      (b ∈ (t.find? (sccSymHash b)).getD [] ∨ b ∈ ys) →
      b ∈ ((ys.foldl sccSymTrieInsert t).find? (sccSymHash b)).getD []
  | [], _, _, h => h.resolve_right (by simp)
  | y :: ys, t, b, h => by
    apply sccSymTrie_foldl_mem ys (sccSymTrieInsert t y) b
    rcases h with ht | hy
    · refine Or.inl ?_
      dsimp only [sccSymTrieInsert]
      by_cases heq : sccSymHash b = sccSymHash y
      · rw [heq, Trie.find?_insert_self, Option.getD_some]
        exact List.mem_cons_of_mem _ (heq ▸ ht)
      · rw [Trie.find?_insert_ne _ _ heq]; exact ht
    · rcases List.mem_cons.mp hy with rfl | hy'
      · left; dsimp only [sccSymTrieInsert]
        rw [Trie.find?_insert_self, Option.getD_some]; exact List.mem_cons_self
      · exact Or.inr hy'

public section

/-- Soundness of `checkDisjSymTrie`: `checkDisjSymTrie xs ys = true` implies
`∀ a ∈ xs, ∀ b ∈ ys, a ≠ b`. -/
theorem disj_of_checkDisjSymTrie {xs ys : List Sym} (h : checkDisjSymTrie xs ys = true) :
    ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b := by
  intro a ha b hb heq; subst heq
  dsimp only [checkDisjSymTrie] at h
  have h1 := List.all_eq_true.mp h a ha
  have hmem := sccSymTrie_foldl_mem ys Trie.empty a (Or.inr hb)
  have h2 : sccSymTrieContains (ys.foldl sccSymTrieInsert Trie.empty) a = true :=
    List.any_eq_true.mpr ⟨a, hmem, beq_self_eq_true a⟩
  rw [h2] at h1; cases h1

end

#assert_std3 mem_sccOrder_flatten_of_mem
#assert_std3 sccSymHash
#assert_std3 sccSymTrieInsert
#assert_std3 sccSymTrieContains
#assert_std3 checkDisjSymTrie
#assert_std3 disj_of_checkDisjSymTrie

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeScc
