/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Spec.SmtExt

/-!
# Prefix extension of Sundance problems (`Sundance/Tactic/Extends.lean`)

The Sundance driver returns a problem `q` that extends the problem `p` the `sundance` tactic sent:
it appends nodes, pool words and literal limbs (Tseitin/lemma terms), and keeps everything else.
The checker certifies `SundanceUnsat q`; this file transfers that to `SundanceUnsat p`.

* `probExtends p q`: a kernel-evaluable check (structural recursion over lists only) that
  - `p` and `q` have the same sorts, symbols and assertions, and no datatype declarations;
  - `p.nodes`, `p.pool` and `p.lits` are prefixes of `q`'s;
  - every pool/literal read that `p`'s symbols and nodes can make stays inside `p`
    (`nodeOkB`, symbol argument ranges), and every assertion of `p` is a node of `p`. The node
    check `nodesOkB` has a linear fast path (all pool words are node ids, all reads in range); the
    kernel evaluates arrays as lists, so per-node pool lookups would be quadratic.
  The headers and lemma lists are not compared: the semantics (`evalProb`) does not read them.
* `probExtends_unsat`: `probExtends p q = true → SundanceUnsat q → SundanceUnsat p`.

The proof shows `probToSig q = probToSig p` and that every node of `p` evaluates identically in
`q` (`evalDagNode_extDag`, strong induction on the node id), so a model of `p` is a model of `q`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Tactic

open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.SmtLib2

/-! ## The check -/

/-- `l₁` is a prefix of `l₂` (structural, kernel-friendly). -/
@[expose] public def listPrefixB {α : Type} [DecidableEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a = b) && listPrefixB as bs

/-- Every word `pool[off .. off + k)` exists and is a node id `< bound`. -/
@[expose] public def poolIdsLtB (pool : Array UInt32) (bound : Nat) (off : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    (match pool[off]? with
     | some w => decide (w.toNat < bound)
     | none => false) && poolIdsLtB pool bound (off + 1) k

/-- The pool/literal reads that `evalDagNode` makes for node `n` stay inside a table with pool
`pool`, `nLits` literal limbs and `nNodes` nodes. -/
@[expose] public def nodeOkB (pool : Array UInt32) (nLits nNodes : Nat) (n : NodeRec) : Bool :=
  match n.ar with
  | .literal => decide (n.a0.toNat + n.a1.toNat ≤ nLits)
  | .pooled => decide (n.a0.toNat + n.a1.toNat ≤ pool.size) &&
      poolIdsLtB pool nNodes n.a0.toNat n.a1.toNat
  | .symApp => decide (n.a0.toNat + n.a1.toNat ≤ pool.size)
  | _ => true

/-- The ranges `nodeOkB` checks, without the per-node pool scan (see `nodesOkB`). -/
@[expose] public def nodeRangeB (nPool nLits : Nat) (n : NodeRec) : Bool :=
  match n.ar with
  | .literal => decide (n.a0.toNat + n.a1.toNat ≤ nLits)
  | .pooled | .symApp => decide (n.a0.toNat + n.a1.toNat ≤ nPool)
  | _ => true

/-- `nodeOkB` for all `nodes`. Fast path (linear): every pool word is a node id `< nNodes` and every
node read is in range; otherwise the per-node check (each pool lookup walks the pool list). -/
@[expose] public def nodesOkB (pool : Array UInt32) (nLits nNodes : Nat) (nodes : List NodeRec) :
    Bool :=
  (pool.toList.all (fun w => decide (w.toNat < nNodes)) &&
    nodes.all (nodeRangeB pool.size nLits)) ||
  nodes.all (nodeOkB pool nLits nNodes)

/-- `q` extends `p` (see the module docstring). -/
@[expose] public def probExtends (p q : SundanceProb) : Bool :=
  decide (p.sorts.toList = q.sorts.toList) &&
  decide (p.syms.toList = q.syms.toList) &&
  decide (p.asserts.toList = q.asserts.toList) &&
  decide (p.dts.toList = q.dts.toList) && decide (p.dtRaw.toList = q.dtRaw.toList) &&
  listPrefixB p.nodes.toList q.nodes.toList &&
  listPrefixB p.pool.toList q.pool.toList &&
  listPrefixB p.lits.toList q.lits.toList &&
  p.syms.toList.all (fun sr => decide (sr.argPoolOff.toNat + sr.arity.toNat ≤ p.pool.size)) &&
  p.asserts.toList.all (fun t => decide (t.toNat < p.nodes.size)) &&
  nodesOkB p.pool p.lits.size p.nodes.size p.nodes.toList

/-- `d` with nodes, pool and literals extended. -/
private def extDag (d : DagTable) (xn : Array NodeRec) (xp : Array UInt32) (xl : Array UInt64) :
    DagTable :=
  { sorts := d.sorts, syms := d.syms, nodes := d.nodes ++ xn, pool := d.pool ++ xp,
    lits := d.lits ++ xl }

/-! ## Array prefix lemmas -/

private theorem listPrefixB_spec {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, listPrefixB l₁ l₂ = true → ∃ t, l₂ = l₁ ++ t
  | [], l₂, _ => ⟨l₂, rfl⟩
  | _ :: _, [], h => nomatch h
  | a :: as, b :: bs, h => by
    dsimp only [listPrefixB] at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨t, rfl⟩ := listPrefixB_spec h
    exact ⟨t, rfl⟩

private theorem array_prefix_of_listPrefixB {α : Type} [DecidableEq α] {a b : Array α}
    (h : listPrefixB a.toList b.toList = true) : ∃ x : Array α, b = a ++ x := by
  obtain ⟨t, ht⟩ := listPrefixB_spec h
  exact ⟨t.toArray, Array.toList_inj.mp (by rw [ht, Array.toList_append, List.toList_toArray])⟩

private theorem array_extract_append_le {α : Type} {a b : Array α} {i j : Nat} (h : j ≤ a.size) :
    (a ++ b).extract i j = a.extract i j := by
  rw [Array.extract_append]
  have h0 : j - a.size = 0 := Nat.sub_eq_zero_of_le h
  rw [h0, Array.extract_empty_of_stop_le_start (Nat.zero_le _), Array.append_empty]

private theorem poolIdsLtB_get {pool : Array UInt32} {bound : Nat} :
    ∀ {off k : Nat}, poolIdsLtB pool bound off k = true →
      ∀ j, off ≤ j → j < off + k → ∃ w, pool[j]? = some w ∧ w.toNat < bound
  | _, 0, _, j, h1, h2 => by omega
  | off, k + 1, h, j, h1, h2 => by
    dsimp only [poolIdsLtB] at h
    rw [Bool.and_eq_true] at h
    obtain ⟨h0, hr⟩ := h
    by_cases hj : j = off
    · subst hj
      cases hw : pool[j]? with
      | none => rw [hw] at h0; exact nomatch h0
      | some w =>
        rw [hw] at h0
        exact ⟨w, rfl, of_decide_eq_true h0⟩
    · exact poolIdsLtB_get hr j (by omega) (by omega)

private theorem poolIdsLtB_of_all {pool : Array UInt32} {bound : Nat}
    (hall : ∀ w ∈ pool.toList, w.toNat < bound) :
    ∀ {off k : Nat}, off + k ≤ pool.size → poolIdsLtB pool bound off k = true
  | _, 0, _ => rfl
  | off, k + 1, h => by
    dsimp only [poolIdsLtB]
    rw [Bool.and_eq_true, Array.getElem?_eq_getElem
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) h)]
    exact ⟨decide_eq_true (hall _ (Array.getElem_mem_toList _)),
      poolIdsLtB_of_all hall (Nat.add_right_comm off 1 k ▸ h)⟩

private theorem nodeOkB_of_range {pool : Array UInt32} {nLits nNodes : Nat}
    (hall : ∀ w ∈ pool.toList, w.toNat < nNodes) {n : NodeRec}
    (h : nodeRangeB pool.size nLits n = true) : nodeOkB pool nLits nNodes n = true := by
  dsimp only [nodeRangeB] at h
  dsimp only [nodeOkB]
  cases har : n.ar with
  | literal => rw [har] at h; exact h
  | pooled =>
    rw [har] at h
    exact Bool.and_eq_true _ _ |>.mpr ⟨h, poolIdsLtB_of_all hall (of_decide_eq_true h)⟩
  | symApp => rw [har] at h; exact h
  | inline0 | inline1 | inline2 | symRef => rfl

private theorem nodesOkB_spec {pool : Array UInt32} {nLits nNodes : Nat} {nodes : List NodeRec}
    (h : nodesOkB pool nLits nNodes nodes = true) :
    ∀ n ∈ nodes, nodeOkB pool nLits nNodes n = true := by
  dsimp only [nodesOkB] at h
  rw [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true, List.all_eq_true] at h
  rcases h with ⟨hall, hr⟩ | h
  · exact fun n hn => nodeOkB_of_range (fun w hw => of_decide_eq_true (hall w hw)) (hr n hn)
  · exact h

private theorem poolIdsLtB_extract {pool : Array UInt32} {bound off k : Nat}
    (h : poolIdsLtB pool bound off k = true) :
    ∀ c ∈ (pool.extract off (off + k)).toList, c.toNat < bound := by
  intro c hc
  rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hc
  obtain ⟨j, hj, rfl⟩ := hc
  rw [Array.size_extract] at hj
  obtain ⟨w, hw, hlt⟩ := poolIdsLtB_get h (off + j) (Nat.le_add_right off j)
    (Nat.lt_of_lt_of_le (Nat.add_comm j off ▸ Nat.add_lt_of_lt_sub hj) (Nat.min_le_left _ _))
  rw [Array.getElem_extract]
  rcases Nat.lt_or_ge (off + j) pool.size with hoff | hoff
  · rw [Array.getElem?_eq_getElem hoff, Option.some.injEq] at hw
    rw [hw]
    exact hlt
  · rw [Array.getElem?_eq_none hoff] at hw
    exact nomatch hw

/-! ## Evaluation in an extended table -/

/-- The reads of every node of `d` stay inside `d`. -/
public def NodesOk (d : DagTable) : Prop :=
  ∀ i (h : i < d.nodes.size), nodeOkB d.pool d.lits.size d.nodes.size d.nodes[i] = true

section Eval

variable (d : DagTable) (xn : Array NodeRec) (xp : Array UInt32) (xl : Array UInt64)

private theorem extDag_sorts : (extDag d xn xp xl).sorts = d.sorts := rfl
private theorem extDag_syms : (extDag d xn xp xl).syms = d.syms := rfl
private theorem extDag_nodes : (extDag d xn xp xl).nodes = d.nodes ++ xn := rfl
private theorem extDag_pool : (extDag d xn xp xl).pool = d.pool ++ xp := rfl
private theorem extDag_lits : (extDag d xn xp xl).lits = d.lits ++ xl := rfl

private theorem decodeLimbsNat_append {l x : Array UInt64} :
    ∀ {off k : Nat}, off + k ≤ l.size → decodeLimbsNat (l ++ x) off k = decodeLimbsNat l off k
  | _, 0, _ => rfl
  | off, k + 1, h => by
    dsimp only [decodeLimbsNat]
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_append_left (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) h),
      decodeLimbsNat_append (Nat.add_right_comm off 1 k ▸ h)]

private theorem decodeRealLit?_append {R : Type} [RealField R] {l x : Array UInt64} {off k : Nat}
    (h : off + k ≤ l.size) :
    (decodeRealLit? (l ++ x) off k : Option R) = decodeRealLit? l off k := by
  dsimp only [decodeRealLit?]
  rw [Array.size_append, ite_eq_left (Nat.le_trans h (Nat.le_add_right _ _)), ite_eq_left h,
    array_extract_append_le h]

private theorem dagNatLitAt?_extDag (hok : NodesOk d) {c : Nat} (hc : c < d.nodes.size) :
    dagNatLitAt? (extDag d xn xp xl) c = dagNatLitAt? d c := by
  dsimp only [dagNatLitAt?]
  rw [extDag_nodes, extDag_sorts, extDag_lits, Array.getElem?_append_left hc,
    Array.getElem?_eq_getElem hc]
  dsimp only [Bind.bind, Option.bind]
  have hk := hok c hc
  cases har : d.nodes[c].ar with
  | literal =>
    dsimp only [nodeOkB] at hk
    rw [har] at hk
    have hk' : d.nodes[c].a0.toNat + d.nodes[c].a1.toNat ≤ d.lits.size := of_decide_eq_true hk
    have hk'' : d.nodes[c].a0.toNat + d.nodes[c].a1.toNat ≤ d.lits.size + xl.size :=
      Nat.le_trans hk' (Nat.le_add_right _ _)
    rw [Array.size_append, ite_eq_right (Nat.not_lt.mpr hk''), ite_eq_right (Nat.not_lt.mpr hk'),
      array_extract_append_le hk']
  | inline0 | inline1 | inline2 | pooled | symApp | symRef => rfl

private theorem decodeBinderVars_extDag :
    ∀ {off k : Nat}, poolIdsLtB d.pool d.nodes.size off k = true →
      decodeBinderVars (extDag d xn xp xl) off k = decodeBinderVars d off k
  | _, 0, _ => rfl
  | off, k + 1, h => by
    obtain ⟨w, hw, hlt⟩ :=
      poolIdsLtB_get h off (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.succ_pos _))
    have hoff : off < d.pool.size := by
      rcases Nat.lt_or_ge off d.pool.size with h' | h'
      · exact h'
      · rw [Array.getElem?_eq_none h'] at hw; exact nomatch hw
    have hr : poolIdsLtB d.pool d.nodes.size (off + 1) k = true := by
      dsimp only [poolIdsLtB] at h; exact (Bool.and_eq_true _ _ |>.mp h).2
    dsimp only [decodeBinderVars]
    rw [extDag_pool, extDag_nodes, extDag_syms, extDag_sorts,
      Array.getElem?_append_left hoff, hw]
    dsimp only [Bind.bind, Option.bind]
    rw [Array.getElem?_append_left hlt]
    cases d.nodes[w.toNat]? with
    | none => rfl
    | some vn =>
      dsimp only [Bind.bind, Option.bind]
      cases (vn.ar != .symRef || NodeOp.ofUInt16? vn.op != some .symRef || vn.a1 != 0)
      · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
        cases d.syms[vn.a0.toNat]? with
        | none => rfl
        | some sr =>
          dsimp only [Bind.bind, Option.bind]
          cases (sr.kind != .varSym || sr.arity != 0 || sr.retSort != vn.sortId)
          · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
            cases resolveSort d.sorts sr.retSort.toNat with
            | none => rfl
            | some σ =>
              dsimp only [Bind.bind, Option.bind]
              rw [decodeBinderVars_extDag hr]
          · rfl
      · rfl

private theorem poolIdsLtB_of_le {pool : Array UInt32} {bound : Nat} :
    ∀ {off k k' : Nat}, poolIdsLtB pool bound off k = true → k' ≤ k →
      poolIdsLtB pool bound off k' = true
  | _, _, 0, _, _ => rfl
  | _, 0, _ + 1, _, h' => by omega
  | off, k + 1, k' + 1, h, h' => by
    dsimp only [poolIdsLtB] at h ⊢
    rw [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, poolIdsLtB_of_le h.2 (by omega)⟩

private theorem evalIndexedInline2Op_extDag (hok : NodesOk d) {sig : Sig} (M : Model sig)
    (op : NodeOp) (rs : SmtSort) {c0 : Nat} (hc : c0 < d.nodes.size)
    (v1 : Σ σ : SmtSort, M.Val σ) :
    evalIndexedInline2Op (extDag d xn xp xl) M op rs c0 v1 =
      evalIndexedInline2Op d M op rs c0 v1 := by
  dsimp only [evalIndexedInline2Op]
  rw [dagNatLitAt?_extDag d xn xp xl hok hc]

private theorem evalBvExtract_extDag (hok : NodesOk d) {sig : Sig} (M : Model sig)
    (rawIds : List Nat) (hids : ∀ c ∈ rawIds, c < d.nodes.size)
    (k : Nat → Nat → Option (Σ σ : SmtSort, M.Val σ)) :
    (match (generalizing := false) rawIds with
     | [cHi, cLo, _] => do
       let hi ← dagNatLitAt? (extDag d xn xp xl) cHi
       let lo ← dagNatLitAt? (extDag d xn xp xl) cLo
       k hi lo
     | _ => none) =
    (match (generalizing := false) rawIds with
     | [cHi, cLo, _] => do
       let hi ← dagNatLitAt? d cHi
       let lo ← dagNatLitAt? d cLo
       k hi lo
     | _ => none) := by
  rcases rawIds with _ | ⟨cHi, _ | ⟨cLo, _ | ⟨cX, _ | ⟨_, _⟩⟩⟩⟩ <;> try rfl
  dsimp only [Bind.bind, Option.bind]
  rw [dagNatLitAt?_extDag d xn xp xl hok (hids cHi (List.mem_cons_self ..)),
    dagNatLitAt?_extDag d xn xp xl hok
      (hids cLo (List.mem_cons_of_mem _ (List.mem_cons_self ..)))]

private theorem evalPooledOp_extDag (hok : NodesOk d) {sig : Sig} (M : Model sig) (op : NodeOp)
    (rs : SmtSort) (rawIds : List Nat) (hids : ∀ c ∈ rawIds, c < d.nodes.size)
    (vals : List (Option (Σ σ : SmtSort, M.Val σ))) :
    evalPooledOp (extDag d xn xp xl) M op rs rawIds vals = evalPooledOp d M op rs rawIds vals := by
  dsimp only [evalPooledOp]
  congr 1
  funext _ _ w x
  exact evalBvExtract_extDag d xn xp xl hok M rawIds hids
    (fun hi lo =>
      if lo ≤ hi && hi < w && rs == SmtSort.bv (hi - lo + 1) then
        some ⟨SmtSort.bv (hi - lo + 1), Ops.Bv.bvextract hi lo x⟩
      else none)

private theorem nat_fix_eq_of_eq {α : Type} {β : α → Sort _} {f : α → Nat}
    {F : (x : α) → ((y : α) → InvImage (· < ·) f y x → β y) → β x}
    {g : (x : α) → β x} (hg : g = WellFounded.Nat.fix f F) (x : α) :
    g x = F x (fun y _ => g y) := by
  subst hg
  exact WellFounded.Nat.fix_eq f F x

private theorem evalBinder_extDag {sig : Sig} (M : Model sig)
    (ρ : VarEnv M) (i : Nat) (n : NodeRec) (resSort : SmtSort)
    (hk1 : n.a0.toNat + n.a1.toNat ≤ d.pool.size)
    (hk2 : poolIdsLtB d.pool d.nodes.size n.a0.toNat n.a1.toNat = true)
    (qEval : List (Nat × SmtSort) → (VarEnv M → Prop) → VarEnv M → Prop)
    (ih : ∀ c, c < i → ∀ ρ' : VarEnv M,
      evalDagNode._unary (extDag d xn xp xl) M ⟨ρ', c⟩ = evalDagNode._unary d M ⟨ρ', c⟩) :
    (if _ : 2 ≤ n.a1.toNat then
      let bodyId := ((extDag d xn xp xl).pool[n.a0.toNat + (n.a1.toNat - 1)]?.getD 0).toNat
      if _ : bodyId < i then
        match decodeBinderVars (extDag d xn xp xl) n.a0.toNat (n.a1.toNat - 1) with
        | some vs =>
          if resSort == .bool then
            (some ⟨.bool, qEval vs (fun ρ' =>
              match evalDagNode._unary (extDag d xn xp xl) M ⟨ρ', bodyId⟩ with
              | some ⟨.bool, p⟩ => p
              | _ => False) ρ⟩ : Option (Σ σ : SmtSort, M.Val σ))
          else none
        | none => none
      else none
    else none) =
    (if _ : 2 ≤ n.a1.toNat then
      let bodyId := (d.pool[n.a0.toNat + (n.a1.toNat - 1)]?.getD 0).toNat
      if _ : bodyId < i then
        match decodeBinderVars d n.a0.toNat (n.a1.toNat - 1) with
        | some vs =>
          if resSort == .bool then
            (some ⟨.bool, qEval vs (fun ρ' =>
              match evalDagNode._unary d M ⟨ρ', bodyId⟩ with
              | some ⟨.bool, p⟩ => p
              | _ => False) ρ⟩ : Option (Σ σ : SmtSort, M.Val σ))
          else none
        | none => none
      else none
    else none) := by
  have hbv := decodeBinderVars_extDag d xn xp xl
    (poolIdsLtB_of_le hk2 (k' := n.a1.toNat - 1) (by omega))
  by_cases h2 : 2 ≤ n.a1.toNat
  · have hj : n.a0.toNat + (n.a1.toNat - 1) < d.pool.size := by omega
    rw [dite_eq_left h2, dite_eq_left h2]
    have hbody : ((extDag d xn xp xl).pool[n.a0.toNat + (n.a1.toNat - 1)]?.getD 0).toNat =
        (d.pool[n.a0.toNat + (n.a1.toNat - 1)]?.getD 0).toNat := by
      rw [extDag_pool, Array.getElem?_append_left hj]
    dsimp only
    rw [hbody, hbv]
    by_cases hlt : (d.pool[n.a0.toNat + (n.a1.toNat - 1)]?.getD 0).toNat < i
    · rw [dite_eq_left hlt, dite_eq_left hlt]
      cases decodeBinderVars d n.a0.toNat (n.a1.toNat - 1) with
      | none => rfl
      | some vs =>
        dsimp only
        cases resSort == .bool
        · rfl
        · rw [ite_eq_left rfl, ite_eq_left rfl]
          congr 1; congr 1; congr 1; funext ρ'; congr 1; exact ih _ hlt ρ'
    · rw [dite_eq_right hlt, dite_eq_right hlt]
  · rw [dite_eq_right h2, dite_eq_right h2]

private theorem map_evalChild_extDag {sig : Sig} (M : Model sig) (ρ : VarEnv M) (i : Nat)
    (ih : ∀ c, c < i → ∀ ρ' : VarEnv M,
      evalDagNode._unary (extDag d xn xp xl) M ⟨ρ', c⟩ = evalDagNode._unary d M ⟨ρ', c⟩)
    (l : List UInt32) :
    (l.map fun cid : UInt32 =>
      if _ : cid.toNat < i then evalDagNode._unary (extDag d xn xp xl) M ⟨ρ, cid.toNat⟩
      else none) =
    (l.map fun cid : UInt32 =>
      if _ : cid.toNat < i then evalDagNode._unary d M ⟨ρ, cid.toNat⟩ else none) := by
  apply List.map_congr_left
  intro cid _
  by_cases hlt : cid.toNat < i
  · rw [dite_eq_left hlt, dite_eq_left hlt]; exact ih _ hlt ρ
  · rw [dite_eq_right hlt, dite_eq_right hlt]

private theorem evalDagNode_extDag (hok : NodesOk d) {sig : Sig} (M : Model sig) :
    ∀ i, i < d.nodes.size → ∀ ρ : VarEnv M,
      evalDagNode (extDag d xn xp xl) M ρ i = evalDagNode d M ρ i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro hi ρ
  have ih' : ∀ c, c < i → ∀ ρ : VarEnv M,
      evalDagNode (extDag d xn xp xl) M ρ c = evalDagNode d M ρ c :=
    fun c hc => ih c hc (by omega)
  have hk := hok i hi
  delta evalDagNode at ih' ⊢
  rw [nat_fix_eq_of_eq (g := evalDagNode._unary (extDag d xn xp xl) M)
        (by delta evalDagNode._unary; rfl),
    nat_fix_eq_of_eq (g := evalDagNode._unary d M) (by delta evalDagNode._unary; rfl)]
  dsimp only
  have hnodes : (extDag d xn xp xl).nodes[i]? = some d.nodes[i] := by
    rw [extDag_nodes, Array.getElem?_append_left hi, Array.getElem?_eq_getElem hi]
  rw [hnodes, Array.getElem?_eq_getElem hi]
  dsimp only
  generalize d.nodes[i] = n at hk ⊢
  cases NodeOp.ofUInt16? n.op with
  | none => rfl
  | some op =>
  rw [show resolveSort (extDag d xn xp xl).sorts n.sortId.toNat =
      resolveSort d.sorts n.sortId.toNat from rfl]
  cases resolveSort d.sorts n.sortId.toNat with
  | none => rfl
  | some resSort =>
  dsimp only
  cases har : n.ar with
  | inline0 => rfl
  | symRef =>
    dsimp only
    rw [show (extDag d xn xp xl).syms[n.a0.toNat]? = d.syms[n.a0.toNat]? from rfl]
  | literal =>
    dsimp only
    dsimp only [nodeOkB] at hk
    rw [har] at hk
    have hk' : n.a0.toNat + n.a1.toNat ≤ d.lits.size := of_decide_eq_true hk
    have hk'' : n.a0.toNat + n.a1.toNat ≤ (extDag d xn xp xl).lits.size := by
      rw [extDag_lits, Array.size_append]; omega
    rw [dite_eq_left hk'', dite_eq_left hk']
    rw [extDag_lits, decodeLimbsNat_append hk', decodeRealLit?_append hk']
  | inline1 =>
    dsimp only
    by_cases h0 : n.a0.toNat < i
    · rw [dite_eq_left h0, dite_eq_left h0]
      congr 1
      exact ih' _ h0 ρ
    · rw [dite_eq_right h0, dite_eq_right h0]
  | inline2 =>
    dsimp only
    by_cases h0 : n.a0.toNat < i
    · rw [dite_eq_left h0, dite_eq_left h0]
      by_cases h1 : n.a1.toNat < i
      · rw [dite_eq_left h1, dite_eq_left h1]
        cases isIndexedInline2Op op
        · rw [dite_eq_right Bool.false_ne_true, dite_eq_right Bool.false_ne_true]
          congr 1
          · exact ih' _ h0 ρ
          · exact ih' _ h1 ρ
        · rw [dite_eq_left rfl, dite_eq_left rfl]
          congr 1
          · exact ih' _ h1 ρ
          · funext v1
            exact evalIndexedInline2Op_extDag d xn xp xl hok M op resSort
              (show n.a0.toNat < d.nodes.size by omega) v1
      · rw [dite_eq_right h1, dite_eq_right h1]
    · rw [dite_eq_right h0, dite_eq_right h0]
  | pooled =>
    dsimp only
    dsimp only [nodeOkB] at hk
    rw [har, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨hk1, hk2⟩ := hk
    have hk1' : n.a0.toNat + n.a1.toNat ≤ (extDag d xn xp xl).pool.size := by
      rw [extDag_pool, Array.size_append]; exact Nat.le_trans hk1 (Nat.le_add_right _ _)
    rw [dite_eq_left hk1', dite_eq_left hk1]
    have hids : ∀ c ∈ List.map UInt32.toNat (d.pool.extract n.a0.toNat
        (n.a0.toNat + n.a1.toNat)).toList, c < d.nodes.size := by
      intro c hc
      rw [List.mem_map] at hc
      obtain ⟨w, hw, rfl⟩ := hc
      exact poolIdsLtB_extract hk2 w hw
    congr 1
    · funext _
      exact evalBinder_extDag d xn xp xl M ρ i n resSort hk1 hk2 (evalForall M) ih'
    · funext _
      exact evalBinder_extDag d xn xp xl M ρ i n resSort hk1 hk2 (evalExists M) ih'
    · funext _
      have hextr : (extDag d xn xp xl).pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat) =
          d.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat) := by
        rw [extDag_pool, array_extract_append_le hk1]
      rw [hextr]
      have hvals := map_evalChild_extDag d xn xp xl M ρ i ih'
        (d.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList
      rw [hvals]
      exact evalPooledOp_extDag d xn xp xl hok M op resSort _ hids _
  | symApp =>
    dsimp only
    dsimp only [nodeOkB] at hk
    rw [har] at hk
    have hk' : n.a0.toNat + n.a1.toNat ≤ d.pool.size := of_decide_eq_true hk
    have hk'' : n.a0.toNat + n.a1.toNat ≤ (extDag d xn xp xl).pool.size := by
      rw [extDag_pool, Array.size_append]; exact Nat.le_trans hk' (Nat.le_add_right _ _)
    by_cases h1 : 1 ≤ n.a1.toNat
    · have hc1 : (decide (1 ≤ n.a1.toNat) &&
          decide (n.a0.toNat + n.a1.toNat ≤ (extDag d xn xp xl).pool.size)) = true :=
        Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true h1, decide_eq_true hk''⟩
      have hc2 : (decide (1 ≤ n.a1.toNat) &&
          decide (n.a0.toNat + n.a1.toNat ≤ d.pool.size)) = true :=
        Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true h1, decide_eq_true hk'⟩
      rw [hc1, hc2, dite_eq_left rfl, dite_eq_left rfl]
      have hget : (extDag d xn xp xl).pool.getD n.a0.toNat 0 = d.pool.getD n.a0.toNat 0 := by
        rw [extDag_pool, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
          Array.getElem?_append_left (show n.a0.toNat < d.pool.size by omega)]
      have hextr : (extDag d xn xp xl).pool.extract (n.a0.toNat + 1) (n.a0.toNat + n.a1.toNat) =
          d.pool.extract (n.a0.toNat + 1) (n.a0.toNat + n.a1.toNat) := by
        rw [extDag_pool, array_extract_append_le hk']
      rw [hget, hextr]
      congr 1
      exact map_evalChild_extDag d xn xp xl M ρ i ih' _
    · have hc1 : (decide (1 ≤ n.a1.toNat) &&
          decide (n.a0.toNat + n.a1.toNat ≤ (extDag d xn xp xl).pool.size)) = false := by
        rw [decide_eq_false h1]; rfl
      have hc2 : (decide (1 ≤ n.a1.toNat) &&
          decide (n.a0.toNat + n.a1.toNat ≤ d.pool.size)) = false := by
        rw [decide_eq_false h1]; rfl
      rw [hc1, hc2, dite_eq_right Bool.false_ne_true, dite_eq_right Bool.false_ne_true]

end Eval

/-! ## Problem-level transfer -/

private theorem resolveSortList_append {sorts : Array SortRec} {pool x : Array UInt32} :
    ∀ {off k : Nat}, off + k ≤ pool.size →
      resolveSortList sorts (pool ++ x) off k = resolveSortList sorts pool off k
  | _, 0, _ => rfl
  | off, k + 1, h => by
    dsimp only [resolveSortList]
    rw [Array.getElem?_append_left
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) h)]
    cases pool[off]? with
    | none => rfl
    | some sid =>
      dsimp only [Bind.bind, Option.bind]
      cases resolveSort sorts sid.toNat with
      | none => rfl
      | some s =>
        dsimp only [Bind.bind, Option.bind]
        rw [resolveSortList_append (show off + 1 + k ≤ pool.size by omega)]

/-- The facts that `probExtends p q = true` provides. -/
public structure ProbExtendsFacts (p q : SundanceProb) : Prop where
  sorts : q.sorts = p.sorts
  syms : q.syms = p.syms
  asserts : q.asserts = p.asserts
  dts : q.dts = p.dts
  dtRaw : q.dtRaw = p.dtRaw
  nodes : ∃ x, q.nodes = p.nodes ++ x
  pool : ∃ x, q.pool = p.pool ++ x
  lits : ∃ x, q.lits = p.lits ++ x
  symsOk : ∀ sr ∈ p.syms.toList, sr.argPoolOff.toNat + sr.arity.toNat ≤ p.pool.size
  assertsOk : ∀ t ∈ p.asserts.toList, t.toNat < p.nodes.size
  nodesOk : NodesOk (probToDag p)

public theorem probExtends_facts {p q : SundanceProb} (h : probExtends p q = true) :
    ProbExtendsFacts p q := by
  dsimp only [probExtends] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hy⟩, ha⟩, hpd⟩, hqd⟩, hn⟩, hp⟩, hl⟩, hsy⟩, has⟩, hno⟩ := h
  replace hno := nodesOkB_spec hno
  refine ⟨(Array.toList_inj.mp hs).symm, (Array.toList_inj.mp hy).symm,
    (Array.toList_inj.mp ha).symm, (Array.toList_inj.mp hpd).symm,
    (Array.toList_inj.mp hqd).symm, array_prefix_of_listPrefixB hn,
    array_prefix_of_listPrefixB hp, array_prefix_of_listPrefixB hl, hsy, has, ?_⟩
  intro i hi
  exact hno _ (Array.getElem_mem_toList hi)

private theorem probToSig_eq_of_facts {p q : SundanceProb} (hf : ProbExtendsFacts p q) :
    probToSig q = probToSig p := by
  obtain ⟨xp, hxp⟩ := hf.pool
  dsimp only [probToSig, dagToSig, probToDag]
  rw [hf.sorts, hf.syms, hxp]
  congr 1
  apply List.map_congr_left
  intro sr hsr
  have hb := hf.symsOk sr hsr
  dsimp only [decodeSymFunSig]
  rw [resolveSortList_append hb]

private theorem probToDtDecls_eq_nil {p : SundanceProb} (h : p.dts = #[]) :
    probToDtDecls p = [] := by
  dsimp only [probToDtDecls, probToDtDeclsRaw]
  rw [h]
  cases checkDtDeclsWf p <;> rfl

/-- `evalProb` with the signature, table, datatypes and assertions as parameters. -/
private def EvalProbAt (dag : DagTable) (dts : List DtDecl) (asserts : Array TermId) (sig : Sig)
    (M : Model sig) : Prop :=
  DtModelAxioms sig dts M ∧ ∀ tid ∈ asserts.toList, evalBoolNode dag M (defaultVarEnv M) tid

public theorem probExtends_unsat {p q : SundanceProb} (h : probExtends p q = true)
    (hp : p.dts = #[]) (hq : SundanceUnsat q) : SundanceUnsat p := by
  have hf := probExtends_facts h
  obtain ⟨xn, hxn⟩ := hf.nodes
  obtain ⟨xp, hxp⟩ := hf.pool
  obtain ⟨xl, hxl⟩ := hf.lits
  have hdag : probToDag q = extDag (probToDag p) xn xp xl := by
    dsimp only [probToDag, extDag]
    rw [hf.sorts, hf.syms, hxn, hxp, hxl]
  have hq' : ∀ M : Model (probToSig q),
      ¬ EvalProbAt (probToDag q) (probToDtDecls q) q.asserts (probToSig q) M := hq
  rw [probToSig_eq_of_facts hf, hdag, probToDtDecls_eq_nil (hf.dts.trans hp), hf.asserts] at hq'
  intro M hM
  apply hq' M
  refine ⟨?_, ?_⟩
  · have := hM.1
    rwa [probToDtDecls_eq_nil hp] at this
  · intro tid htid
    have := hM.2 tid htid
    dsimp only [evalBoolNode] at this ⊢
    rwa [evalDagNode_extDag _ xn xp xl hf.nodesOk M _ (hf.assertsOk tid htid)]

end LeanQbe.T.Examples.Sundance.Tactic
