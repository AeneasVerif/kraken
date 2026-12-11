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

@[expose] public section

/-! ## The check -/

/-- `l₁` is a prefix of `l₂` (structural, kernel-friendly). -/
def listPrefixB {α : Type} [DecidableEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a = b) && listPrefixB as bs

/-- Every word `pool[off .. off + k)` exists and is a node id `< bound`. -/
def poolIdsLtB (pool : Array UInt32) (bound : Nat) (off : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    (match pool[off]? with
     | some w => decide (w.toNat < bound)
     | none => false) && poolIdsLtB pool bound (off + 1) k

/-- The pool/literal reads that `evalDagNode` makes for node `n` stay inside a table with pool
`pool`, `nLits` literal limbs and `nNodes` nodes. -/
def nodeOkB (pool : Array UInt32) (nLits nNodes : Nat) (n : NodeRec) : Bool :=
  match n.ar with
  | .literal => decide (n.a0.toNat + n.a1.toNat ≤ nLits)
  | .pooled => decide (n.a0.toNat + n.a1.toNat ≤ pool.size) &&
      poolIdsLtB pool nNodes n.a0.toNat n.a1.toNat
  | .symApp => decide (n.a0.toNat + n.a1.toNat ≤ pool.size)
  | _ => true

/-- The ranges `nodeOkB` checks, without the per-node pool scan (see `nodesOkB`). -/
def nodeRangeB (nPool nLits : Nat) (n : NodeRec) : Bool :=
  match n.ar with
  | .literal => decide (n.a0.toNat + n.a1.toNat ≤ nLits)
  | .pooled | .symApp => decide (n.a0.toNat + n.a1.toNat ≤ nPool)
  | _ => true

/-- `nodeOkB` for all `nodes`. Fast path (linear): every pool word is a node id `< nNodes` and every
node read is in range; otherwise the per-node check (each pool lookup walks the pool list). -/
def nodesOkB (pool : Array UInt32) (nLits nNodes : Nat) (nodes : List NodeRec) : Bool :=
  (pool.toList.all (fun w => decide (w.toNat < nNodes)) &&
    nodes.all (nodeRangeB pool.size nLits)) ||
  nodes.all (nodeOkB pool nLits nNodes)

/-- `q` extends `p` (see the module docstring). -/
def probExtends (p q : SundanceProb) : Bool :=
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
def extDag (d : DagTable) (xn : Array NodeRec) (xp : Array UInt32) (xl : Array UInt64) :
    DagTable :=
  { sorts := d.sorts, syms := d.syms, nodes := d.nodes ++ xn, pool := d.pool ++ xp,
    lits := d.lits ++ xl }

end -- @[expose] public section

/-! ## Array prefix lemmas -/

public section

theorem listPrefixB_spec {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, listPrefixB l₁ l₂ = true → ∃ t, l₂ = l₁ ++ t
  | [], l₂, _ => ⟨l₂, rfl⟩
  | _ :: _, [], h => by simp [listPrefixB] at h
  | a :: as, b :: bs, h => by
    simp only [listPrefixB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨t, rfl⟩ := listPrefixB_spec h
    exact ⟨t, rfl⟩

theorem array_prefix_of_listPrefixB {α : Type} [DecidableEq α] {a b : Array α}
    (h : listPrefixB a.toList b.toList = true) : ∃ x : Array α, b = a ++ x := by
  obtain ⟨t, ht⟩ := listPrefixB_spec h
  exact ⟨t.toArray, Array.toList_inj.mp (by simp [ht])⟩

theorem array_extract_append_le {α : Type} {a b : Array α} {i j : Nat} (h : j ≤ a.size) :
    (a ++ b).extract i j = a.extract i j := by
  rw [Array.extract_append]
  have : j - a.size = 0 := by omega
  simp [this]

theorem poolIdsLtB_get {pool : Array UInt32} {bound : Nat} :
    ∀ {off k : Nat}, poolIdsLtB pool bound off k = true →
      ∀ j, off ≤ j → j < off + k → ∃ w, pool[j]? = some w ∧ w.toNat < bound
  | _, 0, _, j, h1, h2 => by omega
  | off, k + 1, h, j, h1, h2 => by
    simp only [poolIdsLtB, Bool.and_eq_true] at h
    obtain ⟨h0, hr⟩ := h
    by_cases hj : j = off
    · subst hj
      split at h0
      · next w hw => exact ⟨w, hw, by simpa using h0⟩
      · simp at h0
    · exact poolIdsLtB_get hr j (by omega) (by omega)

theorem poolIdsLtB_of_all {pool : Array UInt32} {bound : Nat}
    (hall : ∀ w ∈ pool.toList, w.toNat < bound) :
    ∀ {off k : Nat}, off + k ≤ pool.size → poolIdsLtB pool bound off k = true
  | _, 0, _ => rfl
  | off, k + 1, h => by
    simp only [poolIdsLtB, Bool.and_eq_true,
      Array.getElem?_eq_getElem (show off < pool.size by omega)]
    exact ⟨decide_eq_true (hall _ (Array.getElem_mem_toList _)),
      poolIdsLtB_of_all hall (by omega)⟩

theorem nodeOkB_of_range {pool : Array UInt32} {nLits nNodes : Nat}
    (hall : ∀ w ∈ pool.toList, w.toNat < nNodes) {n : NodeRec}
    (h : nodeRangeB pool.size nLits n = true) : nodeOkB pool nLits nNodes n = true := by
  unfold nodeRangeB at h; unfold nodeOkB
  split <;> rename_i har <;> simp only [har] at h <;> try rfl
  · exact h
  · exact Bool.and_eq_true _ _ ▸ ⟨h, poolIdsLtB_of_all hall (of_decide_eq_true h)⟩
  · exact h

theorem nodesOkB_spec {pool : Array UInt32} {nLits nNodes : Nat} {nodes : List NodeRec}
    (h : nodesOkB pool nLits nNodes nodes = true) :
    ∀ n ∈ nodes, nodeOkB pool nLits nNodes n = true := by
  simp only [nodesOkB, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  rcases h with ⟨hall, hr⟩ | h
  · exact fun n hn => nodeOkB_of_range hall (hr n hn)
  · exact h

theorem poolIdsLtB_extract {pool : Array UInt32} {bound off k : Nat}
    (h : poolIdsLtB pool bound off k = true) :
    ∀ c ∈ (pool.extract off (off + k)).toList, c.toNat < bound := by
  intro c hc
  rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hc
  obtain ⟨j, hj, rfl⟩ := hc
  simp only [Array.size_extract] at hj
  obtain ⟨w, hw, hlt⟩ := poolIdsLtB_get h (off + j) (by omega) (by omega)
  rw [Array.getElem_extract]
  rw [Array.getElem?_eq_getElem (by omega)] at hw
  simp only [Option.some.injEq] at hw
  rw [hw]
  exact hlt


/-! ## Evaluation in an extended table -/

section Eval

variable (d : DagTable) (xn : Array NodeRec) (xp : Array UInt32) (xl : Array UInt64)

/-- The reads of every node of `d` stay inside `d`. -/
@[expose] def NodesOk : Prop :=
  ∀ i (h : i < d.nodes.size), nodeOkB d.pool d.lits.size d.nodes.size d.nodes[i] = true

@[simp] theorem extDag_sorts : (extDag d xn xp xl).sorts = d.sorts := rfl
@[simp] theorem extDag_syms : (extDag d xn xp xl).syms = d.syms := rfl
@[simp] theorem extDag_nodes : (extDag d xn xp xl).nodes = d.nodes ++ xn := rfl
@[simp] theorem extDag_pool : (extDag d xn xp xl).pool = d.pool ++ xp := rfl
@[simp] theorem extDag_lits : (extDag d xn xp xl).lits = d.lits ++ xl := rfl

theorem decodeLimbsNat_append {l x : Array UInt64} :
    ∀ {off k : Nat}, off + k ≤ l.size → decodeLimbsNat (l ++ x) off k = decodeLimbsNat l off k
  | _, 0, _ => rfl
  | off, k + 1, h => by
    simp only [decodeLimbsNat, Array.getD_eq_getD_getElem?,
      Array.getElem?_append_left (show off < l.size by omega),
      decodeLimbsNat_append (show off + 1 + k ≤ l.size by omega)]

theorem decodeRealLit?_append {R : Type} [RealField R] {l x : Array UInt64} {off k : Nat}
    (h : off + k ≤ l.size) :
    (decodeRealLit? (l ++ x) off k : Option R) = decodeRealLit? l off k := by
  simp only [decodeRealLit?, Array.size_append, array_extract_append_le h, h,
    show off + k ≤ l.size + x.size by omega, ite_true]

theorem dagNatLitAt?_extDag (hok : NodesOk d) {c : Nat} (hc : c < d.nodes.size) :
    dagNatLitAt? (extDag d xn xp xl) c = dagNatLitAt? d c := by
  simp only [dagNatLitAt?, extDag_nodes, extDag_lits, extDag_sorts,
    Array.getElem?_append_left hc, Array.getElem?_eq_getElem hc,
    Option.bind_eq_bind, Option.bind_some]
  have hk := hok c hc
  by_cases har : d.nodes[c].ar = .literal
  · simp only [nodeOkB, har, decide_eq_true_eq] at hk
    have hk' : d.nodes[c].a0.toNat + d.nodes[c].a1.toNat ≤ d.lits.size + xl.size := by omega
    simp only [Array.size_append, array_extract_append_le hk, gt_iff_lt, Nat.not_lt.mpr hk,
      Nat.not_lt.mpr hk', ite_false]
  · have : (d.nodes[c].ar != ArityCode.literal) = true := by
      revert har; cases d.nodes[c].ar <;> decide
    simp [this]

theorem decodeBinderVars_extDag :
    ∀ {off k : Nat}, poolIdsLtB d.pool d.nodes.size off k = true →
      decodeBinderVars (extDag d xn xp xl) off k = decodeBinderVars d off k
  | _, 0, _ => rfl
  | off, k + 1, h => by
    obtain ⟨w, hw, hlt⟩ := poolIdsLtB_get h off (by omega) (by omega)
    have hoff : off < d.pool.size := by
      rcases Nat.lt_or_ge off d.pool.size with h' | h'
      · exact h'
      · simp [Array.getElem?_eq_none h'] at hw
    have hr : poolIdsLtB d.pool d.nodes.size (off + 1) k = true := by
      simp only [poolIdsLtB, Bool.and_eq_true] at h; exact h.2
    simp only [decodeBinderVars, extDag_nodes, extDag_pool, extDag_syms, extDag_sorts,
      Array.getElem?_append_left hoff, hw,
      Option.bind_eq_bind, Option.bind_some, Array.getElem?_append_left hlt,
      decodeBinderVars_extDag hr]

theorem poolIdsLtB_of_le {pool : Array UInt32} {bound : Nat} :
    ∀ {off k k' : Nat}, poolIdsLtB pool bound off k = true → k' ≤ k →
      poolIdsLtB pool bound off k' = true
  | _, _, 0, _, _ => rfl
  | _, 0, _ + 1, _, h' => by omega
  | off, k + 1, k' + 1, h, h' => by
    simp only [poolIdsLtB, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, poolIdsLtB_of_le h.2 (by omega)⟩

theorem evalIndexedInline2Op_extDag (hok : NodesOk d) {sig : Sig} (M : Model sig) (op : NodeOp)
    (rs : SmtSort) {c0 : Nat} (hc : c0 < d.nodes.size) (v1 : Σ σ : SmtSort, M.Val σ) :
    evalIndexedInline2Op (extDag d xn xp xl) M op rs c0 v1 =
      evalIndexedInline2Op d M op rs c0 v1 := by
  simp only [evalIndexedInline2Op, dagNatLitAt?_extDag d xn xp xl hok hc]

theorem evalPooledOp_extDag (hok : NodesOk d) {sig : Sig} (M : Model sig) (op : NodeOp)
    (rs : SmtSort) (rawIds : List Nat) (hids : ∀ c ∈ rawIds, c < d.nodes.size)
    (vals : List (Option (Σ σ : SmtSort, M.Val σ))) :
    evalPooledOp (extDag d xn xp xl) M op rs rawIds vals = evalPooledOp d M op rs rawIds vals := by
  unfold evalPooledOp
  split <;> try rfl
  split <;> try rfl
  next cHi cLo _ =>
  simp only [dagNatLitAt?_extDag d xn xp xl hok (hids cHi (by simp)),
    dagNatLitAt?_extDag d xn xp xl hok (hids cLo (by simp))]

theorem evalDagNode_extDag (hok : NodesOk d) {sig : Sig} (M : Model sig) :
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
  rw [evalDagNode, evalDagNode]
  simp only [extDag_nodes, extDag_sorts, extDag_syms, extDag_pool, extDag_lits,
    Array.getElem?_append_left hi, Array.getElem?_eq_getElem hi]
  generalize d.nodes[i] = n at hk ⊢
  split <;> try rfl
  next op resSort _ _ =>
  cases har : n.ar <;> simp only [nodeOkB, har, Bool.and_eq_true, decide_eq_true_eq] at hk <;>
    dsimp only
  case literal =>
    have hk' : n.a0.toNat + n.a1.toNat ≤ (d.lits ++ xl).size := by simp; omega
    simp only [hk, hk', ite_true, decodeLimbsNat_append hk, decodeRealLit?_append hk]
  case inline1 =>
    simp (contextual := true) only [ih']
  case inline2 =>
    by_cases h0 : n.a0.toNat < i
    · simp (contextual := true) only [h0, dite_true, ih',
        evalIndexedInline2Op_extDag d xn xp xl hok M _ _ (show n.a0.toNat < d.nodes.size by omega)]
    · simp only [h0, dite_false]
  case pooled =>
    obtain ⟨hk1, hk2⟩ := hk
    have hk1' : n.a0.toNat + n.a1.toNat ≤ (d.pool ++ xp).size := by simp; omega
    have hids : ∀ c ∈ List.map UInt32.toNat (d.pool.extract n.a0.toNat
        (n.a0.toNat + n.a1.toNat)).toList, c < d.nodes.size := by
      intro c hc
      simp only [List.mem_map] at hc
      obtain ⟨w, hw, rfl⟩ := hc
      exact poolIdsLtB_extract hk2 w hw
    have hbv : decodeBinderVars (extDag d xn xp xl) n.a0.toNat (n.a1.toNat - 1) =
        decodeBinderVars d n.a0.toNat (n.a1.toNat - 1) :=
      decodeBinderVars_extDag d xn xp xl (poolIdsLtB_of_le hk2 (by omega))
    by_cases h2 : 2 ≤ n.a1.toNat
    · have hj : n.a0.toNat + (n.a1.toNat - 1) < d.pool.size := by omega
      simp (contextual := true) only [hk1, hk1', ite_true, h2, Array.getElem?_append_left hj,
        array_extract_append_le hk1, hbv, ih', evalPooledOp_extDag d xn xp xl hok M _ _ _ hids]
    · simp (contextual := true) only [hk1, hk1', ite_true, h2, ite_false,
        array_extract_append_le hk1, ih', evalPooledOp_extDag d xn xp xl hok M _ _ _ hids]
  case symApp =>
    have hk' : n.a0.toNat + n.a1.toNat ≤ (d.pool ++ xp).size := by simp; omega
    by_cases h1 : 1 ≤ n.a1.toNat
    · simp (contextual := true) only [hk, hk', h1, decide_true, Bool.and_self, ite_true,
        Array.getD_eq_getD_getElem?,
        Array.getElem?_append_left (show n.a0.toNat < d.pool.size by omega),
        array_extract_append_le hk, ih']
    · simp only [h1, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]

end Eval

/-! ## Problem-level transfer -/

theorem resolveSortList_append {sorts : Array SortRec} {pool x : Array UInt32} :
    ∀ {off k : Nat}, off + k ≤ pool.size →
      resolveSortList sorts (pool ++ x) off k = resolveSortList sorts pool off k
  | _, 0, _ => rfl
  | off, k + 1, h => by
    simp only [resolveSortList, Array.getElem?_append_left (show off < pool.size by omega),
      resolveSortList_append (show off + 1 + k ≤ pool.size by omega)]

/-- The facts that `probExtends p q = true` provides. -/
structure ProbExtendsFacts (p q : SundanceProb) : Prop where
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

theorem probExtends_facts {p q : SundanceProb} (h : probExtends p q = true) :
    ProbExtendsFacts p q := by
  simp only [probExtends, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hy⟩, ha⟩, hpd⟩, hqd⟩, hn⟩, hp⟩, hl⟩, hsy⟩, has⟩, hno⟩ := h
  replace hno := nodesOkB_spec hno
  refine ⟨(Array.toList_inj.mp hs).symm, (Array.toList_inj.mp hy).symm,
    (Array.toList_inj.mp ha).symm, (Array.toList_inj.mp hpd).symm,
    (Array.toList_inj.mp hqd).symm, array_prefix_of_listPrefixB hn,
    array_prefix_of_listPrefixB hp, array_prefix_of_listPrefixB hl, hsy, has, ?_⟩
  intro i hi
  exact hno _ (Array.getElem_mem_toList hi)

theorem probToSig_eq_of_facts {p q : SundanceProb} (hf : ProbExtendsFacts p q) :
    probToSig q = probToSig p := by
  obtain ⟨xp, hxp⟩ := hf.pool
  simp only [probToSig, dagToSig, probToDag, hf.sorts, hf.syms, hxp]
  congr 1
  apply List.map_congr_left
  intro sr hsr
  have hb := hf.symsOk sr hsr
  simp only [decodeSymFunSig, resolveSortList_append hb]

theorem probToDtDecls_eq_nil {p : SundanceProb} (h : p.dts = #[]) : probToDtDecls p = [] := by
  unfold probToDtDecls probToDtDeclsRaw
  simp [h]

/-- `evalProb` with the signature, table, datatypes and assertions as parameters. -/
@[expose] def EvalProbAt (dag : DagTable) (dts : List DtDecl) (asserts : Array TermId) (sig : Sig)
    (M : Model sig) : Prop :=
  DtModelAxioms sig dts M ∧ ∀ tid ∈ asserts.toList, evalBoolNode dag M (defaultVarEnv M) tid

theorem probExtends_unsat {p q : SundanceProb} (h : probExtends p q = true)
    (hp : p.dts = #[]) (hq : SundanceUnsat q) : SundanceUnsat p := by
  have hf := probExtends_facts h
  obtain ⟨xn, hxn⟩ := hf.nodes
  obtain ⟨xp, hxp⟩ := hf.pool
  obtain ⟨xl, hxl⟩ := hf.lits
  have hdag : probToDag q = extDag (probToDag p) xn xp xl := by
    simp only [probToDag, extDag, hf.sorts, hf.syms, hxn, hxp, hxl]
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
    unfold evalBoolNode at this ⊢
    rwa [evalDagNode_extDag _ xn xp xl hf.nodesOk M _ (hf.assertsOk tid htid)]


end -- public section

end LeanQbe.T.Examples.Sundance.Tactic
