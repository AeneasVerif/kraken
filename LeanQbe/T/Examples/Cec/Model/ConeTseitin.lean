/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Sat.CNF
public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Kissat.Ref.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.Cec.Ref.Miter

/-!
# Local-Cone Renumbering & Single `t ≠ r` Tseitin Soundness (`Cec.Model.ConeTseitin`)

Pure mathematical soundness proofs for CEC v2 local-cone SAT refutation (`0` LRAT,
`0` C0/WP/Proof imports):
- Strictly ascending gate-cone validator `coneValid` (`O(|cone|)`, `Nodup`).
- Stamp-free `O(|cone|)` local variable renumbering (`nodeToLocal` / `localToNode`, zero
  zeroing required on dirty `nodeToLocal` across queries) + pigeonhole bound
  `localToNode.size ≤ newLen`.
- Single `t ≠ r` CNF encoding `(t ∨ r) ∧ (¬t ∨ ¬r)` (just `2` clauses) and miter-root CNF `[root]`,
  targeting BOTH 0-based Kitten (`cnfOfClauses`, `cnfClause`) and 1-based DIMACS / Kissat
  (`localCnfToDimacs`, `ValidDimacsCnf`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Model

open Std.Sat
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Cec.Ref

/-! ## 1. Cone Validation, Stamp-Free Local Map, & Local CNF Construction -/

section Defs
@[expose] public section

/-- Maximum variable index occurring in a `CNF Nat`. -/
def cnfMaxVar (cnf : CNF Nat) : Nat :=
  cnf.clauses.foldl (fun m cl => cl.literals.foldl (fun m' l => Nat.max m' l.1) m) 0

/-- Validity predicate for DIMACS encoding (`cnfMaxVar`, clause count `< 2^28`, vars `≥ 1`). -/
def ValidDimacsCnf (cnf : CNF Nat) : Prop :=
  cnfMaxVar cnf < dimacsBound ∧ cnf.clauses.size < dimacsBound ∧
  ∀ cl ∈ cnf.clauses.toList, ∀ l ∈ cl.literals, 1 ≤ l.1

/-- Strictly increasing cone validator (`prev < nd < len`) in `O(|cone|)`. -/
def coneValidAux (len prev : Nat) : List Nat → Bool
  | [] => true
  | nd :: rest => prev < nd && nd < len && coneValidAux len nd rest

/-- Validate that `cone` consists of strictly ascending internal gate IDs in `(g.A, len)`. -/
def coneValid (g : Aig) (cone : List Nat) : Bool :=
  coneValidAux (g.A + 1 + g.nodes.size) g.A cone

/-- State of the stamp-free `O(|cone|)` local-variable renumbering map. -/
structure LocalMapState where
  localToNode : Array Nat
  nodeToLocal : Array Nat

/-- Look up the local variable index for node `nd` in `nodeToLocal`. -/
@[inline] def LocalMapState.lookup (st : LocalMapState) (nd : Nat) : Nat :=
  st.nodeToLocal.getD nd 0

/-- Map an AIG node `nd` to a dense 0-based local variable `0 .. nv - 1` without zeroing
`nodeToLocal` across queries. -/
def mapLocal (st : LocalMapState) (nd : Nat) : Nat × LocalMapState :=
  let idx := st.nodeToLocal.getD nd 0
  if h : idx < st.localToNode.size then
    if st.localToNode[idx] == nd then
      (idx, st)
    else
      let nv := st.localToNode.size
      (nv, ⟨st.localToNode.push nd, st.nodeToLocal.set! nd nv⟩)
  else
    let nv := st.localToNode.size
    (nv, ⟨st.localToNode.push nd, st.nodeToLocal.set! nd nv⟩)

/-- Map an AIG literal `l` through `mapLocal`, preserving its polarity bit. -/
def mapLitLocal (st : LocalMapState) (l : UInt32) : Nat × LocalMapState :=
  let (v, st') := mapLocal st (l >>> 1).toNat
  (2 * v + (l &&& 1).toNat, st')

/-- Pass 1: assign dense local variable IDs for every gate in `cone` and its operands. -/
def mapConeNodes (g : Aig) (st : LocalMapState) : List Nat → LocalMapState
  | [] => st
  | nd :: rest =>
    let st1 := (mapLocal st nd).2
    if h : g.A < nd ∧ nd - (g.A + 1) < g.nodes.size then
      let gate := g.nodes[nd - (g.A + 1)]'h.2
      let st2 := (mapLocal st1 (gate.1 >>> 1).toNat).2
      let st3 := (mapLocal st2 (gate.2 >>> 1).toNat).2
      mapConeNodes g st3 rest
    else
      mapConeNodes g st1 rest

/-- Assign local variables for an equivalence query `t ≠ ref` over `cone` starting from an
arbitrary (possibly dirty) `nodeToLocal0` array. -/
def mapEquivCone (g : Aig) (nodeToLocal0 : Array Nat) (cone : List Nat) (t ref : UInt32) :
    LocalMapState :=
  let st1 := mapConeNodes g ⟨#[], nodeToLocal0⟩ cone
  let st2 := (mapLocal st1 (t >>> 1).toNat).2
  (mapLocal st2 (ref >>> 1).toNat).2

/-- Assign local variables for a miter-root query `root = true` over `cone` starting from an
arbitrary (possibly dirty) `nodeToLocal0` array. -/
def mapOutputCone (g : Aig) (nodeToLocal0 : Array Nat) (cone : List Nat) (root : UInt32) :
    LocalMapState :=
  let st1 := mapConeNodes g ⟨#[], nodeToLocal0⟩ cone
  (mapLocal st1 (root >>> 1).toNat).2

/-- Translate AIG literal `l` to a 0-based local SAT literal via `nodeToLocal`. -/
@[inline] def localLit (nodeToLocal : Array Nat) (l : UInt32) : Nat :=
  2 * nodeToLocal.getD (l >>> 1).toNat 0 + (l &&& 1).toNat

/-- Three Tseitin clauses in 0-based local literals for `vo ↔ (vl ∧ vr)`. -/
def andLocalClauses (vo vl vr : Nat) : List (List Nat) :=
  [[vo ^^^ 1, vl], [vo ^^^ 1, vr], [vo, vl ^^^ 1, vr ^^^ 1]]

/-- Pass 2: emit 3 local Tseitin clauses per gate in `cone` using `nodeToLocal`. -/
def coneLocalClauses (g : Aig) (nodeToLocal : Array Nat) (cone : List Nat) : List (List Nat) :=
  cone.flatMap fun nd =>
    if h : g.A < nd ∧ nd - (g.A + 1) < g.nodes.size then
      let gate := g.nodes[nd - (g.A + 1)]'h.2
      let vo := 2 * nodeToLocal.getD nd 0
      let vl := localLit nodeToLocal gate.1
      let vr := localLit nodeToLocal gate.2
      andLocalClauses vo vl vr
    else []

/-- Single `t ≠ r` local CNF clauses: `coneLocalClauses` + `(t ∨ r) ∧ (¬t ∨ ¬r)` (`2` clauses). -/
def equivLocalClauses (g : Aig) (nodeToLocal : Array Nat) (cone : List Nat) (t ref : UInt32) :
    List (List Nat) :=
  let tl := localLit nodeToLocal t
  let rl := localLit nodeToLocal ref
  coneLocalClauses g nodeToLocal cone ++ [[tl, rl], [tl ^^^ 1, rl ^^^ 1]]

/-- Single miter-root local CNF clause list: `coneLocalClauses` + `[root]` (`1` clause). -/
def miterLocalClauses (g : Aig) (nodeToLocal : Array Nat) (cone : List Nat) (root : UInt32) :
    List (List Nat) :=
  coneLocalClauses g nodeToLocal cone ++ [[localLit nodeToLocal root]]

/-- 0-based local `CNF Nat` for `t ≠ r` (directly matches Kitten `cnfClause` / `SemEntails`). -/
def equivLocalCnf0 (g : Aig) (nodeToLocal : Array Nat) (cone : List Nat) (t ref : UInt32) :
    CNF Nat :=
  cnfOfClauses (equivLocalClauses g nodeToLocal cone t ref)

/-- 0-based local `CNF Nat` for `root = true` (directly matches Kitten `cnfClause`). -/
def miterLocalCnf0 (g : Aig) (nodeToLocal : Array Nat) (cone : List Nat) (root : UInt32) :
    CNF Nat :=
  cnfOfClauses (miterLocalClauses g nodeToLocal cone root)

/-- Convert a 0-based local clause into a 1-based DIMACS `CNF.Clause Nat`. -/
def localClauseToDimacs (cl : List Nat) : CNF.Clause Nat :=
  CNF.Clause.ofLiterals (cl.map kissatLitToDimacsLiteral)

/-- Convert a 0-based local clause list into a 1-based DIMACS `CNF Nat`. -/
def localCnfToDimacs (cs : List (List Nat)) : CNF Nat :=
  ⟨(cs.map localClauseToDimacs).toArray⟩

/-- 1-based DIMACS `CNF Nat` for `t ≠ r` (directly matches Kissat `parseDimacs`). -/
def equivDimacsCnf (g : Aig) (nodeToLocal : Array Nat) (cone : List Nat) (t ref : UInt32) :
    CNF Nat :=
  localCnfToDimacs (equivLocalClauses g nodeToLocal cone t ref)

/-- 1-based DIMACS `CNF Nat` for `root = true` (directly matches Kissat `parseDimacs`). -/
def miterDimacsCnf (g : Aig) (nodeToLocal : Array Nat) (cone : List Nat) (root : UInt32) :
    CNF Nat :=
  localCnfToDimacs (miterLocalClauses g nodeToLocal cone root)

/-- Canonical local variable assignment induced by AIG evaluation under primary-input `ρ`. -/
def localAssign (g : Aig) (localToNode : Array Nat) (ρ : Nat → Bool) : Nat → Bool :=
  fun v => g.evalNode ρ (localToNode.getD v 0)

/-- Stamp-free local map invariant (`nodup` on `localToNode`, inverse lookup on `nodeToLocal`). -/
structure LocalMapInv (bound : Nat) (st : LocalMapState) : Prop where
  ntl_sz : bound ≤ st.nodeToLocal.size
  ltn_bd : ∀ i (hi : i < st.localToNode.size), st.localToNode[i] < bound
  nodup : st.localToNode.toList.Nodup
  back_ok : ∀ i (hi : i < st.localToNode.size),
    st.nodeToLocal[st.localToNode[i]]? = some i

/-- Witness that AIG node `nd` has an authoritative local-variable entry in `st`. -/
def LocalMapState.Mapped (st : LocalMapState) (nd : Nat) : Prop :=
  ∃ v < st.localToNode.size,
    st.localToNode[v]? = some nd ∧ st.nodeToLocal[nd]? = some v

end
end Defs

public section

/-! ## 2. Cone Validation & Pigeonhole Bounds -/

private theorem coneValidAux_props (len prev : Nat) (cone : List Nat)
    (h : coneValidAux len prev cone = true) :
    (∀ nd ∈ cone, prev < nd ∧ nd < len) ∧ cone.Nodup ∧ cone.length ≤ len - (prev + 1) := by
  induction cone generalizing prev with
  | nil => simp
  | cons nd rest ih =>
    unfold coneValidAux at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ⟨hp1, hp2⟩ := h.1
    have ⟨hmem, hnd, hlen⟩ := ih nd h.2
    refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨fun hin => ?_, hnd⟩,
      by rw [List.length_cons]; omega⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hp1, hp2⟩
      · have hx' := hmem x hx; omega
    · have := (hmem nd hin).1; omega

theorem coneValid_props {g : Aig} {cone : List Nat} (h : coneValid g cone = true) :
    (∀ nd ∈ cone, g.A < nd ∧ nd < g.A + 1 + g.nodes.size) ∧
    cone.Nodup ∧
    cone.length ≤ g.nodes.size := by
  have hp := coneValidAux_props (g.A + 1 + g.nodes.size) g.A cone h
  exact ⟨hp.1, hp.2.1, by omega⟩

private theorem nodup_lt_length_le :
    ∀ (N : Nat) (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x < N) → xs.length ≤ N
  | 0, [], _, _ => Nat.zero_le 0
  | 0, x :: _, _, hlt => by have := hlt x (by simp); omega
  | N + 1, xs, hnd, hlt => by
    by_cases hmem : N ∈ xs
    · have hnd' : (xs.erase N).Nodup := hnd.erase N
      have hlt' : ∀ y ∈ xs.erase N, y < N := by
        intro y hy
        have hyn := hlt y (List.mem_of_mem_erase hy)
        have hne : y ≠ N := by
          intro heq
          subst heq
          exact (List.Nodup.not_mem_erase hnd) hy
        omega
      have hlen' := nodup_lt_length_le N (xs.erase N) hnd' hlt'
      have hlen_eq := List.length_erase_of_mem hmem
      omega
    · have hlt' : ∀ y ∈ xs, y < N := by
        intro y hy
        have hyn := hlt y hy
        have hne : y ≠ N := fun heq => hmem (heq ▸ hy)
        omega
      exact Nat.le_trans (nodup_lt_length_le N xs hnd hlt') (Nat.le_succ N)

theorem LocalMapInv.length_le {bound : Nat} {st : LocalMapState}
    (h : LocalMapInv bound st) : st.localToNode.size ≤ bound := by
  rw [← Array.length_toList]
  refine nodup_lt_length_le bound st.localToNode.toList h.nodup fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact h.ltn_bd i (by simpa using hi)

theorem LocalMapInv.init {bound : Nat} (nodeToLocal0 : Array Nat)
    (hsz : bound ≤ nodeToLocal0.size) :
    LocalMapInv bound ⟨#[], nodeToLocal0⟩ :=
  ⟨hsz, fun _ hi => by simp at hi, List.nodup_nil, fun _ hi => by simp at hi⟩

theorem LocalMapState.Mapped.lookup_eq {st : LocalMapState} {nd : Nat}
    (hm : st.Mapped nd) :
    ∃ v < st.localToNode.size, st.localToNode[v]? = some nd ∧ st.lookup nd = v := by
  obtain ⟨v, hv, hl, hn⟩ := hm
  refine ⟨v, hv, hl, ?_⟩
  simp [LocalMapState.lookup, Array.getD_eq_getD_getElem?, hn]

private theorem setIfInBounds_getElem? {α : Type} (arr : Array α) (i j : Nat) (v : α)
    (hi : i < arr.size) :
    (arr.set! i v)[j]? = if j = i then some v else arr[j]? := by
  by_cases hji : j = i
  · subst hji; simp [Array.set!_eq_setIfInBounds, hi]
  · simp [Array.set!_eq_setIfInBounds, hji, Ne.symm hji]

private theorem mem_localToNode_of_back {bound : Nat} {st : LocalMapState}
    (hinv : LocalMapInv bound st) {nd : Nat}
    (hnot : ∀ h : st.nodeToLocal.getD nd 0 < st.localToNode.size,
      (st.localToNode[st.nodeToLocal.getD nd 0] == nd) = false) :
    nd ∉ st.localToNode.toList := by
  intro hmem
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
  have hj' : j < st.localToNode.size := by simpa using hj
  have hget' : st.localToNode[j]'hj' = nd := by simpa using hget
  have hback := hinv.back_ok j hj'
  rw [hget'] at hback
  have hidx : st.nodeToLocal.getD nd 0 = j := by
    simp [Array.getD_eq_getD_getElem?, hback]
  have hfalse := hnot (by rw [hidx]; exact hj')
  simp [hidx, hget'] at hfalse

private theorem mapLocal_push_ok {bound : Nat} {st : LocalMapState}
    (hinv : LocalMapInv bound st) {nd : Nat} (hnd : nd < bound)
    (hnot_mem : nd ∉ st.localToNode.toList) :
    let nv := st.localToNode.size
    let st' : LocalMapState := ⟨st.localToNode.push nd, st.nodeToLocal.set! nd nv⟩
    LocalMapInv bound st' ∧
    nv < st'.localToNode.size ∧
    st'.localToNode[nv]? = some nd ∧
    st'.Mapped nd ∧
    (∀ x, st.Mapped x → st'.Mapped x) := by
  have hnd_sz : nd < st.nodeToLocal.size := Nat.lt_of_lt_of_le hnd hinv.ntl_sz
  have hnv : st.localToNode.size < (st.localToNode.push nd).size := by simp
  refine ⟨⟨by simp [hinv.ntl_sz], ?_, ?_, ?_⟩, hnv, ?_, ?_, ?_⟩
  · intro i hi
    simp only [Array.size_push] at hi
    rw [Array.getElem_push]
    split
    · exact hinv.ltn_bd i _
    · exact hnd
  · simp only [Array.toList_push, List.nodup_append, hinv.nodup, List.nodup_cons,
      List.nodup_nil, not_false_eq_true, List.not_mem_nil, and_self, List.mem_singleton, true_and]
    intro a ha b hb
    subst hb
    exact fun heq' => hnot_mem (heq' ▸ ha)
  · intro i hi
    simp only [Array.size_push] at hi
    rw [Array.getElem_push]
    split
    · next hi0 =>
      have hne : st.localToNode[i]'hi0 ≠ nd := fun h =>
        hnot_mem (h ▸ Array.getElem_mem_toList hi0)
      rw [setIfInBounds_getElem? _ _ _ _ hnd_sz]
      simp only [hne, ↓reduceIte]
      exact hinv.back_ok i hi0
    · next hge =>
      have hieq : i = st.localToNode.size := by omega
      subst hieq
      rw [setIfInBounds_getElem? _ _ _ _ hnd_sz]
      simp only [↓reduceIte]
  · rw [Array.getElem?_eq_getElem hnv, Array.getElem_push_eq]
  · refine ⟨st.localToNode.size, hnv, ?_, ?_⟩
    · rw [Array.getElem?_eq_getElem hnv, Array.getElem_push_eq]
    · rw [setIfInBounds_getElem? _ _ _ _ hnd_sz]; simp only [↓reduceIte]
  · intro x ⟨vx, hvx, hlx, hnx⟩
    have hne : x ≠ nd := fun h => by
      subst h
      have hxmem : x ∈ st.localToNode.toList := by
        rw [Array.getElem?_eq_getElem hvx, Option.some.injEq] at hlx
        subst hlx
        exact Array.getElem_mem_toList hvx
      exact hnot_mem hxmem
    refine ⟨vx, by simp; omega, ?_, ?_⟩
    · rw [Array.getElem?_push]; simp only [Nat.ne_of_lt hvx, ↓reduceIte]; exact hlx
    · rw [setIfInBounds_getElem? _ _ _ _ hnd_sz]; simp only [hne, ↓reduceIte]
      exact hnx

/-- Correctness of one stamp-free `mapLocal` call: preserves `LocalMapInv`, monotonically
preserves all prior `Mapped` entries, and guarantees `Mapped` for `nd`. -/
theorem mapLocal_ok {bound : Nat} {st : LocalMapState} (hinv : LocalMapInv bound st)
    {nd : Nat} (hnd : nd < bound) :
    let (v, st') := mapLocal st nd
    LocalMapInv bound st' ∧
    v < st'.localToNode.size ∧
    st'.localToNode[v]? = some nd ∧
    st'.Mapped nd ∧
    (∀ x, st.Mapped x → st'.Mapped x) := by
  unfold mapLocal
  by_cases hlt : st.nodeToLocal.getD nd 0 < st.localToNode.size
  · simp only [hlt, ↓reduceDIte]
    by_cases heq : st.localToNode[st.nodeToLocal.getD nd 0] == nd
    · simp only [heq, ↓reduceIte]
      have hnd_eq : st.localToNode[st.nodeToLocal.getD nd 0]'hlt = nd := beq_iff_eq.mp heq
      have hback := hinv.back_ok _ hlt
      rw [hnd_eq] at hback
      refine ⟨hinv, hlt, ?_, ⟨_, hlt, ?_, hback⟩, fun _ hx => hx⟩
      · rw [Array.getElem?_eq_getElem hlt, hnd_eq]
      · rw [Array.getElem?_eq_getElem hlt, hnd_eq]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      have hnot_mem : nd ∉ st.localToNode.toList :=
        mem_localToNode_of_back hinv fun _ => Bool.eq_false_iff.mpr (fun htrue => heq htrue)
      exact mapLocal_push_ok hinv hnd hnot_mem
  · simp only [hlt, ↓reduceDIte]
    have hnot_mem : nd ∉ st.localToNode.toList :=
      mem_localToNode_of_back hinv fun hlt' => absurd hlt' hlt
    exact mapLocal_push_ok hinv hnd hnot_mem

theorem mapConeNodes_ok {g : Aig} (hwf : g.Wf) (st : LocalMapState)
    (hinv : LocalMapInv (g.A + 1 + g.nodes.size) st) (cone : List Nat)
    (hcone : ∀ nd ∈ cone, g.A < nd ∧ nd < g.A + 1 + g.nodes.size) :
    let st' := mapConeNodes g st cone
    LocalMapInv (g.A + 1 + g.nodes.size) st' ∧
    (∀ x, st.Mapped x → st'.Mapped x) ∧
    (∀ nd ∈ cone, ∀ h : g.A < nd ∧ nd - (g.A + 1) < g.nodes.size,
      st'.Mapped nd ∧
      st'.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).1 >>> 1).toNat ∧
      st'.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).2 >>> 1).toNat) := by
  induction cone generalizing st with
  | nil => exact ⟨hinv, fun _ hx => hx, fun _ h => by cases h⟩
  | cons nd rest ih =>
    have hnd := hcone nd (by simp)
    have h1 := mapLocal_ok hinv hnd.2
    dsimp only at h1
    have hgt : g.A < nd ∧ nd - (g.A + 1) < g.nodes.size := ⟨hnd.1, by omega⟩
    have hwf_gate := hwf (nd - (g.A + 1)) hgt.2
    have hnd_eq : g.A + 1 + (nd - (g.A + 1)) = nd := by omega
    rw [hnd_eq] at hwf_gate
    have h2 := mapLocal_ok h1.1 (by omega : ((g.nodes[nd - (g.A + 1)]'hgt.2).1 >>> 1).toNat <
      g.A + 1 + g.nodes.size)
    dsimp only at h2
    have h3 := mapLocal_ok h2.1 (by omega : ((g.nodes[nd - (g.A + 1)]'hgt.2).2 >>> 1).toNat <
      g.A + 1 + g.nodes.size)
    dsimp only at h3
    have ih' := ih _ h3.1 (fun x hx => hcone x (by simp [hx]))
    unfold mapConeNodes
    simp only [hgt]
    refine ⟨ih'.1, fun x hx => ih'.2.1 x (h3.2.2.2.2 x (h2.2.2.2.2 x (h1.2.2.2.2 x hx))),
      fun y hy hygt => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨ih'.2.1 _ (h3.2.2.2.2 _ (h2.2.2.2.2 _ h1.2.2.2.1)),
        ih'.2.1 _ (h3.2.2.2.2 _ h2.2.2.2.1),
        ih'.2.1 _ h3.2.2.2.1⟩
    · exact ih'.2.2 y hy hygt

theorem mapEquivCone_ok {g : Aig} (hwf : g.Wf) (nodeToLocal0 : Array Nat)
    (hsz : g.A + 1 + g.nodes.size ≤ nodeToLocal0.size) (cone : List Nat)
    (hcone : ∀ nd ∈ cone, g.A < nd ∧ nd < g.A + 1 + g.nodes.size)
    {t ref : UInt32}
    (ht : (t >>> 1).toNat < g.A + 1 + g.nodes.size)
    (href : (ref >>> 1).toNat < g.A + 1 + g.nodes.size) :
    let st := mapEquivCone g nodeToLocal0 cone t ref
    LocalMapInv (g.A + 1 + g.nodes.size) st ∧
    st.localToNode.size ≤ g.A + 1 + g.nodes.size ∧
    st.Mapped (t >>> 1).toNat ∧
    st.Mapped (ref >>> 1).toNat ∧
    (∀ nd ∈ cone, ∀ h : g.A < nd ∧ nd - (g.A + 1) < g.nodes.size,
      st.Mapped nd ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).1 >>> 1).toNat ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).2 >>> 1).toNat) := by
  have hmc := mapConeNodes_ok hwf ⟨#[], nodeToLocal0⟩ (LocalMapInv.init nodeToLocal0 hsz) cone hcone
  dsimp only at hmc
  have ht' := mapLocal_ok hmc.1 ht
  dsimp only at ht'
  have hr' := mapLocal_ok ht'.1 href
  dsimp only at hr'
  unfold mapEquivCone
  refine ⟨hr'.1, hr'.1.length_le, hr'.2.2.2.2 _ ht'.2.2.2.1, hr'.2.2.2.1, fun nd hnd hgt => ?_⟩
  have hm := hmc.2.2 nd hnd hgt
  exact ⟨hr'.2.2.2.2 _ (ht'.2.2.2.2 _ hm.1),
    hr'.2.2.2.2 _ (ht'.2.2.2.2 _ hm.2.1),
    hr'.2.2.2.2 _ (ht'.2.2.2.2 _ hm.2.2)⟩

theorem mapOutputCone_ok {g : Aig} (hwf : g.Wf) (nodeToLocal0 : Array Nat)
    (hsz : g.A + 1 + g.nodes.size ≤ nodeToLocal0.size) (cone : List Nat)
    (hcone : ∀ nd ∈ cone, g.A < nd ∧ nd < g.A + 1 + g.nodes.size)
    {root : UInt32} (hroot : (root >>> 1).toNat < g.A + 1 + g.nodes.size) :
    let st := mapOutputCone g nodeToLocal0 cone root
    LocalMapInv (g.A + 1 + g.nodes.size) st ∧
    st.localToNode.size ≤ g.A + 1 + g.nodes.size ∧
    st.Mapped (root >>> 1).toNat ∧
    (∀ nd ∈ cone, ∀ h : g.A < nd ∧ nd - (g.A + 1) < g.nodes.size,
      st.Mapped nd ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).1 >>> 1).toNat ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).2 >>> 1).toNat) := by
  have hmc := mapConeNodes_ok hwf ⟨#[], nodeToLocal0⟩ (LocalMapInv.init nodeToLocal0 hsz) cone hcone
  dsimp only at hmc
  have hr' := mapLocal_ok hmc.1 hroot
  dsimp only at hr'
  unfold mapOutputCone
  refine ⟨hr'.1, hr'.1.length_le, hr'.2.2.2.1, fun nd hnd hgt => ?_⟩
  have hm := hmc.2.2 nd hnd hgt
  exact ⟨hr'.2.2.2.2 _ hm.1, hr'.2.2.2.2 _ hm.2.1, hr'.2.2.2.2 _ hm.2.2⟩

theorem mapLocal_ntl_size (st : LocalMapState) (nd : Nat) :
    (mapLocal st nd).2.nodeToLocal.size = st.nodeToLocal.size := by
  unfold mapLocal
  dsimp only
  split
  · split <;> simp
  · simp

theorem mapConeNodes_ntl_size (g : Aig) (st : LocalMapState) (cone : List Nat) :
    (mapConeNodes g st cone).nodeToLocal.size = st.nodeToLocal.size := by
  induction cone generalizing st with
  | nil => rfl
  | cons nd rest ih =>
    unfold mapConeNodes
    split <;> rw [ih] <;> simp [mapLocal_ntl_size]

theorem mapEquivCone_ntl_size (g : Aig) (ntl0 : Array Nat) (cone : List Nat) (t ref : UInt32) :
    (mapEquivCone g ntl0 cone t ref).nodeToLocal.size = ntl0.size := by
  unfold mapEquivCone
  rw [mapLocal_ntl_size, mapLocal_ntl_size, mapConeNodes_ntl_size]

theorem mapOutputCone_ntl_size (g : Aig) (ntl0 : Array Nat) (cone : List Nat) (root : UInt32) :
    (mapOutputCone g ntl0 cone root).nodeToLocal.size = ntl0.size := by
  unfold mapOutputCone
  rw [mapLocal_ntl_size, mapConeNodes_ntl_size]

/-! ## 3. Local-Cone Tseitin Soundness (0-Based Kitten & 1-Based DIMACS) -/

private theorem litNeg_eq_local (l : Nat) :
    litNeg l = if l % 2 = 0 then l + 1 else l - 1 := by
  unfold litNeg
  have hm : (l ^^^ 1) % 2 = l % 2 ^^^ 1 := by
    simpa using Nat.xor_mod_two_pow (a := l) (b := 1) (n := 1)
  have hd : (l ^^^ 1) / 2 = l / 2 := by
    simpa using Nat.xor_div_two_pow (a := l) (b := 1) (n := 1)
  rcases Nat.mod_two_eq_zero_or_one l with h | h
  · rw [h] at hm; change (l ^^^ 1) % 2 = 1 at hm; simp [h]; omega
  · rw [h] at hm; change (l ^^^ 1) % 2 = 0 at hm; simp [h]; omega

private theorem litVar_litNeg_local (l : Nat) : litVar (litNeg l) = litVar l := by
  simp [litVar, litNeg_eq_local]; split <;> omega

private theorem litSign_litNeg_local (l : Nat) : litSign (litNeg l) = !litSign l := by
  simp [litSign, litNeg_eq_local]
  rcases Nat.mod_two_eq_zero_or_one l with h | h <;> simp [h] <;> omega

private theorem clause_sat_cnfClause_iff_local (α : Nat → Bool) (lits : List Nat) :
    (cnfClause lits).Sat α ↔ ∃ l ∈ lits, α (litVar l) = !(litSign l) := by
  rw [CNF.Clause.sat_iff_exists_mem_eq]
  constructor
  · rintro ⟨lit, hmem, heq⟩
    have hmem' : lit ∈ (lits.map litToLiteral) := by
      simpa [cnfClause, CNF.Clause.literals_ofLiterals] using
        CNF.Clause.mem_literals_iff.mpr hmem
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hmem'
    exact ⟨l, hl, by simpa [litToLiteral] using heq⟩
  · rintro ⟨l, hl, heq⟩
    refine ⟨litToLiteral l, ?_, heq⟩
    rw [← CNF.Clause.mem_literals_iff, cnfClause, CNF.Clause.literals_ofLiterals]
    exact List.mem_map_of_mem hl

private theorem cnf_sat_cnfOfClauses_iff_local (α : Nat → Bool) (cs : List (List Nat)) :
    (cnfOfClauses cs).Sat α ↔ ∀ c ∈ cs, (cnfClause c).Sat α := by
  rw [CNF.sat_iff_all_mem_sat]
  simp only [CNF.Internal.mem_iff, cnfOfClauses, List.mem_toArray, List.mem_map]
  constructor
  · intro h c hc; exact h (cnfClause c) ⟨c, hc, rfl⟩
  · rintro h _ ⟨c, hc, rfl⟩; exact h c hc

private theorem localLit_eval {g : Aig} {st : LocalMapState} (ρ : Nat → Bool) {l : UInt32}
    (hm : st.Mapped (l >>> 1).toNat) :
    evalLitVal (localAssign g st.localToNode ρ) (localLit st.nodeToLocal l) = g.evalLit ρ l := by
  obtain ⟨v, hv, hltn, hlk⟩ := hm.lookup_eq
  have hltn_getD : st.localToNode.getD v 0 = (l >>> 1).toNat := by
    simp [Array.getD_eq_getD_getElem?, hltn]
  have hlt1 : (l &&& 1).toNat < 2 := by
    rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]
    omega
  have hvar : litVar (localLit st.nodeToLocal l) = v := by
    simp only [localLit, LocalMapState.lookup] at hlk ⊢
    rw [hlk]
    unfold litVar
    omega
  have hsign : litSign (localLit st.nodeToLocal l) = ((l &&& 1) != 0) := by
    simp only [localLit, LocalMapState.lookup] at hlk ⊢
    rw [hlk]
    unfold litSign
    have hm2 : (2 * v + (l &&& 1).toNat) % 2 = (l &&& 1).toNat := by omega
    rw [hm2]
    rcases Nat.mod_two_eq_zero_or_one l.toNat with h0 | h1
    · have h0' : (l &&& 1) = 0 := by
        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (l &&& (1 : UInt32)).toNat = 0
        rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod, h0]
      simp [h0']
    · have h1' : (l &&& 1) = 1 := by
        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (l &&& (1 : UInt32)).toNat = 1
        rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod, h1]
      simp [h1']
  unfold evalLitVal localAssign Aig.evalLit
  rw [hvar, hsign, hltn_getD]

private theorem localLit_xor1_eval {g : Aig} {st : LocalMapState} (ρ : Nat → Bool) {l : UInt32}
    (hm : st.Mapped (l >>> 1).toNat) :
    evalLitVal (localAssign g st.localToNode ρ) (localLit st.nodeToLocal l ^^^ 1) =
      !(g.evalLit ρ l) := by
  have hev := localLit_eval (g := g) ρ hm
  unfold evalLitVal at hev ⊢
  change (localAssign g st.localToNode ρ (litVar (litNeg (localLit st.nodeToLocal l))) !=
    litSign (litNeg (localLit st.nodeToLocal l))) = _
  rw [litVar_litNeg_local, litSign_litNeg_local, ← hev]
  cases localAssign g st.localToNode ρ (litVar (localLit st.nodeToLocal l)) <;>
    cases litSign (localLit st.nodeToLocal l) <;> decide

private theorem localNode_eval {g : Aig} {st : LocalMapState} (ρ : Nat → Bool) {nd : Nat}
    (hm : st.Mapped nd) :
    evalLitVal (localAssign g st.localToNode ρ) (2 * st.nodeToLocal.getD nd 0) =
      g.evalNode ρ nd := by
  obtain ⟨v, _, hltn, hlk⟩ := hm.lookup_eq
  have hltn_getD : st.localToNode.getD v 0 = nd := by simp [Array.getD_eq_getD_getElem?, hltn]
  have hvar : litVar (2 * st.nodeToLocal.getD nd 0) = v := by
    simp only [LocalMapState.lookup] at hlk; rw [hlk]; unfold litVar; omega
  have hsign : litSign (2 * st.nodeToLocal.getD nd 0) = false := by
    simp only [LocalMapState.lookup] at hlk; rw [hlk]; unfold litSign; simp
  unfold evalLitVal localAssign
  rw [hvar, hsign, hltn_getD]
  simp

private theorem localNode_xor1_eval {g : Aig} {st : LocalMapState} (ρ : Nat → Bool) {nd : Nat}
    (hm : st.Mapped nd) :
    evalLitVal (localAssign g st.localToNode ρ) ((2 * st.nodeToLocal.getD nd 0) ^^^ 1) =
      !(g.evalNode ρ nd) := by
  have hev := localNode_eval (g := g) ρ hm
  unfold evalLitVal at hev ⊢
  change (localAssign g st.localToNode ρ (litVar (litNeg _)) != litSign (litNeg _)) = _
  rw [litVar_litNeg_local, litSign_litNeg_local, ← hev]
  cases localAssign g st.localToNode ρ (litVar (2 * st.nodeToLocal.getD nd 0)) <;>
    cases litSign (2 * st.nodeToLocal.getD nd 0) <;> decide

private theorem sat_cnfClause_of_any {α : Nat → Bool} {cl : List Nat}
    (h : cl.any (evalLitVal α) = true) : (cnfClause cl).Sat α := by
  obtain ⟨l, hl, hev⟩ := List.any_eq_true.mp h
  refine (clause_sat_cnfClause_iff_local α cl).mpr ⟨l, hl, ?_⟩
  unfold evalLitVal at hev
  cases hα : α (litVar l) <;> cases hs : litSign l <;> simp_all

theorem coneLocalClauses_sat {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {st : LocalMapState}
    (cone : List Nat)
    (hmapped : ∀ nd ∈ cone, ∀ h : g.A < nd ∧ nd - (g.A + 1) < g.nodes.size,
      st.Mapped nd ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).1 >>> 1).toNat ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).2 >>> 1).toNat) :
    ∀ cl ∈ coneLocalClauses g st.nodeToLocal cone,
      (cnfClause cl).Sat (localAssign g st.localToNode ρ) := by
  intro cl hcl
  unfold coneLocalClauses at hcl
  rw [List.mem_flatMap] at hcl
  rcases hcl with ⟨nd, hnd_mem, hcl_nd⟩
  split at hcl_nd
  · next hgt =>
    have hm := hmapped nd hnd_mem hgt
    have hgate := Aig.evalNode_gate hwf ρ hgt.2
    have hnd_eq : g.A + 1 + (nd - (g.A + 1)) = nd := by omega
    rw [hnd_eq] at hgate
    have ho := localNode_eval (g := g) ρ hm.1
    have hon := localNode_xor1_eval (g := g) ρ hm.1
    have hl := localLit_eval (g := g) ρ hm.2.1
    have hln := localLit_xor1_eval (g := g) ρ hm.2.1
    have hr := localLit_eval (g := g) ρ hm.2.2
    have hrn := localLit_xor1_eval (g := g) ρ hm.2.2
    rw [hgate] at ho hon
    unfold andLocalClauses at hcl_nd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl_nd
    rcases hcl_nd with rfl | rfl | rfl <;> refine sat_cnfClause_of_any ?_ <;>
      simp only [List.any_cons, List.any_nil, Bool.or_false, ho, hon, hl, hln, hr, hrn] <;>
      cases g.evalLit ρ (g.nodes[nd - (g.A + 1)]'hgt.2).1 <;>
      cases g.evalLit ρ (g.nodes[nd - (g.A + 1)]'hgt.2).2 <;> decide
  · cases hcl_nd

/-- Soundness of constant-0 unit clause `[2 * v0 + 1]` whenever node `0` is mapped. -/
theorem constZeroUnit_sat {g : Aig} {st : LocalMapState} (ρ : Nat → Bool) (hm0 : st.Mapped 0) :
    (cnfClause [2 * st.nodeToLocal.getD 0 0 + 1]).Sat (localAssign g st.localToNode ρ) := by
  have heq : 2 * st.nodeToLocal.getD 0 0 + 1 = (2 * st.nodeToLocal.getD 0 0) ^^^ 1 := by
    have hmod : (2 * st.nodeToLocal.getD 0 0) % 2 = 0 := by omega
    have hln := litNeg_eq_local (2 * st.nodeToLocal.getD 0 0)
    unfold litNeg at hln
    rw [hln]
    simp only [hmod, ↓reduceIte]
  rw [heq]
  refine sat_cnfClause_of_any ?_
  simp only [List.any_cons, List.any_nil, Bool.or_false, localNode_xor1_eval ρ hm0,
    Aig.evalNode_zero]
  decide

private theorem equivLocalCnf0_sat_of_ne {g : Aig} (hwf : g.Wf) {st : LocalMapState}
    (cone : List Nat) (t ref : UInt32) (ρ : Nat → Bool)
    (ht : st.Mapped (t >>> 1).toNat)
    (href : st.Mapped (ref >>> 1).toNat)
    (hcone : ∀ nd ∈ cone, ∀ h : g.A < nd ∧ nd - (g.A + 1) < g.nodes.size,
      st.Mapped nd ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).1 >>> 1).toNat ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).2 >>> 1).toNat)
    (hne : g.evalLit ρ t ≠ g.evalLit ρ ref) :
    (equivLocalCnf0 g st.nodeToLocal cone t ref).Sat (localAssign g st.localToNode ρ) := by
  unfold equivLocalCnf0 equivLocalClauses
  rw [cnf_sat_cnfOfClauses_iff_local]
  intro cl hcl
  rcases List.mem_append.mp hcl with hcl | hcl
  · exact coneLocalClauses_sat hwf ρ cone hcone cl hcl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl <;> refine sat_cnfClause_of_any ?_
    · simp only [List.any_cons, List.any_nil, Bool.or_false, localLit_eval ρ ht,
        localLit_eval ρ href]
      cases htv : g.evalLit ρ t <;> cases hrv : g.evalLit ρ ref <;> simp_all
    · simp only [List.any_cons, List.any_nil, Bool.or_false, localLit_xor1_eval ρ ht,
        localLit_xor1_eval ρ href]
      cases htv : g.evalLit ρ t <;> cases hrv : g.evalLit ρ ref <;> simp_all

/-- 0-based Kitten UNSAT soundness for the single `t ≠ r` local CNF `(t ∨ r) ∧ (¬t ∨ ¬r)`. -/
theorem equivLocalCnf0_unsat_sound {g : Aig} (hwf : g.Wf) {st : LocalMapState}
    (cone : List Nat) (t ref : UInt32)
    (ht : st.Mapped (t >>> 1).toNat)
    (href : st.Mapped (ref >>> 1).toNat)
    (hcone : ∀ nd ∈ cone, ∀ h : g.A < nd ∧ nd - (g.A + 1) < g.nodes.size,
      st.Mapped nd ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).1 >>> 1).toNat ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).2 >>> 1).toNat)
    (hu : (equivLocalCnf0 g st.nodeToLocal cone t ref).Unsat) :
    ∀ ρ : Nat → Bool, g.evalLit ρ t = g.evalLit ρ ref := by
  intro ρ
  by_cases heq : g.evalLit ρ t = g.evalLit ρ ref
  · exact heq
  · exact absurd (equivLocalCnf0_sat_of_ne hwf cone t ref ρ ht href hcone heq)
      (CNF.unsat_iff_not_sat.mp hu (localAssign g st.localToNode ρ))

/-- 0-based Kitten UNSAT soundness for the miter-root local CNF `[root]`. -/
theorem miterLocalCnf0_unsat_sound {g : Aig} (hwf : g.Wf) {st : LocalMapState}
    (cone : List Nat) (root : UInt32)
    (hroot : st.Mapped (root >>> 1).toNat)
    (hcone : ∀ nd ∈ cone, ∀ h : g.A < nd ∧ nd - (g.A + 1) < g.nodes.size,
      st.Mapped nd ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).1 >>> 1).toNat ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).2 >>> 1).toNat)
    (hu : (miterLocalCnf0 g st.nodeToLocal cone root).Unsat) :
    ∀ ρ : Nat → Bool, g.evalLit ρ root = false := by
  intro ρ
  cases hrv : g.evalLit ρ root
  · rfl
  · exfalso
    have hsat : (miterLocalCnf0 g st.nodeToLocal cone root).Sat
        (localAssign g st.localToNode ρ) := by
      unfold miterLocalCnf0 miterLocalClauses
      rw [cnf_sat_cnfOfClauses_iff_local]
      intro cl hcl
      rcases List.mem_append.mp hcl with hcl | hcl
      · exact coneLocalClauses_sat hwf ρ cone hcone cl hcl
      · simp only [List.mem_singleton] at hcl
        subst hcl
        refine sat_cnfClause_of_any ?_
        simp [localLit_eval ρ hroot, hrv]
    exact (CNF.unsat_iff_not_sat.mp hu (localAssign g st.localToNode ρ)) hsat

private theorem localCnfToDimacs_unsat_to_cnfOfClauses {cs : List (List Nat)}
    (hu : (localCnfToDimacs cs).Unsat) : (cnfOfClauses cs).Unsat := by
  rw [CNF.unsat_iff_not_sat]
  intro β hsat
  apply (CNF.unsat_iff_not_sat.mp hu (fun v => β (v - 1)))
  rw [CNF.sat_iff_all_mem_sat]
  intro dcl hdcl
  unfold localCnfToDimacs at hdcl
  simp only [CNF.Internal.mem_iff, List.mem_toArray, List.mem_map] at hdcl
  obtain ⟨cl, hcl_mem, rfl⟩ := hdcl
  rw [cnf_sat_cnfOfClauses_iff_local] at hsat
  obtain ⟨l, hl_mem, heq⟩ := (clause_sat_cnfClause_iff_local β cl).mp (hsat cl hcl_mem)
  refine CNF.Clause.sat_iff_exists_mem_eq.mpr ⟨kissatLitToDimacsLiteral l, ?_, ?_⟩
  · unfold localClauseToDimacs
    rw [← CNF.Clause.mem_literals_iff, CNF.Clause.literals_ofLiterals]
    exact List.mem_map_of_mem hl_mem
  · simp [kissatLitToDimacsLiteral, heq]

/-- 1-based DIMACS / Kissat UNSAT soundness for the single `t ≠ r` local CNF. -/
theorem equivDimacsCnf_unsat_sound {g : Aig} (hwf : g.Wf) {st : LocalMapState}
    (cone : List Nat) (t ref : UInt32)
    (ht : st.Mapped (t >>> 1).toNat)
    (href : st.Mapped (ref >>> 1).toNat)
    (hcone : ∀ nd ∈ cone, ∀ h : g.A < nd ∧ nd - (g.A + 1) < g.nodes.size,
      st.Mapped nd ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).1 >>> 1).toNat ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).2 >>> 1).toNat)
    (hu : (equivDimacsCnf g st.nodeToLocal cone t ref).Unsat) :
    ∀ ρ : Nat → Bool, g.evalLit ρ t = g.evalLit ρ ref :=
  equivLocalCnf0_unsat_sound hwf cone t ref ht href hcone
    (localCnfToDimacs_unsat_to_cnfOfClauses hu)

/-- 1-based DIMACS / Kissat UNSAT soundness for the miter-root local CNF. -/
theorem miterDimacsCnf_unsat_sound {g : Aig} (hwf : g.Wf) {st : LocalMapState}
    (cone : List Nat) (root : UInt32)
    (hroot : st.Mapped (root >>> 1).toNat)
    (hcone : ∀ nd ∈ cone, ∀ h : g.A < nd ∧ nd - (g.A + 1) < g.nodes.size,
      st.Mapped nd ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).1 >>> 1).toNat ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).2 >>> 1).toNat)
    (hu : (miterDimacsCnf g st.nodeToLocal cone root).Unsat) :
    ∀ ρ : Nat → Bool, g.evalLit ρ root = false :=
  miterLocalCnf0_unsat_sound hwf cone root hroot hcone
    (localCnfToDimacs_unsat_to_cnfOfClauses hu)

/-! ## 4. Kitten `SemEntails` & Kissat `ValidDimacsCnf` Bridges -/

theorem cnfOfClauses_entails_mem {cs : List (List Nat)} {cl : List Nat} (hcl : cl ∈ cs) :
    ∀ β : Nat → Bool, (cnfOfClauses cs).Sat β → (cnfClause cl).Sat β :=
  fun β hsat => (cnf_sat_cnfOfClauses_iff_local β cs).mp hsat cl hcl

private theorem localLit_lt {st : LocalMapState} {l : UInt32} (hm : st.Mapped (l >>> 1).toNat) :
    localLit st.nodeToLocal l < 2 * st.localToNode.size := by
  obtain ⟨v, hv, _, hlk⟩ := hm.lookup_eq
  have hl1 : (l &&& 1).toNat < 2 := by
    rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]
    omega
  simp only [localLit, LocalMapState.lookup] at hlk ⊢
  rw [hlk]
  omega

private theorem litNeg_lt_two_mul {l N : Nat} (h : l < 2 * N) : l ^^^ 1 < 2 * N := by
  have hln := litNeg_eq_local l
  unfold litNeg at hln
  rw [hln]
  split <;> omega

private theorem coneLocalClauses_length_le (g : Aig) (ntl : Array Nat) (cone : List Nat) :
    (coneLocalClauses g ntl cone).length ≤ 3 * cone.length := by
  induction cone with
  | nil => simp [coneLocalClauses]
  | cons nd rest ih =>
    have hc : coneLocalClauses g ntl (nd :: rest) =
        (if h : g.A < nd ∧ nd - (g.A + 1) < g.nodes.size then
          andLocalClauses (2 * ntl.getD nd 0) (localLit ntl (g.nodes[nd - (g.A + 1)]'h.2).1)
            (localLit ntl (g.nodes[nd - (g.A + 1)]'h.2).2)
        else []) ++ coneLocalClauses g ntl rest := by
      simp [coneLocalClauses]
    rw [hc, List.length_append, List.length_cons]
    have h1 : (if h : g.A < nd ∧ nd - (g.A + 1) < g.nodes.size then
        andLocalClauses (2 * ntl.getD nd 0) (localLit ntl (g.nodes[nd - (g.A + 1)]'h.2).1)
          (localLit ntl (g.nodes[nd - (g.A + 1)]'h.2).2)
        else []).length ≤ 3 := by
      split
      · simp [andLocalClauses]
      · simp
    omega

private theorem coneLocalClauses_lit_lt {g : Aig} {st : LocalMapState} (cone : List Nat)
    (hcone : ∀ nd ∈ cone, ∀ h : g.A < nd ∧ nd - (g.A + 1) < g.nodes.size,
      st.Mapped nd ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).1 >>> 1).toNat ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).2 >>> 1).toNat) :
    ∀ cl ∈ coneLocalClauses g st.nodeToLocal cone, ∀ l ∈ cl, l < 2 * st.localToNode.size := by
  intro cl hcl l hl
  unfold coneLocalClauses at hcl
  rw [List.mem_flatMap] at hcl
  rcases hcl with ⟨nd, hnd_mem, hcl_nd⟩
  split at hcl_nd
  · next hgt =>
    have hm := hcone nd hnd_mem hgt
    obtain ⟨vo, hvo, _, hvo_lk⟩ := hm.1.lookup_eq
    have hvo_lt : 2 * st.nodeToLocal.getD nd 0 < 2 * st.localToNode.size := by
      simp only [LocalMapState.lookup] at hvo_lk; rw [hvo_lk]; omega
    have hvl_lt := localLit_lt hm.2.1
    have hvr_lt := localLit_lt hm.2.2
    unfold andLocalClauses at hcl_nd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl_nd
    rcases hcl_nd with rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
      rcases hl with rfl | rfl | rfl
    · exact litNeg_lt_two_mul hvo_lt
    · exact hvl_lt
    · exact litNeg_lt_two_mul hvo_lt
    · exact hvr_lt
    · exact hvo_lt
    · exact litNeg_lt_two_mul hvl_lt
    · exact litNeg_lt_two_mul hvr_lt
  · cases hcl_nd

theorem equivLocalClauses_lit_lt {g : Aig} {st : LocalMapState} (cone : List Nat) (t ref : UInt32)
    (ht : st.Mapped (t >>> 1).toNat) (href : st.Mapped (ref >>> 1).toNat)
    (hcone : ∀ nd ∈ cone, ∀ h : g.A < nd ∧ nd - (g.A + 1) < g.nodes.size,
      st.Mapped nd ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).1 >>> 1).toNat ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).2 >>> 1).toNat) :
    ∀ cl ∈ equivLocalClauses g st.nodeToLocal cone t ref,
      ∀ l ∈ cl, l < 2 * st.localToNode.size := by
  intro cl hcl l hl
  unfold equivLocalClauses at hcl
  rcases List.mem_append.mp hcl with hcl | hcl
  · exact coneLocalClauses_lit_lt cone hcone cl hcl l hl
  · have htl := localLit_lt ht
    have hrl := localLit_lt href
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
      rcases hl with rfl | rfl
    · exact htl
    · exact hrl
    · exact litNeg_lt_two_mul htl
    · exact litNeg_lt_two_mul hrl

theorem miterLocalClauses_lit_lt {g : Aig} {st : LocalMapState} (cone : List Nat) (root : UInt32)
    (hroot : st.Mapped (root >>> 1).toNat)
    (hcone : ∀ nd ∈ cone, ∀ h : g.A < nd ∧ nd - (g.A + 1) < g.nodes.size,
      st.Mapped nd ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).1 >>> 1).toNat ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).2 >>> 1).toNat) :
    ∀ cl ∈ miterLocalClauses g st.nodeToLocal cone root,
      ∀ l ∈ cl, l < 2 * st.localToNode.size := by
  intro cl hcl l hl
  unfold miterLocalClauses at hcl
  rcases List.mem_append.mp hcl with hcl | hcl
  · exact coneLocalClauses_lit_lt cone hcone cl hcl l hl
  · simp only [List.mem_singleton] at hcl
    subst hcl
    simp only [List.mem_singleton] at hl
    subst hl
    exact localLit_lt hroot

private theorem mem_foldl_lit_max_le {ls : List (Literal Nat)} {bound : Nat}
    (h : ∀ l ∈ ls, l.1 ≤ bound) (m0 : Nat) (hm0 : m0 ≤ bound) :
    ls.foldl (fun m' l => Nat.max m' l.1) m0 ≤ bound := by
  induction ls generalizing m0 with
  | nil => exact hm0
  | cons l ls ih =>
    simp only [List.foldl_cons]
    exact ih (fun x hx => h x (by simp [hx])) _ (Nat.max_le.mpr ⟨hm0, h l (by simp)⟩)

private theorem cnfMaxVar_le_of_all {cnf : CNF Nat} {bound : Nat}
    (h : ∀ cl ∈ cnf.clauses.toList, ∀ l ∈ cl.literals, l.1 ≤ bound) :
    cnfMaxVar cnf ≤ bound := by
  unfold cnfMaxVar
  rw [← Array.foldl_toList]
  suffices ∀ (cls : List (CNF.Clause Nat)) (m0 : Nat),
      m0 ≤ bound → (∀ cl ∈ cls, ∀ l ∈ cl.literals, l.1 ≤ bound) →
      cls.foldl (fun m cl => cl.literals.foldl (fun m' l => Nat.max m' l.1) m) m0 ≤ bound from
    this cnf.clauses.toList 0 (Nat.zero_le _) h
  intro cls
  induction cls with
  | nil => intro m0 hm0 _; exact hm0
  | cons cl cls ih =>
    intro m0 hm0 hcls
    simp only [List.foldl_cons]
    exact ih _ (mem_foldl_lit_max_le (hcls cl (by simp)) m0 hm0)
      (fun c hc => hcls c (by simp [hc]))

private theorem validDimacs_localCnfToDimacs {cs : List (List Nat)} {nv : Nat}
    (hvars : ∀ cl ∈ cs, ∀ l ∈ cl, l < 2 * nv)
    (hnv : nv < dimacsBound) (hcls : cs.length < dimacsBound) :
    ValidDimacsCnf (localCnfToDimacs cs) := by
  have hlit_all : ∀ cl ∈ (localCnfToDimacs cs).clauses.toList,
      ∀ l ∈ cl.literals, 1 ≤ l.1 ∧ l.1 ≤ nv := by
    intro cl hcl l hl
    unfold localCnfToDimacs at hcl
    simp only [List.mem_map] at hcl
    obtain ⟨raw, hraw, rfl⟩ := hcl
    unfold localClauseToDimacs at hl
    rw [CNF.Clause.literals_ofLiterals, List.mem_map] at hl
    obtain ⟨x, hx, rfl⟩ := hl
    have hxlt := hvars raw hraw x hx
    simp only [kissatLitToDimacsLiteral, litVar]
    omega
  refine ⟨?_, ?_, fun cl hcl l hl => (hlit_all cl hcl l hl).1⟩
  · have hmax := cnfMaxVar_le_of_all (fun cl hcl l hl => (hlit_all cl hcl l hl).2)
    omega
  · simp [localCnfToDimacs, hcls]

theorem equivLocalClauses_length_le (g : Aig) (ntl : Array Nat) (cone : List Nat)
    (t ref : UInt32) :
    (equivLocalClauses g ntl cone t ref).length ≤ 3 * cone.length + 2 := by
  unfold equivLocalClauses
  rw [List.length_append]
  have hlen := coneLocalClauses_length_le g ntl cone
  simp only [List.length_cons, List.length_nil]
  omega

theorem miterLocalClauses_length_le (g : Aig) (ntl : Array Nat) (cone : List Nat)
    (root : UInt32) :
    (miterLocalClauses g ntl cone root).length ≤ 3 * cone.length + 1 := by
  unfold miterLocalClauses
  rw [List.length_append]
  have hlen := coneLocalClauses_length_le g ntl cone
  simp only [List.length_singleton]
  omega

theorem validDimacs_equivDimacsCnf {g : Aig} {st : LocalMapState} (cone : List Nat)
    (t ref : UInt32) (ht : st.Mapped (t >>> 1).toNat) (href : st.Mapped (ref >>> 1).toNat)
    (hcone : ∀ nd ∈ cone, ∀ h : g.A < nd ∧ nd - (g.A + 1) < g.nodes.size,
      st.Mapped nd ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).1 >>> 1).toNat ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).2 >>> 1).toNat)
    (hnv : st.localToNode.size < dimacsBound)
    (hcls : 3 * cone.length + 2 < dimacsBound) :
    ValidDimacsCnf (equivDimacsCnf g st.nodeToLocal cone t ref) := by
  refine validDimacs_localCnfToDimacs (equivLocalClauses_lit_lt cone t ref ht href hcone) hnv ?_
  unfold equivLocalClauses
  rw [List.length_append]
  have hlen := coneLocalClauses_length_le g st.nodeToLocal cone
  simp only [List.length_cons, List.length_nil]
  omega

theorem validDimacs_miterDimacsCnf {g : Aig} {st : LocalMapState} (cone : List Nat)
    (root : UInt32) (hroot : st.Mapped (root >>> 1).toNat)
    (hcone : ∀ nd ∈ cone, ∀ h : g.A < nd ∧ nd - (g.A + 1) < g.nodes.size,
      st.Mapped nd ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).1 >>> 1).toNat ∧
      st.Mapped ((g.nodes[nd - (g.A + 1)]'h.2).2 >>> 1).toNat)
    (hnv : st.localToNode.size < dimacsBound)
    (hcls : 3 * cone.length + 1 < dimacsBound) :
    ValidDimacsCnf (miterDimacsCnf g st.nodeToLocal cone root) := by
  refine validDimacs_localCnfToDimacs (miterLocalClauses_lit_lt cone root hroot hcone) hnv ?_
  unfold miterLocalClauses
  rw [List.length_append]
  have hlen := coneLocalClauses_length_le g st.nodeToLocal cone
  simp only [List.length_singleton]
  omega

end

end LeanQbe.T.Examples.Cec.Model
