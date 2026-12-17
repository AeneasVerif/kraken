/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.StepMiter

/-!
# Hierarchical & Compositional Sequential Equivalence (`Cec.Seq.Compose`)

Compositional verification for hierarchical sequential circuits with `k` blackbox submodule
slots and per-port combinational dependencies:
- `Port`, `DepEdge`, `PortAcyclic`: per-port combinational dependency graph (allowing
  bidirectional module interactions such as valid/ready handshakes as long as individual
  ports form a DAG).
- `HierSystem`, `composeCircuit`: flattens a glue circuit and `k` submodule circuits into
  a closed `SeqCircuit` by well-founded evaluation of the acyclic port network.
- `compose_stepMiter`, `compose_equiv`: if each submodule pair satisfies `StepMiterHolds`,
  the glue circuits satisfy `GlueStepMiterHolds` (treating submodule outputs as shared free
  inputs, submodule inputs as compare points, and discharging submodule input assumptions),
  and the golden port graph is acyclic, then the composed full-system `SeqCircuit`s are
  cycle-for-cycle `TraceEquiv`.
- `compose_reuse_identical`: proves a single submodule equivalence once and instantiates it
  at `nRep` distinct slots (optionally alongside `nOther` distinct slots) with zero
  re-verification.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

@[expose] public section

/-! ## 1. Ports, Glue Circuits & Acyclic Combinational Dependency Graph -/

/-- Individual bit-level port of a `k`-slot hierarchical system. -/
inductive Port (k : Nat) (ifaces : Fin k → BlackboxIface) where
  | subIn (s : Fin k) (i : Fin (ifaces s).nIn)
  | subOut (s : Fin k) (j : Fin (ifaces s).nOut)

/-- Per-submodule combinational dependency matrix: `subDep s j i = true` indicates that
output bit `j` of slot `s` may combinationally depend on input bit `i` of slot `s`. -/
abbrev SubDepFn (k : Nat) (ifaces : Fin k → BlackboxIface) : Type :=
  (s : Fin k) → Fin (ifaces s).nOut → Fin (ifaces s).nIn → Bool

/-- Glue combinational dependency matrix: `glueDep s' i s j = true` indicates that input
bit `i` of slot `s'` may combinationally depend on output bit `j` of slot `s`. -/
abbrev GlueDepFn (k : Nat) (ifaces : Fin k → BlackboxIface) : Type :=
  (s' : Fin k) → Fin (ifaces s').nIn → (s : Fin k) → Fin (ifaces s).nOut → Bool

/-- Combinational dependency edge `p₁ → p₂` between system ports. -/
inductive DepEdge {k : Nat} {ifaces : Fin k → BlackboxIface}
    (subDep : SubDepFn k ifaces) (glueDep : GlueDepFn k ifaces) :
    Port k ifaces → Port k ifaces → Prop where
  | sub {s : Fin k} {i : Fin (ifaces s).nIn} {j : Fin (ifaces s).nOut}
      (h : subDep s j i = true) :
      DepEdge subDep glueDep (.subIn s i) (.subOut s j)
  | glue {s : Fin k} {j : Fin (ifaces s).nOut} {s' : Fin k} {i : Fin (ifaces s').nIn}
      (h : glueDep s' i s j = true) :
      DepEdge subDep glueDep (.subOut s j) (.subIn s' i)

/-- Port-level combinational acyclicity witnessed by a topological `rank` function. -/
def PortAcyclic {k : Nat} {ifaces : Fin k → BlackboxIface}
    (subDep : SubDepFn k ifaces) (glueDep : GlueDepFn k ifaces)
    (rank : Port k ifaces → Nat) : Prop :=
  ∀ p₁ p₂, DepEdge subDep glueDep p₁ p₂ → rank p₁ < rank p₂

/-- Top-level glue circuit parameterized by `k` blackbox submodule slots. -/
structure GlueCircuit (k : Nat) (ifaces : Fin k → BlackboxIface) where
  nIn : Nat
  nOut : Nat
  nReg : Nat
  initOk : Bits nReg → Prop := fun _ => True
  assume : Bits nIn → Bits nReg → Prop := fun _ _ => True
  nextState : Bits nIn → Bits nReg → ((s : Fin k) → Bits (ifaces s).nOut) → Bits nReg
  outFn : Bits nIn → Bits nReg → ((s : Fin k) → Bits (ifaces s).nOut) → Bits nOut
  subInFn :
    Bits nIn → Bits nReg → ((s : Fin k) → Bits (ifaces s).nOut) →
      (s : Fin k) → Bits (ifaces s).nIn

/-- Soundness of a submodule dependency matrix `dep`: output bit `j` only reads input bits
`i` for which `dep j i = true`. -/
def RespectsOutDeps (c : SeqCircuit) {iface : BlackboxIface}
    (hIn : c.nIn = iface.nIn) (hOut : c.nOut = iface.nOut)
    (dep : Fin iface.nOut → Fin iface.nIn → Bool) : Prop :=
  ∀ (j : Fin iface.nOut) (inp1 inp2 : Bits iface.nIn) (st : Bits c.nReg),
    (∀ i, dep j i = true → inp1 i = inp2 i) →
    c.outFn (Bits.cast hIn.symm inp1) st (j.cast hOut.symm) =
      c.outFn (Bits.cast hIn.symm inp2) st (j.cast hOut.symm)

/-- Soundness of a glue dependency matrix `dep`: driven input bit `(s', i)` only reads
submodule output bits `(s, j)` for which `dep s' i s j = true`. -/
def RespectsGlueDeps {k : Nat} {ifaces : Fin k → BlackboxIface}
    (glue : GlueCircuit k ifaces) (dep : GlueDepFn k ifaces) : Prop :=
  ∀ s' i inp gSt out1 out2,
    (∀ s j, dep s' i s j = true → out1 s j = out2 s j) →
    glue.subInFn inp gSt out1 s' i = glue.subInFn inp gSt out2 s' i

/-! ## 2. Hierarchical System & Well-Founded Port Evaluation -/

/-- Complete hierarchical sequential system combining a glue circuit, `k` submodule
implementations, and a verified acyclic port dependency graph. -/
structure HierSystem (k : Nat) (ifaces : Fin k → BlackboxIface) where
  glue : GlueCircuit k ifaces
  subs : (s : Fin k) → SeqCircuit
  subInOk : ∀ s, (subs s).nIn = (ifaces s).nIn
  subOutOk : ∀ s, (subs s).nOut = (ifaces s).nOut
  subDep : SubDepFn k ifaces
  glueDep : GlueDepFn k ifaces
  rank : Port k ifaces → Nat
  acyclic : PortAcyclic subDep glueDep rank
  subRespects : ∀ s, RespectsOutDeps (subs s) (subInOk s) (subOutOk s) (subDep s)
  glueRespects : RespectsGlueDeps glue glueDep

end

/-- Evaluate a single port of an acyclic hierarchical network in `rank p + 1` structural steps. -/
public def evalHierPort {V : Type} {k : Nat} {ifaces : Fin k → BlackboxIface}
    (dflt : V) (subDep : SubDepFn k ifaces) (glueDep : GlueDepFn k ifaces)
    (rank : Port k ifaces → Nat)
    (glueSubIn : ((s : Fin k) → Fin (ifaces s).nOut → V) → (s : Fin k) → Fin (ifaces s).nIn → V)
    (subOut : (s : Fin k) → (Fin (ifaces s).nIn → V) → Fin (ifaces s).nOut → V)
    (p : Port k ifaces) : V :=
  go (rank p + 1) p
where
  go : Nat → Port k ifaces → V
    | 0, _ => dflt
    | fuel + 1, .subIn s' i =>
      glueSubIn (fun s j => if glueDep s' i s j then go fuel (.subOut s j) else dflt) s' i
    | fuel + 1, .subOut s j =>
      subOut s (fun i => if subDep s j i then go fuel (.subIn s i) else dflt) j

/-- Generic 1-step fixpoint equations for submodule inputs and outputs under `evalHierPort`. -/
public theorem evalHierPort_eq {V : Type} {k : Nat} {ifaces : Fin k → BlackboxIface}
    (dflt : V) (subDep : SubDepFn k ifaces) (glueDep : GlueDepFn k ifaces)
    (rank : Port k ifaces → Nat) (hAcyc : PortAcyclic subDep glueDep rank)
    (glueSubIn : ((s : Fin k) → Fin (ifaces s).nOut → V) → (s : Fin k) → Fin (ifaces s).nIn → V)
    (subOut : (s : Fin k) → (Fin (ifaces s).nIn → V) → Fin (ifaces s).nOut → V)
    (hGlue : ∀ s' i out1 out2,
      (∀ s j, glueDep s' i s j = true → out1 s j = out2 s j) →
      glueSubIn out1 s' i = glueSubIn out2 s' i)
    (hSub : ∀ s j in1 in2,
      (∀ i, subDep s j i = true → in1 i = in2 i) →
      subOut s in1 j = subOut s in2 j) :
    (∀ s' i,
      evalHierPort dflt subDep glueDep rank glueSubIn subOut (.subIn s' i) =
        glueSubIn
          (fun s j => evalHierPort dflt subDep glueDep rank glueSubIn subOut (.subOut s j)) s' i) ∧
    (∀ s j,
      evalHierPort dflt subDep glueDep rank glueSubIn subOut (.subOut s j) =
        subOut s
          (fun i => evalHierPort dflt subDep glueDep rank glueSubIn subOut (.subIn s i)) j) := by
  have irrel : ∀ (f₁ f₂ : Nat) (p : Port k ifaces), rank p < f₁ → rank p < f₂ →
      evalHierPort.go dflt subDep glueDep glueSubIn subOut f₁ p =
        evalHierPort.go dflt subDep glueDep glueSubIn subOut f₂ p := by
    intro f₁; induction f₁ with
    | zero => intro _ _ h₁ _; exact absurd h₁ (Nat.not_lt_zero _)
    | succ f₁ ih =>
      intro f₂ p h₁ h₂; cases f₂ with
      | zero => exact absurd h₂ (Nat.not_lt_zero _)
      | succ f₂ =>
        cases p with
        | subIn s' i =>
          refine hGlue s' i _ _ fun s j hj => ?_
          have hr := hAcyc (.subOut s j) (.subIn s' i) (.glue hj)
          rw [ite_eq_left hj, ite_eq_left hj]
          exact ih f₂ (.subOut s j) (Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ h₁))
            (Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ h₂))
        | subOut s j =>
          refine hSub s j _ _ fun i hi => ?_
          have hr := hAcyc (.subIn s i) (.subOut s j) (.sub hi)
          rw [ite_eq_left hi, ite_eq_left hi]
          exact ih f₂ (.subIn s i) (Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ h₁))
            (Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ h₂))
  refine ⟨fun s' i => hGlue s' i _ _ fun s j hj => ?_, fun s j => hSub s j _ _ fun i hi => ?_⟩
  · dsimp only [evalHierPort]; rw [ite_eq_left hj]
    exact irrel _ _ _ (hAcyc _ _ (.glue hj)) (Nat.lt_succ_self _)
  · dsimp only [evalHierPort]; rw [ite_eq_left hi]
    exact irrel _ _ _ (hAcyc _ _ (.sub hi)) (Nat.lt_succ_self _)

@[expose] public section

/-- Evaluate a single port of `sys` in one combinational step via `evalHierPort`. -/
def evalPort {k : Nat} {ifaces : Fin k → BlackboxIface} (sys : HierSystem k ifaces)
    (inp : Bits sys.glue.nIn) (gSt : Bits sys.glue.nReg)
    (subSt : (s : Fin k) → Bits (sys.subs s).nReg)
    (p : Port k ifaces) : Bool :=
  evalHierPort false sys.subDep sys.glueDep sys.rank
    (sys.glue.subInFn inp gSt)
    (fun s subIn j =>
      (sys.subs s).outFn (Bits.cast (sys.subInOk s).symm subIn) (subSt s)
        (j.cast (sys.subOutOk s).symm))
    p

/-- Submodule input port values induced by `evalPort`. -/
def sysSubIn {k : Nat} {ifaces : Fin k → BlackboxIface} (sys : HierSystem k ifaces)
    (inp : Bits sys.glue.nIn) (gSt : Bits sys.glue.nReg)
    (subSt : (s : Fin k) → Bits (sys.subs s).nReg)
    (s : Fin k) : Bits (ifaces s).nIn :=
  fun i => evalPort sys inp gSt subSt (.subIn s i)

/-- Submodule output port values induced by `evalPort`. -/
def sysSubOut {k : Nat} {ifaces : Fin k → BlackboxIface} (sys : HierSystem k ifaces)
    (inp : Bits sys.glue.nIn) (gSt : Bits sys.glue.nReg)
    (subSt : (s : Fin k) → Bits (sys.subs s).nReg)
    (s : Fin k) : Bits (ifaces s).nOut :=
  fun j => evalPort sys inp gSt subSt (.subOut s j)

/-- Fixpoint equation for `sysSubIn`. -/
theorem sysSubIn_eq {k : Nat} {ifaces : Fin k → BlackboxIface} (sys : HierSystem k ifaces)
    (inp : Bits sys.glue.nIn) (gSt : Bits sys.glue.nReg)
    (subSt : (s : Fin k) → Bits (sys.subs s).nReg) (s' : Fin k) (i : Fin (ifaces s').nIn) :
    sysSubIn sys inp gSt subSt s' i =
      sys.glue.subInFn inp gSt (sysSubOut sys inp gSt subSt) s' i :=
  (evalHierPort_eq false sys.subDep sys.glueDep sys.rank sys.acyclic _ _
    (fun s' i => sys.glueRespects s' i inp gSt)
    (fun s j in1 in2 => sys.subRespects s j in1 in2 (subSt s))).1 s' i

/-- Fixpoint equation for `sysSubOut`. -/
theorem sysSubOut_eq {k : Nat} {ifaces : Fin k → BlackboxIface} (sys : HierSystem k ifaces)
    (inp : Bits sys.glue.nIn) (gSt : Bits sys.glue.nReg)
    (subSt : (s : Fin k) → Bits (sys.subs s).nReg) (s : Fin k) (j : Fin (ifaces s).nOut) :
    sysSubOut sys inp gSt subSt s j =
      (sys.subs s).outFn (Bits.cast (sys.subInOk s).symm (sysSubIn sys inp gSt subSt s))
        (subSt s) (j.cast (sys.subOutOk s).symm) :=
  (evalHierPort_eq false sys.subDep sys.glueDep sys.rank sys.acyclic _ _
    (fun s' i => sys.glueRespects s' i inp gSt)
    (fun s j in1 in2 => sys.subRespects s j in1 in2 (subSt s))).2 s j

/-- Uniqueness of the combinational fixpoint for any acyclic `HierSystem`. -/
theorem evalPort_unique {k : Nat} {ifaces : Fin k → BlackboxIface} (sys : HierSystem k ifaces)
    (inp : Bits sys.glue.nIn) (gSt : Bits sys.glue.nReg)
    (subSt : (s : Fin k) → Bits (sys.subs s).nReg)
    (inV : (s : Fin k) → Bits (ifaces s).nIn)
    (outV : (s : Fin k) → Bits (ifaces s).nOut)
    (hInFix : ∀ s' i, inV s' i = sys.glue.subInFn inp gSt outV s' i)
    (hOutFix : ∀ s j, outV s j =
      (sys.subs s).outFn (Bits.cast (sys.subInOk s).symm (inV s)) (subSt s)
        (j.cast (sys.subOutOk s).symm)) :
    (∀ s i, inV s i = sysSubIn sys inp gSt subSt s i) ∧
    (∀ s j, outV s j = sysSubOut sys inp gSt subSt s j) := by
  have hMain : ∀ n : Nat, ∀ p : Port k ifaces, sys.rank p ≤ n →
      match p with
      | .subIn s i => inV s i = sysSubIn sys inp gSt subSt s i
      | .subOut s j => outV s j = sysSubOut sys inp gSt subSt s j := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro p hp
      cases p with
      | subIn s' i =>
        dsimp only
        rw [hInFix s' i, sysSubIn_eq]
        apply sys.glueRespects
        intro s j hj
        have hr : sys.rank (.subOut s j) < sys.rank (.subIn s' i) :=
          sys.acyclic (.subOut s j) (.subIn s' i) (.glue hj)
        exact ih (sys.rank (.subOut s j)) (by omega) (.subOut s j) (Nat.le_refl _)
      | subOut s j =>
        dsimp only
        rw [hOutFix s j, sysSubOut_eq]
        apply sys.subRespects
        intro i hi
        have hr : sys.rank (.subIn s i) < sys.rank (.subOut s j) :=
          sys.acyclic (.subIn s i) (.subOut s j) (.sub hi)
        exact ih (sys.rank (.subIn s i)) (by omega) (.subIn s i) (Nat.le_refl _)
  exact ⟨fun s i => hMain (sys.rank (.subIn s i)) (.subIn s i) (Nat.le_refl _),
         fun s j => hMain (sys.rank (.subOut s j)) (.subOut s j) (Nat.le_refl _)⟩

/-! ## 3. Flattened State Packing & Composed `SeqCircuit` -/

/-- Prefix sum of submodule register widths `f 0 + ... + f (m - 1)`. -/
def prefixSum {k : Nat} (f : Fin k → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => prefixSum f n + if h : n < k then f ⟨n, h⟩ else 0

@[simp] theorem prefixSum_zero {k : Nat} (f : Fin k → Nat) : prefixSum f 0 = 0 := rfl

theorem prefixSum_succ_lt {k : Nat} (f : Fin k → Nat) {n : Nat} (hn : n < k) :
    prefixSum f (n + 1) = prefixSum f n + f ⟨n, hn⟩ := by
  simp [prefixSum, hn]

theorem prefixSum_mono {k : Nat} (f : Fin k → Nat) {a b : Nat} (hab : a ≤ b) :
    prefixSum f a ≤ prefixSum f b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    simp only [prefixSum]
    omega

theorem prefixSum_slot_lt {k : Nat} (f : Fin k → Nat) (s : Fin k) {j : Nat} (hj : j < f s) :
    prefixSum f s.val + j < prefixSum f k := by
  have h1 : prefixSum f s.val + j < prefixSum f (s.val + 1) := by
    rw [prefixSum_succ_lt f s.isLt]
    simp only [Fin.eta]
    omega
  exact Nat.lt_of_lt_of_le h1 (prefixSum_mono f s.isLt)

/-- Recursive reader for flattened `(glue, sub[0..k-1])` state arrays. -/
def readPacked {V : Type} {k : Nat} (f : Fin k → Nat) (gN : Nat) (gSt : Fin gN → V)
    (sSt : (s : Fin k) → Fin (f s) → V) :
    (m : Nat) → m ≤ k → (idx : Nat) → idx < gN + prefixSum f m → V
  | 0, _, idx, h => gSt ⟨idx, by simpa [prefixSum] using h⟩
  | m + 1, hm, idx, h =>
    if hlt : idx < gN + prefixSum f m then
      readPacked f gN gSt sSt m (Nat.le_of_lt hm) idx hlt
    else
      have hm' : m < k := hm
      let off := idx - (gN + prefixSum f m)
      have hoff : off < f ⟨m, hm'⟩ := by
        have hps := prefixSum_succ_lt f hm'
        omega
      sSt ⟨m, hm'⟩ ⟨off, hoff⟩

private theorem readPacked_glue {V : Type} {k : Nat} (f : Fin k → Nat) (gN : Nat)
    (gSt : Fin gN → V) (sSt : (s : Fin k) → Fin (f s) → V) (m : Nat) (hm : m ≤ k)
    (i : Fin gN) (hi : i.val < gN + prefixSum f m) :
    readPacked f gN gSt sSt m hm i.val hi = gSt i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hlt : i.val < gN + prefixSum f m := by omega
    dsimp only [readPacked]
    rw [dite_eq_left hlt]
    exact ih (Nat.le_of_lt hm) hlt

private theorem readPacked_sub {V : Type} {k : Nat} (f : Fin k → Nat) (gN : Nat)
    (gSt : Fin gN → V) (sSt : (s : Fin k) → Fin (f s) → V) (m : Nat) (hm : m ≤ k)
    (s : Fin k) (hs : s.val < m) (j : Fin (f s))
    (hj : gN + prefixSum f s.val + j.val < gN + prefixSum f m) :
    readPacked f gN gSt sSt m hm (gN + prefixSum f s.val + j.val) hj = sSt s j := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hsm : s.val < m
    · have h1 : prefixSum f s.val + j.val < prefixSum f (s.val + 1) := by
        rw [prefixSum_succ_lt f s.isLt]
        simp only [Fin.eta]
        exact Nat.add_lt_add_left j.isLt _
      have h2 : prefixSum f (s.val + 1) ≤ prefixSum f m := prefixSum_mono f hsm
      have hlt : gN + prefixSum f s.val + j.val < gN + prefixSum f m := by omega
      dsimp only [readPacked]
      rw [dite_eq_left hlt]
      exact ih (Nat.le_of_lt hm) hsm hlt
    · have hEq : s.val = m := by omega
      have hge : ¬ (gN + prefixSum f s.val + j.val < gN + prefixSum f m) := by
        rw [hEq]; omega
      dsimp only [readPacked]
      rw [dite_eq_right hge]
      rcases s with ⟨sv, hltS⟩
      dsimp only at hEq
      subst hEq
      have hoff : gN + prefixSum f sv + j.val - (gN + prefixSum f sv) = j.val := by omega
      congr 1
      exact Fin.ext hoff

/-- Pack glue state and all `k` submodule states into one flat register vector. -/
def packState {V : Type} {k : Nat} (f : Fin k → Nat) (gN : Nat) (gSt : Fin gN → V)
    (sSt : (s : Fin k) → Fin (f s) → V) : Fin (gN + prefixSum f k) → V :=
  fun idx => readPacked f gN gSt sSt k (Nat.le_refl k) idx.val idx.isLt

/-- Extract the glue register slice from a flattened system state. -/
def unpackGlue {V : Type} {k : Nat} (f : Fin k → Nat) (gN : Nat)
    (st : Fin (gN + prefixSum f k) → V) : Fin gN → V :=
  fun i => st ⟨i.val, by omega⟩

/-- Extract submodule slot `s`'s register slice from a flattened system state. -/
def unpackSub {V : Type} {k : Nat} (f : Fin k → Nat) (gN : Nat)
    (st : Fin (gN + prefixSum f k) → V) (s : Fin k) : Fin (f s) → V :=
  fun j => st ⟨gN + prefixSum f s.val + j.val, by
    have := prefixSum_slot_lt f s j.isLt
    omega⟩

@[simp] theorem unpackGlue_packState {V : Type} {k : Nat} (f : Fin k → Nat) (gN : Nat)
    (gSt : Fin gN → V) (sSt : (s : Fin k) → Fin (f s) → V) :
    unpackGlue f gN (packState f gN gSt sSt) = gSt :=
  funext fun i => readPacked_glue f gN gSt sSt k (Nat.le_refl k) i _

@[simp] theorem unpackSub_packState {V : Type} {k : Nat} (f : Fin k → Nat) (gN : Nat)
    (gSt : Fin gN → V) (sSt : (s : Fin k) → Fin (f s) → V) (s : Fin k) :
    unpackSub f gN (packState f gN gSt sSt) s = sSt s :=
  funext fun j => readPacked_sub f gN gSt sSt k (Nat.le_refl k) s s.isLt j _

/-- Compose a `HierSystem k` into a single flat closed `SeqCircuit`. -/
def composeCircuit {k : Nat} {ifaces : Fin k → BlackboxIface}
    (sys : HierSystem k ifaces) : SeqCircuit where
  nIn := sys.glue.nIn
  nOut := sys.glue.nOut
  nReg := sys.glue.nReg + prefixSum (fun s => (sys.subs s).nReg) k
  initOk := fun st =>
    let gSt := unpackGlue (fun s => (sys.subs s).nReg) sys.glue.nReg st
    let sSt := unpackSub (fun s => (sys.subs s).nReg) sys.glue.nReg st
    sys.glue.initOk gSt ∧ ∀ s, (sys.subs s).initOk (sSt s)
  assume := fun inp st =>
    let f := fun s => (sys.subs s).nReg
    let gSt := unpackGlue f sys.glue.nReg st
    let sSt := unpackSub f sys.glue.nReg st
    let subIn := sysSubIn sys inp gSt sSt
    sys.glue.assume inp gSt ∧
      ∀ s, (sys.subs s).assume (Bits.cast (sys.subInOk s).symm (subIn s)) (sSt s)
  nextState := fun inp st =>
    let f := fun s => (sys.subs s).nReg
    let gSt := unpackGlue f sys.glue.nReg st
    let sSt := unpackSub f sys.glue.nReg st
    let subIn := sysSubIn sys inp gSt sSt
    let subOut := sysSubOut sys inp gSt sSt
    packState f sys.glue.nReg
      (sys.glue.nextState inp gSt subOut)
      (fun s => (sys.subs s).nextState (Bits.cast (sys.subInOk s).symm (subIn s)) (sSt s))
  outFn := fun inp st =>
    let f := fun s => (sys.subs s).nReg
    let gSt := unpackGlue f sys.glue.nReg st
    let sSt := unpackSub f sys.glue.nReg st
    sys.glue.outFn inp gSt (sysSubOut sys inp gSt sSt)
  blackboxes := (List.finRange k).map ifaces

/-! ## 4. Compositional Equivalence & Instance Reuse Theorems -/

/-- 1-step equivalence obligation on the top-level glue circuits: treating submodule
outputs `subOut` as shared free inputs, glue outputs, submodule inputs, next-states,
and submodule input assumptions `subInAssume` all hold. -/
def GlueStepMiterHolds {k : Nat} {ifaces : Fin k → BlackboxIface}
    (glueG glueI : GlueCircuit k ifaces)
    (hIn : glueI.nIn = glueG.nIn) (hOut : glueI.nOut = glueG.nOut)
    (R_glue Inv_glue : Bits glueG.nReg → Bits glueI.nReg → Prop)
    (subInAssume : (s : Fin k) → Bits (ifaces s).nIn → Prop) : Prop :=
  ∀ (inp : Bits glueG.nIn) (gStG : Bits glueG.nReg) (gStI : Bits glueI.nReg)
    (subOut : (s : Fin k) → Bits (ifaces s).nOut),
    let inpI := Bits.cast hIn.symm inp
    glueG.assume inp gStG →
    glueI.assume inpI gStI →
    R_glue gStG gStI →
    Inv_glue gStG gStI →
    Bits.cast hOut (glueI.outFn inpI gStI subOut) = glueG.outFn inp gStG subOut ∧
    R_glue (glueG.nextState inp gStG subOut) (glueI.nextState inpI gStI subOut) ∧
    Inv_glue (glueG.nextState inp gStG subOut) (glueI.nextState inpI gStI subOut) ∧
    (∀ s : Fin k,
      glueI.subInFn inpI gStI subOut s = glueG.subInFn inp gStG subOut s ∧
      subInAssume s (glueI.subInFn inpI gStI subOut s))

/-- Product state relation lifted from glue and per-submodule relations to flattened
composed system states. -/
def ProdStateRel {k : Nat} {ifaces : Fin k → BlackboxIface}
    (sysG sysI : HierSystem k ifaces)
    (R_glue : Bits sysG.glue.nReg → Bits sysI.glue.nReg → Prop)
    (subR : (s : Fin k) → Bits (sysG.subs s).nReg → Bits (sysI.subs s).nReg → Prop)
    (stG : Bits (composeCircuit sysG).nReg)
    (stI : Bits (composeCircuit sysI).nReg) : Prop :=
  R_glue
    (unpackGlue (fun s => (sysG.subs s).nReg) sysG.glue.nReg stG)
    (unpackGlue (fun s => (sysI.subs s).nReg) sysI.glue.nReg stI) ∧
  ∀ s : Fin k,
    subR s
      (unpackSub (fun s => (sysG.subs s).nReg) sysG.glue.nReg stG s)
      (unpackSub (fun s => (sysI.subs s).nReg) sysI.glue.nReg stI s)

private theorem hier_ports_agree {k : Nat} {ifaces : Fin k → BlackboxIface}
    (sysG sysI : HierSystem k ifaces)
    (hIn : sysI.glue.nIn = sysG.glue.nIn) (hOut : sysI.glue.nOut = sysG.glue.nOut)
    (R_glue Inv_glue : Bits sysG.glue.nReg → Bits sysI.glue.nReg → Prop)
    (subR subInv : (s : Fin k) → Bits (sysG.subs s).nReg → Bits (sysI.subs s).nReg → Prop)
    (subInAssume : (s : Fin k) → Bits (ifaces s).nIn → Prop)
    (hGlue : GlueStepMiterHolds sysG.glue sysI.glue hIn hOut R_glue Inv_glue subInAssume)
    (hSubs : ∀ s : Fin k,
      StepMiterHolds (sysG.subs s) (sysI.subs s)
        ((sysI.subInOk s).trans (sysG.subInOk s).symm)
        ((sysI.subOutOk s).trans (sysG.subOutOk s).symm)
        (subR s) (subInv s))
    (hDomG : ∀ s inp' stG, subInAssume s inp' →
      (sysG.subs s).assume (Bits.cast (sysG.subInOk s).symm inp') stG)
    (hDomI : ∀ s inp' stI, subInAssume s inp' →
      (sysI.subs s).assume (Bits.cast (sysI.subInOk s).symm inp') stI)
    (inp : Bits sysG.glue.nIn)
    (gStG : Bits sysG.glue.nReg) (gStI : Bits sysI.glue.nReg)
    (sStG : (s : Fin k) → Bits (sysG.subs s).nReg)
    (sStI : (s : Fin k) → Bits (sysI.subs s).nReg)
    (hAG : sysG.glue.assume inp gStG)
    (hAI : sysI.glue.assume (Bits.cast hIn.symm inp) gStI)
    (hRG : R_glue gStG gStI) (hIG : Inv_glue gStG gStI)
    (hRS : ∀ s, subR s (sStG s) (sStI s)) (hIS : ∀ s, subInv s (sStG s) (sStI s)) :
    (∀ s i, sysSubIn sysG inp gStG sStG s i =
            sysSubIn sysI (Bits.cast hIn.symm inp) gStI sStI s i) ∧
    (∀ s j, sysSubOut sysG inp gStG sStG s j =
            sysSubOut sysI (Bits.cast hIn.symm inp) gStI sStI s j) := by
  let inpI := Bits.cast hIn.symm inp
  let outI := sysSubOut sysI inpI gStI sStI
  let inI := sysSubIn sysI inpI gStI sStI
  have hg := hGlue inp gStG gStI outI hAG hAI hRG hIG
  have hMain : ∀ n : Nat, ∀ p : Port k ifaces, sysG.rank p ≤ n →
      match p with
      | .subIn s i => sysSubIn sysG inp gStG sStG s i = inI s i
      | .subOut s j => sysSubOut sysG inp gStG sStG s j = outI s j := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro p hp
      cases p with
      | subIn s' i =>
        dsimp only [inI]
        rw [sysSubIn_eq sysG, sysSubIn_eq sysI]
        have h1 : sysG.glue.subInFn inp gStG (sysSubOut sysG inp gStG sStG) s' i =
            sysG.glue.subInFn inp gStG outI s' i := by
          apply sysG.glueRespects
          intro s j hj
          have hr := sysG.acyclic (.subOut s j) (.subIn s' i) (.glue hj)
          exact ih (sysG.rank (.subOut s j)) (by omega) (.subOut s j) (Nat.le_refl _)
        rw [h1]
        exact (hg.2.2.2 s').1.symm ▸ rfl
      | subOut s j =>
        dsimp only [outI]
        rw [sysSubOut_eq sysG, sysSubOut_eq sysI]
        have h1 : (sysG.subs s).outFn
              (Bits.cast (sysG.subInOk s).symm (sysSubIn sysG inp gStG sStG s))
              (sStG s) (j.cast (sysG.subOutOk s).symm) =
            (sysG.subs s).outFn
              (Bits.cast (sysG.subInOk s).symm (inI s))
              (sStG s) (j.cast (sysG.subOutOk s).symm) := by
          apply sysG.subRespects
          intro i hi
          have hr := sysG.acyclic (.subIn s i) (.subOut s j) (.sub hi)
          exact ih (sysG.rank (.subIn s i)) (by omega) (.subIn s i) (Nat.le_refl _)
        rw [h1]
        have hInAssume : subInAssume s (inI s) := by
          have hfx : inI s = sysI.glue.subInFn inpI gStI outI s := by
            funext i; exact sysSubIn_eq sysI inpI gStI sStI s i
          rw [hfx]
          exact (hg.2.2.2 s).2
        have hSubStep := hSubs s
          (Bits.cast (sysG.subInOk s).symm (inI s)) (sStG s) (sStI s)
          (hDomG s (inI s) (sStG s) hInAssume)
          (by simpa [Bits.cast_cast] using hDomI s (inI s) (sStI s) hInAssume)
          (hRS s) (hIS s)
        have hOutEq := congrFun hSubStep.1 (j.cast (sysG.subOutOk s).symm)
        simpa [Bits.cast_apply, Bits.cast_cast] using hOutEq.symm
  exact ⟨fun s i => hMain (sysG.rank (.subIn s i)) (.subIn s i) (Nat.le_refl _),
         fun s j => hMain (sysG.rank (.subOut s j)) (.subOut s j) (Nat.le_refl _)⟩

/-- Compositional step-miter theorem: per-submodule `StepMiterHolds` plus
`GlueStepMiterHolds` and port-level acyclicity yield `StepMiterHolds` for the composed
full-system circuits under the product state relation and invariant. -/
theorem compose_stepMiter {k : Nat} {ifaces : Fin k → BlackboxIface}
    (sysG sysI : HierSystem k ifaces)
    (hIn : sysI.glue.nIn = sysG.glue.nIn) (hOut : sysI.glue.nOut = sysG.glue.nOut)
    (R_glue Inv_glue : Bits sysG.glue.nReg → Bits sysI.glue.nReg → Prop)
    (subR subInv : (s : Fin k) → Bits (sysG.subs s).nReg → Bits (sysI.subs s).nReg → Prop)
    (subInAssume : (s : Fin k) → Bits (ifaces s).nIn → Prop)
    (hGlue : GlueStepMiterHolds sysG.glue sysI.glue hIn hOut R_glue Inv_glue subInAssume)
    (hSubs : ∀ s : Fin k,
      StepMiterHolds (sysG.subs s) (sysI.subs s)
        ((sysI.subInOk s).trans (sysG.subInOk s).symm)
        ((sysI.subOutOk s).trans (sysG.subOutOk s).symm)
        (subR s) (subInv s))
    (hDomG : ∀ s inp' stG, subInAssume s inp' →
      (sysG.subs s).assume (Bits.cast (sysG.subInOk s).symm inp') stG)
    (hDomI : ∀ s inp' stI, subInAssume s inp' →
      (sysI.subs s).assume (Bits.cast (sysI.subInOk s).symm inp') stI) :
    StepMiterHolds (composeCircuit sysG) (composeCircuit sysI) hIn hOut
      (ProdStateRel sysG sysI R_glue subR)
      (ProdStateRel sysG sysI Inv_glue subInv) := by
  intro inp stG stI inpI hAG hAI hR hInv
  dsimp only [composeCircuit] at hAG hAI ⊢
  let gStG := unpackGlue (fun s => (sysG.subs s).nReg) sysG.glue.nReg stG
  let sStG := unpackSub (fun s => (sysG.subs s).nReg) sysG.glue.nReg stG
  let gStI := unpackGlue (fun s => (sysI.subs s).nReg) sysI.glue.nReg stI
  let sStI := unpackSub (fun s => (sysI.subs s).nReg) sysI.glue.nReg stI
  have hPorts := hier_ports_agree sysG sysI hIn hOut R_glue Inv_glue subR subInv
    subInAssume hGlue hSubs hDomG hDomI inp gStG gStI sStG sStI
    hAG.1 hAI.1 hR.1 hInv.1 hR.2 hInv.2
  have hOutEq : sysSubOut sysG inp gStG sStG = sysSubOut sysI inpI gStI sStI := by
    funext s j; exact hPorts.2 s j
  have hInEq : sysSubIn sysG inp gStG sStG = sysSubIn sysI inpI gStI sStI := by
    funext s i; exact hPorts.1 s i
  have hg := hGlue inp gStG gStI (sysSubOut sysI inpI gStI sStI)
    hAG.1 hAI.1 hR.1 hInv.1
  have hSubSteps : ∀ s : Fin k,
      R_glue (sysG.glue.nextState inp gStG (sysSubOut sysG inp gStG sStG))
             (sysI.glue.nextState inpI gStI (sysSubOut sysI inpI gStI sStI)) ∧
      Inv_glue (sysG.glue.nextState inp gStG (sysSubOut sysG inp gStG sStG))
               (sysI.glue.nextState inpI gStI (sysSubOut sysI inpI gStI sStI)) ∧
      subR s ((sysG.subs s).nextState
               (Bits.cast (sysG.subInOk s).symm (sysSubIn sysG inp gStG sStG s)) (sStG s))
             ((sysI.subs s).nextState
               (Bits.cast (sysI.subInOk s).symm (sysSubIn sysI inpI gStI sStI s)) (sStI s)) ∧
      subInv s ((sysG.subs s).nextState
                 (Bits.cast (sysG.subInOk s).symm (sysSubIn sysG inp gStG sStG s)) (sStG s))
               ((sysI.subs s).nextState
                 (Bits.cast (sysI.subInOk s).symm (sysSubIn sysI inpI gStI sStI s)) (sStI s)) := by
    intro s
    have hInAssume : subInAssume s (sysSubIn sysI inpI gStI sStI s) := by
      have hfx : sysSubIn sysI inpI gStI sStI s =
          sysI.glue.subInFn inpI gStI (sysSubOut sysI inpI gStI sStI) s := by
        funext i; exact sysSubIn_eq sysI inpI gStI sStI s i
      rw [hfx]
      exact (hg.2.2.2 s).2
    have hSub := hSubs s
      (Bits.cast (sysG.subInOk s).symm (sysSubIn sysI inpI gStI sStI s))
      (sStG s) (sStI s)
      (hDomG s _ (sStG s) hInAssume)
      (by simpa [Bits.cast_cast] using hDomI s _ (sStI s) hInAssume)
      (hR.2 s) (hInv.2 s)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hOutEq]; exact hg.2.1
    · rw [hOutEq]; exact hg.2.2.1
    · rw [hInEq]; simpa [Bits.cast_cast] using hSub.2.1
    · rw [hInEq]; simpa [Bits.cast_cast] using hSub.2.2
  refine ⟨?_, ⟨?_, fun s => ?_⟩, ⟨?_, fun s => ?_⟩⟩
  · rw [hOutEq]; exact hg.1
  · simp only [unpackGlue_packState]
    rw [hOutEq]; exact hg.2.1
  · simp only [unpackSub_packState]
    exact (hSubSteps s).2.2.1
  · simp only [unpackGlue_packState]
    rw [hOutEq]; exact hg.2.2.1
  · simp only [unpackSub_packState]
    exact (hSubSteps s).2.2.2

/-- Hierarchical / compositional equivalence theorem: if every submodule pair is equivalent
under assumptions discharged by the glue, the glue circuits are equivalent, and the port
dependency graph is acyclic, then the composed full-system circuits are cycle-for-cycle
`TraceEquiv`. -/
theorem compose_equiv {k : Nat} {ifaces : Fin k → BlackboxIface}
    (sysG sysI : HierSystem k ifaces)
    (hIn : sysI.glue.nIn = sysG.glue.nIn) (hOut : sysI.glue.nOut = sysG.glue.nOut)
    (R_glue Inv_glue : Bits sysG.glue.nReg → Bits sysI.glue.nReg → Prop)
    (subR subInv : (s : Fin k) → Bits (sysG.subs s).nReg → Bits (sysI.subs s).nReg → Prop)
    (subInAssume : (s : Fin k) → Bits (ifaces s).nIn → Prop)
    (hGlue : GlueStepMiterHolds sysG.glue sysI.glue hIn hOut R_glue Inv_glue subInAssume)
    (hSubs : ∀ s : Fin k,
      StepMiterHolds (sysG.subs s) (sysI.subs s)
        ((sysI.subInOk s).trans (sysG.subInOk s).symm)
        ((sysI.subOutOk s).trans (sysG.subOutOk s).symm)
        (subR s) (subInv s))
    (hDomG : ∀ s inp' stG, subInAssume s inp' →
      (sysG.subs s).assume (Bits.cast (sysG.subInOk s).symm inp') stG)
    (hDomI : ∀ s inp' stI, subInAssume s inp' →
      (sysI.subs s).assume (Bits.cast (sysI.subInOk s).symm inp') stI) :
    TraceEquiv (composeCircuit sysG) (composeCircuit sysI) hIn hOut
      (fun stG stI =>
        ProdStateRel sysG sysI R_glue subR stG stI ∧
        ProdStateRel sysG sysI Inv_glue subInv stG stI) :=
  simStep_implies_traceEquiv
    (compose_stepMiter sysG sysI hIn hOut R_glue Inv_glue subR subInv
      subInAssume hGlue hSubs hDomG hDomI)

/-- Instance-reuse composition theorem: prove equivalence for a replicated module pair
`(coreG, coreI)` ONCE and instantiate it across `nRep` identical slots (alongside `nOther`
distinct slots, e.g. peripherals) with zero re-verification. Static per-instance parameters
such as `core_id` can be supplied by the glue on the replicated slots' inputs. -/
theorem compose_reuse_identical {nRep nOther : Nat}
    {ifaces : Fin (nRep + nOther) → BlackboxIface}
    (sysG sysI : HierSystem (nRep + nOther) ifaces)
    (hIn : sysI.glue.nIn = sysG.glue.nIn) (hOut : sysI.glue.nOut = sysG.glue.nOut)
    (coreIface : BlackboxIface)
    (coreG coreI : SeqCircuit)
    (hCoreInG : coreG.nIn = coreIface.nIn) (hCoreOutG : coreG.nOut = coreIface.nOut)
    (hCoreInI : coreI.nIn = coreIface.nIn) (hCoreOutI : coreI.nOut = coreIface.nOut)
    (hRepIface : ∀ s : Fin (nRep + nOther), s.val < nRep → ifaces s = coreIface)
    (hRepSubG : ∀ s : Fin (nRep + nOther), s.val < nRep → sysG.subs s = coreG)
    (hRepSubI : ∀ s : Fin (nRep + nOther), s.val < nRep → sysI.subs s = coreI)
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
    (R_glue Inv_glue : Bits sysG.glue.nReg → Bits sysI.glue.nReg → Prop)
    (otherR otherInv :
      (s : Fin (nRep + nOther)) → Bits (sysG.subs s).nReg → Bits (sysI.subs s).nReg → Prop)
    (otherInAssume : (s : Fin (nRep + nOther)) → Bits (ifaces s).nIn → Prop)
    (hOtherSteps : ∀ s : Fin (nRep + nOther), ¬ s.val < nRep →
      StepMiterHolds (sysG.subs s) (sysI.subs s)
        ((sysI.subInOk s).trans (sysG.subInOk s).symm)
        ((sysI.subOutOk s).trans (sysG.subOutOk s).symm)
        (otherR s) (otherInv s))
    (hOtherDomG : ∀ s, ¬ s.val < nRep → ∀ inp' stG, otherInAssume s inp' →
      (sysG.subs s).assume (Bits.cast (sysG.subInOk s).symm inp') stG)
    (hOtherDomI : ∀ s, ¬ s.val < nRep → ∀ inp' stI, otherInAssume s inp' →
      (sysI.subs s).assume (Bits.cast (sysI.subInOk s).symm inp') stI)
    (hGlue : GlueStepMiterHolds sysG.glue sysI.glue hIn hOut R_glue Inv_glue
      (fun s inp' =>
        if h : s.val < nRep then
          coreInAssume (Bits.cast (congrArg BlackboxIface.nIn (hRepIface s h)) inp')
        else otherInAssume s inp')) :
    TraceEquiv (composeCircuit sysG) (composeCircuit sysI) hIn hOut
      (fun stG stI =>
        ProdStateRel sysG sysI R_glue
          (fun s stGs stIs =>
            if h : s.val < nRep then
              coreR (Bits.cast (congrArg SeqCircuit.nReg (hRepSubG s h)) stGs)
                    (Bits.cast (congrArg SeqCircuit.nReg (hRepSubI s h)) stIs)
            else otherR s stGs stIs) stG stI ∧
        ProdStateRel sysG sysI Inv_glue
          (fun s stGs stIs =>
            if h : s.val < nRep then
              coreInv (Bits.cast (congrArg SeqCircuit.nReg (hRepSubG s h)) stGs)
                      (Bits.cast (congrArg SeqCircuit.nReg (hRepSubI s h)) stIs)
            else otherInv s stGs stIs) stG stI) := by
  let subR : (s : Fin (nRep + nOther)) →
      Bits (sysG.subs s).nReg → Bits (sysI.subs s).nReg → Prop :=
    fun s stGs stIs =>
      if h : s.val < nRep then
        coreR (Bits.cast (congrArg SeqCircuit.nReg (hRepSubG s h)) stGs)
              (Bits.cast (congrArg SeqCircuit.nReg (hRepSubI s h)) stIs)
      else otherR s stGs stIs
  let subInv : (s : Fin (nRep + nOther)) →
      Bits (sysG.subs s).nReg → Bits (sysI.subs s).nReg → Prop :=
    fun s stGs stIs =>
      if h : s.val < nRep then
        coreInv (Bits.cast (congrArg SeqCircuit.nReg (hRepSubG s h)) stGs)
                (Bits.cast (congrArg SeqCircuit.nReg (hRepSubI s h)) stIs)
      else otherInv s stGs stIs
  let subInAssume : (s : Fin (nRep + nOther)) → Bits (ifaces s).nIn → Prop :=
    fun s inp' =>
      if h : s.val < nRep then
        coreInAssume (Bits.cast (congrArg BlackboxIface.nIn (hRepIface s h)) inp')
      else otherInAssume s inp'
  refine compose_equiv sysG sysI hIn hOut R_glue Inv_glue subR subInv subInAssume hGlue ?_ ?_ ?_
  · intro s
    by_cases h : s.val < nRep
    · have hIf := hRepIface s h
      have hSG := hRepSubG s h
      have hSI := hRepSubI s h
      have hInG := sysG.subInOk s
      have hOutG := sysG.subOutOk s
      have hInI := sysI.subInOk s
      have hOutI := sysI.subOutOk s
      cases hIf
      cases hSG
      cases hSI
      intro inp stGs stIs inpI hAG hAI hRs hIs
      simp only [subR, subInv, h, ↓reduceDIte, Bits.cast_rfl] at hRs hIs ⊢
      exact hCoreStep inp stGs stIs hAG hAI hRs hIs
    · intro inp stGs stIs inpI hAG hAI hRs hIs
      simp only [subR, subInv, h, ↓reduceDIte] at hRs hIs ⊢
      exact hOtherSteps s h inp stGs stIs hAG hAI hRs hIs
  · intro s inp' stG hAss
    by_cases h : s.val < nRep
    · have hIf := hRepIface s h
      have hSG := hRepSubG s h
      cases hIf
      cases hSG
      simp only [subInAssume, h, ↓reduceDIte, Bits.cast_rfl] at hAss
      exact hCoreDomG inp' stG hAss
    · simp only [subInAssume, h, ↓reduceDIte] at hAss
      exact hOtherDomG s h inp' stG hAss
  · intro s inp' stI hAss
    by_cases h : s.val < nRep
    · have hIf := hRepIface s h
      have hSI := hRepSubI s h
      cases hIf
      cases hSI
      simp only [subInAssume, h, ↓reduceDIte, Bits.cast_rfl] at hAss
      exact hCoreDomI inp' stI hAss
    · simp only [subInAssume, h, ↓reduceDIte] at hAss
      exact hOtherDomI s h inp' stI hAss

end

end LeanQbe.T.Examples.Cec.Seq
