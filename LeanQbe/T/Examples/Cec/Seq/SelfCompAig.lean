/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Seq.AigGrind
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.SubAig
public import LeanQbe.T.Examples.Cec.Seq.SelfCompCore

/-!
# Constructive 2-Copy AIG Self-Composition Step-Miter (`Cec.Seq.SelfCompAig`)

Builds a 2-valued AIG step-miter `selfCompMiter` / `selfCompMiterWithInv` from a
single-copy AIG realization `SeqAig` and optional inductive invariant `InvAig`, and proves:
- `selfCompMiter_wf`: AIG topological well-formedness.
- `selfCompMiter_implies_traceNonInterference`: a single `MiterEquiv` accept implies
  unbounded `TraceNonInterference`.
- `selfCompMiter_with_invariant`: generalized theorem with an inductive state invariant
  checked jointly as an extra compare point.
- `selfCompMiter_cex_implies_leak` / `selfCompMiterWithInv_cex_implies_leak`:
  counterexample soundness producing a concrete secret-dependent leak (or invariant
  violation) from `MiterNonEquiv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref

/-! ## 0. Compact Pure-Nat & Push Helpers -/

private theorem two_mul_le_lt {a b c : Nat} (hab : a ≤ b) (hbc : 2 * b < c) : 2 * a < c :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hab) hbc
private theorem u32_ofNat_two_mul_lsr1_le (n : Nat) :
    (UInt32.ofNat (2 * n) >>> 1).toNat ≤ n := by
  rw [AigGrind.u32_lsr1_toNat, UInt32.toNat_ofNat']
  exact Nat.le_trans (Nat.div_le_div_right (Nat.mod_le _ _))
    (Nat.le_of_eq (Nat.mul_div_right n (by decide : 0 < 2)))
private theorem sub_one_lt {n a : Nat} (h1 : 1 ≤ n) (h2 : n ≤ a) : n - 1 < a :=
  Nat.sub_lt_left_of_lt_add h1 (Nat.add_comm a 1 ▸ Nat.lt_succ_of_le h2)
private theorem sub_sub_one_lt {n a b : Nat} (h1 : a + 1 ≤ n) (h2 : n ≤ a + b) :
    n - a - 1 < b :=
  (Nat.sub_sub n a 1).symm ▸
    Nat.sub_lt_left_of_lt_add h1 (Nat.add_right_comm a b 1 ▸ Nat.lt_succ_of_le h2)
private theorem add_succ_add_le {a b c : Nat} (h : b < c) : a + 1 + b ≤ a + c :=
  Nat.add_right_comm a 1 b ▸ Nat.add_le_add_left h a
private theorem le_two_mul_self (a : Nat) : a ≤ 2 * a := by
  rw [Nat.two_mul]; exact Nat.le_add_right a a
private theorem pushNode_out_lt {g : Aig} {lhs rhs : UInt32}
    (hb : 2 * (g.A + 1 + g.nodes.size) < 4294967296) :
    ((g.pushNode lhs rhs).2 >>> 1).toNat <
      (g.pushNode lhs rhs).1.A + 1 + (g.pushNode lhs rhs).1.nodes.size := by
  rw [AigGrind.aig_pushNode_out_lsr1 _ _ _ hb, AigGrind.aig_pushNode_A,
    AigGrind.aig_pushNode_nodes_size, ← Nat.add_assoc]; exact Nat.lt_succ_self _

@[expose] public section

/-! ## 1. Single-Copy Circuit AIG & 2-Copy Invariant AIG Interfaces -/

/-- Canonical atom assignment for a single-copy `SeqAig`: atoms `1..nIn` carry
primary inputs and atoms `nIn+1..nIn+nReg` carry state registers. -/
def seqEnv {c : SeqCircuit} (inp : Bits c.nIn) (st : Bits c.nReg) (n : Nat) : Bool :=
  if h1 : 1 ≤ n ∧ n ≤ c.nIn then
    inp ⟨n - 1, Nat.sub_lt_left_of_lt_add h1.1 (Nat.add_comm c.nIn 1 ▸ Nat.lt_succ_of_le h1.2)⟩
  else if h2 : c.nIn + 1 ≤ n ∧ n ≤ c.nIn + c.nReg then
    st ⟨n - c.nIn - 1, (Nat.sub_sub n c.nIn 1).symm ▸
      Nat.sub_lt_left_of_lt_add h2.1 (Nat.add_right_comm c.nIn c.nReg 1 ▸ Nat.lt_succ_of_le h2.2)⟩
  else false
/-- Canonical atom assignment for a 2-copy state invariant AIG (`1..nReg` for `s0`,
`nReg+1..2*nReg` for `s1`). -/
def pairStateEnv {nReg : Nat} (s0 s1 : Bits nReg) (n : Nat) : Bool :=
  if h1 : 1 ≤ n ∧ n ≤ nReg then
    s0 ⟨n - 1, Nat.sub_lt_left_of_lt_add h1.1 (Nat.add_comm nReg 1 ▸ Nat.lt_succ_of_le h1.2)⟩
  else if h2 : nReg + 1 ≤ n ∧ n ≤ nReg + nReg then
    s1 ⟨n - nReg - 1, (Nat.sub_sub n nReg 1).symm ▸
      Nat.sub_lt_left_of_lt_add h2.1 (Nat.add_right_comm nReg nReg 1 ▸ Nat.lt_succ_of_le h2.2)⟩
  else false
/-- Single-copy AIG realization of a `SeqCircuit` under partition `p`. -/
structure SeqAig (c : SeqCircuit) (p : SecPartition c) where
  aig : Aig
  wf : aig.Wf
  atoms_ok : aig.A = c.nIn + c.nReg
  outLits : Fin c.nOut → UInt32
  nextLits : Fin c.nReg → UInt32
  assumeLit : UInt32 := 1
  pubAssumeLit : UInt32 := 1
  outLits_wf : ∀ j, (outLits j >>> 1).toNat < aig.A + 1 + aig.nodes.size
  nextLits_wf : ∀ i, (nextLits i >>> 1).toNat < aig.A + 1 + aig.nodes.size
  assumeLit_wf : (assumeLit >>> 1).toNat < aig.A + 1 + aig.nodes.size
  pubAssumeLit_wf : (pubAssumeLit >>> 1).toNat < aig.A + 1 + aig.nodes.size
  out_ok : ∀ inp st j, c.assume inp st → p.pubAssume inp st →
    aig.evalLit (seqEnv inp st) (outLits j) = c.outFn inp st j
  next_ok : ∀ inp st i, c.assume inp st → p.pubAssume inp st →
    aig.evalLit (seqEnv inp st) (nextLits i) = c.nextState inp st i
  assume_ok : ∀ inp st, aig.evalLit (seqEnv inp st) assumeLit = true ↔ c.assume inp st
  pubAssume_ok : ∀ inp st, aig.evalLit (seqEnv inp st) pubAssumeLit = true ↔ p.pubAssume inp st
/-- Pure-AIG representation of a 2-copy state invariant `Inv : Bits c.nReg → Bits c.nReg → Prop`. -/
structure InvAig (c : SeqCircuit) (Inv : Bits c.nReg → Bits c.nReg → Prop) where
  aig : Aig
  wf : aig.Wf
  atoms_ok : aig.A = c.nReg + c.nReg
  invLit : UInt32
  invLit_wf : (invLit >>> 1).toNat < aig.A + 1 + aig.nodes.size
  inv_ok : ∀ s0 s1, aig.evalLit (pairStateEnv s0 s1) invLit = true ↔ Inv s0 s1

/-! ## 2. Self-Composition AIG Miter Builder (`selfCompMiter`, `selfCompMiterWithInv`) -/

/-- Atom-literal map for copy 0 of a `SeqAig`: maps atoms `1..nIn+nReg` directly to
atoms `1..nIn+nReg` of the self-composed AIG. -/
def scAtomLits0 (nIn nReg : Nat) (n : Nat) : UInt32 :=
  if 1 ≤ n ∧ n ≤ nIn + nReg then UInt32.ofNat (2 * n) else 0
/-- Atom-literal map for copy 1 of a `SeqAig`: shares public input and public register
atoms with copy 0, and maps secret input and secret register atoms to fresh copy-1
atoms `A1 + n`. -/
def scAtomLits1 {c : SeqCircuit} (p : SecPartition c) (n : Nat) : UInt32 :=
  let A1 := c.nIn + c.nReg
  if h1 : 1 ≤ n ∧ n ≤ c.nIn then
    if p.pubPI ⟨n - 1, Nat.sub_lt_left_of_lt_add h1.1
        (Nat.add_comm c.nIn 1 ▸ Nat.lt_succ_of_le h1.2)⟩
    then UInt32.ofNat (2 * n) else UInt32.ofNat (2 * (A1 + n))
  else if h2 : c.nIn + 1 ≤ n ∧ n ≤ A1 then
    if p.pubReg ⟨n - c.nIn - 1, (Nat.sub_sub n c.nIn 1).symm ▸
        Nat.sub_lt_left_of_lt_add h2.1
          (Nat.add_right_comm c.nIn c.nReg 1 ▸ Nat.lt_succ_of_le h2.2)⟩
    then UInt32.ofNat (2 * n) else UInt32.ofNat (2 * (A1 + n))
  else 0
/-- Current-state atom-literal map for a 2-copy `InvAig`. -/
def scInvCurAtomLits {c : SeqCircuit} (p : SecPartition c) (n : Nat) : UInt32 :=
  let A1 := c.nIn + c.nReg
  if _ : 1 ≤ n ∧ n ≤ c.nReg then UInt32.ofNat (2 * (c.nIn + n))
  else if h2 : c.nReg + 1 ≤ n ∧ n ≤ c.nReg + c.nReg then
    let r := n - c.nReg - 1
    if p.pubReg ⟨r, show n - c.nReg - 1 < c.nReg from (Nat.sub_sub n c.nReg 1).symm ▸
        Nat.sub_lt_left_of_lt_add h2.1
          (Nat.add_right_comm c.nReg c.nReg 1 ▸ Nat.lt_succ_of_le h2.2)⟩
    then UInt32.ofNat (2 * (c.nIn + 1 + r)) else UInt32.ofNat (2 * (A1 + c.nIn + 1 + r))
  else 0
/-- Next-state literal map for a 2-copy `InvAig`. -/
def scInvNextAtomLits {c : SeqCircuit} (nextLits0 nextLits1 : Fin c.nReg → UInt32)
    (n : Nat) : UInt32 :=
  if h1 : 1 ≤ n ∧ n ≤ c.nReg then
    nextLits0 ⟨n - 1, Nat.sub_lt_left_of_lt_add h1.1
      (Nat.add_comm c.nReg 1 ▸ Nat.lt_succ_of_le h1.2)⟩
  else if h2 : c.nReg + 1 ≤ n ∧ n ≤ c.nReg + c.nReg then
    nextLits1 ⟨n - c.nReg - 1, (Nat.sub_sub n c.nReg 1).symm ▸
      Nat.sub_lt_left_of_lt_add h2.1
        (Nat.add_right_comm c.nReg c.nReg 1 ▸ Nat.lt_succ_of_le h2.2)⟩
  else 0
/-- Observable output and public next-state compare-point literal pairs extracted from
both self-composed copies. -/
def scComparePairs {c : SeqCircuit} {p : SecPartition c} (sa : SeqAig c p)
    (remap0 remap1 : UInt32 → UInt32) : List (UInt32 × UInt32) :=
  ((List.finRange c.nOut).filterMap fun j =>
      if p.obsPO j then some (remap0 (sa.outLits j), remap1 (sa.outLits j)) else none) ++
  ((List.finRange c.nReg).filterMap fun i =>
      if p.pubReg i then some (remap0 (sa.nextLits i), remap1 (sa.nextLits i)) else none)
/-- Total node budget upper bound for `selfCompMiter` / `selfCompMiterWithInv`. -/
def scNodeBound {c : SeqCircuit} {p : SecPartition c} (sa : SeqAig c p)
    (invNodes : Nat := 0) : Nat :=
  let A1 := c.nIn + c.nReg
  2 * A1 + 1 + (2 * sa.aig.nodes.size + 2 * invNodes + 6 + 2 * (c.nOut + c.nReg + 1))

/-- Intermediate 2-copy base AIG construction shared by `selfCompMiter` and
`selfCompMiterWithInv`. -/
structure ScBaseResult where
  g0 : Aig
  res0 : Aig × (UInt32 → UInt32)
  res1 : Aig × (UInt32 → UInt32)
  gA : Aig
  gAss : UInt32
  gB : Aig
  gPub : UInt32
  gBase : Aig
  guardCore : UInt32
/-- Construct the shared 2-copy AIG base (`res0`, `res1`, and combined validity/public
assumption guard `guardCore`). -/
def scBaseBuild {c : SeqCircuit} {p : SecPartition c} (sa : SeqAig c p) : ScBaseResult :=
  let A1 := c.nIn + c.nReg; let g0 : Aig := { A := 2 * A1, nodes := #[] }
  let res0 := appendSubAig g0 sa.aig (scAtomLits0 c.nIn c.nReg)
  let res1 := appendSubAig res0.1 sa.aig (scAtomLits1 p)
  let pA := res1.1.pushNode (res0.2 sa.assumeLit) (res1.2 sa.assumeLit)
  let pB := pA.1.pushNode (res0.2 sa.pubAssumeLit) (res1.2 sa.pubAssumeLit)
  let pC := pB.1.pushNode pA.2 pB.2
  { g0 := g0, res0 := res0, res1 := res1, gA := pA.1, gAss := pA.2,
    gB := pB.1, gPub := pB.2, gBase := pC.1, guardCore := pC.2 }
/-- Core builder for the 2-copy AIG self-composition step-miter (`selfCompMiter` when
`ia = none`, `selfCompMiterWithInv` when `ia = some _`). -/
def selfCompMiterBuild {c : SeqCircuit} {p : SecPartition c} (sa : SeqAig c p)
    {Inv : Bits c.nReg → Bits c.nReg → Prop} (ia : Option (InvAig c Inv)) :
    CecMiter × UInt32 × Option (UInt32 × UInt32) :=
  let b := scBaseBuild sa; let rawPairs := scComparePairs sa b.res0.2 b.res1.2
  match ia with
  | none =>
    let pgp := pushGuardedPairs b.gBase b.guardCore rawPairs
    (⟨pgp.1, pgp.2⟩, b.guardCore, none)
  | some inv =>
    let cRes := appendSubAig b.gBase inv.aig (scInvCurAtomLits p)
    let dRes := appendSubAig cRes.1 inv.aig
      (scInvNextAtomLits (fun i => b.res0.2 (sa.nextLits i)) (fun i => b.res1.2 (sa.nextLits i)))
    let invCurLit := cRes.2 inv.invLit; let invNextLit := dRes.2 inv.invLit
    let gPush := dRes.1.pushNode b.guardCore invCurLit
    let pgp := pushGuardedPairs gPush.1 gPush.2 rawPairs
    let fPush := pgp.1.pushNode gPush.2 invNextLit
    let invPair := (fPush.2, gPush.2)
    (⟨fPush.1, pgp.2 ++ [invPair]⟩, gPush.2, some invPair)
/-- Constructive 2-copy AIG self-composition step-miter without invariant. -/
def selfCompMiter {c : SeqCircuit} {p : SecPartition c} (sa : SeqAig c p) : CecMiter :=
  (selfCompMiterBuild (Inv := fun _ _ => True) sa none).1
/-- Constructive 2-copy AIG self-composition step-miter with inductive invariant `Inv`
checked jointly as an extra compare point. -/
def selfCompMiterWithInv {c : SeqCircuit} {p : SecPartition c} (sa : SeqAig c p)
    {Inv : Bits c.nReg → Bits c.nReg → Prop} (ia : InvAig c Inv) : CecMiter :=
  (selfCompMiterBuild sa (some ia)).1

/-! ## 3. Encoding / Decoding Between Circuit States and Self-Composed AIG Atoms -/

/-- Encode two public-agreeing circuit steps `(inp0, inp1, s0, s1)` into a flat atom
assignment `ρ : Nat → Bool` for the self-composed AIG. -/
def scEncode {c : SeqCircuit} (inp0 inp1 : Bits c.nIn) (s0 s1 : Bits c.nReg) (n : Nat) : Bool :=
  let A1 := c.nIn + c.nReg
  if h1 : 1 ≤ n ∧ n ≤ c.nIn then
    inp0 ⟨n - 1, Nat.sub_lt_left_of_lt_add h1.1 (Nat.add_comm c.nIn 1 ▸ Nat.lt_succ_of_le h1.2)⟩
  else if h2 : c.nIn + 1 ≤ n ∧ n ≤ A1 then
    s0 ⟨n - c.nIn - 1, (Nat.sub_sub n c.nIn 1).symm ▸
      Nat.sub_lt_left_of_lt_add h2.1 (Nat.add_right_comm c.nIn c.nReg 1 ▸ Nat.lt_succ_of_le h2.2)⟩
  else if h3 : A1 + 1 ≤ n ∧ n ≤ A1 + c.nIn then
    inp1 ⟨n - A1 - 1, (Nat.sub_sub n A1 1).symm ▸
      Nat.sub_lt_left_of_lt_add h3.1 (Nat.add_right_comm A1 c.nIn 1 ▸ Nat.lt_succ_of_le h3.2)⟩
  else if h4 : A1 + c.nIn + 1 ≤ n ∧ n ≤ A1 + A1 then
    s1 ⟨n - A1 - c.nIn - 1, (Nat.sub_sub n A1 c.nIn).symm ▸ (Nat.sub_sub n (A1 + c.nIn) 1).symm ▸
      Nat.sub_lt_left_of_lt_add h4.1 (Nat.add_right_comm (A1 + c.nIn) c.nReg 1 ▸
        Nat.lt_succ_of_le ((Nat.add_assoc A1 c.nIn c.nReg).symm ▸ h4.2))⟩
  else false
/-- Decode an arbitrary AIG atom assignment `ρ : Nat → Bool` into two circuit steps
`(inp0, inp1, s0, s1)` guaranteed to agree on `pubPI` and `pubReg`. -/
def scDecode {c : SeqCircuit} (p : SecPartition c) (ρ : Nat → Bool) :
    Bits c.nIn × Bits c.nIn × Bits c.nReg × Bits c.nReg :=
  let A1 := c.nIn + c.nReg; let inp0 : Bits c.nIn := fun i => ρ (1 + i.val)
  let s0 : Bits c.nReg := fun r => ρ (c.nIn + 1 + r.val)
  let inp1 : Bits c.nIn := fun i => if p.pubPI i then ρ (1 + i.val) else ρ (A1 + 1 + i.val)
  let s1 : Bits c.nReg := fun r =>
    if p.pubReg r then ρ (c.nIn + 1 + r.val) else ρ (A1 + c.nIn + 1 + r.val)
  (inp0, inp1, s0, s1)
theorem scDecode_pubPI_agree {c : SeqCircuit} (p : SecPartition c) (ρ : Nat → Bool) :
    AgreeOn p.pubPI (scDecode p ρ).1 (scDecode p ρ).2.1 := fun i hi => by
  dsimp only [scDecode]; simp only [hi, ↓reduceIte]
theorem scDecode_pubReg_agree {c : SeqCircuit} (p : SecPartition c) (ρ : Nat → Bool) :
    AgreeOn p.pubReg (scDecode p ρ).2.2.1 (scDecode p ρ).2.2.2 := fun r hr => by
  dsimp only [scDecode]; simp only [hr, ↓reduceIte]
private theorem scEncode_in0 {c : SeqCircuit} (inp0 inp1 : Bits c.nIn) (s0 s1 : Bits c.nReg)
    (i : Fin c.nIn) : scEncode inp0 inp1 s0 s1 (1 + i.val) = inp0 i := by
  dsimp only [scEncode]
  rw [dite_eq_left ⟨Nat.le_add_right 1 i.val, Nat.add_comm 1 i.val ▸ i.isLt⟩]
  exact congrArg inp0 (Fin.ext (Nat.add_sub_cancel_left 1 i.val))
private theorem scEncode_s0 {c : SeqCircuit} (inp0 inp1 : Bits c.nIn) (s0 s1 : Bits c.nReg)
    (r : Fin c.nReg) : scEncode inp0 inp1 s0 s1 (c.nIn + 1 + r.val) = s0 r := by
  dsimp only [scEncode]
  rw [dite_eq_right (fun h => Nat.not_le_of_gt
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)) h.2),
      dite_eq_left ⟨Nat.le_add_right _ _, add_succ_add_le r.isLt⟩]
  exact congrArg s0 (Fin.ext (by dsimp only; rw [Nat.sub_sub, Nat.add_sub_cancel_left]))
private theorem scEncode_in1 {c : SeqCircuit} (inp0 inp1 : Bits c.nIn) (s0 s1 : Bits c.nReg)
    (i : Fin c.nIn) : scEncode inp0 inp1 s0 s1 (c.nIn + c.nReg + 1 + i.val) = inp1 i := by
  dsimp only [scEncode]; let A1 := c.nIn + c.nReg
  rw [dite_eq_right (fun h => Nat.not_le_of_gt (Nat.lt_of_lt_of_le
        (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_succ_self _))
        (Nat.le_add_right _ _)) h.2),
      dite_eq_right (fun h => Nat.not_le_of_gt
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self A1) (Nat.le_add_right _ _)) h.2),
      dite_eq_left ⟨Nat.le_add_right _ _, add_succ_add_le i.isLt⟩]
  exact congrArg inp1 (Fin.ext (by dsimp only; rw [Nat.sub_sub, Nat.add_sub_cancel_left]))
private theorem scEncode_s1 {c : SeqCircuit} (inp0 inp1 : Bits c.nIn) (s0 s1 : Bits c.nReg)
    (r : Fin c.nReg) : scEncode inp0 inp1 s0 s1 (c.nIn + c.nReg + c.nIn + 1 + r.val) = s1 r := by
  dsimp only [scEncode]; let A1 := c.nIn + c.nReg
  rw [dite_eq_right (fun h => Nat.not_le_of_gt (Nat.lt_of_lt_of_le
        (Nat.lt_of_le_of_lt (Nat.le_add_left c.nIn A1) (Nat.lt_succ_self _))
        (Nat.le_add_right _ _)) h.2),
      dite_eq_right (fun h => Nat.not_le_of_gt (Nat.lt_of_lt_of_le
        (Nat.lt_of_le_of_lt (Nat.le_add_right A1 c.nIn) (Nat.lt_succ_self _))
        (Nat.le_add_right _ _)) h.2),
      dite_eq_right (fun h => Nat.not_le_of_gt
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)) h.2),
      dite_eq_left ⟨Nat.le_add_right _ _, Nat.add_assoc A1 c.nIn c.nReg ▸ add_succ_add_le r.isLt⟩]
  exact congrArg s1 (Fin.ext (by
    dsimp only; rw [Nat.sub_sub, Nat.sub_sub, ← Nat.add_assoc A1 c.nIn 1, Nat.add_sub_cancel_left]))

theorem scDecode_scEncode {c : SeqCircuit} (p : SecPartition c)
    (inp0 inp1 : Bits c.nIn) (s0 s1 : Bits c.nReg)
    (hPI : AgreeOn p.pubPI inp0 inp1) (hReg : AgreeOn p.pubReg s0 s1) :
    scDecode p (scEncode inp0 inp1 s0 s1) = (inp0, inp1, s0, s1) :=
  Prod.ext (funext (scEncode_in0 inp0 inp1 s0 s1)) <|
    Prod.ext (funext fun i => by
      dsimp only [scDecode]; split; · (next hp => rw [scEncode_in0]; exact hPI i hp)
      · exact scEncode_in1 inp0 inp1 s0 s1 i) <|
    Prod.ext (funext (scEncode_s0 inp0 inp1 s0 s1)) <| funext fun r => by
      dsimp only [scDecode]; split; · (next hp => rw [scEncode_s0]; exact hReg r hp)
      · exact scEncode_s1 inp0 inp1 s0 s1 r

/-! ## 4. Soundness & Counterexample Completeness Proofs -/

private theorem scComparePairs_length_le {c : SeqCircuit} {p : SecPartition c}
    (sa : SeqAig c p) (r0 r1 : UInt32 → UInt32) :
    (scComparePairs sa r0 r1).length ≤ c.nOut + c.nReg := by
  dsimp only [scComparePairs]; rw [List.length_append]
  have h1 := List.length_filterMap_le
    (fun j => if p.obsPO j then some (r0 (sa.outLits j), r1 (sa.outLits j)) else none)
    (List.finRange c.nOut)
  have h2 := List.length_filterMap_le
    (fun i => if p.pubReg i then some (r0 (sa.nextLits i), r1 (sa.nextLits i)) else none)
    (List.finRange c.nReg)
  rw [List.length_finRange] at h1 h2; exact Nat.add_le_add h1 h2
private theorem scAtomLits0_lt {c : SeqCircuit} (A : Nat) (hA : A = 2 * (c.nIn + c.nReg))
    (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ c.nIn + c.nReg) :
    (scAtomLits0 c.nIn c.nReg n >>> 1).toNat < A + 1 := by
  dsimp only [scAtomLits0]; rw [ite_eq_left ⟨h1, h2⟩]
  exact Nat.lt_of_le_of_lt (u32_ofNat_two_mul_lsr1_le n)
    (Nat.lt_succ_of_le (hA ▸ Nat.le_trans h2 (le_two_mul_self _)))
private theorem scAtomLits1_lt {c : SeqCircuit} (p : SecPartition c) (A N : Nat)
    (hA : A = 2 * (c.nIn + c.nReg)) (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ c.nIn + c.nReg) :
    (scAtomLits1 p n >>> 1).toNat < A + 1 + N := by
  have hLe1 : n ≤ A := hA ▸ Nat.le_trans h2 (le_two_mul_self _)
  have hLe2 : c.nIn + c.nReg + n ≤ A := by rw [hA, Nat.two_mul]; exact Nat.add_le_add_left h2 _
  have hBd (x : Nat) (hx : x ≤ A) := Nat.lt_of_le_of_lt (u32_ofNat_two_mul_lsr1_le x)
    (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hx) (Nat.le_add_right _ N))
  dsimp only [scAtomLits1]
  by_cases hn1 : 1 ≤ n ∧ n ≤ c.nIn
  · rw [dite_eq_left hn1]; split; exact hBd _ hLe1; exact hBd _ hLe2
  · rw [dite_eq_right hn1, dite_eq_left ⟨Nat.lt_of_not_ge (fun h => hn1 ⟨h1, h⟩), h2⟩]
    split; exact hBd _ hLe1; exact hBd _ hLe2
private theorem scInvCurAtomLits_lt {c : SeqCircuit} (p : SecPartition c) (A N : Nat)
    (hA : A = 2 * (c.nIn + c.nReg)) (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ c.nReg + c.nReg) :
    (scInvCurAtomLits p n >>> 1).toNat < A + 1 + N := by
  have hBd (x : Nat) (hx : x ≤ A) := Nat.lt_of_le_of_lt (u32_ofNat_two_mul_lsr1_le x)
    (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hx) (Nat.le_add_right _ N))
  dsimp only [scInvCurAtomLits]
  by_cases hn1 : 1 ≤ n ∧ n ≤ c.nReg
  · rw [dite_eq_left hn1]
    exact hBd _ (hA ▸ Nat.le_trans (Nat.add_le_add_left hn1.2 c.nIn) (le_two_mul_self _))
  · have hn2 : c.nReg + 1 ≤ n ∧ n ≤ c.nReg + c.nReg :=
      ⟨Nat.lt_of_not_ge (fun h => hn1 ⟨h1, h⟩), h2⟩
    have hrLt := sub_sub_one_lt hn2.1 hn2.2
    rw [dite_eq_right hn1, dite_eq_left hn2]; split
    · exact hBd _ (hA ▸ Nat.le_trans (add_succ_add_le hrLt) (le_two_mul_self _))
    · exact hBd _ (by rw [hA, Nat.two_mul, ← Nat.add_assoc (c.nIn + c.nReg) c.nIn c.nReg]
                      exact add_succ_add_le hrLt)
private theorem sc_env0_eq_seqEnv_decode {c : SeqCircuit} (p : SecPartition c)
    (g : Aig) (hgA : g.A = 2 * (c.nIn + c.nReg)) (hb : 2 * (g.A + 1) < 4294967296)
    (ρ : Nat → Bool) (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ c.nIn + c.nReg) :
    g.evalLit ρ (scAtomLits0 c.nIn c.nReg n) =
      seqEnv (scDecode p ρ).1 (scDecode p ρ).2.2.1 n := by
  dsimp only [scAtomLits0, scDecode, seqEnv]
  rw [ite_eq_left ⟨h1, h2⟩, eval_atom_two_mul ρ h1 (hgA ▸ Nat.le_trans h2 (le_two_mul_self _)) hb]
  by_cases hn1 : 1 ≤ n ∧ n ≤ c.nIn
  · rw [dite_eq_left hn1]; exact congrArg ρ (Nat.add_sub_of_le h1).symm
  · have hn2 : c.nIn + 1 ≤ n ∧ n ≤ c.nIn + c.nReg := ⟨Nat.lt_of_not_ge (fun h => hn1 ⟨h1, h⟩), h2⟩
    rw [dite_eq_right hn1, dite_eq_left hn2]
    exact congrArg ρ (by rw [Nat.sub_sub, Nat.add_sub_of_le hn2.1])
private theorem sc_env1_eq_seqEnv_decode {c : SeqCircuit} (p : SecPartition c)
    (g : Aig) (hgA : g.A = 2 * (c.nIn + c.nReg)) (hb : 2 * (g.A + 1) < 4294967296)
    (ρ : Nat → Bool) (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ c.nIn + c.nReg) :
    g.evalLit ρ (scAtomLits1 p n) = seqEnv (scDecode p ρ).2.1 (scDecode p ρ).2.2.2 n := by
  have hLe1 : n ≤ g.A := hgA ▸ Nat.le_trans h2 (le_two_mul_self _)
  have hLe2 : c.nIn + c.nReg + n ≤ g.A := by rw [hgA, Nat.two_mul]; exact Nat.add_le_add_left h2 _
  have h1' : 1 ≤ c.nIn + c.nReg + n := Nat.le_trans h1 (Nat.le_add_left n _)
  dsimp only [scAtomLits1, scDecode, seqEnv]
  by_cases hn1 : 1 ≤ n ∧ n ≤ c.nIn
  · rw [dite_eq_left hn1, dite_eq_left hn1]
    by_cases hp : p.pubPI ⟨n - 1, sub_one_lt hn1.1 hn1.2⟩ = true
    · rw [ite_eq_left hp, ite_eq_left hp, eval_atom_two_mul _ h1 hLe1 hb]
      exact congrArg ρ (Nat.add_sub_of_le h1).symm
    · rw [ite_eq_right hp, ite_eq_right hp, eval_atom_two_mul _ h1' hLe2 hb]
      exact congrArg ρ (by rw [Nat.add_assoc (c.nIn + c.nReg) 1, Nat.add_sub_of_le h1])
  · have hn2 : c.nIn + 1 ≤ n ∧ n ≤ c.nIn + c.nReg := ⟨Nat.lt_of_not_ge (fun h => hn1 ⟨h1, h⟩), h2⟩
    rw [dite_eq_right hn1, dite_eq_right hn1, dite_eq_left hn2, dite_eq_left hn2]
    by_cases hp : p.pubReg ⟨n - c.nIn - 1, sub_sub_one_lt hn2.1 hn2.2⟩ = true
    · rw [ite_eq_left hp, ite_eq_left hp, eval_atom_two_mul _ h1 hLe1 hb]
      exact congrArg ρ (by rw [Nat.sub_sub, Nat.add_sub_of_le hn2.1])
    · rw [ite_eq_right hp, ite_eq_right hp, eval_atom_two_mul _ h1' hLe2 hb]
      exact congrArg ρ (by rw [Nat.sub_sub, Nat.add_assoc (c.nIn + c.nReg),
        Nat.add_assoc (c.nIn + c.nReg), Nat.add_sub_of_le hn2.1])
private theorem sc_invCur_eq_pairStateEnv {c : SeqCircuit} (p : SecPartition c)
    (g : Aig) (hgA : g.A = 2 * (c.nIn + c.nReg)) (hb : 2 * (g.A + 1) < 4294967296)
    (ρ : Nat → Bool) (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ c.nReg + c.nReg) :
    g.evalLit ρ (scInvCurAtomLits p n) =
      pairStateEnv (scDecode p ρ).2.2.1 (scDecode p ρ).2.2.2 n := by
  dsimp only [scInvCurAtomLits, scDecode, pairStateEnv]
  by_cases hn1 : 1 ≤ n ∧ n ≤ c.nReg
  · rw [dite_eq_left hn1, dite_eq_left hn1,
      eval_atom_two_mul _ (Nat.le_trans h1 (Nat.le_add_left n c.nIn))
        (hgA ▸ Nat.le_trans (Nat.add_le_add_left hn1.2 c.nIn) (le_two_mul_self _)) hb]
    exact congrArg ρ (by rw [Nat.add_assoc, Nat.add_sub_of_le h1])
  · have hn2 : c.nReg + 1 ≤ n ∧ n ≤ c.nReg + c.nReg :=
      ⟨Nat.lt_of_not_ge (fun h => hn1 ⟨h1, h⟩), h2⟩
    have hrLt := sub_sub_one_lt hn2.1 hn2.2
    rw [dite_eq_right hn1, dite_eq_right hn1, dite_eq_left hn2, dite_eq_left hn2]
    by_cases hp : p.pubReg ⟨n - c.nReg - 1, hrLt⟩ = true
    · rw [ite_eq_left hp, ite_eq_left hp, eval_atom_two_mul _
        (Nat.le_trans (Nat.le_add_left 1 c.nIn) (Nat.le_add_right _ _))
        (hgA ▸ Nat.le_trans (add_succ_add_le hrLt) (le_two_mul_self _)) hb]
    · rw [ite_eq_right hp, ite_eq_right hp, eval_atom_two_mul _
        (Nat.le_trans (Nat.le_add_left 1 _) (Nat.le_add_right _ _))
        (by rw [hgA, Nat.two_mul, ← Nat.add_assoc (c.nIn + c.nReg) c.nIn c.nReg]
            exact add_succ_add_le hrLt) hb]

private theorem pushGuard3_spec {g0 g : Aig} (hext0 : g0 ≤ g) (hwf : g.Wf) {a0 a1 p0 p1 : UInt32}
    (ha0 : (a0 >>> 1).toNat < g0.A + 1 + g0.nodes.size)
    (ha1 : (a1 >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hp0 : (p0 >>> 1).toNat < g0.A + 1 + g0.nodes.size)
    (hp1 : (p1 >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : 2 * (g.A + 1 + g.nodes.size + 2) < 4294967296) :
    let pA := g.pushNode a0 a1; let pB := pA.1.pushNode p0 p1; let pC := pB.1.pushNode pA.2 pB.2
    pC.1.A = g.A ∧ pC.1.nodes.size = g.nodes.size + 3 ∧ pC.1.Wf ∧ g ≤ pC.1 ∧
    (pC.2 >>> 1).toNat < pC.1.A + 1 + pC.1.nodes.size ∧
    ∀ ρ, pC.1.evalLit ρ pC.2 =
      ((g0.evalLit ρ a0 && g.evalLit ρ a1) && (g0.evalLit ρ p0 && g.evalLit ρ p1)) := by
  let pA := g.pushNode a0 a1; let pB := pA.1.pushNode p0 p1; let pC := pB.1.pushNode pA.2 pB.2
  have hSzA := AigGrind.aig_pushNode_nodes_size g a0 a1
  have hSzB : pB.1.nodes.size = g.nodes.size + 2 := by rw [AigGrind.aig_pushNode_nodes_size, hSzA]
  have hExtA : g ≤ pA.1 := Aig.pushNode_extends _ _ _
  have hExtB : pA.1 ≤ pB.1 := Aig.pushNode_extends _ _ _
  have hb0 := two_mul_le_lt (Nat.le_add_right _ 2) hb
  have hb1 : 2 * (pA.1.A + 1 + pA.1.nodes.size) < 4294967296 := by
    change 2 * (g.A + 1 + pA.1.nodes.size) < 4294967296
    rw [hSzA, ← Nat.add_assoc]; exact two_mul_le_lt (Nat.add_le_add_left (by decide : 1 ≤ 2) _) hb
  have hb2 : 2 * (pB.1.A + 1 + pB.1.nodes.size) < 4294967296 := by
    change 2 * (g.A + 1 + pB.1.nodes.size) < 4294967296; rw [hSzB, ← Nat.add_assoc]; exact hb
  have ha0' := AigGrind.aig_extends_lit_lt hext0 ha0
  have hp0' := AigGrind.aig_extends_lit_lt (Aig.extends_trans hext0 hExtA) hp0
  have hp1' := AigGrind.aig_extends_lit_lt hExtA hp1
  have hwfA : pA.1.Wf := Aig.pushNode_wf hwf ha0' ha1
  have hwfB : pB.1.Wf := Aig.pushNode_wf hwfA hp0' hp1'
  have hpALt : (pA.2 >>> 1).toNat < pB.1.A + 1 + pB.1.nodes.size :=
    AigGrind.aig_extends_lit_lt hExtB (pushNode_out_lt hb0)
  have hpBLt : (pB.2 >>> 1).toNat < pB.1.A + 1 + pB.1.nodes.size := pushNode_out_lt hb1
  refine ⟨rfl, by rw [AigGrind.aig_pushNode_nodes_size, hSzB], Aig.pushNode_wf hwfB hpALt hpBLt,
    Aig.extends_trans (Aig.extends_trans hExtA hExtB) (Aig.pushNode_extends _ _ _),
    pushNode_out_lt hb2, fun ρ => ?_⟩
  rw [Aig.pushNode_evalLit hwfB ρ hpALt hpBLt hb2,
    Aig.evalLit_extend_node hExtB (pushNode_out_lt hb0), Aig.pushNode_evalLit hwf ρ ha0' ha1 hb0,
    Aig.pushNode_evalLit hwfA ρ hp0' hp1' hb1, Aig.evalLit_extend_node hext0 ha0,
    Aig.evalLit_extend_node (Aig.extends_trans hext0 hExtA) hp0,
    Aig.evalLit_extend_node hExtA hp1]
private theorem scBase_properties {c : SeqCircuit} {p : SecPartition c} (sa : SeqAig c p)
    (invNodes : Nat) (hBound : 2 * scNodeBound sa invNodes < 4294967296) :
    (scBaseBuild sa).gBase.A = 2 * (c.nIn + c.nReg) ∧
    (scBaseBuild sa).gBase.nodes.size = 2 * sa.aig.nodes.size + 3 ∧ (scBaseBuild sa).gBase.Wf ∧
    ((scBaseBuild sa).guardCore >>> 1).toNat <
      (scBaseBuild sa).gBase.A + 1 + (scBaseBuild sa).gBase.nodes.size ∧
    (∀ l : UInt32, (l >>> 1).toNat < sa.aig.A + 1 + sa.aig.nodes.size →
      ((scBaseBuild sa).res0.2 l >>> 1).toNat <
        (scBaseBuild sa).gBase.A + 1 + (scBaseBuild sa).gBase.nodes.size ∧
      ((scBaseBuild sa).res1.2 l >>> 1).toNat <
        (scBaseBuild sa).gBase.A + 1 + (scBaseBuild sa).gBase.nodes.size) ∧
    (∀ ρ : Nat → Bool,
      (∀ l : UInt32, (l >>> 1).toNat < sa.aig.A + 1 + sa.aig.nodes.size →
        (scBaseBuild sa).gBase.evalLit ρ ((scBaseBuild sa).res0.2 l) =
          sa.aig.evalLit (seqEnv (scDecode p ρ).1 (scDecode p ρ).2.2.1) l ∧
        (scBaseBuild sa).gBase.evalLit ρ ((scBaseBuild sa).res1.2 l) =
          sa.aig.evalLit (seqEnv (scDecode p ρ).2.1 (scDecode p ρ).2.2.2) l) ∧
      ((scBaseBuild sa).gBase.evalLit ρ (scBaseBuild sa).guardCore = true ↔
        c.assume (scDecode p ρ).1 (scDecode p ρ).2.2.1 ∧
        c.assume (scDecode p ρ).2.1 (scDecode p ρ).2.2.2 ∧
        p.pubAssume (scDecode p ρ).1 (scDecode p ρ).2.2.1 ∧
        p.pubAssume (scDecode p ρ).2.1 (scDecode p ρ).2.2.2) ∧
      (∀ n, 1 ≤ n → n ≤ c.nReg + c.nReg →
        (scBaseBuild sa).gBase.evalLit ρ (scInvCurAtomLits p n) =
          pairStateEnv (scDecode p ρ).2.2.1 (scDecode p ρ).2.2.2 n)) := by
  dsimp only [scNodeBound] at hBound
  have hres0 : (scBaseBuild sa).res0 =
      appendSubAig (scBaseBuild sa).g0 sa.aig (scAtomLits0 c.nIn c.nReg) := rfl
  have hres1 : (scBaseBuild sa).res1 =
      appendSubAig (scBaseBuild sa).res0.1 sa.aig (scAtomLits1 p) := rfl
  have hwf0 : (scBaseBuild sa).g0.Wf := fun _ hi => absurd hi (Nat.not_lt_zero _)
  have hBdTail : 2 * (2 * (c.nIn + c.nReg) + 1 + (2 * sa.aig.nodes.size + 2)) < 4294967296 :=
    two_mul_le_lt (Nat.add_le_add_left (Nat.le_trans
      (Nat.add_le_add (Nat.le_add_right _ (2 * invNodes)) (by decide : 2 ≤ 6))
      (Nat.le_add_right _ _)) _) hBound
  have hb0 : 2 * ((scBaseBuild sa).g0.A + 1) < 4294967296 :=
    two_mul_le_lt (Nat.le_add_right _ _) hBdTail
  have hbRes0 : 2 * ((scBaseBuild sa).g0.A + 1 + (scBaseBuild sa).g0.nodes.size +
      sa.aig.nodes.size) < 4294967296 := two_mul_le_lt
    (Nat.add_le_add_left (Nat.le_trans (le_two_mul_self _) (Nat.le_add_right _ 2)) _) hBdTail
  have hA1 : (scBaseBuild sa).res0.1.A = 2 * (c.nIn + c.nReg) := appendSubAig_A _ _ _
  have hSz1 : (scBaseBuild sa).res0.1.nodes.size = sa.aig.nodes.size :=
    (appendSubAig_size _ _ _).trans (Nat.zero_add _)
  have hbRes1 : 2 * ((scBaseBuild sa).res0.1.A + 1 + (scBaseBuild sa).res0.1.nodes.size +
      sa.aig.nodes.size) < 4294967296 := by
    rw [hA1, hSz1, Nat.add_assoc (2 * (c.nIn + c.nReg) + 1), ← Nat.two_mul]
    exact two_mul_le_lt (Nat.add_le_add_left (Nat.le_add_right _ 2) _) hBdTail
  have hAtoms0 : ∀ n, 1 ≤ n → n ≤ sa.aig.A → (scAtomLits0 c.nIn c.nReg n >>> 1).toNat <
      (scBaseBuild sa).g0.A + 1 + (scBaseBuild sa).g0.nodes.size :=
    fun n h1 h2 => scAtomLits0_lt _ rfl n h1 (sa.atoms_ok ▸ h2)
  have hAtoms1 : ∀ n, 1 ≤ n → n ≤ sa.aig.A → (scAtomLits1 p n >>> 1).toNat <
      (scBaseBuild sa).res0.1.A + 1 + (scBaseBuild sa).res0.1.nodes.size :=
    fun n h1 h2 => by rw [hA1]; exact scAtomLits1_lt p _ _ rfl n h1 (sa.atoms_ok ▸ h2)
  have hwf1 : (scBaseBuild sa).res0.1.Wf := appendSubAig_wf hwf0 sa.wf hAtoms0 hbRes0
  have hwf2 : (scBaseBuild sa).res1.1.Wf := appendSubAig_wf hwf1 sa.wf hAtoms1 hbRes1
  have hA2 : (scBaseBuild sa).res1.1.A = 2 * (c.nIn + c.nReg) := (appendSubAig_A _ _ _).trans hA1
  have hSz2 : (scBaseBuild sa).res1.1.nodes.size = 2 * sa.aig.nodes.size := by
    rw [hres1, appendSubAig_size, hSz1, Nat.two_mul]
  have hr0Lt {l : UInt32} (hl : (l >>> 1).toNat < sa.aig.A + 1 + sa.aig.nodes.size) :
      ((scBaseBuild sa).res0.2 l >>> 1).toNat <
        (scBaseBuild sa).res0.1.A + 1 + (scBaseBuild sa).res0.1.nodes.size :=
    appendSubAig_remap_lt hAtoms0 hbRes0 hl
  have hr1Lt {l : UInt32} (hl : (l >>> 1).toNat < sa.aig.A + 1 + sa.aig.nodes.size) :
      ((scBaseBuild sa).res1.2 l >>> 1).toNat <
        (scBaseBuild sa).res1.1.A + 1 + (scBaseBuild sa).res1.1.nodes.size :=
    appendSubAig_remap_lt hAtoms1 hbRes1 hl
  have hExt01 : (scBaseBuild sa).g0 ≤ (scBaseBuild sa).res0.1 := appendSubAig_extends _ _ _
  have hExt12 : (scBaseBuild sa).res0.1 ≤ (scBaseBuild sa).res1.1 := appendSubAig_extends _ _ _
  have hev0_1 (ρ : Nat → Bool) {l : UInt32}
      (hl : (l >>> 1).toNat < sa.aig.A + 1 + sa.aig.nodes.size) :
      (scBaseBuild sa).res0.1.evalLit ρ ((scBaseBuild sa).res0.2 l) =
        sa.aig.evalLit (seqEnv (scDecode p ρ).1 (scDecode p ρ).2.2.1) l := by
    rw [hres0, show (appendSubAig _ _ _).1.evalLit ρ _ = _ from
      appendSubAig_evalLit hwf0 sa.wf ρ hAtoms0 hbRes0 hl]
    refine evalLit_congr_atoms (fun n h1 h2 => ?_) l; simp only [h1, h2, and_self, ↓reduceIte]
    exact sc_env0_eq_seqEnv_decode p (scBaseBuild sa).g0 rfl hb0 ρ n h1 (sa.atoms_ok ▸ h2)
  have hev1_2 (ρ : Nat → Bool) {l : UInt32}
      (hl : (l >>> 1).toNat < sa.aig.A + 1 + sa.aig.nodes.size) :
      (scBaseBuild sa).res1.1.evalLit ρ ((scBaseBuild sa).res1.2 l) =
        sa.aig.evalLit (seqEnv (scDecode p ρ).2.1 (scDecode p ρ).2.2.2) l := by
    rw [hres1, show (appendSubAig _ _ _).1.evalLit ρ _ = _ from
      appendSubAig_evalLit hwf1 sa.wf ρ hAtoms1 hbRes1 hl]
    refine evalLit_congr_atoms (fun n h1 h2 => ?_) l; simp only [h1, h2, and_self, ↓reduceIte]
    rw [Aig.evalLit_extend_node hExt01 (scAtomLits1_lt p _ 0 rfl n h1 (sa.atoms_ok ▸ h2))]
    exact sc_env1_eq_seqEnv_decode p (scBaseBuild sa).g0 rfl hb0 ρ n h1 (sa.atoms_ok ▸ h2)
  have hbG3 : 2 * ((scBaseBuild sa).res1.1.A + 1 + (scBaseBuild sa).res1.1.nodes.size + 2) <
      4294967296 := by rw [hA2, hSz2, Nat.add_assoc (2 * (c.nIn + c.nReg) + 1)]; exact hBdTail
  rcases pushGuard3_spec hExt12 hwf2 (hr0Lt sa.assumeLit_wf) (hr1Lt sa.assumeLit_wf)
    (hr0Lt sa.pubAssumeLit_wf) (hr1Lt sa.pubAssumeLit_wf) hbG3 with
    ⟨hABase, hSzBase, hwfBase, hExt2Base, hGuardLt, hGuardEv⟩
  change (scBaseBuild sa).gBase.A = _ at hABase
  change (scBaseBuild sa).gBase.nodes.size = _ at hSzBase
  change (scBaseBuild sa).gBase.Wf at hwfBase; change _ ≤ (scBaseBuild sa).gBase at hExt2Base
  change ((scBaseBuild sa).guardCore >>> 1).toNat < _ at hGuardLt
  have hExt1Base := Aig.extends_trans hExt12 hExt2Base
  refine ⟨hABase.trans hA2, by rw [hSzBase, hSz2], hwfBase, hGuardLt,
    fun l hl => ⟨AigGrind.aig_extends_lit_lt hExt1Base (hr0Lt hl),
                 AigGrind.aig_extends_lit_lt hExt2Base (hr1Lt hl)⟩,
    fun ρ => ⟨fun l hl =>
      ⟨(Aig.evalLit_extend_node hExt1Base (hr0Lt hl)).trans (hev0_1 ρ hl),
       (Aig.evalLit_extend_node hExt2Base (hr1Lt hl)).trans (hev1_2 ρ hl)⟩, ?_, fun n h1 h2 => by
      rw [Aig.evalLit_extend_node (Aig.extends_trans hExt01 hExt1Base)
        (scInvCurAtomLits_lt p _ 0 rfl n h1 h2)]
      exact sc_invCur_eq_pairStateEnv p (scBaseBuild sa).g0 rfl hb0 ρ n h1 h2⟩⟩
  have hEv := hGuardEv ρ
  change (scBaseBuild sa).gBase.evalLit ρ (scBaseBuild sa).guardCore = _ at hEv
  rw [hEv, hev0_1 ρ sa.assumeLit_wf, hev1_2 ρ sa.assumeLit_wf,
    hev0_1 ρ sa.pubAssumeLit_wf, hev1_2 ρ sa.pubAssumeLit_wf]
  simp only [Bool.and_eq_true, sa.assume_ok, sa.pubAssume_ok, and_assoc]
private theorem scRawPairs_wf {c : SeqCircuit} {p : SecPartition c} (sa : SeqAig c p)
    {r0 r1 : UInt32 → UInt32} {bound : Nat}
    (hrLt : ∀ l : UInt32, (l >>> 1).toNat < sa.aig.A + 1 + sa.aig.nodes.size →
      (r0 l >>> 1).toNat < bound ∧ (r1 l >>> 1).toNat < bound) :
    ∀ q ∈ scComparePairs sa r0 r1, (q.1 >>> 1).toNat < bound ∧ (q.2 >>> 1).toNat < bound := by
  intro q hq; dsimp only [scComparePairs] at hq
  rcases List.mem_append.mp hq with hOut | hReg
  · rcases List.mem_filterMap.mp hOut with ⟨j, _, hj⟩
    cases hObs : p.obsPO j <;>
      simp only [hObs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hj
    · cases hj
    · subst hj; exact hrLt _ (sa.outLits_wf j)
  · rcases List.mem_filterMap.mp hReg with ⟨i, _, hi⟩
    cases hPub : p.pubReg i <;>
      simp only [hPub, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hi
    · cases hi
    · subst hi; exact hrLt _ (sa.nextLits_wf i)
private theorem scRawPairs_decode_leak {c : SeqCircuit} {p : SecPartition c}
    (sa : SeqAig c p) {r0 r1 : UInt32 → UInt32} {g : Aig} (ρ : Nat → Bool)
    (hEvSub : ∀ l : UInt32, (l >>> 1).toNat < sa.aig.A + 1 + sa.aig.nodes.size →
      g.evalLit ρ (r0 l) = sa.aig.evalLit (seqEnv (scDecode p ρ).1 (scDecode p ρ).2.2.1) l ∧
      g.evalLit ρ (r1 l) = sa.aig.evalLit (seqEnv (scDecode p ρ).2.1 (scDecode p ρ).2.2.2) l)
    (hA0 : c.assume (scDecode p ρ).1 (scDecode p ρ).2.2.1)
    (hA1 : c.assume (scDecode p ρ).2.1 (scDecode p ρ).2.2.2)
    (hP0 : p.pubAssume (scDecode p ρ).1 (scDecode p ρ).2.2.1)
    (hP1 : p.pubAssume (scDecode p ρ).2.1 (scDecode p ρ).2.2.2)
    {pair : UInt32 × UInt32} (hMem : pair ∈ scComparePairs sa r0 r1)
    (hDiff : g.evalLit ρ pair.1 ≠ g.evalLit ρ pair.2) :
    LeakKind c p (scDecode p ρ).1 (scDecode p ρ).2.1 (scDecode p ρ).2.2.1 (scDecode p ρ).2.2.2 := by
  dsimp only [scComparePairs] at hMem
  rcases List.mem_append.mp hMem with hOut | hReg
  · rcases List.mem_filterMap.mp hOut with ⟨j, _, hj⟩
    by_cases hjObs : p.obsPO j = true
    · simp only [hjObs, ↓reduceIte, Option.some.injEq] at hj; subst hj
      rw [(hEvSub _ (sa.outLits_wf j)).1, (hEvSub _ (sa.outLits_wf j)).2,
        sa.out_ok _ _ j hA0 hP0, sa.out_ok _ _ j hA1 hP1] at hDiff; exact .obsOut j hjObs hDiff
    · simp only [hjObs] at hj; cases hj
  · rcases List.mem_filterMap.mp hReg with ⟨i, _, hi⟩
    by_cases hiPub : p.pubReg i = true
    · simp only [hiPub, ↓reduceIte, Option.some.injEq] at hi; subst hi
      rw [(hEvSub _ (sa.nextLits_wf i)).1, (hEvSub _ (sa.nextLits_wf i)).2,
        sa.next_ok _ _ i hA0 hP0, sa.next_ok _ _ i hA1 hP1] at hDiff
      exact .pubNextReg i hiPub hDiff
    · simp only [hiPub] at hi; cases hi
private theorem scComparePairs_mem_out {c : SeqCircuit} {p : SecPartition c} (sa : SeqAig c p)
    (r0 r1 : UInt32 → UInt32) {j : Fin c.nOut} (hj : p.obsPO j = true) :
    (r0 (sa.outLits j), r1 (sa.outLits j)) ∈ scComparePairs sa r0 r1 :=
  List.mem_append.mpr (Or.inl (List.mem_filterMap.mpr
    ⟨j, List.mem_finRange j, by simp only [hj, ↓reduceIte]⟩))
private theorem scComparePairs_mem_reg {c : SeqCircuit} {p : SecPartition c} (sa : SeqAig c p)
    (r0 r1 : UInt32 → UInt32) {i : Fin c.nReg} (hi : p.pubReg i = true) :
    (r0 (sa.nextLits i), r1 (sa.nextLits i)) ∈ scComparePairs sa r0 r1 :=
  List.mem_append.mpr (Or.inr (List.mem_filterMap.mpr
    ⟨i, List.mem_finRange i, by simp only [hi, ↓reduceIte]⟩))
/-- Well-formedness of `selfCompMiter`. -/
theorem selfCompMiter_wf {c : SeqCircuit} {p : SecPartition c} (sa : SeqAig c p)
    (hBound : 2 * scNodeBound sa 0 < 4294967296) : (selfCompMiter sa).orig.Wf := by
  rcases scBase_properties sa 0 hBound with ⟨_, _, hwfBase, hGuardCoreLt, hrLt, _⟩
  exact pushGuardedPairs_wf hwfBase hGuardCoreLt (scRawPairs_wf sa hrLt)
theorem selfCompMiter_eval {c : SeqCircuit} {p : SecPartition c}
    (sa : SeqAig c p) (hBound : 2 * scNodeBound sa 0 < 4294967296) (ρ : Nat → Bool) :
    let m := selfCompMiter sa
    let inp0 := (scDecode p ρ).1; let inp1 := (scDecode p ρ).2.1
    let s0 := (scDecode p ρ).2.2.1; let s1 := (scDecode p ρ).2.2.2
    (∀ j : Fin c.nOut, p.obsPO j = true →
      c.assume inp0 s0 → c.assume inp1 s1 → p.pubAssume inp0 s0 → p.pubAssume inp1 s1 →
      ∃ q ∈ m.outs, m.orig.evalLit ρ q.1 = c.outFn inp0 s0 j ∧
                    m.orig.evalLit ρ q.2 = c.outFn inp1 s1 j) ∧
    (∀ i : Fin c.nReg, p.pubReg i = true →
      c.assume inp0 s0 → c.assume inp1 s1 → p.pubAssume inp0 s0 → p.pubAssume inp1 s1 →
      ∃ q ∈ m.outs, m.orig.evalLit ρ q.1 = c.nextState inp0 s0 i ∧
                    m.orig.evalLit ρ q.2 = c.nextState inp1 s1 i) ∧
    (MiterCounterexample m ρ →
      c.assume inp0 s0 ∧ c.assume inp1 s1 ∧ p.pubAssume inp0 s0 ∧ p.pubAssume inp1 s1 ∧
      LeakKind c p inp0 inp1 s0 s1) := by
  rcases scBase_properties sa 0 hBound with ⟨hABase, hSzBase, hwfBase, hGuardCoreLt, hrLt, hEvBase⟩
  rcases hEvBase ρ with ⟨hEvSub, hEvGuardCore, _⟩; dsimp only [scNodeBound] at hBound
  have hRawLen := scComparePairs_length_le sa (scBaseBuild sa).res0.2 (scBaseBuild sa).res1.2
  have hbPgp : 2 * ((scBaseBuild sa).gBase.A + 1 + (scBaseBuild sa).gBase.nodes.size +
      2 * (scComparePairs sa (scBaseBuild sa).res0.2 (scBaseBuild sa).res1.2).length) <
      4294967296 := by
    rw [hABase, hSzBase, Nat.add_assoc (2 * (c.nIn + c.nReg) + 1)]
    exact two_mul_le_lt (Nat.add_le_add_left (Nat.add_le_add
      (Nat.add_le_add (Nat.le_add_right _ (2 * 0)) (by decide : 3 ≤ 6))
      (Nat.mul_le_mul_left 2 (Nat.le_trans hRawLen (Nat.le_succ (c.nOut + c.nReg))))) _) hBound
  have hPgp := pushGuardedPairs_spec hwfBase ρ hGuardCoreLt (scRawPairs_wf sa hrLt) hbPgp
  dsimp only [selfCompMiter, selfCompMiterBuild]; refine ⟨?_, ?_, ?_⟩
  · intro j hj hA0 hA1 hP0 hP1
    rcases hPgp.1 _ (scComparePairs_mem_out sa _ _ hj) with ⟨q, hqMem, hq1, hq2⟩
    have hgTrue := hEvGuardCore.mpr ⟨hA0, hA1, hP0, hP1⟩
    exact ⟨q, hqMem,
      by rw [hq1, hgTrue, Bool.true_and, (hEvSub _ (sa.outLits_wf j)).1, sa.out_ok _ _ j hA0 hP0],
      by rw [hq2, hgTrue, Bool.true_and, (hEvSub _ (sa.outLits_wf j)).2, sa.out_ok _ _ j hA1 hP1]⟩
  · intro i hi hA0 hA1 hP0 hP1
    rcases hPgp.1 _ (scComparePairs_mem_reg sa _ _ hi) with ⟨q, hqMem, hq1, hq2⟩
    have hgTrue := hEvGuardCore.mpr ⟨hA0, hA1, hP0, hP1⟩
    exact ⟨q, hqMem,
      by rw [hq1, hgTrue, Bool.true_and, (hEvSub _ (sa.nextLits_wf i)).1, sa.next_ok _ _ i hA0 hP0],
      by rw [hq2, hgTrue, Bool.true_and, (hEvSub _ (sa.nextLits_wf i)).2, sa.next_ok _ _ i hA1 hP1]⟩
  · rintro ⟨q, hqMem, hDiff⟩; rcases hPgp.2 q hqMem with ⟨pair, hMem, hq1, hq2⟩
    rw [hq1, hq2] at hDiff
    cases hg : (scBaseBuild sa).gBase.evalLit ρ (scBaseBuild sa).guardCore
    · rw [hg, Bool.false_and, Bool.false_and] at hDiff; exact absurd rfl hDiff
    · have ⟨hA0, hA1, hP0, hP1⟩ := hEvGuardCore.mp hg
      rw [hg, Bool.true_and, Bool.true_and] at hDiff
      exact ⟨hA0, hA1, hP0, hP1, scRawPairs_decode_leak sa ρ hEvSub hA0 hA1 hP0 hP1 hMem hDiff⟩
/-- Core security theorem: a single 2-valued `MiterEquiv` accept on `selfCompMiter sa`
proves `TraceNonInterference` for all unbounded traces! -/
theorem selfCompMiter_implies_traceNonInterference {c : SeqCircuit} {p : SecPartition c}
    (sa : SeqAig c p) (hBound : 2 * scNodeBound sa 0 < 4294967296)
    (hm : MiterEquiv (selfCompMiter sa)) : TraceNonInterference c p := by
  apply selfCompStep_implies_traceNonInterference
  intro inp0 inp1 s0 s1 hPI hReg hA0 hA1 hP0 hP1 _
  let ρ := scEncode inp0 inp1 s0 s1; have hEv := selfCompMiter_eval sa hBound ρ
  rw [scDecode_scEncode p inp0 inp1 s0 s1 hPI hReg] at hEv; refine ⟨?_, ?_, trivial⟩
  · intro j hj; rcases hEv.1 j hj hA0 hA1 hP0 hP1 with ⟨q, hqMem, hq1, hq2⟩
    rw [← hq1, ← hq2]; exact hm ρ q hqMem
  · intro i hi; rcases hEv.2.1 i hi hA0 hA1 hP0 hP1 with ⟨q, hqMem, hq1, hq2⟩
    rw [← hq1, ← hq2]; exact hm ρ q hqMem
/-- Constructive counterexample soundness (`Type`-valued): a `MiterCounterexample` on
`selfCompMiter sa` decodes to a concrete `SelfCompLeak` witness. -/
def selfCompMiter_cex_to_leak {c : SeqCircuit} {p : SecPartition c}
    (sa : SeqAig c p) (hBound : 2 * scNodeBound sa 0 < 4294967296)
    {ρ : Nat → Bool} (hcex : MiterCounterexample (selfCompMiter sa) ρ) : SelfCompLeak c p :=
  let h := (selfCompMiter_eval sa hBound ρ).2.2 hcex
  ⟨(scDecode p ρ).1, (scDecode p ρ).2.1, (scDecode p ρ).2.2.1, (scDecode p ρ).2.2.2,
    scDecode_pubPI_agree p ρ, scDecode_pubReg_agree p ρ,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, trivial, h.2.2.2.2⟩
/-- Counterexample soundness: a `MiterNonEquiv` witness on `selfCompMiter sa` produces a
concrete secret-dependent leak on observable outputs or public state! -/
theorem selfCompMiter_cex_implies_leak {c : SeqCircuit} {p : SecPartition c}
    (sa : SeqAig c p) (hBound : 2 * scNodeBound sa 0 < 4294967296)
    (hne : MiterNonEquiv (selfCompMiter sa)) : Nonempty (SelfCompLeak c p) :=
  let ⟨_, hcex⟩ := hne; ⟨selfCompMiter_cex_to_leak sa hBound hcex⟩
/-- Completeness of `selfCompMiter`: whenever 1-step self-composition holds on `c`,
`MiterEquiv (selfCompMiter sa)` holds for any AIG realization `sa`. -/
theorem selfCompMiter_complete {c : SeqCircuit} {p : SecPartition c}
    (sa : SeqAig c p) (hBound : 2 * scNodeBound sa 0 < 4294967296)
    (hStep : SelfCompStepHolds c p (fun _ _ => True)) : MiterEquiv (selfCompMiter sa) := by
  intro ρ q hq; apply Classical.byContradiction; intro hNeq
  have h := (selfCompMiter_eval sa hBound ρ).2.2 ⟨q, hq, hNeq⟩
  have hs := hStep _ _ _ _ (scDecode_pubPI_agree p ρ) (scDecode_pubReg_agree p ρ)
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 trivial
  cases h.2.2.2.2 with
  | obsOut j hj hDiff => exact hDiff (hs.1 j hj)
  | pubNextReg i hi hDiff => exact hDiff (hs.2.1 i hi)
/-- Counterexample completeness for `selfCompMiter`: any concrete `SelfCompLeak` induces a
`MiterCounterexample` on `selfCompMiter sa` at `scEncode leak.inp0 leak.inp1 leak.s0 leak.s1`. -/
theorem selfCompMiter_cex_of_leak {c : SeqCircuit} {p : SecPartition c}
    (sa : SeqAig c p) (hBound : 2 * scNodeBound sa 0 < 4294967296)
    (leak : SelfCompLeak c p (fun _ _ => True)) :
    MiterCounterexample (selfCompMiter sa) (scEncode leak.inp0 leak.inp1 leak.s0 leak.s1) := by
  let ρ := scEncode leak.inp0 leak.inp1 leak.s0 leak.s1
  have hEv := selfCompMiter_eval sa hBound ρ
  rw [scDecode_scEncode p _ _ _ _ leak.pubPI_agree leak.pubReg_agree] at hEv
  cases leak.leak with
  | obsOut j hj hDiff =>
    rcases hEv.1 j hj leak.assume0 leak.assume1 leak.pubAssume0 leak.pubAssume1 with ⟨q, hM, h1, h2⟩
    exact ⟨q, hM, by rw [h1, h2]; exact hDiff⟩
  | pubNextReg i hi hDiff =>
    rcases hEv.2.1 i hi leak.assume0 leak.assume1 leak.pubAssume0 leak.pubAssume1 with
      ⟨q, hM, h1, h2⟩
    exact ⟨q, hM, by rw [h1, h2]; exact hDiff⟩
private theorem pushInvMiterTail_spec {gBase gC gD : Aig}
    (hextBC : gBase ≤ gC) (hextCD : gC ≤ gD) (hwfD : gD.Wf) (ρ : Nat → Bool)
    {guardCore invCurLit invNextLit : UInt32}
    (hCoreLt : (guardCore >>> 1).toNat < gBase.A + 1 + gBase.nodes.size)
    (hCurLt : (invCurLit >>> 1).toNat < gC.A + 1 + gC.nodes.size)
    (hNextLt : (invNextLit >>> 1).toNat < gD.A + 1 + gD.nodes.size)
    {pairs : List (UInt32 × UInt32)}
    (hpWf : ∀ p ∈ pairs, (p.1 >>> 1).toNat < gBase.A + 1 + gBase.nodes.size ∧
      (p.2 >>> 1).toNat < gBase.A + 1 + gBase.nodes.size)
    (hb : 2 * (gD.A + 1 + gD.nodes.size + 1 + 2 * pairs.length) < 4294967296) :
    let gPush := gD.pushNode guardCore invCurLit; let pgp := pushGuardedPairs gPush.1 gPush.2 pairs
    let fPush := pgp.1.pushNode gPush.2 invNextLit
    let guardVal := gBase.evalLit ρ guardCore && gC.evalLit ρ invCurLit
    (∀ p ∈ pairs, ∃ q ∈ pgp.2, fPush.1.evalLit ρ q.1 = (guardVal && gBase.evalLit ρ p.1) ∧
      fPush.1.evalLit ρ q.2 = (guardVal && gBase.evalLit ρ p.2)) ∧
    (∀ q ∈ pgp.2, ∃ p ∈ pairs, fPush.1.evalLit ρ q.1 = (guardVal && gBase.evalLit ρ p.1) ∧
      fPush.1.evalLit ρ q.2 = (guardVal && gBase.evalLit ρ p.2)) ∧
    fPush.1.evalLit ρ fPush.2 = (guardVal && gD.evalLit ρ invNextLit) ∧
    fPush.1.evalLit ρ gPush.2 = guardVal := by
  let gPush := gD.pushNode guardCore invCurLit; let pgp := pushGuardedPairs gPush.1 gPush.2 pairs
  let fPush := pgp.1.pushNode gPush.2 invNextLit
  have hExtBD := Aig.extends_trans hextBC hextCD
  have hExtDG := Aig.pushNode_extends gD guardCore invCurLit
  have hExtBG := Aig.extends_trans hExtBD hExtDG
  have hExtGP := pushGuardedPairs_extends gPush.1 gPush.2 pairs
  have hExtPF := Aig.pushNode_extends pgp.1 gPush.2 invNextLit
  have hCoreD := AigGrind.aig_extends_lit_lt hExtBD hCoreLt
  have hCurD := AigGrind.aig_extends_lit_lt hextCD hCurLt
  have hwfG : gPush.1.Wf := Aig.pushNode_wf hwfD hCoreD hCurD
  have hbD := two_mul_le_lt (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)) hb
  have hgLt : (gPush.2 >>> 1).toNat < gPush.1.A + 1 + gPush.1.nodes.size := pushNode_out_lt hbD
  have hbG : 2 * (gPush.1.A + 1 + gPush.1.nodes.size + 2 * pairs.length) < 4294967296 := by
    rw [AigGrind.aig_pushNode_A, AigGrind.aig_pushNode_nodes_size, ← Nat.add_assoc (gD.A + 1)]
    exact hb
  have hRawWf : ∀ q ∈ pairs, (q.1 >>> 1).toNat < gPush.1.A + 1 + gPush.1.nodes.size ∧
      (q.2 >>> 1).toNat < gPush.1.A + 1 + gPush.1.nodes.size := fun q hq =>
    let h := hpWf q hq
    ⟨AigGrind.aig_extends_lit_lt hExtBG h.1, AigGrind.aig_extends_lit_lt hExtBG h.2⟩
  have hPgp := pushGuardedPairs_spec hwfG ρ hgLt hRawWf hbG
  have hbP : 2 * (pgp.1.A + 1 + pgp.1.nodes.size) < 4294967296 := by
    rw [pushGuardedPairs_A, pushGuardedPairs_size, ← Nat.add_assoc (gPush.1.A + 1)]; exact hbG
  have hGdVal : gPush.1.evalLit ρ gPush.2 =
      (gBase.evalLit ρ guardCore && gC.evalLit ρ invCurLit) := by
    rw [Aig.pushNode_evalLit hwfD ρ hCoreD hCurD hbD,
      Aig.evalLit_extend_node hExtBD hCoreLt, Aig.evalLit_extend_node hextCD hCurLt]
  have hLift {p q : UInt32 × UInt32}
      (hqOut : (q.1 >>> 1).toNat < pgp.1.A + 1 + pgp.1.nodes.size ∧
        (q.2 >>> 1).toNat < pgp.1.A + 1 + pgp.1.nodes.size)
      (hpB : (p.1 >>> 1).toNat < gBase.A + 1 + gBase.nodes.size ∧
        (p.2 >>> 1).toNat < gBase.A + 1 + gBase.nodes.size)
      (hEq : pgp.1.evalLit ρ q.1 = (gPush.1.evalLit ρ gPush.2 && gPush.1.evalLit ρ p.1) ∧
        pgp.1.evalLit ρ q.2 = (gPush.1.evalLit ρ gPush.2 && gPush.1.evalLit ρ p.2)) :
      fPush.1.evalLit ρ q.1 =
          ((gBase.evalLit ρ guardCore && gC.evalLit ρ invCurLit) && gBase.evalLit ρ p.1) ∧
      fPush.1.evalLit ρ q.2 =
          ((gBase.evalLit ρ guardCore && gC.evalLit ρ invCurLit) && gBase.evalLit ρ p.2) := by
    rw [Aig.evalLit_extend_node hExtPF hqOut.1, Aig.evalLit_extend_node hExtPF hqOut.2, hEq.1,
      hEq.2, hGdVal, Aig.evalLit_extend_node hExtBG hpB.1, Aig.evalLit_extend_node hExtBG hpB.2]
    exact ⟨rfl, rfl⟩
  refine ⟨fun p hp => ?_, fun q hq => ?_, ?_, ?_⟩
  · rcases hPgp.1 p hp with ⟨q, hqMem, hEq⟩
    exact ⟨q, hqMem, hLift (pushGuardedPairs_outs_lt hRawWf hgLt hbG hqMem) (hpWf p hp) hEq⟩
  · rcases hPgp.2 q hq with ⟨p, hpMem, hEq⟩
    exact ⟨p, hpMem, hLift (pushGuardedPairs_outs_lt hRawWf hgLt hbG hq) (hpWf p hpMem) hEq⟩
  · rw [Aig.pushNode_evalLit (pushGuardedPairs_wf hwfG hgLt hRawWf) ρ
        (AigGrind.aig_extends_lit_lt hExtGP hgLt)
        (AigGrind.aig_extends_lit_lt (Aig.extends_trans hExtDG hExtGP) hNextLt) hbP,
      Aig.evalLit_extend_node hExtGP hgLt, hGdVal,
      Aig.evalLit_extend_node (Aig.extends_trans hExtDG hExtGP) hNextLt]
  · rw [Aig.evalLit_extend_node (Aig.extends_trans hExtGP hExtPF) hgLt, hGdVal]
private theorem selfCompMiterWithInv_eval {c : SeqCircuit} {p : SecPartition c}
    (sa : SeqAig c p) {Inv : Bits c.nReg → Bits c.nReg → Prop} (inv : InvAig c Inv)
    (hBound : 2 * scNodeBound sa inv.aig.nodes.size < 4294967296) (ρ : Nat → Bool) :
    let m := selfCompMiterWithInv sa inv
    let inp0 := (scDecode p ρ).1; let inp1 := (scDecode p ρ).2.1
    let s0 := (scDecode p ρ).2.2.1; let s1 := (scDecode p ρ).2.2.2
    (∀ j : Fin c.nOut, p.obsPO j = true →
      c.assume inp0 s0 → c.assume inp1 s1 → p.pubAssume inp0 s0 → p.pubAssume inp1 s1 → Inv s0 s1 →
      ∃ q ∈ m.outs, m.orig.evalLit ρ q.1 = c.outFn inp0 s0 j ∧
                    m.orig.evalLit ρ q.2 = c.outFn inp1 s1 j) ∧
    (∀ i : Fin c.nReg, p.pubReg i = true →
      c.assume inp0 s0 → c.assume inp1 s1 → p.pubAssume inp0 s0 → p.pubAssume inp1 s1 → Inv s0 s1 →
      ∃ q ∈ m.outs, m.orig.evalLit ρ q.1 = c.nextState inp0 s0 i ∧
                    m.orig.evalLit ρ q.2 = c.nextState inp1 s1 i) ∧
    (c.assume inp0 s0 → c.assume inp1 s1 → p.pubAssume inp0 s0 → p.pubAssume inp1 s1 → Inv s0 s1 →
      ∃ q ∈ m.outs,
        (m.orig.evalLit ρ q.1 = true ↔ Inv (c.nextState inp0 s0) (c.nextState inp1 s1)) ∧
        m.orig.evalLit ρ q.2 = true) ∧
    (MiterCounterexample m ρ →
      c.assume inp0 s0 ∧ c.assume inp1 s1 ∧ p.pubAssume inp0 s0 ∧ p.pubAssume inp1 s1 ∧
      Inv s0 s1 ∧ LeakOrInvKind c p Inv inp0 inp1 s0 s1) := by
  rcases scBase_properties sa inv.aig.nodes.size hBound with
    ⟨hABase, hSzBase, hwfBase, hGuardCoreLt, hrLt, hEvBase⟩
  rcases hEvBase ρ with ⟨hEvSub, hEvGuardCore, hEvInvCurAtom⟩
  dsimp only [selfCompMiterWithInv, selfCompMiterBuild]; dsimp only [scNodeBound] at hBound
  generalize scBaseBuild sa = b at *
  let cRes := appendSubAig b.gBase inv.aig (scInvCurAtomLits p)
  have hAC : cRes.1.A = 2 * (c.nIn + c.nReg) := (appendSubAig_A _ _ _).trans hABase
  have hSzC : cRes.1.nodes.size = 2 * sa.aig.nodes.size + 3 + inv.aig.nodes.size := by
    rw [appendSubAig_size, hSzBase]
  have hInvCurAtoms : ∀ n, 1 ≤ n → n ≤ inv.aig.A →
      (scInvCurAtomLits p n >>> 1).toNat < b.gBase.A + 1 + b.gBase.nodes.size := fun n h1 h2 => by
    rw [hABase]; exact scInvCurAtomLits_lt p _ _ rfl n h1 (inv.atoms_ok ▸ h2)
  have hbBaseInv : 2 * (2 * (c.nIn + c.nReg) + 1 +
      (2 * sa.aig.nodes.size + 3 + 2 * inv.aig.nodes.size + 1 +
        2 * (scComparePairs sa b.res0.2 b.res1.2).length)) < 4294967296 :=
    two_mul_le_lt (Nat.add_le_add_left (by
      rw [Nat.add_right_comm (2 * sa.aig.nodes.size) 3 (2 * inv.aig.nodes.size),
        Nat.add_assoc (2 * sa.aig.nodes.size + 2 * inv.aig.nodes.size)]
      exact Nat.add_le_add (Nat.add_le_add_left (by decide : 4 ≤ 6) _)
        (Nat.mul_le_mul_left 2
          (Nat.le_trans (scComparePairs_length_le sa b.res0.2 b.res1.2) (Nat.le_succ _)))) _) hBound
  have hbC : 2 * (b.gBase.A + 1 + b.gBase.nodes.size + inv.aig.nodes.size) < 4294967296 := by
    rw [hABase, hSzBase, Nat.add_assoc (2 * (c.nIn + c.nReg) + 1)]
    exact two_mul_le_lt (Nat.add_le_add_left (Nat.le_trans
      (Nat.add_le_add_left (le_two_mul_self _) _)
      (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))) _) hbBaseInv
  have hwfC := appendSubAig_wf hwfBase inv.wf hInvCurAtoms hbC
  let invNextMap := scInvNextAtomLits (fun i => b.res0.2 (sa.nextLits i))
    (fun i => b.res1.2 (sa.nextLits i))
  have hExtBC : b.gBase ≤ cRes.1 := appendSubAig_extends _ _ _
  have hInvNextAtoms : ∀ n, 1 ≤ n → n ≤ inv.aig.A →
      (invNextMap n >>> 1).toNat < cRes.1.A + 1 + cRes.1.nodes.size := fun n h1 h2 => by
    rw [inv.atoms_ok] at h2; dsimp only [invNextMap, scInvNextAtomLits]
    by_cases hn1 : 1 ≤ n ∧ n ≤ c.nReg
    · rw [dite_eq_left hn1]
      exact AigGrind.aig_extends_lit_lt hExtBC
        (hrLt _ (sa.nextLits_wf ⟨n - 1, sub_one_lt hn1.1 hn1.2⟩)).1
    · have hn2 : c.nReg + 1 ≤ n ∧ n ≤ c.nReg + c.nReg :=
        ⟨Nat.lt_of_not_ge (fun h => hn1 ⟨h1, h⟩), h2⟩
      rw [dite_eq_right hn1, dite_eq_left hn2]
      exact AigGrind.aig_extends_lit_lt hExtBC
        (hrLt _ (sa.nextLits_wf ⟨n - c.nReg - 1, sub_sub_one_lt hn2.1 hn2.2⟩)).2
  let dRes := appendSubAig cRes.1 inv.aig invNextMap
  have hAD : dRes.1.A = 2 * (c.nIn + c.nReg) := (appendSubAig_A _ _ _).trans hAC
  have hSzD : dRes.1.nodes.size = 2 * sa.aig.nodes.size + 3 + 2 * inv.aig.nodes.size := by
    rw [appendSubAig_size, hSzC, Nat.add_assoc, ← Nat.two_mul]
  have hbD0 : 2 * (cRes.1.A + 1 + cRes.1.nodes.size + inv.aig.nodes.size) < 4294967296 := by
    rw [hAC, hSzC, Nat.add_assoc (2 * (c.nIn + c.nReg) + 1),
      Nat.add_assoc (2 * sa.aig.nodes.size + 3), ← Nat.two_mul]
    exact two_mul_le_lt (Nat.add_le_add_left
      (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)) _) hbBaseInv
  have hwfD := appendSubAig_wf hwfC inv.wf hInvNextAtoms hbD0
  have hInvCurEval : cRes.1.evalLit ρ (cRes.2 inv.invLit) = true ↔
      Inv (scDecode p ρ).2.2.1 (scDecode p ρ).2.2.2 := by
    rw [show cRes.1.evalLit ρ (cRes.2 inv.invLit) = _ from
      appendSubAig_evalLit hwfBase inv.wf ρ hInvCurAtoms hbC inv.invLit_wf]
    rw [evalLit_congr_atoms (ρ2 := pairStateEnv (scDecode p ρ).2.2.1 (scDecode p ρ).2.2.2)
      (fun n h1 h2 => by
        simp only [h1, h2, and_self, ↓reduceIte]; exact hEvInvCurAtom n h1 (inv.atoms_ok ▸ h2))
      inv.invLit, inv.inv_ok]
  have hGuardVal : (b.gBase.evalLit ρ b.guardCore && cRes.1.evalLit ρ (cRes.2 inv.invLit)) = true ↔
      c.assume (scDecode p ρ).1 (scDecode p ρ).2.2.1 ∧
      c.assume (scDecode p ρ).2.1 (scDecode p ρ).2.2.2 ∧
      p.pubAssume (scDecode p ρ).1 (scDecode p ρ).2.2.1 ∧
      p.pubAssume (scDecode p ρ).2.1 (scDecode p ρ).2.2.2 ∧
      Inv (scDecode p ρ).2.2.1 (scDecode p ρ).2.2.2 := by
    rw [Bool.and_eq_true, hEvGuardCore, hInvCurEval]; simp only [and_assoc]
  have hInvNextEval (hA0 : c.assume (scDecode p ρ).1 (scDecode p ρ).2.2.1)
      (hA1 : c.assume (scDecode p ρ).2.1 (scDecode p ρ).2.2.2)
      (hP0 : p.pubAssume (scDecode p ρ).1 (scDecode p ρ).2.2.1)
      (hP1 : p.pubAssume (scDecode p ρ).2.1 (scDecode p ρ).2.2.2) :
      dRes.1.evalLit ρ (dRes.2 inv.invLit) = true ↔
        Inv (c.nextState (scDecode p ρ).1 (scDecode p ρ).2.2.1)
            (c.nextState (scDecode p ρ).2.1 (scDecode p ρ).2.2.2) := by
    rw [show dRes.1.evalLit ρ (dRes.2 inv.invLit) = _ from
      appendSubAig_evalLit hwfC inv.wf ρ hInvNextAtoms hbD0 inv.invLit_wf,
      evalLit_congr_atoms (ρ2 := pairStateEnv (c.nextState (scDecode p ρ).1 (scDecode p ρ).2.2.1)
        (c.nextState (scDecode p ρ).2.1 (scDecode p ρ).2.2.2)) (fun n h1 h2 => by
        simp only [h1, h2, and_self, ↓reduceIte]; rw [inv.atoms_ok] at h2
        dsimp only [invNextMap, scInvNextAtomLits, pairStateEnv]
        by_cases hn1 : 1 ≤ n ∧ n ≤ c.nReg
        · rw [dite_eq_left hn1, dite_eq_left hn1, Aig.evalLit_extend_node hExtBC
              (hrLt _ (sa.nextLits_wf ⟨n - 1, sub_one_lt hn1.1 hn1.2⟩)).1,
            (hEvSub _ (sa.nextLits_wf ⟨n - 1, sub_one_lt hn1.1 hn1.2⟩)).1, sa.next_ok _ _ _ hA0 hP0]
        · have hn2 : c.nReg + 1 ≤ n ∧ n ≤ c.nReg + c.nReg :=
            ⟨Nat.lt_of_not_ge (fun h => hn1 ⟨h1, h⟩), h2⟩
          rw [dite_eq_right hn1, dite_eq_right hn1, dite_eq_left hn2, dite_eq_left hn2,
            Aig.evalLit_extend_node hExtBC
              (hrLt _ (sa.nextLits_wf ⟨n - c.nReg - 1, sub_sub_one_lt hn2.1 hn2.2⟩)).2,
            (hEvSub _ (sa.nextLits_wf ⟨n - c.nReg - 1, sub_sub_one_lt hn2.1 hn2.2⟩)).2,
            sa.next_ok _ _ _ hA1 hP1]) inv.invLit, inv.inv_ok]
  have hbTail : 2 * (dRes.1.A + 1 + dRes.1.nodes.size + 1 +
      2 * (scComparePairs sa b.res0.2 b.res1.2).length) < 4294967296 := by
    rw [hAD, hSzD, Nat.add_assoc (2 * (c.nIn + c.nReg) + 1),
      Nat.add_assoc (2 * (c.nIn + c.nReg) + 1)]; exact hbBaseInv
  rcases pushInvMiterTail_spec hExtBC (appendSubAig_extends _ _ _) hwfD ρ hGuardCoreLt
    (appendSubAig_remap_lt hInvCurAtoms hbC inv.invLit_wf)
    (appendSubAig_remap_lt hInvNextAtoms hbD0 inv.invLit_wf)
    (scRawPairs_wf sa hrLt) hbTail with ⟨hFwd, hBwd, hEvInvOut, hEvGuardOut⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj hA0 hA1 hP0 hP1 hInv
    rcases hFwd _ (scComparePairs_mem_out sa _ _ hj) with ⟨q, hM, h1, h2⟩
    have hg := hGuardVal.mpr ⟨hA0, hA1, hP0, hP1, hInv⟩
    exact ⟨q, List.mem_append.mpr (Or.inl hM),
      by rw [h1, hg, Bool.true_and, (hEvSub _ (sa.outLits_wf j)).1, sa.out_ok _ _ j hA0 hP0],
      by rw [h2, hg, Bool.true_and, (hEvSub _ (sa.outLits_wf j)).2, sa.out_ok _ _ j hA1 hP1]⟩
  · intro i hi hA0 hA1 hP0 hP1 hInv
    rcases hFwd _ (scComparePairs_mem_reg sa _ _ hi) with ⟨q, hM, h1, h2⟩
    have hg := hGuardVal.mpr ⟨hA0, hA1, hP0, hP1, hInv⟩
    exact ⟨q, List.mem_append.mpr (Or.inl hM),
      by rw [h1, hg, Bool.true_and, (hEvSub _ (sa.nextLits_wf i)).1, sa.next_ok _ _ i hA0 hP0],
      by rw [h2, hg, Bool.true_and, (hEvSub _ (sa.nextLits_wf i)).2, sa.next_ok _ _ i hA1 hP1]⟩
  · intro hA0 hA1 hP0 hP1 hInv
    have hg := hGuardVal.mpr ⟨hA0, hA1, hP0, hP1, hInv⟩
    refine ⟨_, List.mem_append.mpr (Or.inr List.mem_cons_self), ?_, by rw [hEvGuardOut, hg]⟩
    rw [hEvInvOut, hg, Bool.true_and]; exact hInvNextEval hA0 hA1 hP0 hP1
  · rintro ⟨q, hqMem, hDiff⟩; rcases List.mem_append.mp hqMem with hqBase | hqInv
    · rcases hBwd q hqBase with ⟨pair, hMem, hq1, hq2⟩
      change _ ≠ _ at hDiff; rw [hq1, hq2] at hDiff
      cases hg : (b.gBase.evalLit ρ b.guardCore && cRes.1.evalLit ρ (cRes.2 inv.invLit))
      · rw [hg, Bool.false_and, Bool.false_and] at hDiff; exact absurd rfl hDiff
      · have ⟨hA0, hA1, hP0, hP1, hInv⟩ := hGuardVal.mp hg
        rw [hg, Bool.true_and, Bool.true_and] at hDiff
        exact ⟨hA0, hA1, hP0, hP1, hInv,
          .leak (scRawPairs_decode_leak sa ρ hEvSub hA0 hA1 hP0 hP1 hMem hDiff)⟩
    · simp only [List.mem_singleton] at hqInv; subst hqInv
      change _ ≠ _ at hDiff; rw [hEvInvOut, hEvGuardOut] at hDiff
      cases hg : (b.gBase.evalLit ρ b.guardCore && cRes.1.evalLit ρ (cRes.2 inv.invLit))
      · rw [hg, Bool.false_and] at hDiff; exact absurd rfl hDiff
      · have ⟨hA0, hA1, hP0, hP1, hInv⟩ := hGuardVal.mp hg
        rw [hg, Bool.true_and] at hDiff
        exact ⟨hA0, hA1, hP0, hP1, hInv,
          .invViolated fun hN => hDiff ((hInvNextEval hA0 hA1 hP0 hP1).mpr hN)⟩

/-- Generalized security theorem with inductive invariant `Inv` checked jointly as an extra
compare point: a single `MiterEquiv` accept on `selfCompMiterWithInv sa inv` proves
`TraceNonInterferenceWithInv c p Inv` for all unbounded traces! -/
theorem selfCompMiter_with_invariant {c : SeqCircuit} {p : SecPartition c}
    (sa : SeqAig c p) {Inv : Bits c.nReg → Bits c.nReg → Prop} (inv : InvAig c Inv)
    (hBound : 2 * scNodeBound sa inv.aig.nodes.size < 4294967296)
    (hm : MiterEquiv (selfCompMiterWithInv sa inv)) : TraceNonInterferenceWithInv c p Inv := by
  apply selfCompStep_with_invariant Inv
  intro inp0 inp1 s0 s1 hPI hReg hA0 hA1 hP0 hP1 hInv
  let ρ := scEncode inp0 inp1 s0 s1; have hEv := selfCompMiterWithInv_eval sa inv hBound ρ
  rw [scDecode_scEncode p inp0 inp1 s0 s1 hPI hReg] at hEv; refine ⟨?_, ?_, ?_⟩
  · intro j hj; rcases hEv.1 j hj hA0 hA1 hP0 hP1 hInv with ⟨q, hqMem, hq1, hq2⟩
    rw [← hq1, ← hq2]; exact hm ρ q hqMem
  · intro i hi; rcases hEv.2.1 i hi hA0 hA1 hP0 hP1 hInv with ⟨q, hqMem, hq1, hq2⟩
    rw [← hq1, ← hq2]; exact hm ρ q hqMem
  · rcases hEv.2.2.1 hA0 hA1 hP0 hP1 hInv with ⟨q, hqMem, hq1, hq2⟩
    rw [← hq1, hm ρ q hqMem]; exact hq2
/-- Counterexample soundness for `selfCompMiterWithInv`: a `MiterNonEquiv` witness
produces a concrete `SelfCompLeakWithInv` witness (either a leak or an invariant breach). -/
theorem selfCompMiterWithInv_cex_implies_leak {c : SeqCircuit} {p : SecPartition c}
    (sa : SeqAig c p) {Inv : Bits c.nReg → Bits c.nReg → Prop} (inv : InvAig c Inv)
    (hBound : 2 * scNodeBound sa inv.aig.nodes.size < 4294967296)
    (hne : MiterNonEquiv (selfCompMiterWithInv sa inv)) :
    Nonempty (SelfCompLeakWithInv c p Inv) :=
  let ⟨ρ, hcex⟩ := hne; let h := (selfCompMiterWithInv_eval sa inv hBound ρ).2.2.2 hcex
  ⟨⟨(scDecode p ρ).1, (scDecode p ρ).2.1, (scDecode p ρ).2.2.1, (scDecode p ρ).2.2.2,
    scDecode_pubPI_agree p ρ, scDecode_pubReg_agree p ρ,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩
/-- Completeness of `selfCompMiterWithInv`: whenever 1-step self-composition with invariant `Inv`
holds on `c`, `MiterEquiv (selfCompMiterWithInv sa inv)` holds. -/
theorem selfCompMiterWithInv_complete {c : SeqCircuit} {p : SecPartition c}
    (sa : SeqAig c p) {Inv : Bits c.nReg → Bits c.nReg → Prop} (inv : InvAig c Inv)
    (hBound : 2 * scNodeBound sa inv.aig.nodes.size < 4294967296)
    (hStep : SelfCompStepHolds c p Inv) : MiterEquiv (selfCompMiterWithInv sa inv) := by
  intro ρ q hq; apply Classical.byContradiction; intro hNeq
  have h := (selfCompMiterWithInv_eval sa inv hBound ρ).2.2.2 ⟨q, hq, hNeq⟩
  have hs := hStep _ _ _ _ (scDecode_pubPI_agree p ρ) (scDecode_pubReg_agree p ρ)
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
  cases h.2.2.2.2.2 with
  | leak lk =>
    cases lk with
    | obsOut j hj hDiff => exact hDiff (hs.1 j hj)
    | pubNextReg i hi hDiff => exact hDiff (hs.2.1 i hi)
  | invViolated hNotInv => exact hNotInv hs.2.2

end

end LeanQbe.T.Examples.Cec.Seq
