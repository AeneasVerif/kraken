/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter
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

@[expose] public section

/-! ## 1. Single-Copy Circuit AIG & 2-Copy Invariant AIG Interfaces -/

/-- Canonical atom assignment for a single-copy `SeqAig`: atoms `1..nIn` carry
primary inputs and atoms `nIn+1..nIn+nReg` carry state registers. -/
def seqEnv {c : SeqCircuit} (inp : Bits c.nIn) (st : Bits c.nReg) (n : Nat) : Bool :=
  if h1 : 1 ≤ n ∧ n ≤ c.nIn then
    inp ⟨n - 1, by omega⟩
  else if h2 : c.nIn + 1 ≤ n ∧ n ≤ c.nIn + c.nReg then
    st ⟨n - c.nIn - 1, by omega⟩
  else
    false

/-- Canonical atom assignment for a 2-copy state invariant AIG (`1..nReg` for `s0`,
`nReg+1..2*nReg` for `s1`). -/
def pairStateEnv {nReg : Nat} (s0 s1 : Bits nReg) (n : Nat) : Bool :=
  if h1 : 1 ≤ n ∧ n ≤ nReg then
    s0 ⟨n - 1, by omega⟩
  else if h2 : nReg + 1 ≤ n ∧ n ≤ nReg + nReg then
    s1 ⟨n - nReg - 1, by omega⟩
  else
    false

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
  out_ok : ∀ inp st j,
    c.assume inp st → p.pubAssume inp st →
    aig.evalLit (seqEnv inp st) (outLits j) = c.outFn inp st j
  next_ok : ∀ inp st i,
    c.assume inp st → p.pubAssume inp st →
    aig.evalLit (seqEnv inp st) (nextLits i) = c.nextState inp st i
  assume_ok : ∀ inp st,
    aig.evalLit (seqEnv inp st) assumeLit = true ↔ c.assume inp st
  pubAssume_ok : ∀ inp st,
    aig.evalLit (seqEnv inp st) pubAssumeLit = true ↔ p.pubAssume inp st

/-- Pure-AIG representation of a 2-copy state invariant `Inv : Bits c.nReg → Bits c.nReg → Prop`. -/
structure InvAig (c : SeqCircuit) (Inv : Bits c.nReg → Bits c.nReg → Prop) where
  aig : Aig
  wf : aig.Wf
  atoms_ok : aig.A = c.nReg + c.nReg
  invLit : UInt32
  invLit_wf : (invLit >>> 1).toNat < aig.A + 1 + aig.nodes.size
  inv_ok : ∀ s0 s1,
    aig.evalLit (pairStateEnv s0 s1) invLit = true ↔ Inv s0 s1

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
    if p.pubPI ⟨n - 1, by omega⟩ then UInt32.ofNat (2 * n)
    else UInt32.ofNat (2 * (A1 + n))
  else if h2 : c.nIn + 1 ≤ n ∧ n ≤ A1 then
    if p.pubReg ⟨n - c.nIn - 1, by omega⟩ then UInt32.ofNat (2 * n)
    else UInt32.ofNat (2 * (A1 + n))
  else 0

/-- Current-state atom-literal map for a 2-copy `InvAig`. -/
def scInvCurAtomLits {c : SeqCircuit} (p : SecPartition c) (n : Nat) : UInt32 :=
  let A1 := c.nIn + c.nReg
  if _h1 : 1 ≤ n ∧ n ≤ c.nReg then
    UInt32.ofNat (2 * (c.nIn + n))
  else if _h2 : c.nReg + 1 ≤ n ∧ n ≤ c.nReg + c.nReg then
    let r := n - c.nReg - 1
    if p.pubReg ⟨r, by omega⟩ then UInt32.ofNat (2 * (c.nIn + 1 + r))
    else UInt32.ofNat (2 * (A1 + c.nIn + 1 + r))
  else 0

/-- Next-state literal map for a 2-copy `InvAig`. -/
def scInvNextAtomLits {c : SeqCircuit} (nextLits0 nextLits1 : Fin c.nReg → UInt32)
    (n : Nat) : UInt32 :=
  if h1 : 1 ≤ n ∧ n ≤ c.nReg then
    nextLits0 ⟨n - 1, by omega⟩
  else if h2 : c.nReg + 1 ≤ n ∧ n ≤ c.nReg + c.nReg then
    nextLits1 ⟨n - c.nReg - 1, by omega⟩
  else 0

/-- Observable output and public next-state compare-point literal pairs extracted from
both self-composed copies. -/
def scComparePairs {c : SeqCircuit} {p : SecPartition c} (sa : SeqAig c p)
    (remap0 remap1 : UInt32 → UInt32) : List (UInt32 × UInt32) :=
  let outPairs :=
    (List.finRange c.nOut).filterMap fun j =>
      if p.obsPO j then
        some (remap0 (sa.outLits j), remap1 (sa.outLits j))
      else none
  let regPairs :=
    (List.finRange c.nReg).filterMap fun i =>
      if p.pubReg i then
        some (remap0 (sa.nextLits i), remap1 (sa.nextLits i))
      else none
  outPairs ++ regPairs

/-- Total node budget upper bound for `selfCompMiter` / `selfCompMiterWithInv`. -/
def scNodeBound {c : SeqCircuit} {p : SecPartition c} (sa : SeqAig c p)
    (invNodes : Nat := 0) : Nat :=
  let A1 := c.nIn + c.nReg
  2 * A1 + 1 + (2 * sa.aig.nodes.size + 2 * invNodes + 6 +
    2 * (c.nOut + c.nReg + 1))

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
def scBaseBuild {c : SeqCircuit} {p : SecPartition c} (sa : SeqAig c p) :
    ScBaseResult :=
  let A1 := c.nIn + c.nReg
  let g0 : Aig := { A := 2 * A1, nodes := #[] }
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
  let b := scBaseBuild sa
  let rawPairs := scComparePairs sa b.res0.2 b.res1.2
  match ia with
  | none =>
    let (gOut, outs) := pushGuardedPairs b.gBase b.guardCore rawPairs
    (⟨gOut, outs⟩, b.guardCore, none)
  | some inv =>
    let (gC, remapInvCur) := appendSubAig b.gBase inv.aig (scInvCurAtomLits p)
    let (gD, remapInvNext) := appendSubAig gC inv.aig
      (scInvNextAtomLits (fun i => b.res0.2 (sa.nextLits i))
                         (fun i => b.res1.2 (sa.nextLits i)))
    let invCurLit := remapInvCur inv.invLit
    let invNextLit := remapInvNext inv.invLit
    let (gG, guardLit) := gD.pushNode b.guardCore invCurLit
    let (gOut, outsBase) := pushGuardedPairs gG guardLit rawPairs
    let (gFinal, invOutL) := gOut.pushNode guardLit invNextLit
    let invPair := (invOutL, guardLit)
    (⟨gFinal, outsBase ++ [invPair]⟩, guardLit, some invPair)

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
def scEncode {c : SeqCircuit} (inp0 inp1 : Bits c.nIn) (s0 s1 : Bits c.nReg)
    (n : Nat) : Bool :=
  let A1 := c.nIn + c.nReg
  if h1 : 1 ≤ n ∧ n ≤ c.nIn then
    inp0 ⟨n - 1, by omega⟩
  else if h2 : c.nIn + 1 ≤ n ∧ n ≤ A1 then
    s0 ⟨n - c.nIn - 1, by omega⟩
  else if h3 : A1 + 1 ≤ n ∧ n ≤ A1 + c.nIn then
    inp1 ⟨n - A1 - 1, by omega⟩
  else if h4 : A1 + c.nIn + 1 ≤ n ∧ n ≤ A1 + A1 then
    s1 ⟨n - A1 - c.nIn - 1, by omega⟩
  else
    false

/-- Decode an arbitrary AIG atom assignment `ρ : Nat → Bool` into two circuit steps
`(inp0, inp1, s0, s1)` guaranteed to agree on `pubPI` and `pubReg`. -/
def scDecode {c : SeqCircuit} (p : SecPartition c) (ρ : Nat → Bool) :
    Bits c.nIn × Bits c.nIn × Bits c.nReg × Bits c.nReg :=
  let A1 := c.nIn + c.nReg
  let inp0 : Bits c.nIn := fun i => ρ (1 + i.val)
  let s0 : Bits c.nReg := fun r => ρ (c.nIn + 1 + r.val)
  let inp1 : Bits c.nIn := fun i =>
    if p.pubPI i then ρ (1 + i.val) else ρ (A1 + 1 + i.val)
  let s1 : Bits c.nReg := fun r =>
    if p.pubReg r then ρ (c.nIn + 1 + r.val) else ρ (A1 + c.nIn + 1 + r.val)
  (inp0, inp1, s0, s1)

theorem scDecode_pubPI_agree {c : SeqCircuit} (p : SecPartition c) (ρ : Nat → Bool) :
    AgreeOn p.pubPI (scDecode p ρ).1 (scDecode p ρ).2.1 := by
  intro i hi
  simp [scDecode, hi]

theorem scDecode_pubReg_agree {c : SeqCircuit} (p : SecPartition c) (ρ : Nat → Bool) :
    AgreeOn p.pubReg (scDecode p ρ).2.2.1 (scDecode p ρ).2.2.2 := by
  intro r hr
  simp [scDecode, hr]

theorem scDecode_scEncode {c : SeqCircuit} (p : SecPartition c)
    (inp0 inp1 : Bits c.nIn) (s0 s1 : Bits c.nReg)
    (hPI : AgreeOn p.pubPI inp0 inp1) (hReg : AgreeOn p.pubReg s0 s1) :
    scDecode p (scEncode inp0 inp1 s0 s1) = (inp0, inp1, s0, s1) := by
  dsimp only [scDecode]
  let A1 := c.nIn + c.nReg
  have hIn0 : (fun i : Fin c.nIn => scEncode inp0 inp1 s0 s1 (1 + i.val)) = inp0 := by
    funext i
    have h1 : 1 ≤ 1 + i.val ∧ 1 + i.val ≤ c.nIn := ⟨by omega, by omega⟩
    dsimp only [scEncode]; rw [dite_eq_left h1]
    congr 1; exact Fin.ext (by dsimp; omega)
  have hS0 : (fun r : Fin c.nReg => scEncode inp0 inp1 s0 s1 (c.nIn + 1 + r.val)) = s0 := by
    funext r
    have hn1 : ¬ (1 ≤ c.nIn + 1 + r.val ∧ c.nIn + 1 + r.val ≤ c.nIn) := by omega
    have h2 : c.nIn + 1 ≤ c.nIn + 1 + r.val ∧ c.nIn + 1 + r.val ≤ c.nIn + c.nReg := by omega
    dsimp only [scEncode]; rw [dite_eq_right hn1, dite_eq_left h2]
    congr 1; exact Fin.ext (by dsimp; omega)
  have hIn1 : (fun i : Fin c.nIn =>
      if p.pubPI i then scEncode inp0 inp1 s0 s1 (1 + i.val)
      else scEncode inp0 inp1 s0 s1 (A1 + 1 + i.val)) = inp1 := by
    funext i
    by_cases hp : p.pubPI i = true
    · rw [ite_eq_left hp]
      have h1 : 1 ≤ 1 + i.val ∧ 1 + i.val ≤ c.nIn := ⟨by omega, by omega⟩
      dsimp only [scEncode]; rw [dite_eq_left h1]
      have heq : inp0 ⟨1 + i.val - 1, by omega⟩ = inp0 i := by
        congr 1; exact Fin.ext (by dsimp; omega)
      rw [heq]; exact hPI i hp
    · rw [ite_eq_right hp]
      have hn1 : ¬ (1 ≤ A1 + 1 + i.val ∧ A1 + 1 + i.val ≤ c.nIn) := by omega
      have hn2 : ¬ (c.nIn + 1 ≤ A1 + 1 + i.val ∧ A1 + 1 + i.val ≤ A1) := by omega
      have h3 : A1 + 1 ≤ A1 + 1 + i.val ∧ A1 + 1 + i.val ≤ A1 + c.nIn := by omega
      dsimp only [scEncode]; rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_left h3]
      congr 1; exact Fin.ext (by dsimp [A1]; omega)
  have hS1 : (fun r : Fin c.nReg =>
      if p.pubReg r then scEncode inp0 inp1 s0 s1 (c.nIn + 1 + r.val)
      else scEncode inp0 inp1 s0 s1 (A1 + c.nIn + 1 + r.val)) = s1 := by
    funext r
    by_cases hp : p.pubReg r = true
    · rw [ite_eq_left hp]
      have hn1 : ¬ (1 ≤ c.nIn + 1 + r.val ∧ c.nIn + 1 + r.val ≤ c.nIn) := by omega
      have h2 : c.nIn + 1 ≤ c.nIn + 1 + r.val ∧ c.nIn + 1 + r.val ≤ c.nIn + c.nReg := by omega
      dsimp only [scEncode]; rw [dite_eq_right hn1, dite_eq_left h2]
      have heq : s0 ⟨c.nIn + 1 + r.val - c.nIn - 1, by omega⟩ = s0 r := by
        congr 1; exact Fin.ext (by dsimp; omega)
      rw [heq]; exact hReg r hp
    · rw [ite_eq_right hp]
      have hn1 : ¬ (1 ≤ A1 + c.nIn + 1 + r.val ∧ A1 + c.nIn + 1 + r.val ≤ c.nIn) := by omega
      have hn2 : ¬ (c.nIn + 1 ≤ A1 + c.nIn + 1 + r.val ∧
          A1 + c.nIn + 1 + r.val ≤ A1) := by omega
      have hn3 : ¬ (A1 + 1 ≤ A1 + c.nIn + 1 + r.val ∧
          A1 + c.nIn + 1 + r.val ≤ A1 + c.nIn) := by omega
      have h4 : A1 + c.nIn + 1 ≤ A1 + c.nIn + 1 + r.val ∧
          A1 + c.nIn + 1 + r.val ≤ A1 + A1 := by omega
      dsimp only [scEncode]
      rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_right hn3, dite_eq_left h4]
      congr 1; exact Fin.ext (by dsimp [A1]; omega)
  rw [hIn0, hS0, hIn1, hS1]

/-! ## 4. Soundness & Counterexample Completeness Proofs -/

private theorem scComparePairs_length_le {c : SeqCircuit} {p : SecPartition c}
    (sa : SeqAig c p) (r0 r1 : UInt32 → UInt32) :
    (scComparePairs sa r0 r1).length ≤ c.nOut + c.nReg := by
  have hfm : ∀ {α β : Type} (l : List α) (f : α → Option β),
      (l.filterMap f).length ≤ l.length := by
    intro α β l f
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filterMap_cons, List.length_cons]
      cases f x <;> simp <;> omega
  dsimp only [scComparePairs]
  rw [List.length_append]
  have h1 := hfm (List.finRange c.nOut)
    (fun j => if p.obsPO j then some (r0 (sa.outLits j), r1 (sa.outLits j)) else none)
  have h2 := hfm (List.finRange c.nReg)
    (fun i => if p.pubReg i then some (r0 (sa.nextLits i), r1 (sa.nextLits i)) else none)
  rw [List.length_finRange] at h1 h2
  omega

private theorem scAtomLits0_lt {c : SeqCircuit} (A : Nat)
    (hA : A = 2 * (c.nIn + c.nReg)) (hB : 2 * (A + 1) < 4294967296)
    (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ c.nIn + c.nReg) :
    (scAtomLits0 c.nIn c.nReg n >>> 1).toNat < A + 1 := by
  simp only [scAtomLits0, h1, h2, and_self, ↓reduceIte]
  rw [lsr1_u32_two_mul_lt (by omega : n < A + 1) hB]
  omega

private theorem scAtomLits1_lt {c : SeqCircuit} (p : SecPartition c) (A N : Nat)
    (hA : A = 2 * (c.nIn + c.nReg)) (hB : 2 * (A + 1) < 4294967296)
    (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ c.nIn + c.nReg) :
    (scAtomLits1 p n >>> 1).toNat < A + 1 + N := by
  dsimp only [scAtomLits1]
  by_cases hn1 : 1 ≤ n ∧ n ≤ c.nIn
  · rw [dite_eq_left hn1]
    by_cases hp : p.pubPI ⟨n - 1, by omega⟩ = true
    · rw [ite_eq_left hp, lsr1_u32_two_mul_lt (by omega : n < A + 1) hB]; omega
    · rw [ite_eq_right hp, lsr1_u32_two_mul_lt (by omega : c.nIn + c.nReg + n < A + 1) hB]; omega
  · have hn2 : c.nIn + 1 ≤ n ∧ n ≤ c.nIn + c.nReg := by omega
    rw [dite_eq_right hn1, dite_eq_left hn2]
    by_cases hp : p.pubReg ⟨n - c.nIn - 1, by omega⟩ = true
    · rw [ite_eq_left hp, lsr1_u32_two_mul_lt (by omega : n < A + 1) hB]; omega
    · rw [ite_eq_right hp, lsr1_u32_two_mul_lt (by omega : c.nIn + c.nReg + n < A + 1) hB]; omega

private theorem scInvCurAtomLits_lt {c : SeqCircuit} (p : SecPartition c) (A N : Nat)
    (hA : A = 2 * (c.nIn + c.nReg)) (hB : 2 * (A + 1) < 4294967296)
    (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ c.nReg + c.nReg) :
    (scInvCurAtomLits p n >>> 1).toNat < A + 1 + N := by
  dsimp only [scInvCurAtomLits]
  by_cases hn1 : 1 ≤ n ∧ n ≤ c.nReg
  · rw [dite_eq_left hn1, lsr1_u32_two_mul_lt (by omega : c.nIn + n < A + 1) hB]; omega
  · have hn2 : c.nReg + 1 ≤ n ∧ n ≤ c.nReg + c.nReg := by omega
    rw [dite_eq_right hn1, dite_eq_left hn2]
    by_cases hp : p.pubReg ⟨n - c.nReg - 1, by omega⟩ = true
    · rw [ite_eq_left hp, lsr1_u32_two_mul_lt (by omega : c.nIn + 1 + (n - c.nReg - 1) < A + 1) hB]
      omega
    · rw [ite_eq_right hp, lsr1_u32_two_mul_lt
        (by omega : c.nIn + c.nReg + c.nIn + 1 + (n - c.nReg - 1) < A + 1) hB]
      omega

private theorem sc_env0_eq_seqEnv_decode {c : SeqCircuit} (p : SecPartition c)
    (g : Aig) (hgA : g.A = 2 * (c.nIn + c.nReg))
    (hb : 2 * (g.A + 1) < 4294967296) (ρ : Nat → Bool)
    (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ c.nIn + c.nReg) :
    g.evalLit ρ (scAtomLits0 c.nIn c.nReg n) =
      seqEnv (scDecode p ρ).1 (scDecode p ρ).2.2.1 n := by
  simp only [scAtomLits0, h1, h2, and_self, ↓reduceIte]
  rw [eval_atom_two_mul _ h1 (by omega) hb]
  dsimp only [scDecode, seqEnv]
  by_cases hn1 : 1 ≤ n ∧ n ≤ c.nIn
  · rw [dite_eq_left hn1]; congr 1; omega
  · have hn2 : c.nIn + 1 ≤ n ∧ n ≤ c.nIn + c.nReg := by omega
    rw [dite_eq_right hn1, dite_eq_left hn2]; congr 1; omega

private theorem sc_env1_eq_seqEnv_decode {c : SeqCircuit} (p : SecPartition c)
    (g : Aig) (hgA : g.A = 2 * (c.nIn + c.nReg))
    (hb : 2 * (g.A + 1) < 4294967296) (ρ : Nat → Bool)
    (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ c.nIn + c.nReg) :
    g.evalLit ρ (scAtomLits1 p n) =
      seqEnv (scDecode p ρ).2.1 (scDecode p ρ).2.2.2 n := by
  dsimp only [scAtomLits1]
  by_cases hn1 : 1 ≤ n ∧ n ≤ c.nIn
  · rw [dite_eq_left hn1]
    by_cases hp : p.pubPI ⟨n - 1, by omega⟩ = true
    · rw [ite_eq_left hp, eval_atom_two_mul _ h1 (by omega) hb]
      dsimp only [scDecode, seqEnv]; rw [dite_eq_left hn1, ite_eq_left hp]
      congr 1; omega
    · rw [ite_eq_right hp, eval_atom_two_mul _ (by omega) (by omega) hb]
      dsimp only [scDecode, seqEnv]; rw [dite_eq_left hn1, ite_eq_right hp]
      congr 1; omega
  · have hn2 : c.nIn + 1 ≤ n ∧ n ≤ c.nIn + c.nReg := by omega
    rw [dite_eq_right hn1, dite_eq_left hn2]
    by_cases hp : p.pubReg ⟨n - c.nIn - 1, by omega⟩ = true
    · rw [ite_eq_left hp, eval_atom_two_mul _ h1 (by omega) hb]
      dsimp only [scDecode, seqEnv]; rw [dite_eq_right hn1, dite_eq_left hn2, ite_eq_left hp]
      congr 1; omega
    · rw [ite_eq_right hp, eval_atom_two_mul _ (by omega) (by omega) hb]
      dsimp only [scDecode, seqEnv]; rw [dite_eq_right hn1, dite_eq_left hn2, ite_eq_right hp]
      congr 1; omega

private theorem sc_invCur_eq_pairStateEnv {c : SeqCircuit} (p : SecPartition c)
    (g : Aig) (hgA : g.A = 2 * (c.nIn + c.nReg))
    (hb : 2 * (g.A + 1) < 4294967296) (ρ : Nat → Bool)
    (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ c.nReg + c.nReg) :
    g.evalLit ρ (scInvCurAtomLits p n) =
      pairStateEnv (scDecode p ρ).2.2.1 (scDecode p ρ).2.2.2 n := by
  dsimp only [scInvCurAtomLits]
  by_cases hn1 : 1 ≤ n ∧ n ≤ c.nReg
  · rw [dite_eq_left hn1, eval_atom_two_mul _ (by omega) (by omega) hb]
    dsimp only [scDecode, pairStateEnv]; rw [dite_eq_left hn1]
    congr 1; omega
  · have hn2 : c.nReg + 1 ≤ n ∧ n ≤ c.nReg + c.nReg := by omega
    rw [dite_eq_right hn1, dite_eq_left hn2]
    by_cases hp : p.pubReg ⟨n - c.nReg - 1, by omega⟩ = true
    · rw [ite_eq_left hp, eval_atom_two_mul _ (by omega) (by omega) hb]
      dsimp only [scDecode, pairStateEnv]; rw [dite_eq_right hn1, dite_eq_left hn2, ite_eq_left hp]
    · rw [ite_eq_right hp, eval_atom_two_mul _ (by omega) (by omega) hb]
      dsimp only [scDecode, pairStateEnv]; rw [dite_eq_right hn1, dite_eq_left hn2, ite_eq_right hp]

private theorem pushGuardedPairs_outs_lt {g : Aig} {guardLit : UInt32}
    {pairs : List (UInt32 × UInt32)}
    (hpWf : ∀ p ∈ pairs,
      (p.1 >>> 1).toNat < g.A + 1 + g.nodes.size ∧
      (p.2 >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hgLit : (guardLit >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size + 2 * pairs.length) < 4294967296)
    {q : UInt32 × UInt32} (hq : q ∈ (pushGuardedPairs g guardLit pairs).2) :
    (q.1 >>> 1).toNat < (pushGuardedPairs g guardLit pairs).1.A + 1 +
      (pushGuardedPairs g guardLit pairs).1.nodes.size ∧
    (q.2 >>> 1).toNat < (pushGuardedPairs g guardLit pairs).1.A + 1 +
      (pushGuardedPairs g guardLit pairs).1.nodes.size := by
  induction pairs generalizing g with
  | nil => simp [pushGuardedPairs] at hq
  | cons hd tl ih =>
    dsimp only [pushGuardedPairs] at hq
    let rA := g.pushNode guardLit hd.1
    let rB := rA.1.pushNode guardLit hd.2
    have hAA : rA.1.A = g.A := rfl
    have hASz : rA.1.nodes.size = g.nodes.size + 1 := by simp [rA, Aig.pushNode]
    have hBA : rB.1.A = g.A := rfl
    have hBSz : rB.1.nodes.size = g.nodes.size + 2 := by simp [rB, rA, Aig.pushNode]
    have hb0 : 2 * (g.A + 1 + g.nodes.size) < 4294967296 := by
      simp only [List.length_cons] at hbound; omega
    have hbA : 2 * (rA.1.A + 1 + rA.1.nodes.size) < 4294967296 := by
      simp only [List.length_cons] at hbound; rw [hAA, hASz]; omega
    rcases List.mem_cons.mp hq with rfl | hqTl
    · have hAFin : (pushGuardedPairs rB.1 guardLit tl).1.A = rB.1.A :=
        pushGuardedPairs_A _ _ _
      have hSzFin : (pushGuardedPairs rB.1 guardLit tl).1.nodes.size =
          rB.1.nodes.size + 2 * tl.length := pushGuardedPairs_size _ _ _
      have hL1 : (rA.2 >>> 1).toNat < rB.1.A + 1 + rB.1.nodes.size := by
        have h : (rA.2 >>> 1).toNat = g.A + 1 + g.nodes.size :=
          pushNode_out_lsr1 hb0 (lhs := guardLit) (rhs := hd.1)
        rw [hBA, hBSz]; omega
      have hL2 : (rB.2 >>> 1).toNat < rB.1.A + 1 + rB.1.nodes.size := by
        have h : (rB.2 >>> 1).toNat = rA.1.A + 1 + rA.1.nodes.size :=
          pushNode_out_lsr1 hbA (lhs := guardLit) (rhs := hd.2)
        rw [hAA, hASz] at h; rw [hBA, hBSz]; omega
      change (rA.2 >>> 1).toNat < (pushGuardedPairs rB.1 guardLit tl).1.A + 1 +
          (pushGuardedPairs rB.1 guardLit tl).1.nodes.size ∧
        (rB.2 >>> 1).toNat < (pushGuardedPairs rB.1 guardLit tl).1.A + 1 +
          (pushGuardedPairs rB.1 guardLit tl).1.nodes.size
      rw [hAFin, hSzFin]
      exact ⟨by omega, by omega⟩
    · have hih1 : ∀ p ∈ tl,
          (p.1 >>> 1).toNat < rB.1.A + 1 + rB.1.nodes.size ∧
          (p.2 >>> 1).toNat < rB.1.A + 1 + rB.1.nodes.size := by
        intro p hp; have := hpWf p (List.mem_cons_of_mem hd hp); rw [hBA, hBSz]; omega
      have hih2 : (guardLit >>> 1).toNat < rB.1.A + 1 + rB.1.nodes.size := by
        rw [hBA, hBSz]; omega
      have hih3 : 2 * (rB.1.A + 1 + rB.1.nodes.size + 2 * tl.length) < 4294967296 := by
        simp only [List.length_cons] at hbound; rw [hBA, hBSz]; omega
      exact ih hih1 hih2 hih3 hqTl

private theorem scBase_properties {c : SeqCircuit} {p : SecPartition c} (sa : SeqAig c p)
    (invNodes : Nat)
    (hBound : 2 * scNodeBound sa invNodes < 4294967296) :
    (scBaseBuild sa).gBase.A = 2 * (c.nIn + c.nReg) ∧
    (scBaseBuild sa).gBase.nodes.size = 2 * sa.aig.nodes.size + 3 ∧
    (scBaseBuild sa).gBase.Wf ∧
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
        p.pubAssume (scDecode p ρ).2.1 (scDecode p ρ).2.2.2)) := by
  dsimp only [scNodeBound] at hBound
  have hg0 : (scBaseBuild sa).g0 = { A := 2 * (c.nIn + c.nReg), nodes := #[] } := rfl
  have hres0 : (scBaseBuild sa).res0 =
      appendSubAig (scBaseBuild sa).g0 sa.aig (scAtomLits0 c.nIn c.nReg) := rfl
  have hres1 : (scBaseBuild sa).res1 =
      appendSubAig (scBaseBuild sa).res0.1 sa.aig (scAtomLits1 p) := rfl
  have hgA : (scBaseBuild sa).gA =
      ((scBaseBuild sa).res1.1.pushNode
        ((scBaseBuild sa).res0.2 sa.assumeLit) ((scBaseBuild sa).res1.2 sa.assumeLit)).1 := rfl
  have hgAss : (scBaseBuild sa).gAss =
      ((scBaseBuild sa).res1.1.pushNode
        ((scBaseBuild sa).res0.2 sa.assumeLit) ((scBaseBuild sa).res1.2 sa.assumeLit)).2 := rfl
  have hgB : (scBaseBuild sa).gB =
      ((scBaseBuild sa).gA.pushNode
        ((scBaseBuild sa).res0.2 sa.pubAssumeLit)
        ((scBaseBuild sa).res1.2 sa.pubAssumeLit)).1 := rfl
  have hgPub : (scBaseBuild sa).gPub =
      ((scBaseBuild sa).gA.pushNode
        ((scBaseBuild sa).res0.2 sa.pubAssumeLit)
        ((scBaseBuild sa).res1.2 sa.pubAssumeLit)).2 := rfl
  have hgBase : (scBaseBuild sa).gBase =
      ((scBaseBuild sa).gB.pushNode (scBaseBuild sa).gAss (scBaseBuild sa).gPub).1 := rfl
  have hguardCore : (scBaseBuild sa).guardCore =
      ((scBaseBuild sa).gB.pushNode (scBaseBuild sa).gAss (scBaseBuild sa).gPub).2 := rfl
  have hwf0 : (scBaseBuild sa).g0.Wf := fun _ hi => by simp [hg0] at hi
  have hb0 : 2 * ((scBaseBuild sa).g0.A + 1) < 4294967296 := by simp [hg0]; omega
  have hA1 : (scBaseBuild sa).res0.1.A = 2 * (c.nIn + c.nReg) := appendSubAig_A _ _ _
  have hSz1 : (scBaseBuild sa).res0.1.nodes.size = sa.aig.nodes.size := by
    rw [hres0, appendSubAig_size]; simp [hg0]
  have hAtoms0 : ∀ n, 1 ≤ n → n ≤ sa.aig.A →
      (scAtomLits0 c.nIn c.nReg n >>> 1).toNat <
        (scBaseBuild sa).g0.A + 1 + (scBaseBuild sa).g0.nodes.size := by
    intro n h1 h2; rw [sa.atoms_ok] at h2
    simpa [hg0] using scAtomLits0_lt (scBaseBuild sa).g0.A rfl hb0 n h1 h2
  have hAtoms1 : ∀ n, 1 ≤ n → n ≤ sa.aig.A →
      (scAtomLits1 p n >>> 1).toNat <
        (scBaseBuild sa).res0.1.A + 1 + (scBaseBuild sa).res0.1.nodes.size := by
    intro n h1 h2; rw [sa.atoms_ok] at h2; rw [hA1, hSz1]
    exact scAtomLits1_lt p (2 * (c.nIn + c.nReg)) sa.aig.nodes.size rfl hb0 n h1 h2
  have hwf1 : (scBaseBuild sa).res0.1.Wf :=
    appendSubAig_wf hwf0 sa.wf hAtoms0 (by simp [hg0]; omega)
  have hwf2 : (scBaseBuild sa).res1.1.Wf :=
    appendSubAig_wf hwf1 sa.wf hAtoms1 (by rw [hA1, hSz1]; omega)
  have hA2 : (scBaseBuild sa).res1.1.A = 2 * (c.nIn + c.nReg) := by
    rw [hres1, appendSubAig_A, hA1]
  have hSz2 : (scBaseBuild sa).res1.1.nodes.size = 2 * sa.aig.nodes.size := by
    rw [hres1, appendSubAig_size, hSz1]; omega
  have hr0Lt1 : ∀ l : UInt32, (l >>> 1).toNat < sa.aig.A + 1 + sa.aig.nodes.size →
      ((scBaseBuild sa).res0.2 l >>> 1).toNat <
        (scBaseBuild sa).res0.1.A + 1 + (scBaseBuild sa).res0.1.nodes.size :=
    fun l hl => appendSubAig_remap_lt hAtoms0 (by simp [hg0]; omega) hl
  have hr1Lt2 : ∀ l : UInt32, (l >>> 1).toNat < sa.aig.A + 1 + sa.aig.nodes.size →
      ((scBaseBuild sa).res1.2 l >>> 1).toNat <
        (scBaseBuild sa).res1.1.A + 1 + (scBaseBuild sa).res1.1.nodes.size :=
    fun l hl => appendSubAig_remap_lt hAtoms1 (by rw [hA1, hSz1]; omega) hl
  have hr0Lt2 : ∀ l : UInt32, (l >>> 1).toNat < sa.aig.A + 1 + sa.aig.nodes.size →
      ((scBaseBuild sa).res0.2 l >>> 1).toNat <
        (scBaseBuild sa).res1.1.A + 1 + (scBaseBuild sa).res1.1.nodes.size := by
    intro l hl; have := hr0Lt1 l hl; rw [hA1, hSz1] at this; rw [hA2, hSz2]; omega
  have hAA : (scBaseBuild sa).gA.A = 2 * (c.nIn + c.nReg) := by rw [hgA]; exact hA2
  have hASz : (scBaseBuild sa).gA.nodes.size = 2 * sa.aig.nodes.size + 1 := by
    rw [hgA]; simp only [Aig.pushNode, Array.size_push]; omega
  have hBA : (scBaseBuild sa).gB.A = 2 * (c.nIn + c.nReg) := by rw [hgB]; exact hAA
  have hBSz : (scBaseBuild sa).gB.nodes.size = 2 * sa.aig.nodes.size + 2 := by
    rw [hgB]; simp only [Aig.pushNode, Array.size_push]; omega
  have hwfA : (scBaseBuild sa).gA.Wf := by
    rw [hgA]; exact Aig.pushNode_wf hwf2 (hr0Lt2 sa.assumeLit sa.assumeLit_wf)
      (hr1Lt2 sa.assumeLit sa.assumeLit_wf)
  have hwfB : (scBaseBuild sa).gB.Wf := by
    rw [hgB]
    exact Aig.pushNode_wf hwfA
      (by rw [hAA, hASz]; have := hr0Lt2 sa.pubAssumeLit sa.pubAssumeLit_wf
          rw [hA2, hSz2] at this; omega)
      (by rw [hAA, hASz]; have := hr1Lt2 sa.pubAssumeLit sa.pubAssumeLit_wf
          rw [hA2, hSz2] at this; omega)
  have hb2 : 2 * ((scBaseBuild sa).res1.1.A + 1 + (scBaseBuild sa).res1.1.nodes.size) <
      4294967296 := by rw [hA2, hSz2]; omega
  have hbA : 2 * ((scBaseBuild sa).gA.A + 1 + (scBaseBuild sa).gA.nodes.size) < 4294967296 := by
    rw [hAA, hASz]; omega
  have hbB : 2 * ((scBaseBuild sa).gB.A + 1 + (scBaseBuild sa).gB.nodes.size) < 4294967296 := by
    rw [hBA, hBSz]; omega
  have hgAssLt : ((scBaseBuild sa).gAss >>> 1).toNat <
      (scBaseBuild sa).gA.A + 1 + (scBaseBuild sa).gA.nodes.size := by
    rw [hgAss, pushNode_out_lsr1 hb2, hAA, hASz, hA2, hSz2]; omega
  have hgPubLt : ((scBaseBuild sa).gPub >>> 1).toNat <
      (scBaseBuild sa).gB.A + 1 + (scBaseBuild sa).gB.nodes.size := by
    rw [hgPub, pushNode_out_lsr1 hbA, hBA, hBSz, hAA, hASz]; omega
  have hwfBase : (scBaseBuild sa).gBase.Wf := by
    rw [hgBase]
    exact Aig.pushNode_wf hwfB
      (by rw [hBA, hBSz]; rw [hAA, hASz] at hgAssLt; omega) hgPubLt
  have hABase : (scBaseBuild sa).gBase.A = 2 * (c.nIn + c.nReg) := by rw [hgBase]; exact hBA
  have hSzBase : (scBaseBuild sa).gBase.nodes.size = 2 * sa.aig.nodes.size + 3 := by
    rw [hgBase]; simp only [Aig.pushNode, Array.size_push]; omega
  have hGuardLt : ((scBaseBuild sa).guardCore >>> 1).toNat <
      (scBaseBuild sa).gBase.A + 1 + (scBaseBuild sa).gBase.nodes.size := by
    rw [hguardCore, pushNode_out_lsr1 hbB, hABase, hSzBase, hBA, hBSz]; omega
  have hExt12 : (scBaseBuild sa).res0.1 ≤ (scBaseBuild sa).res1.1 := appendSubAig_extends _ _ _
  have hExt2A : (scBaseBuild sa).res1.1 ≤ (scBaseBuild sa).gA := by
    rw [hgA]; exact Aig.pushNode_extends _ _ _
  have hExtAB : (scBaseBuild sa).gA ≤ (scBaseBuild sa).gB := by
    rw [hgB]; exact Aig.pushNode_extends _ _ _
  have hExtBBase : (scBaseBuild sa).gB ≤ (scBaseBuild sa).gBase := by
    rw [hgBase]; exact Aig.pushNode_extends _ _ _
  have hExt1Base : (scBaseBuild sa).res0.1 ≤ (scBaseBuild sa).gBase :=
    Aig.extends_trans hExt12 (Aig.extends_trans hExt2A (Aig.extends_trans hExtAB hExtBBase))
  have hExt2Base : (scBaseBuild sa).res1.1 ≤ (scBaseBuild sa).gBase :=
    Aig.extends_trans hExt2A (Aig.extends_trans hExtAB hExtBBase)
  refine ⟨hABase, hSzBase, hwfBase, hGuardLt, fun l hl => ?_, fun ρ => ?_⟩
  · exact ⟨by rw [hABase, hSzBase]; have := hr0Lt2 l hl; rw [hA2, hSz2] at this; omega,
           by rw [hABase, hSzBase]; have := hr1Lt2 l hl; rw [hA2, hSz2] at this; omega⟩
  · have hev0 : ∀ l : UInt32, (l >>> 1).toNat < sa.aig.A + 1 + sa.aig.nodes.size →
        (scBaseBuild sa).gBase.evalLit ρ ((scBaseBuild sa).res0.2 l) =
          sa.aig.evalLit (seqEnv (scDecode p ρ).1 (scDecode p ρ).2.2.1) l := by
      intro l hl
      rw [Aig.evalLit_extend_node hExt1Base (hr0Lt1 l hl)]
      have hAp := appendSubAig_evalLit hwf0 sa.wf ρ hAtoms0 (by simp [hg0]; omega) hl
      dsimp only at hAp
      rw [hres0, hAp]
      apply evalLit_congr_atoms
      intro n h1 h2
      simp only [h1, h2, and_self, ↓reduceIte]
      rw [sa.atoms_ok] at h2
      exact sc_env0_eq_seqEnv_decode p (scBaseBuild sa).g0 rfl hb0 ρ n h1 h2
    have hev1 : ∀ l : UInt32, (l >>> 1).toNat < sa.aig.A + 1 + sa.aig.nodes.size →
        (scBaseBuild sa).gBase.evalLit ρ ((scBaseBuild sa).res1.2 l) =
          sa.aig.evalLit (seqEnv (scDecode p ρ).2.1 (scDecode p ρ).2.2.2) l := by
      intro l hl
      rw [Aig.evalLit_extend_node hExt2Base (hr1Lt2 l hl)]
      have hAp := appendSubAig_evalLit hwf1 sa.wf ρ hAtoms1 (by rw [hA1, hSz1]; omega) hl
      dsimp only at hAp
      rw [hres1, hAp]
      apply evalLit_congr_atoms
      intro n h1 h2
      simp only [h1, h2, and_self, ↓reduceIte]
      rw [sa.atoms_ok] at h2
      have hExt01 : (scBaseBuild sa).g0 ≤ (scBaseBuild sa).res0.1 := appendSubAig_extends _ _ _
      have hLit1 : (scAtomLits1 p n >>> 1).toNat <
          (scBaseBuild sa).g0.A + 1 + (scBaseBuild sa).g0.nodes.size := by
        simpa [hg0] using scAtomLits1_lt p (2 * (c.nIn + c.nReg)) 0 rfl hb0 n h1 h2
      rw [Aig.evalLit_extend_node hExt01 hLit1]
      exact sc_env1_eq_seqEnv_decode p (scBaseBuild sa).g0 rfl hb0 ρ n h1 h2
    refine ⟨fun l hl => ⟨hev0 l hl, hev1 l hl⟩, ?_⟩
    have hP3 := Aig.pushNode_evalLit hwfB ρ
      (lhs := (scBaseBuild sa).gAss) (rhs := (scBaseBuild sa).gPub)
      (by rw [hBA, hBSz]; rw [hAA, hASz] at hgAssLt; omega) hgPubLt hbB
    have hP2 := Aig.pushNode_evalLit hwfA ρ
      (lhs := (scBaseBuild sa).res0.2 sa.pubAssumeLit)
      (rhs := (scBaseBuild sa).res1.2 sa.pubAssumeLit)
      (by rw [hAA, hASz]; have := hr0Lt2 sa.pubAssumeLit sa.pubAssumeLit_wf
          rw [hA2, hSz2] at this; omega)
      (by rw [hAA, hASz]; have := hr1Lt2 sa.pubAssumeLit sa.pubAssumeLit_wf
          rw [hA2, hSz2] at this; omega) hbA
    have hP1 := Aig.pushNode_evalLit hwf2 ρ
      (lhs := (scBaseBuild sa).res0.2 sa.assumeLit)
      (rhs := (scBaseBuild sa).res1.2 sa.assumeLit)
      (hr0Lt2 sa.assumeLit sa.assumeLit_wf)
      (hr1Lt2 sa.assumeLit sa.assumeLit_wf) hb2
    rw [hgBase, hguardCore]
    rw [hP3, Aig.evalLit_extend_node hExtAB hgAssLt,
        hgA, hgAss, hP1, hgPub, hgB, hP2]
    rw [Aig.evalLit_extend_node hExt2A (hr0Lt2 sa.pubAssumeLit sa.pubAssumeLit_wf),
        Aig.evalLit_extend_node hExt2A (hr1Lt2 sa.pubAssumeLit sa.pubAssumeLit_wf)]
    have hAss0' : (scBaseBuild sa).res1.1.evalLit ρ ((scBaseBuild sa).res0.2 sa.assumeLit) =
        sa.aig.evalLit (seqEnv (scDecode p ρ).1 (scDecode p ρ).2.2.1) sa.assumeLit := by
      rw [← Aig.evalLit_extend_node hExt2Base (hr0Lt2 sa.assumeLit sa.assumeLit_wf)]
      exact hev0 sa.assumeLit sa.assumeLit_wf
    have hAss1' : (scBaseBuild sa).res1.1.evalLit ρ ((scBaseBuild sa).res1.2 sa.assumeLit) =
        sa.aig.evalLit (seqEnv (scDecode p ρ).2.1 (scDecode p ρ).2.2.2) sa.assumeLit := by
      rw [← Aig.evalLit_extend_node hExt2Base (hr1Lt2 sa.assumeLit sa.assumeLit_wf)]
      exact hev1 sa.assumeLit sa.assumeLit_wf
    have hPub0' : (scBaseBuild sa).res1.1.evalLit ρ ((scBaseBuild sa).res0.2 sa.pubAssumeLit) =
        sa.aig.evalLit (seqEnv (scDecode p ρ).1 (scDecode p ρ).2.2.1) sa.pubAssumeLit := by
      rw [← Aig.evalLit_extend_node hExt2Base (hr0Lt2 sa.pubAssumeLit sa.pubAssumeLit_wf)]
      exact hev0 sa.pubAssumeLit sa.pubAssumeLit_wf
    have hPub1' : (scBaseBuild sa).res1.1.evalLit ρ ((scBaseBuild sa).res1.2 sa.pubAssumeLit) =
        sa.aig.evalLit (seqEnv (scDecode p ρ).2.1 (scDecode p ρ).2.2.2) sa.pubAssumeLit := by
      rw [← Aig.evalLit_extend_node hExt2Base (hr1Lt2 sa.pubAssumeLit sa.pubAssumeLit_wf)]
      exact hev1 sa.pubAssumeLit sa.pubAssumeLit_wf
    rw [hAss0', hAss1', hPub0', hPub1']
    simp only [Bool.and_eq_true, sa.assume_ok, sa.pubAssume_ok]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨h1, h2, h3, h4⟩,
           fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩

private theorem scRawPairs_wf {c : SeqCircuit} {p : SecPartition c} (sa : SeqAig c p)
    {r0 r1 : UInt32 → UInt32} {bound : Nat}
    (hrLt : ∀ l : UInt32, (l >>> 1).toNat < sa.aig.A + 1 + sa.aig.nodes.size →
      (r0 l >>> 1).toNat < bound ∧ (r1 l >>> 1).toNat < bound) :
    ∀ q ∈ scComparePairs sa r0 r1,
      (q.1 >>> 1).toNat < bound ∧ (q.2 >>> 1).toNat < bound := by
  intro q hq
  dsimp only [scComparePairs] at hq
  rcases List.mem_append.mp hq with hOut | hReg
  · rcases List.mem_filterMap.mp hOut with ⟨j, _, hj⟩
    cases hObs : p.obsPO j <;> simp [hObs] at hj
    subst hj; exact hrLt _ (sa.outLits_wf j)
  · rcases List.mem_filterMap.mp hReg with ⟨i, _, hi⟩
    cases hPub : p.pubReg i <;> simp [hPub] at hi
    subst hi; exact hrLt _ (sa.nextLits_wf i)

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
    LeakKind c p (scDecode p ρ).1 (scDecode p ρ).2.1
      (scDecode p ρ).2.2.1 (scDecode p ρ).2.2.2 := by
  dsimp only [scComparePairs] at hMem
  rcases List.mem_append.mp hMem with hOut | hReg
  · rcases List.mem_filterMap.mp hOut with ⟨j, _, hj⟩
    by_cases hjObs : p.obsPO j = true
    · simp only [hjObs, ↓reduceIte, Option.some.injEq] at hj
      subst hj
      rw [(hEvSub _ (sa.outLits_wf j)).1, (hEvSub _ (sa.outLits_wf j)).2,
          sa.out_ok _ _ j hA0 hP0, sa.out_ok _ _ j hA1 hP1] at hDiff
      exact .obsOut j hjObs hDiff
    · simp [hjObs] at hj
  · rcases List.mem_filterMap.mp hReg with ⟨i, _, hi⟩
    by_cases hiPub : p.pubReg i = true
    · simp only [hiPub, ↓reduceIte, Option.some.injEq] at hi
      subst hi
      rw [(hEvSub _ (sa.nextLits_wf i)).1, (hEvSub _ (sa.nextLits_wf i)).2,
          sa.next_ok _ _ i hA0 hP0, sa.next_ok _ _ i hA1 hP1] at hDiff
      exact .pubNextReg i hiPub hDiff
    · simp [hiPub] at hi

/-- Well-formedness of `selfCompMiter`. -/
theorem selfCompMiter_wf {c : SeqCircuit} {p : SecPartition c} (sa : SeqAig c p)
    (hBound : 2 * scNodeBound sa 0 < 4294967296) :
    (selfCompMiter sa).orig.Wf := by
  rcases scBase_properties sa 0 hBound with ⟨_, _, hwfBase, hGuardCoreLt, hrLt, _⟩
  exact pushGuardedPairs_wf hwfBase hGuardCoreLt (scRawPairs_wf sa hrLt)

theorem selfCompMiter_eval {c : SeqCircuit} {p : SecPartition c}
    (sa : SeqAig c p) (hBound : 2 * scNodeBound sa 0 < 4294967296) (ρ : Nat → Bool) :
    let m := selfCompMiter sa
    let inp0 := (scDecode p ρ).1
    let inp1 := (scDecode p ρ).2.1
    let s0 := (scDecode p ρ).2.2.1
    let s1 := (scDecode p ρ).2.2.2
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
  rcases scBase_properties sa 0 hBound with
    ⟨hABase, hSzBase, hwfBase, hGuardCoreLt, hrLt, hEvBase⟩
  rcases hEvBase ρ with ⟨hEvSub, hEvGuardCore⟩
  dsimp only [scNodeBound] at hBound
  have hRawLen := scComparePairs_length_le sa (scBaseBuild sa).res0.2 (scBaseBuild sa).res1.2
  have hPgp := pushGuardedPairs_spec hwfBase ρ hGuardCoreLt (scRawPairs_wf sa hrLt)
    (by rw [hABase, hSzBase]; omega)
  dsimp only [selfCompMiter, selfCompMiterBuild]
  change
    (∀ j : Fin c.nOut, p.obsPO j = true →
      c.assume _ _ → c.assume _ _ → p.pubAssume _ _ → p.pubAssume _ _ →
      ∃ q ∈ (pushGuardedPairs (scBaseBuild sa).gBase (scBaseBuild sa).guardCore
          (scComparePairs sa (scBaseBuild sa).res0.2 (scBaseBuild sa).res1.2)).2,
        (pushGuardedPairs (scBaseBuild sa).gBase (scBaseBuild sa).guardCore
          (scComparePairs sa (scBaseBuild sa).res0.2 (scBaseBuild sa).res1.2)).1.evalLit
          ρ q.1 = c.outFn _ _ j ∧
        (pushGuardedPairs (scBaseBuild sa).gBase (scBaseBuild sa).guardCore
          (scComparePairs sa (scBaseBuild sa).res0.2 (scBaseBuild sa).res1.2)).1.evalLit
          ρ q.2 = c.outFn _ _ j) ∧
    (∀ i : Fin c.nReg, p.pubReg i = true →
      c.assume _ _ → c.assume _ _ → p.pubAssume _ _ → p.pubAssume _ _ →
      ∃ q ∈ (pushGuardedPairs (scBaseBuild sa).gBase (scBaseBuild sa).guardCore
          (scComparePairs sa (scBaseBuild sa).res0.2 (scBaseBuild sa).res1.2)).2,
        (pushGuardedPairs (scBaseBuild sa).gBase (scBaseBuild sa).guardCore
          (scComparePairs sa (scBaseBuild sa).res0.2 (scBaseBuild sa).res1.2)).1.evalLit
          ρ q.1 = c.nextState _ _ i ∧
        (pushGuardedPairs (scBaseBuild sa).gBase (scBaseBuild sa).guardCore
          (scComparePairs sa (scBaseBuild sa).res0.2 (scBaseBuild sa).res1.2)).1.evalLit
          ρ q.2 = c.nextState _ _ i) ∧
    (MiterCounterexample
      ⟨(pushGuardedPairs (scBaseBuild sa).gBase (scBaseBuild sa).guardCore
          (scComparePairs sa (scBaseBuild sa).res0.2 (scBaseBuild sa).res1.2)).1,
       (pushGuardedPairs (scBaseBuild sa).gBase (scBaseBuild sa).guardCore
          (scComparePairs sa (scBaseBuild sa).res0.2 (scBaseBuild sa).res1.2)).2⟩ ρ →
      c.assume _ _ ∧ c.assume _ _ ∧ p.pubAssume _ _ ∧ p.pubAssume _ _ ∧
      LeakKind c p _ _ _ _)
  refine ⟨?_, ?_, ?_⟩
  · intro j hj hA0 hA1 hP0 hP1
    have hMem : ((scBaseBuild sa).res0.2 (sa.outLits j),
                 (scBaseBuild sa).res1.2 (sa.outLits j)) ∈
        scComparePairs sa (scBaseBuild sa).res0.2 (scBaseBuild sa).res1.2 := by
      dsimp only [scComparePairs]
      exact List.mem_append.mpr (Or.inl (List.mem_filterMap.mpr
        ⟨j, List.mem_finRange j, by simp [hj]⟩))
    rcases hPgp.1 _ hMem with ⟨q, hqMem, hq1, hq2⟩
    have hgTrue : (scBaseBuild sa).gBase.evalLit ρ (scBaseBuild sa).guardCore = true :=
      hEvGuardCore.mpr ⟨hA0, hA1, hP0, hP1⟩
    refine ⟨q, hqMem, ?_, ?_⟩
    · rw [hq1, hgTrue, Bool.true_and, (hEvSub _ (sa.outLits_wf j)).1, sa.out_ok _ _ j hA0 hP0]
    · rw [hq2, hgTrue, Bool.true_and, (hEvSub _ (sa.outLits_wf j)).2, sa.out_ok _ _ j hA1 hP1]
  · intro i hi hA0 hA1 hP0 hP1
    have hMem : ((scBaseBuild sa).res0.2 (sa.nextLits i),
                 (scBaseBuild sa).res1.2 (sa.nextLits i)) ∈
        scComparePairs sa (scBaseBuild sa).res0.2 (scBaseBuild sa).res1.2 := by
      dsimp only [scComparePairs]
      exact List.mem_append.mpr (Or.inr (List.mem_filterMap.mpr
        ⟨i, List.mem_finRange i, by simp [hi]⟩))
    rcases hPgp.1 _ hMem with ⟨q, hqMem, hq1, hq2⟩
    have hgTrue : (scBaseBuild sa).gBase.evalLit ρ (scBaseBuild sa).guardCore = true :=
      hEvGuardCore.mpr ⟨hA0, hA1, hP0, hP1⟩
    refine ⟨q, hqMem, ?_, ?_⟩
    · rw [hq1, hgTrue, Bool.true_and, (hEvSub _ (sa.nextLits_wf i)).1, sa.next_ok _ _ i hA0 hP0]
    · rw [hq2, hgTrue, Bool.true_and, (hEvSub _ (sa.nextLits_wf i)).2, sa.next_ok _ _ i hA1 hP1]
  · rintro ⟨q, hqMem, hDiff⟩
    rcases hPgp.2 q hqMem with ⟨pair, hMem, hq1, hq2⟩
    rw [hq1, hq2] at hDiff
    have hgTrue : (scBaseBuild sa).gBase.evalLit ρ (scBaseBuild sa).guardCore = true := by
      by_cases hg : (scBaseBuild sa).gBase.evalLit ρ (scBaseBuild sa).guardCore = true
      · exact hg
      · simp [hg] at hDiff
    have ⟨hA0, hA1, hP0, hP1⟩ := hEvGuardCore.mp hgTrue
    simp only [hgTrue, Bool.true_and] at hDiff
    exact ⟨hA0, hA1, hP0, hP1, scRawPairs_decode_leak sa ρ hEvSub hA0 hA1 hP0 hP1 hMem hDiff⟩

/-- Core security theorem: a single 2-valued `MiterEquiv` accept on `selfCompMiter sa`
proves `TraceNonInterference` for all unbounded traces! -/
theorem selfCompMiter_implies_traceNonInterference {c : SeqCircuit} {p : SecPartition c}
    (sa : SeqAig c p) (hBound : 2 * scNodeBound sa 0 < 4294967296)
    (hm : MiterEquiv (selfCompMiter sa)) :
    TraceNonInterference c p := by
  apply selfCompStep_implies_traceNonInterference
  intro inp0 inp1 s0 s1 hPI hReg hA0 hA1 hP0 hP1 _
  let ρ := scEncode inp0 inp1 s0 s1
  have hDec := scDecode_scEncode p inp0 inp1 s0 s1 hPI hReg
  have hEv := selfCompMiter_eval sa hBound ρ
  rw [hDec] at hEv
  refine ⟨?_, ?_, trivial⟩
  · intro j hj
    rcases hEv.1 j hj hA0 hA1 hP0 hP1 with ⟨q, hqMem, hq1, hq2⟩
    rw [← hq1, ← hq2]
    exact hm ρ q hqMem
  · intro i hi
    rcases hEv.2.1 i hi hA0 hA1 hP0 hP1 with ⟨q, hqMem, hq1, hq2⟩
    rw [← hq1, ← hq2]
    exact hm ρ q hqMem

/-- Constructive counterexample soundness (`Type`-valued): a `MiterCounterexample` on
`selfCompMiter sa` decodes to a concrete `SelfCompLeak` witness. -/
def selfCompMiter_cex_to_leak {c : SeqCircuit} {p : SecPartition c}
    (sa : SeqAig c p) (hBound : 2 * scNodeBound sa 0 < 4294967296)
    {ρ : Nat → Bool} (hcex : MiterCounterexample (selfCompMiter sa) ρ) :
    SelfCompLeak c p :=
  let h := (selfCompMiter_eval sa hBound ρ).2.2 hcex
  ⟨(scDecode p ρ).1, (scDecode p ρ).2.1, (scDecode p ρ).2.2.1, (scDecode p ρ).2.2.2,
    scDecode_pubPI_agree p ρ, scDecode_pubReg_agree p ρ,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, trivial, h.2.2.2.2⟩

/-- Counterexample soundness: a `MiterNonEquiv` witness on `selfCompMiter sa` produces a
concrete secret-dependent leak on observable outputs or public state! -/
theorem selfCompMiter_cex_implies_leak {c : SeqCircuit} {p : SecPartition c}
    (sa : SeqAig c p) (hBound : 2 * scNodeBound sa 0 < 4294967296)
    (hne : MiterNonEquiv (selfCompMiter sa)) :
    Nonempty (SelfCompLeak c p) :=
  let ⟨_, hcex⟩ := hne
  ⟨selfCompMiter_cex_to_leak sa hBound hcex⟩

/-- Completeness of `selfCompMiter`: whenever 1-step self-composition holds on `c`,
`MiterEquiv (selfCompMiter sa)` holds for any AIG realization `sa`. -/
theorem selfCompMiter_complete {c : SeqCircuit} {p : SecPartition c}
    (sa : SeqAig c p) (hBound : 2 * scNodeBound sa 0 < 4294967296)
    (hStep : SelfCompStepHolds c p (fun _ _ => True)) :
    MiterEquiv (selfCompMiter sa) := by
  intro ρ q hq
  apply Classical.byContradiction
  intro hNeq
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
    MiterCounterexample (selfCompMiter sa)
      (scEncode leak.inp0 leak.inp1 leak.s0 leak.s1) := by
  let ρ := scEncode leak.inp0 leak.inp1 leak.s0 leak.s1
  have hEv := selfCompMiter_eval sa hBound ρ
  rw [scDecode_scEncode p _ _ _ _ leak.pubPI_agree leak.pubReg_agree] at hEv
  cases leak.leak with
  | obsOut j hj hDiff =>
    rcases hEv.1 j hj leak.assume0 leak.assume1 leak.pubAssume0 leak.pubAssume1 with
      ⟨q, hqMem, hq1, hq2⟩
    exact ⟨q, hqMem, by rw [hq1, hq2]; exact hDiff⟩
  | pubNextReg i hi hDiff =>
    rcases hEv.2.1 i hi leak.assume0 leak.assume1 leak.pubAssume0 leak.pubAssume1 with
      ⟨q, hqMem, hq1, hq2⟩
    exact ⟨q, hqMem, by rw [hq1, hq2]; exact hDiff⟩

private theorem selfCompMiterWithInv_eval {c : SeqCircuit} {p : SecPartition c}
    (sa : SeqAig c p) {Inv : Bits c.nReg → Bits c.nReg → Prop} (inv : InvAig c Inv)
    (hBound : 2 * scNodeBound sa inv.aig.nodes.size < 4294967296) (ρ : Nat → Bool) :
    let m := selfCompMiterWithInv sa inv
    let inp0 := (scDecode p ρ).1
    let inp1 := (scDecode p ρ).2.1
    let s0 := (scDecode p ρ).2.2.1
    let s1 := (scDecode p ρ).2.2.2
    (∀ j : Fin c.nOut, p.obsPO j = true →
      c.assume inp0 s0 → c.assume inp1 s1 → p.pubAssume inp0 s0 → p.pubAssume inp1 s1 →
      Inv s0 s1 →
      ∃ q ∈ m.outs, m.orig.evalLit ρ q.1 = c.outFn inp0 s0 j ∧
                    m.orig.evalLit ρ q.2 = c.outFn inp1 s1 j) ∧
    (∀ i : Fin c.nReg, p.pubReg i = true →
      c.assume inp0 s0 → c.assume inp1 s1 → p.pubAssume inp0 s0 → p.pubAssume inp1 s1 →
      Inv s0 s1 →
      ∃ q ∈ m.outs, m.orig.evalLit ρ q.1 = c.nextState inp0 s0 i ∧
                    m.orig.evalLit ρ q.2 = c.nextState inp1 s1 i) ∧
    (c.assume inp0 s0 → c.assume inp1 s1 → p.pubAssume inp0 s0 → p.pubAssume inp1 s1 →
      Inv s0 s1 →
      ∃ q ∈ m.outs,
        (m.orig.evalLit ρ q.1 = true ↔ Inv (c.nextState inp0 s0) (c.nextState inp1 s1)) ∧
        m.orig.evalLit ρ q.2 = true) ∧
    (MiterCounterexample m ρ →
      c.assume inp0 s0 ∧ c.assume inp1 s1 ∧ p.pubAssume inp0 s0 ∧ p.pubAssume inp1 s1 ∧
      Inv s0 s1 ∧ LeakOrInvKind c p Inv inp0 inp1 s0 s1) := by
  rcases scBase_properties sa inv.aig.nodes.size hBound with
    ⟨hABase, hSzBase, hwfBase, hGuardCoreLt, hrLt, hEvBase⟩
  rcases hEvBase ρ with ⟨hEvSub, hEvGuardCore⟩
  dsimp only [scNodeBound] at hBound
  have hb0 : 2 * (2 * (c.nIn + c.nReg) + 1) < 4294967296 := by omega
  let gC := (appendSubAig (scBaseBuild sa).gBase inv.aig (scInvCurAtomLits p)).1
  let rCur := (appendSubAig (scBaseBuild sa).gBase inv.aig (scInvCurAtomLits p)).2
  have hAC : gC.A = 2 * (c.nIn + c.nReg) := by rw [appendSubAig_A, hABase]
  have hSzC : gC.nodes.size = 2 * sa.aig.nodes.size + 3 + inv.aig.nodes.size := by
    rw [appendSubAig_size, hSzBase]
  have hInvCurAtoms : ∀ n, 1 ≤ n → n ≤ inv.aig.A →
      (scInvCurAtomLits p n >>> 1).toNat <
        (scBaseBuild sa).gBase.A + 1 + (scBaseBuild sa).gBase.nodes.size := by
    intro n h1 h2; rw [inv.atoms_ok] at h2; rw [hABase, hSzBase]
    exact scInvCurAtomLits_lt p (2 * (c.nIn + c.nReg)) (2 * sa.aig.nodes.size + 3) rfl hb0 n h1 h2
  have hwfC : gC.Wf := appendSubAig_wf hwfBase inv.wf hInvCurAtoms (by
    rw [hABase, hSzBase]; omega)
  let invNextMap := scInvNextAtomLits (fun i => (scBaseBuild sa).res0.2 (sa.nextLits i))
    (fun i => (scBaseBuild sa).res1.2 (sa.nextLits i))
  have hInvNextAtoms : ∀ n, 1 ≤ n → n ≤ inv.aig.A →
      (invNextMap n >>> 1).toNat < gC.A + 1 + gC.nodes.size := by
    intro n h1 h2; rw [inv.atoms_ok] at h2; dsimp only [invNextMap, scInvNextAtomLits]
    rw [hAC, hSzC]
    by_cases hn1 : 1 ≤ n ∧ n ≤ c.nReg
    · rw [dite_eq_left hn1]
      have hlt := (hrLt _ (sa.nextLits_wf ⟨n - 1, by omega⟩)).1
      rw [hABase, hSzBase] at hlt; omega
    · have hn2 : c.nReg + 1 ≤ n ∧ n ≤ c.nReg + c.nReg := by omega
      rw [dite_eq_right hn1, dite_eq_left hn2]
      have hlt := (hrLt _ (sa.nextLits_wf ⟨n - c.nReg - 1, by omega⟩)).2
      rw [hABase, hSzBase] at hlt; omega
  let gD := (appendSubAig gC inv.aig invNextMap).1
  let rNext := (appendSubAig gC inv.aig invNextMap).2
  have hAD : gD.A = 2 * (c.nIn + c.nReg) := by rw [appendSubAig_A, hAC]
  have hSzD : gD.nodes.size = 2 * sa.aig.nodes.size + 3 + inv.aig.nodes.size +
      inv.aig.nodes.size := by rw [appendSubAig_size, hSzC]
  have hwfD : gD.Wf := appendSubAig_wf hwfC inv.wf hInvNextAtoms (by rw [hAC, hSzC]; omega)
  have hCurLtC : (rCur inv.invLit >>> 1).toNat < gC.A + 1 + gC.nodes.size :=
    appendSubAig_remap_lt hInvCurAtoms (by rw [hABase, hSzBase]; omega) inv.invLit_wf
  have hCurLtD : (rCur inv.invLit >>> 1).toNat < gD.A + 1 + gD.nodes.size := by
    rw [hAC, hSzC] at hCurLtC; rw [hAD, hSzD]; omega
  have hNextLtD : (rNext inv.invLit >>> 1).toNat < gD.A + 1 + gD.nodes.size :=
    appendSubAig_remap_lt hInvNextAtoms (by rw [hAC, hSzC]; omega) inv.invLit_wf
  let gG := (gD.pushNode (scBaseBuild sa).guardCore (rCur inv.invLit)).1
  let guardLit := (gD.pushNode (scBaseBuild sa).guardCore (rCur inv.invLit)).2
  have hwfG : gG.Wf := Aig.pushNode_wf hwfD
    (by rw [hAD, hSzD]; rw [hABase, hSzBase] at hGuardCoreLt; omega) hCurLtD
  have hbD : 2 * (gD.A + 1 + gD.nodes.size) < 4294967296 := by rw [hAD, hSzD]; omega
  have hGuardLtG : (guardLit >>> 1).toNat < gG.A + 1 + gG.nodes.size := by
    have h : (guardLit >>> 1).toNat = gD.A + 1 + gD.nodes.size :=
      pushNode_out_lsr1 hbD (lhs := (scBaseBuild sa).guardCore) (rhs := rCur inv.invLit)
    have hAG' : gG.A = gD.A := rfl
    have hSzG' : gG.nodes.size = gD.nodes.size + 1 := by simp [gG, Aig.pushNode]
    rw [hAG', hSzG']; omega
  have hAG : gG.A = 2 * (c.nIn + c.nReg) := by simp only [gG, Aig.pushNode, hAD]
  have hSzG : gG.nodes.size = gD.nodes.size + 1 := by simp only [gG, Aig.pushNode, Array.size_push]
  have hRawLen := scComparePairs_length_le sa (scBaseBuild sa).res0.2 (scBaseBuild sa).res1.2
  have hRawWfG : ∀ q ∈ scComparePairs sa (scBaseBuild sa).res0.2 (scBaseBuild sa).res1.2,
      (q.1 >>> 1).toNat < gG.A + 1 + gG.nodes.size ∧
      (q.2 >>> 1).toNat < gG.A + 1 + gG.nodes.size := by
    intro q hq
    refine scRawPairs_wf sa (fun l hl => ?_) q hq
    have h0 := hrLt l hl; rw [hABase, hSzBase] at h0; rw [hAG, hSzG, hSzD]; omega
  let pgp := pushGuardedPairs gG guardLit
    (scComparePairs sa (scBaseBuild sa).res0.2 (scBaseBuild sa).res1.2)
  have hwfOut : pgp.1.Wf := pushGuardedPairs_wf hwfG hGuardLtG hRawWfG
  have hAOut : pgp.1.A = gG.A := pushGuardedPairs_A _ _ _
  have hSzOut : pgp.1.nodes.size = gG.nodes.size +
      2 * (scComparePairs sa (scBaseBuild sa).res0.2 (scBaseBuild sa).res1.2).length :=
    pushGuardedPairs_size _ _ _
  have hPgp := pushGuardedPairs_spec hwfG ρ hGuardLtG hRawWfG (by rw [hAG, hSzG, hSzD]; omega)
  let gFinal := (pgp.1.pushNode guardLit (rNext inv.invLit)).1
  let invOutL := (pgp.1.pushNode guardLit (rNext inv.invLit)).2
  have hExtBaseC : (scBaseBuild sa).gBase ≤ gC := appendSubAig_extends _ _ _
  have hExtCD : gC ≤ gD := appendSubAig_extends _ _ _
  have hExtBaseD : (scBaseBuild sa).gBase ≤ gD := Aig.extends_trans hExtBaseC hExtCD
  have hExtDG : gD ≤ gG := Aig.pushNode_extends _ _ _
  have hExtBaseG : (scBaseBuild sa).gBase ≤ gG := Aig.extends_trans hExtBaseD hExtDG
  have hExtGOut : gG ≤ pgp.1 := pushGuardedPairs_extends _ _ _
  have hExtOutFinal : pgp.1 ≤ gFinal := Aig.pushNode_extends _ _ _
  have hExtGFinal : gG ≤ gFinal := Aig.extends_trans hExtGOut hExtOutFinal
  have hGuardLtOut : (guardLit >>> 1).toNat < pgp.1.A + 1 + pgp.1.nodes.size := by
    rw [hAOut, hSzOut]; omega
  have hNextLtOut : (rNext inv.invLit >>> 1).toNat < pgp.1.A + 1 + pgp.1.nodes.size := by
    rw [hAD, hSzD] at hNextLtD
    rw [hAOut, hSzOut, hAG, hSzG, hSzD]; omega
  have hbOut : 2 * (pgp.1.A + 1 + pgp.1.nodes.size) < 4294967296 := by
    rw [hAOut, hSzOut, hAG, hSzG, hSzD]; omega
  have hInvCurEval : gC.evalLit ρ (rCur inv.invLit) = true ↔
      Inv (scDecode p ρ).2.2.1 (scDecode p ρ).2.2.2 := by
    have hAp := appendSubAig_evalLit hwfBase inv.wf ρ hInvCurAtoms
      (by rw [hABase, hSzBase]; omega) inv.invLit_wf
    dsimp only at hAp
    have hEq : gC.evalLit ρ (rCur inv.invLit) =
        inv.aig.evalLit (pairStateEnv (scDecode p ρ).2.2.1 (scDecode p ρ).2.2.2) inv.invLit := by
      rw [hAp]
      apply evalLit_congr_atoms
      intro n h1 h2
      simp only [h1, h2, and_self, ↓reduceIte]
      rw [inv.atoms_ok] at h2
      have hExt0Base : (scBaseBuild sa).g0 ≤ (scBaseBuild sa).gBase :=
        Aig.extends_trans (appendSubAig_extends _ _ _)
          (Aig.extends_trans (appendSubAig_extends _ _ _)
            (Aig.extends_trans (Aig.pushNode_extends _ _ _)
              (Aig.extends_trans (Aig.pushNode_extends _ _ _) (Aig.pushNode_extends _ _ _))))
      have hg0 : (scBaseBuild sa).g0 = { A := 2 * (c.nIn + c.nReg), nodes := #[] } := rfl
      have hLit0 : (scInvCurAtomLits p n >>> 1).toNat <
          (scBaseBuild sa).g0.A + 1 + (scBaseBuild sa).g0.nodes.size := by
        simpa [hg0] using scInvCurAtomLits_lt p (2 * (c.nIn + c.nReg)) 0 rfl hb0 n h1 h2
      rw [Aig.evalLit_extend_node hExt0Base hLit0]
      exact sc_invCur_eq_pairStateEnv p (scBaseBuild sa).g0 rfl hb0 ρ n h1 h2
    rw [hEq, inv.inv_ok]
  have hEvGuardG : gG.evalLit ρ guardLit = true ↔
      c.assume (scDecode p ρ).1 (scDecode p ρ).2.2.1 ∧
      c.assume (scDecode p ρ).2.1 (scDecode p ρ).2.2.2 ∧
      p.pubAssume (scDecode p ρ).1 (scDecode p ρ).2.2.1 ∧
      p.pubAssume (scDecode p ρ).2.1 (scDecode p ρ).2.2.2 ∧
      Inv (scDecode p ρ).2.2.1 (scDecode p ρ).2.2.2 := by
    have hPG := Aig.pushNode_evalLit hwfD ρ
      (lhs := (scBaseBuild sa).guardCore) (rhs := rCur inv.invLit)
      (by rw [hAD, hSzD]; rw [hABase, hSzBase] at hGuardCoreLt; omega) hCurLtD hbD
    dsimp only [gG, guardLit] at hPG ⊢
    rw [hPG, Aig.evalLit_extend_node hExtBaseD hGuardCoreLt,
        Aig.evalLit_extend_node hExtCD hCurLtC, Bool.and_eq_true, hEvGuardCore, hInvCurEval]
    exact ⟨fun ⟨⟨h1, h2, h3, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
           fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨h1, h2, h3, h4⟩, h5⟩⟩
  have hInvNextEval :
      c.assume (scDecode p ρ).1 (scDecode p ρ).2.2.1 →
      c.assume (scDecode p ρ).2.1 (scDecode p ρ).2.2.2 →
      p.pubAssume (scDecode p ρ).1 (scDecode p ρ).2.2.1 →
      p.pubAssume (scDecode p ρ).2.1 (scDecode p ρ).2.2.2 →
      (gD.evalLit ρ (rNext inv.invLit) = true ↔
        Inv (c.nextState (scDecode p ρ).1 (scDecode p ρ).2.2.1)
            (c.nextState (scDecode p ρ).2.1 (scDecode p ρ).2.2.2)) := by
    intro hA0 hA1 hP0 hP1
    have hAp := appendSubAig_evalLit hwfC inv.wf ρ hInvNextAtoms
      (by rw [hAC, hSzC]; omega) inv.invLit_wf
    dsimp only at hAp
    have hEq : gD.evalLit ρ (rNext inv.invLit) =
        inv.aig.evalLit (pairStateEnv
          (c.nextState (scDecode p ρ).1 (scDecode p ρ).2.2.1)
          (c.nextState (scDecode p ρ).2.1 (scDecode p ρ).2.2.2)) inv.invLit := by
      rw [hAp]
      apply evalLit_congr_atoms
      intro n h1 h2
      simp only [h1, h2, and_self, ↓reduceIte]
      rw [inv.atoms_ok] at h2
      dsimp only [invNextMap, scInvNextAtomLits, pairStateEnv]
      by_cases hn1 : 1 ≤ n ∧ n ≤ c.nReg
      · rw [dite_eq_left hn1, dite_eq_left hn1]
        have hlt := (hrLt _ (sa.nextLits_wf ⟨n - 1, by omega⟩)).1
        rw [Aig.evalLit_extend_node hExtBaseC hlt,
            (hEvSub _ (sa.nextLits_wf ⟨n - 1, by omega⟩)).1,
            sa.next_ok _ _ _ hA0 hP0]
      · have hn2 : c.nReg + 1 ≤ n ∧ n ≤ c.nReg + c.nReg := by omega
        rw [dite_eq_right hn1, dite_eq_right hn1, dite_eq_left hn2, dite_eq_left hn2]
        have hlt := (hrLt _ (sa.nextLits_wf ⟨n - c.nReg - 1, by omega⟩)).2
        rw [Aig.evalLit_extend_node hExtBaseC hlt,
            (hEvSub _ (sa.nextLits_wf ⟨n - c.nReg - 1, by omega⟩)).2,
            sa.next_ok _ _ _ hA1 hP1]
    rw [hEq, inv.inv_ok]
  have hPOut : ∀ {q : UInt32 × UInt32}, q ∈ pgp.2 →
      (q.1 >>> 1).toNat < pgp.1.A + 1 + pgp.1.nodes.size ∧
      (q.2 >>> 1).toNat < pgp.1.A + 1 + pgp.1.nodes.size :=
    fun hqMem => pushGuardedPairs_outs_lt hRawWfG hGuardLtG (by rw [hAG, hSzG, hSzD]; omega) hqMem
  dsimp only [selfCompMiterWithInv, selfCompMiterBuild]
  change
    (∀ j : Fin c.nOut, p.obsPO j = true →
      c.assume _ _ → c.assume _ _ → p.pubAssume _ _ → p.pubAssume _ _ → Inv _ _ →
      ∃ q ∈ pgp.2 ++ [(invOutL, guardLit)],
        gFinal.evalLit ρ q.1 = c.outFn _ _ j ∧
        gFinal.evalLit ρ q.2 = c.outFn _ _ j) ∧
    (∀ i : Fin c.nReg, p.pubReg i = true →
      c.assume _ _ → c.assume _ _ → p.pubAssume _ _ → p.pubAssume _ _ → Inv _ _ →
      ∃ q ∈ pgp.2 ++ [(invOutL, guardLit)],
        gFinal.evalLit ρ q.1 = c.nextState _ _ i ∧
        gFinal.evalLit ρ q.2 = c.nextState _ _ i) ∧
    (c.assume _ _ → c.assume _ _ → p.pubAssume _ _ → p.pubAssume _ _ → Inv _ _ →
      ∃ q ∈ pgp.2 ++ [(invOutL, guardLit)],
        (gFinal.evalLit ρ q.1 = true ↔ Inv (c.nextState _ _) (c.nextState _ _)) ∧
        gFinal.evalLit ρ q.2 = true) ∧
    (MiterCounterexample ⟨gFinal, pgp.2 ++ [(invOutL, guardLit)]⟩ ρ →
      c.assume _ _ ∧ c.assume _ _ ∧ p.pubAssume _ _ ∧ p.pubAssume _ _ ∧
      Inv _ _ ∧ LeakOrInvKind c p Inv _ _ _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj hA0 hA1 hP0 hP1 hInv
    have hMem : ((scBaseBuild sa).res0.2 (sa.outLits j),
                 (scBaseBuild sa).res1.2 (sa.outLits j)) ∈
        scComparePairs sa (scBaseBuild sa).res0.2 (scBaseBuild sa).res1.2 := by
      dsimp only [scComparePairs]
      exact List.mem_append.mpr (Or.inl (List.mem_filterMap.mpr
        ⟨j, List.mem_finRange j, by simp [hj]⟩))
    rcases hPgp.1 _ hMem with ⟨q, hqMem, hq1, hq2⟩
    have hgTrue : gG.evalLit ρ guardLit = true :=
      hEvGuardG.mpr ⟨hA0, hA1, hP0, hP1, hInv⟩
    have hqWf := hPOut hqMem
    refine ⟨q, List.mem_append.mpr (Or.inl hqMem), ?_, ?_⟩
    · rw [Aig.evalLit_extend_node hExtOutFinal hqWf.1, hq1, hgTrue, Bool.true_and,
          Aig.evalLit_extend_node hExtBaseG (hrLt _ (sa.outLits_wf j)).1,
          (hEvSub _ (sa.outLits_wf j)).1, sa.out_ok _ _ j hA0 hP0]
    · rw [Aig.evalLit_extend_node hExtOutFinal hqWf.2, hq2, hgTrue, Bool.true_and,
          Aig.evalLit_extend_node hExtBaseG (hrLt _ (sa.outLits_wf j)).2,
          (hEvSub _ (sa.outLits_wf j)).2, sa.out_ok _ _ j hA1 hP1]
  · intro i hi hA0 hA1 hP0 hP1 hInv
    have hMem : ((scBaseBuild sa).res0.2 (sa.nextLits i),
                 (scBaseBuild sa).res1.2 (sa.nextLits i)) ∈
        scComparePairs sa (scBaseBuild sa).res0.2 (scBaseBuild sa).res1.2 := by
      dsimp only [scComparePairs]
      exact List.mem_append.mpr (Or.inr (List.mem_filterMap.mpr
        ⟨i, List.mem_finRange i, by simp [hi]⟩))
    rcases hPgp.1 _ hMem with ⟨q, hqMem, hq1, hq2⟩
    have hgTrue : gG.evalLit ρ guardLit = true :=
      hEvGuardG.mpr ⟨hA0, hA1, hP0, hP1, hInv⟩
    have hqWf := hPOut hqMem
    refine ⟨q, List.mem_append.mpr (Or.inl hqMem), ?_, ?_⟩
    · rw [Aig.evalLit_extend_node hExtOutFinal hqWf.1, hq1, hgTrue, Bool.true_and,
          Aig.evalLit_extend_node hExtBaseG (hrLt _ (sa.nextLits_wf i)).1,
          (hEvSub _ (sa.nextLits_wf i)).1, sa.next_ok _ _ i hA0 hP0]
    · rw [Aig.evalLit_extend_node hExtOutFinal hqWf.2, hq2, hgTrue, Bool.true_and,
          Aig.evalLit_extend_node hExtBaseG (hrLt _ (sa.nextLits_wf i)).2,
          (hEvSub _ (sa.nextLits_wf i)).2, sa.next_ok _ _ i hA1 hP1]
  · intro hA0 hA1 hP0 hP1 hInv
    have hgTrueG : gG.evalLit ρ guardLit = true :=
      hEvGuardG.mpr ⟨hA0, hA1, hP0, hP1, hInv⟩
    have hgTrueFin : gFinal.evalLit ρ guardLit = true := by
      rw [Aig.evalLit_extend_node hExtGFinal hGuardLtG]; exact hgTrueG
    have hPInv := Aig.pushNode_evalLit hwfOut ρ hGuardLtOut hNextLtOut hbOut
    have hExtDOut : gD ≤ pgp.1 := Aig.extends_trans hExtDG hExtGOut
    refine ⟨(invOutL, guardLit), by simp, ?_, hgTrueFin⟩
    dsimp only [gFinal, invOutL]
    rw [hPInv, Aig.evalLit_extend_node hExtGOut hGuardLtG, hgTrueG, Bool.true_and,
        Aig.evalLit_extend_node hExtDOut hNextLtD]
    exact hInvNextEval hA0 hA1 hP0 hP1
  · rintro ⟨q, hqMem, hDiff⟩
    rcases List.mem_append.mp hqMem with hqBase | hqInv
    · have hqWf := hPOut hqBase
      change gFinal.evalLit ρ q.1 ≠ gFinal.evalLit ρ q.2 at hDiff
      rw [Aig.evalLit_extend_node hExtOutFinal hqWf.1,
          Aig.evalLit_extend_node hExtOutFinal hqWf.2] at hDiff
      rcases hPgp.2 q hqBase with ⟨pair, hMem, hq1, hq2⟩
      rw [hq1, hq2] at hDiff
      have hgTrue : gG.evalLit ρ guardLit = true := by
        by_cases hg : gG.evalLit ρ guardLit = true
        · exact hg
        · simp [hg] at hDiff
      have ⟨hA0, hA1, hP0, hP1, hInv⟩ := hEvGuardG.mp hgTrue
      simp only [hgTrue, Bool.true_and] at hDiff
      rcases scRawPairs_wf sa hrLt pair hMem with ⟨hp1, hp2⟩
      rw [Aig.evalLit_extend_node hExtBaseG hp1, Aig.evalLit_extend_node hExtBaseG hp2] at hDiff
      exact ⟨hA0, hA1, hP0, hP1, hInv,
        .leak (scRawPairs_decode_leak sa ρ hEvSub hA0 hA1 hP0 hP1 hMem hDiff)⟩
    · simp only [List.mem_singleton] at hqInv
      subst hqInv
      have hPInv := Aig.pushNode_evalLit hwfOut ρ hGuardLtOut hNextLtOut hbOut
      have hExtDOut : gD ≤ pgp.1 := Aig.extends_trans hExtDG hExtGOut
      change gFinal.evalLit ρ invOutL ≠ gFinal.evalLit ρ guardLit at hDiff
      rw [show gFinal.evalLit ρ invOutL = _ from hPInv,
          Aig.evalLit_extend_node hExtGFinal hGuardLtG,
          Aig.evalLit_extend_node hExtGOut hGuardLtG,
          Aig.evalLit_extend_node hExtDOut hNextLtD] at hDiff
      have hgTrue : gG.evalLit ρ guardLit = true := by
        by_cases hg : gG.evalLit ρ guardLit = true
        · exact hg
        · simp [hg] at hDiff
      have ⟨hA0, hA1, hP0, hP1, hInv⟩ := hEvGuardG.mp hgTrue
      simp only [hgTrue, Bool.true_and] at hDiff
      have hNotInv : ¬ Inv (c.nextState (scDecode p ρ).1 (scDecode p ρ).2.2.1)
          (c.nextState (scDecode p ρ).2.1 (scDecode p ρ).2.2.2) := by
        intro hN
        have hT := (hInvNextEval hA0 hA1 hP0 hP1).mpr hN
        exact hDiff hT
      exact ⟨hA0, hA1, hP0, hP1, hInv, .invViolated hNotInv⟩

/-- Generalized security theorem with inductive invariant `Inv` checked jointly as an extra
compare point: a single `MiterEquiv` accept on `selfCompMiterWithInv sa inv` proves
`TraceNonInterferenceWithInv c p Inv` for all unbounded traces! -/
theorem selfCompMiter_with_invariant {c : SeqCircuit} {p : SecPartition c}
    (sa : SeqAig c p) {Inv : Bits c.nReg → Bits c.nReg → Prop} (inv : InvAig c Inv)
    (hBound : 2 * scNodeBound sa inv.aig.nodes.size < 4294967296)
    (hm : MiterEquiv (selfCompMiterWithInv sa inv)) :
    TraceNonInterferenceWithInv c p Inv := by
  apply selfCompStep_with_invariant Inv
  intro inp0 inp1 s0 s1 hPI hReg hA0 hA1 hP0 hP1 hInv
  let ρ := scEncode inp0 inp1 s0 s1
  have hDec := scDecode_scEncode p inp0 inp1 s0 s1 hPI hReg
  have hEv := selfCompMiterWithInv_eval sa inv hBound ρ
  rw [hDec] at hEv
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rcases hEv.1 j hj hA0 hA1 hP0 hP1 hInv with ⟨q, hqMem, hq1, hq2⟩
    rw [← hq1, ← hq2]; exact hm ρ q hqMem
  · intro i hi
    rcases hEv.2.1 i hi hA0 hA1 hP0 hP1 hInv with ⟨q, hqMem, hq1, hq2⟩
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
  let ⟨ρ, hcex⟩ := hne
  let h := (selfCompMiterWithInv_eval sa inv hBound ρ).2.2.2 hcex
  ⟨⟨(scDecode p ρ).1, (scDecode p ρ).2.1, (scDecode p ρ).2.2.1, (scDecode p ρ).2.2.2,
    scDecode_pubPI_agree p ρ, scDecode_pubReg_agree p ρ,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- Completeness of `selfCompMiterWithInv`: whenever 1-step self-composition with invariant `Inv`
holds on `c`, `MiterEquiv (selfCompMiterWithInv sa inv)` holds. -/
theorem selfCompMiterWithInv_complete {c : SeqCircuit} {p : SecPartition c}
    (sa : SeqAig c p) {Inv : Bits c.nReg → Bits c.nReg → Prop} (inv : InvAig c Inv)
    (hBound : 2 * scNodeBound sa inv.aig.nodes.size < 4294967296)
    (hStep : SelfCompStepHolds c p Inv) :
    MiterEquiv (selfCompMiterWithInv sa inv) := by
  intro ρ q hq
  apply Classical.byContradiction
  intro hNeq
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
