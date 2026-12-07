/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Proofs.Full
public import LeanQbe.T.Examples.Cec.KissatLink

/-!
# CEC v2 Miter, Parser & Module Definitions (`LeanQbe/Claims/Core/CecDefs.lean`)

Restated `KeyDefinitions` for `LeanQbe/Claims/Core/Cec.lean`: `MiterEquiv`, `MiterCounterexample`,
`MiterNonEquiv`, `CecProb.toMiter`, `Aig.evalLit`, `Aig.Wf`, `bytesMem`, `parseCecProb`,
`ModuleOk`, and `Env.ofModule` (`<= std3` axioms).
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.CecDefs

open Kraken
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Proofs.Full
open LeanQbe.T.Examples.Cec.KissatLink

public section

section KeyDefinitions

/-- Combinational equivalence of a dual-output AIG miter: under every primary-input assignment `ρ`,
every output pair `(lhs, rhs)` in `m.outs` evaluates identically in `m.orig`. -/
theorem MiterEquiv_def (m : CecMiter) :
    MiterEquiv m ↔
      ∀ ρ : Nat → Bool, ∀ p ∈ m.outs, m.orig.evalLit ρ p.1 = m.orig.evalLit ρ p.2 :=
  Iff.rfl

/-- Witness predicate that primary-input assignment `ρ` distinguishes at least one output pair. -/
theorem MiterCounterexample_def (m : CecMiter) (ρ : Nat → Bool) :
    MiterCounterexample m ρ ↔
      ∃ p ∈ m.outs, m.orig.evalLit ρ p.1 ≠ m.orig.evalLit ρ p.2 :=
  Iff.rfl

/-- Combinational non-equivalence: existence of a distinguishing primary-input assignment `ρ`. -/
theorem MiterNonEquiv_def (m : CecMiter) :
    MiterNonEquiv m ↔ ∃ ρ : Nat → Bool, MiterCounterexample m ρ :=
  Iff.rfl

/-- Projection of a parsed `CEC2` problem `CecProb` to its `CecMiter` target. -/
theorem CecProb.toMiter_def (p : CecProb) :
    p.toMiter = ⟨p.orig, p.outs⟩ :=
  rfl

/-- AIG literal evaluation: node value at `l >>> 1` XOR polarity bit `(l &&& 1) != 0`. -/
theorem Aig.evalLit_def (g : Aig) (ρ : Nat → Bool) (l : UInt32) :
    g.evalLit ρ l = (g.evalNode ρ (l >>> 1).toNat ^^ ((l &&& 1) != 0)) :=
  rfl

/-- Topological AIG well-formedness: every AND gate refers strictly to earlier nodes `< A+1+i`. -/
theorem Aig.Wf_def (g : Aig) :
    g.Wf ↔
      ∀ i (_h : i < g.nodes.size),
        (g.nodes[i].1 >>> 1).toNat < g.A + 1 + i ∧
        (g.nodes[i].2 >>> 1).toNat < g.A + 1 + i :=
  Iff.rfl

/-- Separation-logic byte-slice predicate `bytesMem ptr bs` (`array (t := i8)`). -/
theorem bytesMem_def (ptr : BitVec 64) (bs : List UInt8) :
    bytesMem ptr bs = array (t := i8) ptr (bs.map UInt8.toBitVec) :=
  rfl

/-- `CEC2` binary problem parser (`[magic=0x32434543, ver=2, n_pi, n_gates, n_out]`, topological
gates, bounded output pairs, exact trailing byte-length check). -/
theorem parseCecProb_header_def (bs : List UInt8) :
    parseCecProb bs =
      match rd32List bs 5 0 #[] with
      | none => none
      | some (hdr, pos0) =>
        let magic := hdr.getD 0 0
        let ver := hdr.getD 1 0
        let nPi := (hdr.getD 2 0).toNat
        let nGates := (hdr.getD 3 0).toNat
        let nOut := (hdr.getD 4 0).toNat
        let origLen := nPi + 1 + nGates
        if magic == cec2Magic && ver == cec2Version &&
            origLen < cecMaxNodes && 1 ≤ nOut && nOut ≤ cecMaxOut then
          match parseGates bs nPi nGates pos0 0 #[] with
          | none => none
          | some (gates, pos1) =>
            match parseOutPairs bs origLen nOut pos1 [] with
            | none => none
            | some (outs, pos2) =>
              if pos2 == bs.length then
                some { orig := { A := nPi, nodes := gates }, outs := outs }
              else none
        else none :=
  rfl

/-- Acyclic module soundness `ModuleOk Γ M`: unique names, and every function is `Wf`, calls only
earlier functions or declared externs (`M.exits` for exits), and satisfies `Γ → Func.wp`. -/
theorem ModuleOk_def (Γ : Env) (M : Module) :
    ModuleOk Γ M ↔
      M.namesNodup ∧
      ∀ pre fn post, M.fns = pre ++ fn :: post →
        fn.Wf ∧ fn.callsOk (pre.map Fn.sig ++ M.externs.map Extern.sig) M.exits ∧
          ∀ xs m Q X, Γ fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X :=
  ⟨fun h => ⟨h.nodup, h.fnsOk⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-- Module-restricted environment `Env.ofModule M Γ`: admits only signatures declared in `M.sigs`
with contracts from `Γ`. -/
theorem Env.ofModule_def (M : Module) (Γ : Env) (f : Sym) (as bs : List Ty)
    (xs : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost) :
    Env.ofModule M Γ f as bs xs m Q X ↔
      ((f, as, bs) ∈ M.sigs ∧ Γ f as bs xs m Q X) :=
  Iff.rfl

end KeyDefinitions

end

/-- info: 'LeanQbe.Claims.Core.CecDefs.MiterEquiv_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecDefs.MiterEquiv_def
/-- info: 'LeanQbe.Claims.Core.CecDefs.parseCecProb_header_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecDefs.parseCecProb_header_def
/-- info: 'LeanQbe.Claims.Core.CecDefs.ModuleOk_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecDefs.ModuleOk_def

end LeanQbe.Claims.Core.CecDefs
