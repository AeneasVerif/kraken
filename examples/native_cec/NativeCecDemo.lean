/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Native.CecProc
public import LeanQbeAttest
import CecHost
meta import Lean
meta import LeanQbeAttest
meta import LeanQbe.T.Examples.Native.CecProc
meta import CecHost

/-!
# End-to-End Mechanism-Agnostic Combinational CEC Showcase (`NativeCecDemo`)

Unified Combinational Equivalence Checking (`CEC2`) showcase running on `LeanQbe.Attest.runExec`
(`attest/LeanQbeAttest.lean`), written once with zero ISA / `LeanQbeNative` imports:
1. `cecProc` (`LeanQbe.T.Examples.Native.CecProc`) is arch-free (`<= std3`, `520` functions:
   Kissat 4.0.4 + Kitten + Bitblast Core + CEC v2 Core).
2. `CecHost` optionally registers `@[native_realization]` for the host architecture on Linux
   x86-64 / AArch64 (`host/none` registers nothing, falling back seamlessly to `.interp`).
3. `native_cec_equiv` / `native_cec_nonequiv` verify real combinational circuits directly inside
   Lean via `runExec (cecProc workCap)`:
   - Mux identities: AND-OR mux `s ? a : b` vs algebraic XOR-AND mux `b ⊕ (s ∧ (a ⊕ b))`, and
     polarity-swapped mux `(¬s) ? b : a`.
   - 4-bit Ripple-Carry Adder vs 4-bit Carry-Lookahead Adder (CLA) (`9` PIs, `5` outputs).
   - Buggy 4-bit adder counterexample rejection (`rc = 10#64` SAT + `MiterNonEquiv` witness).
-/

set_option autoImplicit false

namespace NativeCecDemo

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Proofs.FullNv
open LeanQbe.T.Examples.Native.CecProc

/-! ## 1. Pure-Lean Combinational AIG Circuit Builders -/

public section

/-- Pure-Lean AIG helpers (`nPi` primary inputs, 1-based literals `2..2*nPi`). -/
@[expose] def aigPi (idx0 : Nat) : UInt32 :=
  UInt32.ofNat (2 * (idx0 + 1))

@[expose] def aigNeg (l : UInt32) : UInt32 :=
  l ^^^ 1

@[expose] def aigMkAnd (g : Aig) (a b : UInt32) : Aig × UInt32 :=
  let lit := UInt32.ofNat (2 * (g.A + 1 + g.nodes.size))
  ({ g with nodes := g.nodes.push (a, b) }, lit)

@[expose] def aigOr (g : Aig) (a b : UInt32) : Aig × UInt32 :=
  let (g1, n) := aigMkAnd g (aigNeg a) (aigNeg b)
  (g1, aigNeg n)

@[expose] def aigXor (g : Aig) (a b : UInt32) : Aig × UInt32 :=
  let (g1, c0) := aigMkAnd g a (aigNeg b)
  let (g2, c1) := aigMkAnd g1 (aigNeg a) b
  aigOr g2 c0 c1

@[expose] def aigMux (g : Aig) (s a b : UInt32) : Aig × UInt32 :=
  let (g1, t0) := aigMkAnd g s a
  let (g2, t1) := aigMkAnd g1 (aigNeg s) b
  aigOr g2 t0 t1

@[expose] def aigMuxXor (g : Aig) (s a b : UInt32) : Aig × UInt32 :=
  let (g1, d) := aigXor g a b
  let (g2, sd) := aigMkAnd g1 s d
  aigXor g2 b sd

/-- 1-bit mux (`s ? a : b`) built via 3-gate AND-OR (`3` PIs). -/
@[expose] def muxSpecCircuit : Aig × List UInt32 :=
  let (g, r) := aigMux { A := 3, nodes := #[] } (aigPi 0) (aigPi 1) (aigPi 2)
  (g, [r])

/-- 1-bit mux built via algebraic XOR-AND form `b ⊕ (s ∧ (a ⊕ b))` (`3` PIs). -/
@[expose] def muxXorCircuit : Aig × List UInt32 :=
  let (g, r) := aigMuxXor { A := 3, nodes := #[] } (aigPi 0) (aigPi 1) (aigPi 2)
  (g, [r])

/-- 1-bit mux built via negated selector `(¬s) ? b : a` (`3` PIs). -/
@[expose] def muxSwapCircuit : Aig × List UInt32 :=
  let (g, r) := aigMux { A := 3, nodes := #[] } (aigNeg (aigPi 0)) (aigPi 2) (aigPi 1)
  (g, [r])

@[expose] def addFA (g : Aig) (a b cin : UInt32) : Aig × UInt32 × UInt32 :=
  let (g, axb) := aigXor g a b
  let (g, sum) := aigXor g axb cin
  let (g, ab) := aigMkAnd g a b
  let (g, caxb) := aigMkAnd g cin axb
  let (g, cout) := aigOr g ab caxb
  (g, sum, cout)

/-- 4-bit Ripple-Carry Adder (`a[0..3], b[0..3], cin` -> `[sum0..sum3, cout]`, `9` PIs). -/
@[expose] def rippleAdder4Circuit : Aig × List UInt32 :=
  let g0 : Aig := { A := 9, nodes := #[] }
  let (g1, s0, c1) := addFA g0 (aigPi 0) (aigPi 4) (aigPi 8)
  let (g2, s1, c2) := addFA g1 (aigPi 1) (aigPi 5) c1
  let (g3, s2, c3) := addFA g2 (aigPi 2) (aigPi 6) c2
  let (g4, s3, c4) := addFA g3 (aigPi 3) (aigPi 7) c3
  (g4, [s0, s1, s2, s3, c4])

/-- 4-bit Carry-Lookahead Adder (CLA) computing all carries in parallel (`9` PIs). -/
@[expose] def claAdder4Circuit : Aig × List UInt32 :=
  let g0 : Aig := { A := 9, nodes := #[] }
  let cin := aigPi 8
  let (g, p0) := aigXor g0 (aigPi 0) (aigPi 4)
  let (g, g0b) := aigMkAnd g (aigPi 0) (aigPi 4)
  let (g, p1) := aigXor g (aigPi 1) (aigPi 5)
  let (g, g1b) := aigMkAnd g (aigPi 1) (aigPi 5)
  let (g, p2) := aigXor g (aigPi 2) (aigPi 6)
  let (g, g2b) := aigMkAnd g (aigPi 2) (aigPi 6)
  let (g, p3) := aigXor g (aigPi 3) (aigPi 7)
  let (g, g3b) := aigMkAnd g (aigPi 3) (aigPi 7)
  let (g, p0c) := aigMkAnd g p0 cin
  let (g, c1) := aigOr g g0b p0c
  let (g, p1g0) := aigMkAnd g p1 g0b
  let (g, p10c) := aigMkAnd g p1 p0c
  let (g, t2) := aigOr g p1g0 p10c
  let (g, c2) := aigOr g g1b t2
  let (g, p2g1) := aigMkAnd g p2 g1b
  let (g, p21g0) := aigMkAnd g p2 p1g0
  let (g, p210c) := aigMkAnd g p2 p10c
  let (g, t3a) := aigOr g p21g0 p210c
  let (g, t3b) := aigOr g p2g1 t3a
  let (g, c3) := aigOr g g2b t3b
  let (g, p3g2) := aigMkAnd g p3 g2b
  let (g, p32g1) := aigMkAnd g p3 p2g1
  let (g, p321g0) := aigMkAnd g p3 p21g0
  let (g, p3210c) := aigMkAnd g p3 p210c
  let (g, t4a) := aigOr g p321g0 p3210c
  let (g, t4b) := aigOr g p32g1 t4a
  let (g, t4c) := aigOr g p3g2 t4b
  let (g, c4) := aigOr g g3b t4c
  let (g, s0) := aigXor g p0 cin
  let (g, s1) := aigXor g p1 c1
  let (g, s2) := aigXor g p2 c2
  let (g, s3) := aigXor g p3 c3
  (g, [s0, s1, s2, s3, c4])

/-- Buggy 4-bit adder omitting carry-in on bit 2 (`s2 := a2 ⊕ b2`) for counterexample demo. -/
@[expose] def buggyAdder4Circuit : Aig × List UInt32 :=
  let g0 : Aig := { A := 9, nodes := #[] }
  let (g1, s0, c1) := addFA g0 (aigPi 0) (aigPi 4) (aigPi 8)
  let (g2, s1, c2) := addFA g1 (aigPi 1) (aigPi 5) c1
  let (g2b, s2) := aigXor g2 (aigPi 2) (aigPi 6)
  let (g3, _, c3) := addFA g2b (aigPi 2) (aigPi 6) c2
  let (g4, s3, c4) := addFA g3 (aigPi 3) (aigPi 7) c3
  (g4, [s0, s1, s2, s3, c4])

/-- Two combinational AIGs `(g0, outs0)` and `(g1, outs1)` are output-equivalent under all
Boolean valuations `ρ : Nat → Bool`. -/
@[expose] def CombPairEquiv (g0 : Aig) (outs0 : List UInt32) (g1 : Aig) (outs1 : List UInt32) :
    Prop :=
  ∃ hlen : outs0.length = outs1.length,
    ∀ (ρ : Nat → Bool) (i : Nat) (hi : i < outs0.length),
      g0.evalLit ρ outs0[i] = g1.evalLit ρ (outs1[i]'(hlen ▸ hi))

/-- Two combinational AIGs `(g0, outs0)` and `(g1, outs1)` are non-equivalent (there exists a
distinguishing primary-input valuation `ρ` and output index `i`). -/
@[expose] def CombPairNonEquiv (g0 : Aig) (outs0 : List UInt32) (g1 : Aig) (outs1 : List UInt32) :
    Prop :=
  ∃ (hlen : outs0.length = outs1.length) (ρ : Nat → Bool) (i : Nat) (hi : i < outs0.length),
    g0.evalLit ρ outs0[i] ≠ g1.evalLit ρ (outs1[i]'(hlen ▸ hi))

theorem combPairNonEquiv_of_sized {g0 g1 : Aig} {outs0 outs1 : List UInt32}
    (hcheck : checkCombPairWf g0 outs0 g1 outs1 = true)
    {sb0 sb1 : SizedBytes} {resOuts : NativeOutputs}
    (hsb0 : sb0.toList = encodeCecProbOf (combMiterProb g0 outs0 g1 outs1))
    (hpost : cecPost (sizedInputs #[sb0, sb1]) ⟨cecSat64, resOuts⟩) :
    CombPairNonEquiv g0 outs0 g1 outs1 := by
  have hm := miterNonEquiv_of_cecPost_sized (probWf_of_checkCombPairWf hcheck) hsb0 hpost
  have hcheck' := hcheck
  simp only [checkCombPairWf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at hcheck'
  rcases hcheck' with ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hA⟩, hbd⟩, _⟩, _⟩, hlen⟩, ho0⟩, ho1⟩
  obtain ⟨ρ, i, hi, hne⟩ := combMiter_nonequiv
    (aigWf_of_checkAigWf h0) (aigWf_of_checkAigWf h1) hA hbd hlen ho0 ho1 hm
  exact ⟨hlen, ρ, i, hi, hne⟩

end

/-! ## 2. Mechanism-Agnostic CEC Tactics (`native_cec_equiv`, `native_cec_nonequiv`) -/

meta section

private def evalByteArrayK (e : Expr) : MetaM ByteArray := do
  let nExpr := mkApp (mkConst ``SizedBytes.n) (mkApp (mkConst ``SizedBytes.ofList) e)
  match Kernel.whnf (← getEnv) {} nExpr with
  | .ok w =>
    let some n := w.consumeMData.rawNatLit?
      | throwError "native_cec: expected Nat literal from SizedBytes.n, got{indentExpr w}"
    return decodeByteArray n
  | .error _ => throwError "native_cec: kernel reduction failed on{indentExpr e}"

private def runExecCec (workCap : Nat) (hintsBA : ByteArray) (g0E outs0E g1E outs1E : Expr) :
    MetaM (ExecResult × Expr × Expr × Expr × Expr × Expr × Expr) := do
  let probE := mkApp4 (mkConst ``combMiterProb) g0E outs0E g1E outs1E
  let probBytesE := mkApp (mkConst ``encodeCecProbOf) probE
  let probBA ← evalByteArrayK probBytesE
  let procE := mkApp (mkConst ``cecProc) (mkNatLit workCap)
  let (res, hPost) ← LeanQbe.Attest.runExec procE #[probBA, hintsBA]
  let hPostTy := (← inferType hPost).consumeMData
  let_expr NativeProc.post _ insE obsE := hPostTy
    | throwError "native_cec: unexpected post type{indentExpr hPostTy}"
  let_expr sizedInputs arrE := insE.consumeMData
    | throwError "native_cec: expected sizedInputs{indentExpr insE}"
  let_expr List.toArray _ listE := arrE.consumeMData
    | throwError "native_cec: expected array literal{indentExpr arrE}"
  let sb0 := listE.getArg! 1
  let sb1 := (listE.getArg! 2).getArg! 1
  let resOutsE := obsE.consumeMData.getArg! 1
  let sbTy := mkConst ``SizedBytes
  let listUInt8Ty := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
  let sb0OfList := mkApp (mkConst ``SizedBytes.ofList) probBytesE
  let hSbEq := mkApp2 (mkConst ``id [.zero])
    (mkApp3 (mkConst ``Eq [.succ .zero]) sbTy sb0 sb0OfList)
    (mkApp2 (mkConst ``Eq.refl [.succ .zero]) sbTy sb0)
  let hCongr := mkApp6 (mkConst ``congrArg [.succ .zero, .succ .zero])
    sbTy listUInt8Ty sb0 sb0OfList (mkConst ``SizedBytes.toList) hSbEq
  let hToList := mkApp (mkConst ``SizedBytes.toList_ofList) probBytesE
  let hsb0 := mkApp6 (mkConst ``Eq.trans [.succ .zero])
    listUInt8Ty
    (mkApp (mkConst ``SizedBytes.toList) sb0)
    (mkApp (mkConst ``SizedBytes.toList) sb0OfList)
    probBytesE hCongr hToList
  let checkE := mkApp4 (mkConst ``checkCombPairWf) g0E outs0E g1E outs1E
  let hcheck := mkApp2 (mkConst ``id [.zero])
    (mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) checkE (mkConst ``Bool.true))
    (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true))
  return (res, hcheck, sb0, sb1, resOutsE, hsb0, hPost)

end

public section

/-- Prove `CombPairEquiv g0 outs0 g1 outs1` by running `cecProc workCap` via `runExec`. -/
syntax "native_cec_equiv" (ppSpace term:max)? : tactic

/-- Prove `CombPairNonEquiv g0 outs0 g1 outs1` by running `cecProc workCap` on a `CEX_PI` hint
(`piMask` packs primary-input bits `0..31` in little-endian bit order). -/
syntax "native_cec_nonequiv" ppSpace term:max (ppSpace term:max)? : tactic

end

elab_rules : tactic
  | `(tactic| native_cec_equiv $[$workStx?]?) => withMainContext do
    let workCap ← match workStx? with
      | some stx =>
        let e ← Elab.Term.elabTerm stx (some (mkConst ``Nat))
        let some n ← (Meta.evalNat e).run
          | throwError "native_cec_equiv: workCap must be a concrete Nat"
        pure n
      | none => pure cecWorkCapDefault
    let target ← instantiateMVars (← getMainTarget)
    let_expr CombPairEquiv g0E outs0E g1E outs1E := target
      | throwError "native_cec_equiv: expected `CombPairEquiv g0 outs0 g1 outs1`, got {target}"
    let (res, hcheck, sb0, sb1, resOutsE, hsb0, hPost) ←
      runExecCec workCap ByteArray.empty g0E outs0E g1E outs1E
    let rc := res.rc
    unless rc == 20 do
      throwError "native_cec_equiv: CEC returned rc = {rc} (expected 20)"
    let prf := mkAppN (mkConst ``cecProveEquivOfSized)
      #[g0E, g1E, outs0E, outs1E, hcheck, sb0, sb1, resOutsE, hsb0, hPost]
    (← getMainGoal).assign prf
  | `(tactic| native_cec_nonequiv $cexStx $[$workStx?]?) => withMainContext do
    let cexE ← Elab.Term.elabTerm cexStx (some (mkConst ``Nat))
    let some piMask ← (Meta.evalNat cexE).run
      | throwError "native_cec_nonequiv: piMask must be a concrete Nat"
    let workCap ← match workStx? with
      | some stx =>
        let e ← Elab.Term.elabTerm stx (some (mkConst ``Nat))
        let some n ← (Meta.evalNat e).run
          | throwError "native_cec_nonequiv: workCap must be a concrete Nat"
        pure n
      | none => pure cecWorkCapDefault
    let target ← instantiateMVars (← getMainTarget)
    let_expr CombPairNonEquiv g0E outs0E g1E outs1E := target
      | throwError
        "native_cec_nonequiv: expected `CombPairNonEquiv g0 outs0 g1 outs1`, got {target}"
    let hintsBA := ByteArray.mk (encodeCecHints [.cexPi #[UInt32.ofNat piMask]]).toArray
    let (res, hcheck, sb0, sb1, resOutsE, hsb0, hPost) ←
      runExecCec workCap hintsBA g0E outs0E g1E outs1E
    let rc := res.rc
    unless rc == 10 do
      throwError "native_cec_nonequiv: CEC returned rc = {rc} (expected 10)"
    let prf := mkAppN (mkConst ``combPairNonEquiv_of_sized)
      #[g0E, g1E, outs0E, outs1E, hcheck, sb0, sb1, resOutsE, hsb0, hPost]
    (← getMainGoal).assign prf

/-! ## 3. Live End-to-End Combinational Equivalence & Counterexample Proofs -/

public section

/-- Mux identity 1: AND-OR mux `s ? a : b` equals XOR-AND mux `b ⊕ (s ∧ (a ⊕ b))`. -/
theorem mux_andor_eq_xor :
    CombPairEquiv muxSpecCircuit.1 muxSpecCircuit.2 muxXorCircuit.1 muxXorCircuit.2 := by
  native_cec_equiv

/-- Mux identity 2: `s ? a : b` equals `(¬s) ? b : a`. -/
theorem mux_swap_polarity :
    CombPairEquiv muxSpecCircuit.1 muxSpecCircuit.2 muxSwapCircuit.1 muxSwapCircuit.2 := by
  native_cec_equiv

/-- 4-bit Ripple-Carry Adder equals 4-bit Carry-Lookahead Adder (CLA) across all `2^9 = 512`
input combinations (`5` outputs: `sum[0..3]` + `cout`). -/
theorem ripple4_eq_cla4 :
    CombPairEquiv
      rippleAdder4Circuit.1 rippleAdder4Circuit.2
      claAdder4Circuit.1 claAdder4Circuit.2 := by
  native_cec_equiv 1048576

/-- Negative equivalence check: buggy 4-bit adder is rejected cleanly (`0` axioms minted). -/
theorem buggy_adder_rejected : True := by
  fail_if_success
    have : CombPairEquiv
        rippleAdder4Circuit.1 rippleAdder4Circuit.2
        buggyAdder4Circuit.1 buggyAdder4Circuit.2 := by
      native_cec_equiv 1048576
  trivial

/-- Certified counterexample witness (`rc = 10#64` SAT): `buggyAdder4Circuit` differs from
`rippleAdder4Circuit` for some concrete input valuation `ρ` and output bit `i`. -/
theorem ripple4_ne_buggy4 :
    CombPairNonEquiv
      rippleAdder4Circuit.1 rippleAdder4Circuit.2
      buggyAdder4Circuit.1 buggyAdder4Circuit.2 := by
  native_cec_nonequiv 0x13

end

/-! ## 4. Mechanism & Axiom Audit (`native` on host, `.interp` fallback under `none`) -/

open LeanQbe.T.Native.Std3Guard in
run_meta do
  let isNatObs (n : Name) : Bool :=
    (n.toString.splitOn "_native_obs").length > 1 &&
    (n.toString.splitOn "_native_obs_unpinned").length == 1
  let isIntObs (n : Name) : Bool :=
    (n.toString.splitOn "_interp_obs").length > 1
  let isObs (n : Name) : Bool := isNatObs n || isIntObs n
  let (res, _, _, _, _, _, _) ← runExecCec cecWorkCapDefault ByteArray.empty
    (mkConst ``muxSpecCircuit |>.proj ``Prod 0)
    (mkConst ``muxSpecCircuit |>.proj ``Prod 1)
    (mkConst ``muxXorCircuit |>.proj ``Prod 0)
    (mkConst ``muxXorCircuit |>.proj ``Prod 1)
  let imgs ← LeanQbe.Attest.loadedImages
  let expectNat := res.mechanism matches .native _
  if expectNat then
    unless imgs == 1 do throwError "expected loadedImages=1 for {repr res.mechanism}, got {imgs}"
  else
    unless imgs == 0 do throwError "expected loadedImages=0 for {repr res.mechanism}, got {imgs}"
  for thm in [``mux_andor_eq_xor, ``mux_swap_polarity, ``ripple4_eq_cla4, ``ripple4_ne_buggy4] do
    let axs ← collectAxioms thm
    if expectNat then
      unless axs.any isNatObs && !axs.any isIntObs do
        throwError "{thm}: expected _native_obs axiom, got {axs}"
    else if res.mechanism == .interp then
      unless axs.any isIntObs && !axs.any isNatObs do
        throwError "{thm}: expected _interp_obs axiom, got {axs}"
    for ax in axs do
      if !isObs ax && ax ∉ [``propext, ``Classical.choice, ``Quot.sound] then
        throwError "{thm}: unexpected axiom {ax}"
  IO.println s!"NativeCecDemo OK: mechanism={repr res.mechanism}, loadedImages={imgs}"

end NativeCecDemo
