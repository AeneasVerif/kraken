/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Native.CecProc
import LeanQbe.T.Examples.Cec.Proofs.FullNvKitten
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Native.ExecConfig
meta import Lean
meta import LeanQbe.T.Examples.Native.CecProc
meta import LeanQbe.T.Examples.Cec.Proofs.FullNvKitten
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.ExecConfig

/-!
# Arch-Free `CecProc` & Verified `.interp` Combinational Circuit Tests (`CecProcInterpTest`)

ISA-free (`0` Amd64/Arm64 imports, `<= std3`) end-to-end test and demo suite for
`LeanQbe.T.Examples.Native.CecProc`:
1. Strict `#assert_std3` audits across every core definition and theorem of `CecProc`.
2. `attest`-contract `run_meta` verification: `Std3Guard.ensureStd3ClosedOfType` on `cecProc`,
   `cecProcKitten`, and `cecInterpRealization`; `@[interp_realization]` registry lookup
   (`unitConst?` + `findInterpRealization?`); `Kernel.isDefEq` fast `lenOnly` domain check; and
   `nativeArenaDomSized` validation on encoded circuit payloads.
3. Real multi-bit combinational circuit equivalence & counterexample theorems (`<= std3`):
   - 2-bit ripple-carry adder vs carry-lookahead adder (`5` PIs, `3` outputs, different topologies
     and XOR associativity — requires Tier-1 Kitten SAT solving, not strash alone).
   - 2:1 mux AND-OR encoding vs XOR-based encoding (`3` PIs, `1` output).
   - Buggy 2-bit CLA adder (missing `p1 ∧ p0 ∧ cin` term) with `CEX_PI` counterexample witness.
4. Live execution of the `523`-function `cecInterpRealization` via compiled `decodeFlatModule` +
   `interpFlatCallBA` (plus differential check against spec `interpFlatCall`) verifying:
   - `nvProbBs` (`20#64`), `nvBadProbBs` + `nvCexHintsBs` (`10#64`), `nvKProbBs` (`20#64`),
   - 2-bit ripple vs CLA adder (`20#64`), 2:1 AND-OR vs XOR mux (`20#64`),
   - buggy 2-bit adder + `CEX_PI` (`10#64`), and malformed `CEC2` payload (`0#64`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecProcInterpTest

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Proofs.FullNv
open LeanQbe.T.Examples.Cec.Proofs.FullNvKitten
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Native.CecProc

/-! ## 1. Real Combinational Circuit AIG Fixtures -/

/-- Build a 1-bit full adder `(sum, cout)` in `g` via standard ripple-carry equations:
`axb = a ⊕ b`, `sum = axb ⊕ cin`, `cout = (a ∧ b) ∨ (cin ∧ axb)`. -/
def addFullAdderRipple (g : Aig) (a b cin : UInt32) : Aig × UInt32 × UInt32 :=
  let (g1, axb) := aigXor g a b
  let (g2, sum) := aigXor g1 axb cin
  let (g3, ab) := aigMkAnd g2 a b
  let (g4, caxb) := aigMkAnd g3 cin axb
  let (g5, cout) := aigOr g4 ab caxb
  (g5, sum, cout)

/-- 2-bit ripple-carry adder AIG (`5` PIs: `a0=2, a1=4, b0=6, b1=8, cin=10`;
outputs `[s0, s1, cout]`). -/
def adder2RipplePair : Aig × List UInt32 :=
  let g0 : Aig := { A := 5, nodes := #[] }
  let (g1, s0, c1) := addFullAdderRipple g0 2 6 10
  let (g2, s1, cout) := addFullAdderRipple g1 4 8 c1
  (g2, [s0, s1, cout])

def adder2RippleAig : Aig := adder2RipplePair.1
def adder2RippleOuts : List UInt32 := adder2RipplePair.2

/-- 2-bit carry-lookahead adder AIG (`5` PIs: `a0=2, a1=4, b0=6, b1=8, cin=10`;
outputs `[s0, s1, cout]`) with distinct propagate/generate carry tree and re-associated XOR sums
so structural hashing cannot collapse it without SAT refutation. -/
def adder2ClaPair : Aig × List UInt32 :=
  let g0 : Aig := { A := 5, nodes := #[] }
  let (g1, p0) := aigOr g0 2 6
  let (g2, g0Bit) := aigMkAnd g1 2 6
  let (g3, p1) := aigOr g2 4 8
  let (g4, g1Bit) := aigMkAnd g3 4 8
  let (g5, p0c) := aigMkAnd g4 p0 10
  let (g6, c1) := aigOr g5 g0Bit p0c
  let (g7, p1g0) := aigMkAnd g6 p1 g0Bit
  let (g8, p1p0) := aigMkAnd g7 p1 p0
  let (g9, p1p0c) := aigMkAnd g8 p1p0 10
  let (g10, g1OrP1g0) := aigOr g9 g1Bit p1g0
  let (g11, cout) := aigOr g10 g1OrP1g0 p1p0c
  let (g12, b0c) := aigXor g11 6 10
  let (g13, s0) := aigXor g12 2 b0c
  let (g14, b1c1) := aigXor g13 8 c1
  let (g15, s1) := aigXor g14 4 b1c1
  (g15, [s0, s1, cout])

def adder2ClaAig : Aig := adder2ClaPair.1
def adder2ClaOuts : List UInt32 := adder2ClaPair.2

/-- Buggy 2-bit CLA adder missing the `p1 ∧ p0 ∧ cin` carry-out term (`cout = g1 ∨ (p1 ∧ g0)`). -/
def adder2BuggyPair : Aig × List UInt32 :=
  let g0 : Aig := { A := 5, nodes := #[] }
  let (g1, p0) := aigOr g0 2 6
  let (g2, g0Bit) := aigMkAnd g1 2 6
  let (g3, p1) := aigOr g2 4 8
  let (g4, g1Bit) := aigMkAnd g3 4 8
  let (g5, p0c) := aigMkAnd g4 p0 10
  let (g6, c1) := aigOr g5 g0Bit p0c
  let (g7, p1g0) := aigMkAnd g6 p1 g0Bit
  let (g8, coutBuggy) := aigOr g7 g1Bit p1g0
  let (g9, b0c) := aigXor g8 6 10
  let (g10, s0) := aigXor g9 2 b0c
  let (g11, b1c1) := aigXor g10 8 c1
  let (g12, s1) := aigXor g11 4 b1c1
  (g12, [s0, s1, coutBuggy])

def adder2BuggyAig : Aig := adder2BuggyPair.1
def adder2BuggyOuts : List UInt32 := adder2BuggyPair.2

/-- `CEH2` counterexample hint for `adder2Buggy`: `a = 0b11, b = 0b00, cin = 1`
(PI bits `0, 1, 4` set → word `0x13`). -/
def adder2BuggyHints : List UInt8 :=
  encodeCecHints [.cexPi #[0x13]]

/-- 2:1 mux via standard AND-OR encoding (`3` PIs: `sel=2, d0=4, d1=6`):
`(sel ∧ d1) ∨ (¬sel ∧ d0)`. -/
def muxAndOrPair : Aig × List UInt32 :=
  let g0 : Aig := { A := 3, nodes := #[] }
  let (g1, t1) := aigMkAnd g0 2 6
  let (g2, t0) := aigMkAnd g1 3 4
  let (g3, out) := aigOr g2 t1 t0
  (g3, [out])

def muxAndOrAig : Aig := muxAndOrPair.1
def muxAndOrOuts : List UInt32 := muxAndOrPair.2

/-- 2:1 mux via XOR encoding (`3` PIs: `sel=2, d0=4, d1=6`): `d0 ⊕ (sel ∧ (d0 ⊕ d1))`. -/
def muxXorPair : Aig × List UInt32 :=
  let g0 : Aig := { A := 3, nodes := #[] }
  let (g1, d01) := aigXor g0 4 6
  let (g2, sd) := aigMkAnd g1 2 d01
  let (g3, out) := aigXor g2 4 sd
  (g3, [out])

def muxXorAig : Aig := muxXorPair.1
def muxXorOuts : List UInt32 := muxXorPair.2

/-! ## 2. Machine-Checked `<= std3` Circuit Equivalence & Counterexample Theorems -/

def adder2Prob : CecProb :=
  combMiterProb adder2RippleAig adder2RippleOuts adder2ClaAig adder2ClaOuts

def adder2ProbBytes : List UInt8 :=
  encodeCecProbOf adder2Prob

def muxProb : CecProb :=
  combMiterProb muxAndOrAig muxAndOrOuts muxXorAig muxXorOuts

def muxProbBytes : List UInt8 :=
  encodeCecProbOf muxProb

def adder2BuggyProb : CecProb :=
  combMiterProb adder2RippleAig adder2RippleOuts adder2BuggyAig adder2BuggyOuts

def adder2BuggyProbBytes : List UInt8 :=
  encodeCecProbOf adder2BuggyProb

private theorem adder2_pairWf :
    checkCombPairWf adder2RippleAig adder2RippleOuts adder2ClaAig adder2ClaOuts = true := by
  decide

private theorem mux_pairWf :
    checkCombPairWf muxAndOrAig muxAndOrOuts muxXorAig muxXorOuts = true := by
  decide

private theorem adder2Buggy_pairWf :
    checkCombPairWf adder2RippleAig adder2RippleOuts adder2BuggyAig adder2BuggyOuts = true := by
  decide

private theorem adder2_probWf : ProbWf adder2Prob :=
  probWf_of_checkCombPairWf adder2_pairWf

private theorem nvKProb_wf : ProbWf nvKProb :=
  probWf_of_checkProbWf (by decide)

private theorem adder2RippleOuts_len : adder2RippleOuts.length = 3 := rfl
private theorem adder2ClaOuts_len : adder2ClaOuts.length = 3 := rfl
private theorem adder2BuggyOuts_len : adder2BuggyOuts.length = 3 := rfl

private theorem adder2_domKitten :
    cecDom cecWorkCapKitten #[adder2ProbBytes, []] = true :=
  cecDom_combMiter_of_le (by decide)

private theorem mux_domKitten :
    cecDom cecWorkCapKitten #[muxProbBytes, []] = true :=
  cecDom_combMiter_of_le (by decide)

private theorem adder2Buggy_domDefault :
    cecDom cecWorkCapDefault #[adder2BuggyProbBytes, adder2BuggyHints] = true :=
  cecDom_combMiter_of_le (by decide)

/-- `runExec`-facing `SizedBytes` theorem: a `20#64` `cecPost` observation closes universal 3-bit
combinational equivalence between `adder2RippleAig` and `adder2ClaAig` for all `ρ : Nat → Bool`. -/
theorem adder2_equiv_of_sizedPost
    (sb0 sb1 : SizedBytes)
    (hsb0 : sb0.toList = adder2ProbBytes)
    (hpost : cecPost (sizedInputs #[sb0, sb1]) ⟨cecAccept64, sizedOutputs #[]⟩) :
    ∀ (ρ : Nat → Bool) (i : Nat) (hi : i < 3),
      adder2RippleAig.evalLit ρ (adder2RippleOuts[i]'(adder2RippleOuts_len.symm ▸ hi)) =
      adder2ClaAig.evalLit ρ (adder2ClaOuts[i]'(adder2ClaOuts_len.symm ▸ hi)) := by
  obtain ⟨_, heq⟩ := cecProveEquivOfSized adder2_pairWf hsb0 hpost
  intro ρ i hi
  exact heq ρ i (adder2RippleOuts_len.symm ▸ hi)

/-- Direct `.interp` (`interpFlatCallBA` + `cecInterpRealization`) theorem closing universal 3-bit
combinational equivalence between the ripple-carry and carry-lookahead 2-bit adders. -/
theorem adder2_equiv_of_interpBA {fm : FlatModule} {fuel : Nat}
    (hdec : decodeFlatModule cecInterpRealization.flatNat = some fm)
    (hrun : (interpFlatCallBA fm "cec_check_bytes" (cecAbi cecWorkCapKitten)
      (inputsToByteArrays #[adder2ProbBytes, []]) fuel).toCallResult = .ok ⟨cecAccept64, #[]⟩) :
    ∀ (ρ : Nat → Bool) (i : Nat) (hi : i < 3),
      adder2RippleAig.evalLit ρ (adder2RippleOuts[i]'(adder2RippleOuts_len.symm ▸ hi)) =
      adder2ClaAig.evalLit ρ (adder2ClaOuts[i]'(adder2ClaOuts_len.symm ▸ hi)) := by
  obtain ⟨_, heq⟩ := cecProveEquivOfInterpBA cecInterpRealization hdec adder2_pairWf
    adder2_domKitten hrun
  intro ρ i hi
  exact heq ρ i (adder2RippleOuts_len.symm ▸ hi)

/-- Direct `NativeProc.Returns` theorem closing universal 2:1 mux equivalence (AND-OR vs XOR). -/
theorem mux_equiv_of_returns
    (hret : cecProcKitten.Returns #[muxProbBytes, []] ⟨cecAccept64, #[]⟩) :
    ∀ ρ : Nat → Bool,
      muxAndOrAig.evalLit ρ (muxAndOrOuts[0]'(by decide)) =
      muxXorAig.evalLit ρ (muxXorOuts[0]'(by decide)) := by
  obtain ⟨_, heq⟩ := cecProveEquiv mux_pairWf hret
  intro ρ
  exact heq ρ 0 (by decide)

/-- Direct `NativeProc.Returns` theorem extracting a concrete counterexample witness for the buggy
2-bit CLA adder when `cecProc` returns `10#64`. -/
theorem adder2Buggy_nonequiv_of_returns
    (hret : (cecProc cecWorkCapDefault).Returns
      #[adder2BuggyProbBytes, adder2BuggyHints] ⟨cecSat64, #[]⟩) :
    ∃ (ρ : Nat → Bool) (i : Nat) (hi : i < 3),
      adder2RippleAig.evalLit ρ (adder2RippleOuts[i]'(adder2RippleOuts_len.symm ▸ hi)) ≠
      adder2BuggyAig.evalLit ρ (adder2BuggyOuts[i]'(adder2BuggyOuts_len.symm ▸ hi)) := by
  obtain ⟨_, ρ, i, hi, hne⟩ := cecProveNonEquiv adder2Buggy_pairWf hret
  exact ⟨ρ, i, adder2RippleOuts_len ▸ hi, hne⟩

/-- Unconditional machine-free non-vacuity: `cecProcKitten` is consistent and admits a valid
`Returns` observation on `adder2ProbBytes`. -/
theorem adder2_cecProc_exists_returns :
    ∃ obs, cecProcKitten.Returns #[adder2ProbBytes, []] obs ∧
      cecPost #[adder2ProbBytes, []] obs :=
  cecProc_exists_returns adder2_domKitten

/-! ## 3. Strict `#assert_std3` Audits on `CecProc` & Circuit Theorems -/

#assert_std3 LeanQbe.T.Examples.Native.CecProc.cecUnit
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cecUnit_externs
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cecUnit_exits
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cecInterpRealization
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cecInterpRealizationOfChunks
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cecAbi
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cecDom
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cecPost
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cec_callSpec
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cecProc_sound
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cecProc
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cecProcKitten
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cecDom_of_len_le
#assert_std3 LeanQbe.T.Examples.Native.CecProc.encodeCecProbOf_length
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cecDom_encode_of_le
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cecDom_nvAccept
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cecDom_nvCex
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cecProc_consistent
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cecProc_exists_returns
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cec_interp_returns
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cec_interpBA_returns
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cec_interpKernel_returns
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cec_interpReal_returns
#assert_std3 LeanQbe.T.Examples.Native.CecProc.miterEquiv_of_cecPost
#assert_std3 LeanQbe.T.Examples.Native.CecProc.miterNonEquiv_of_cecPost
#assert_std3 LeanQbe.T.Examples.Native.CecProc.miterEquiv_of_cec_returns
#assert_std3 LeanQbe.T.Examples.Native.CecProc.miterNonEquiv_of_cec_returns
#assert_std3 LeanQbe.T.Examples.Native.CecProc.miterEquiv_of_cecPost_sized
#assert_std3 LeanQbe.T.Examples.Native.CecProc.miterNonEquiv_of_cecPost_sized
#assert_std3 LeanQbe.T.Examples.Native.CecProc.aig_equiv_of_cec_returns
#assert_std3 LeanQbe.T.Examples.Native.CecProc.aig_litEquiv_of_cec_returns
#assert_std3 LeanQbe.T.Examples.Native.CecProc.aig_litEquiv_of_cecPost_sized
#assert_std3 LeanQbe.T.Examples.Native.CecProc.aig_litNonEquiv_of_cec_returns
#assert_std3 LeanQbe.T.Examples.Native.CecProc.probWf_of_checkProbWf
#assert_std3 LeanQbe.T.Examples.Native.CecProc.probWf_of_checkCombPairWf
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cecDom_combMiter_of_le
#assert_std3 LeanQbe.T.Examples.Native.CecProc.combMiterAig_wf
#assert_std3 LeanQbe.T.Examples.Native.CecProc.combMiterProb_wf
#assert_std3 LeanQbe.T.Examples.Native.CecProc.combMiter_equiv
#assert_std3 LeanQbe.T.Examples.Native.CecProc.combMiter_nonequiv
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cecProveEquivOfPost
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cecProveEquiv
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cecProveEquivOfSized
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cecProveEquivOfInterpBA
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cecProveNonEquiv
#assert_std3 LeanQbe.T.Examples.Native.CecProc.cecProveNonEquivOfInterpBA
#assert_std3 adder2_probWf
#assert_std3 nvKProb_wf
#assert_std3 adder2_equiv_of_sizedPost
#assert_std3 adder2_equiv_of_interpBA
#assert_std3 mux_equiv_of_returns
#assert_std3 adder2Buggy_nonequiv_of_returns
#assert_std3 adder2_cecProc_exists_returns

/-! ## 4. `attest`-Contract Meta Verification (`Std3Guard` + `@[interp_realization]` Registry) -/

run_meta do
  let env := (← Lean.getEnv).setExporting false
  let procDefault := Lean.mkApp (Lean.mkConst ``cecProc) (Lean.mkNatLit cecWorkCapDefault)
  let procKitten := Lean.mkConst ``cecProcKitten
  let unitE := Lean.mkConst ``cecUnit
  LeanQbe.T.Native.Std3Guard.ensureStd3ClosedOfType procDefault (Lean.mkConst ``NativeProc)
  LeanQbe.T.Native.Std3Guard.ensureStd3ClosedOfType procKitten (Lean.mkConst ``NativeProc)
  LeanQbe.T.Native.Std3Guard.ensureStd3ClosedOfType (Lean.mkConst ``cecInterpRealization)
    (Lean.mkApp (Lean.mkConst ``InterpRealization) unitE)
  let u1 := unitConst? env (Lean.mkApp (Lean.mkConst ``NativeProc.unit) procDefault)
  unless u1 == some ``cecUnit do
    throwError "unitConst? failed on `cecProc`: got {u1}"
  let u2 := unitConst? env (Lean.mkApp (Lean.mkConst ``NativeProc.unit) procKitten)
  unless u2 == some ``cecUnit do
    throwError "unitConst? failed on `cecProcKitten`: got {u2}"
  let ir? := findInterpRealization? env ``cecUnit
  unless ir? == some ``cecInterpRealization do
    throwError "findInterpRealization? failed for `cecUnit`: got {ir?}"
  let abiE := Lean.mkApp (Lean.mkConst ``NativeProc.abi) procKitten
  let domE := Lean.mkApp (Lean.mkConst ``NativeProc.dom) procKitten
  let maxE := Lean.mkConst ``maxNativeArenaBytes
  let isLenOnly :=
    (Lean.Kernel.isDefEq env {} domE
      (Lean.mkApp2 (Lean.mkConst ``nativeArenaDom) abiE maxE)) matches .ok true
  unless isLenOnly do
    throwError "cecDom is not kernel-defeq to nativeArenaDom (fast lenOnly path broken)"
  let bsE ← mkSizedBytesArray #[ByteArray.mk adder2ProbBytes.toArray, ByteArray.empty]
  kBoolTrue env "nativeArenaDomSized rejected valid 2-bit adder payload"
    (Lean.mkApp3 (Lean.mkConst ``nativeArenaDomSized) abiE bsE maxE)

/-! ## 5. Live `.interp` Execution of `523`-Fn `cecInterpRealization` on Real Circuits -/

meta def checkCecInterpRun (label : String) (fm : FlatModule) (workCap : Nat)
    (probBs hintsBs : List UInt8) (wantRc : UInt64) (fuel : Nat := 2000000)
    (checkDiff : Bool := false) : IO Unit := do
  let ins : NativeInputs := #[probBs, hintsBs]
  let inputs := inputsToByteArrays ins
  let abi := cecAbi workCap
  let t0 ← IO.monoNanosNow
  let rBA := interpFlatCallBA fm "cec_check_bytes" abi inputs fuel
  let t1 ← IO.monoNanosNow
  let ms := (t1 - t0).toFloat / 1000000.0
  match rBA with
  | .ok rc outs =>
    if rc != wantRc || !outs.isEmpty then
      throw <| IO.userError s!"{label}: expected rc={wantRc} outs=[], got rc={rc} outs={outs.size}"
    if checkDiff then
      let rSpec := interpFlatCall fm "cec_check_bytes" abi ins fuel
      if rBA.toCallResult != rSpec then
        throw <| IO.userError s!"{label}: interpFlatCallBA != interpFlatCall"
    IO.println s!"[cec-interp {label}] rc={rc} ({ms} ms)"
  | .outOfFuel =>
    throw <| IO.userError s!"{label}: interpFlatCallBA ran out of fuel ({fuel})"
  | .ub =>
    throw <| IO.userError s!"{label}: interpFlatCallBA hit UB"
  | .badAbi =>
    throw <| IO.userError s!"{label}: interpFlatCallBA returned badAbi"

#eval show IO Unit from do
  let some fm := decodeFlatModule cecInterpRealization.flatNat
    | throw <| IO.userError "decodeFlatModule cecInterpRealization.flatNat failed"
  if fm.fns.size != 523 then
    throw <| IO.userError s!"expected 523 fns in cecUnit FlatModule, got {fm.fns.size}"
  -- 1. NV-1 Tier-0 accept (`20`), NV-1 `CEX_PI` (`10`), and differential check vs `interpFlatCall`
  checkCecInterpRun "NV-1 Tier-0 accept" fm cecWorkCapSmoke nvProbBs [] 20 (checkDiff := true)
  checkCecInterpRun "NV-1 CEX_PI" fm cecWorkCapSmoke nvBadProbBs nvCexHintsBs 10 (checkDiff := true)
  -- 2. NV-1 Tier-1 Kitten (`2`-PI / `2`-gate, empty hints)
  checkCecInterpRun "NV-1 Tier-1 Kitten" fm cecWorkCapKitten nvKProbBs [] 20
  -- 3. Real combinational circuit: 2:1 mux AND-OR vs XOR encoding (empty hints -> Kitten `20`)
  checkCecInterpRun "2:1 Mux (AND-OR vs XOR)" fm cecWorkCapKitten muxProbBytes [] 20
  -- 4. Real multi-bit circuit: 2-bit ripple-carry vs CLA adder (empty hints -> Kitten `20`)
  checkCecInterpRun "2-bit Adder (Ripple vs CLA)" fm cecWorkCapKitten adder2ProbBytes [] 20
  -- 5. Buggy 2-bit CLA adder + `CEX_PI` hint -> verified counterexample (`10`)
  checkCecInterpRun "2-bit Buggy Adder (CEX_PI)" fm cecWorkCapDefault
    adder2BuggyProbBytes adder2BuggyHints 10
  -- 6. Malformed `CEC2` payload -> safe reject (`0`)
  checkCecInterpRun "Malformed CEC2 reject" fm cecWorkCapSmoke [0, 1, 2, 3] [] 0

end LeanQbeTest.T.CecProcInterpTest
