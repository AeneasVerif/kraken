/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.Native.AriscaWasm
public import LeanQbe.T.Examples.Native.AriscaWasmShipped
public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Bitblast.Ref.BVProgInit
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigToBvp1

/-!
# Arch-Free Tier-0 `shippedAriscaWasmUnit` AIG-Pair & Unconditional `MulStage1` Bridge
  (`AriscaBridge`)

Pure-Lean `<= std3` (`0` `LeanQbeAttest`, `0` `MetaM`, `0` custom axioms) `shippedAriscaProc`
binding, symbolic soundness bridge (`aigPair_evalComb_eq_of_ariscaWasmPost`), and unconditional
`132`-FF `MulStage1` congruence theorems (`mulStage1_uncond_equiv_of_lanes_and_shell`,
`mulStage1_evalComb_congr_of_lanes_and_shell`).

The chip-agnostic AIG-pair to `BVP1` encoder (`encodeAigPairToBvp1`) and its symbolic soundness
proof (`evalComb_eq_of_encodeAigPairToBvp1_unsat`) live in `LeanQbe.T.Examples.Cec.Seq.AigToBvp1`
and are re-exported here for backwards compatibility.
-/

set_option autoImplicit false

namespace AriscaBridge

open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Seq.AigToBvp1
open LeanQbe.T.Examples.Native.AriscaWasm
open LeanQbe.T.Examples.Native.AriscaWasmShipped

export LeanQbe.T.Examples.Cec.Seq.AigToBvp1 (
  rightLitNode emitVarTableAux emitPiNodesAux emitGateNodesAux emitOutChainAux
  encodeAigPairToBvp1 assignOfBoolEnv evalComb_eq_of_encodeAigPairToBvp1_unsat
)

/-! ## 1. Closed Arch-Free `shippedAriscaProc` (Direct `shippedAriscaWasmUnit` Binding) -/

@[expose] public section

/-- Closed `NativeProc` for `shippedAriscaWasmUnit` at arbitrary `(wmemCap, workCap)`, exposing
`unit := shippedAriscaWasmUnit` directly so `LeanQbe.Attest.runExec` discovers
`@[native_realization] shippedAriscaRealX64` (and `@[interp_realization] shippedAriscaInterpReal`).
-/
def shippedAriscaProc (wmemCap workCap : Nat) : NativeProc where
  unit := shippedAriscaWasmUnit
  fn := "bv_solve_bytes_arisca_native"
  abi := ariscaWasmAbi wmemCap workCap
  dom := ariscaWasmDom wmemCap workCap
  post := ariscaWasmPost
  spec := shippedAriscaWasm_callSpec wmemCap workCap

def shippedAriscaProcTier0 : NativeProc := shippedAriscaProc tier0WmemCap tier0WorkCap
def shippedAriscaProcTier1 : NativeProc := shippedAriscaProc tier1WmemCap tier1WorkCap
def shippedAriscaProcTier2 : NativeProc := shippedAriscaProc tier2WmemCap tier2WorkCap

/-- `SizedBytes` `BVP1` pack for `ws : List Nat` via balanced-split `bvWordsEncodeSplit`. -/
def bvp1WordsSized (ws : List Nat) : SizedBytes :=
  ⟨4 * ws.length, bvWordsEncodeSplit ws⟩

/-- Attested `BVP1` combinational equivalence pack witness extracted directly from
`ariscaWasmPost` (`rc = 20#64`, zero kernel `BVP1` parsing). -/
def AttestedBvp1PairPack (sb : SizedBytes) : Prop :=
  ∀ prog : BVProgInit.BVLogicalExpr, BVProgInit.parse sb.toList = some prog → prog.Unsat

end

/-! ## 2. `ariscaWasmPost` Soundness Bridges (`<= std3`) -/

public section

/-- **Main Arch-Free `<= std3` Soundness Bridge (`aigPair_evalComb_eq_of_ariscaWasmPost`):**
Turns any `ariscaWasmPost` (`rc = 20#64`) returned by `LeanQbe.Attest.runExec` / `runExecBatch`
on `shippedAriscaProc` directly into `∀ iv : Nat → Bool, gA.evalComb iv = gB.evalComb iv`
(zero kernel `BVP1` parsing, zero custom axioms). -/
theorem aigPair_evalComb_eq_of_ariscaWasmPost {gA gB : AigerSeq}
    (hWfA : gA.Wf) (hWfB : gB.Wf)
    (ws : List Nat) (n : Nat) {outs : NativeOutputs}
    (hEnc : encodeAigPairToBvp1 gA gB = some ws)
    (hNat : bvWordsEncodeSplit ws = n)
    (hPost : ariscaWasmPost (sizedInputs #[⟨4 * ws.length, n⟩]) ⟨20#64, outs⟩) :
    ∀ iv : Nat → Bool, gA.evalComb iv = gB.evalComb iv := by
  obtain ⟨prog, hParse, hImp⟩ := evalComb_eq_of_encodeAigPairToBvp1_unsat hWfA hWfB hEnc
  have hUnsat : prog.Unsat :=
    unsat_of_arisca_wasm_init_sizedBytes ws prog n
      (fun h20 hpos p hp => hPost h20 hpos p hp) hParse hNat
  exact hImp hUnsat

/-- Extract `AttestedBvp1PairPack sb` directly from `ariscaWasmPost` (`rc = 20#64`, `<= std3`). -/
theorem attestedBvp1PairPack_of_ariscaWasmPost {sb : SizedBytes} {outs : NativeOutputs}
    (hPost : ariscaWasmPost (sizedInputs #[sb]) ⟨20#64, outs⟩) :
    AttestedBvp1PairPack sb := fun prog hParse =>
  hPost rfl (by simp [sizedInputs]) prog (by simpa [sizedInputs] using hParse)

/-! ## 3. Unconditional `132`-FF `MulStage1` Congruence Theorems (`<= std3`) -/

/-- **Unconditional `132`-FF `MulStage1` Equivalence Theorem (`<= std3`):**
Given:
1. Bit-exact equivalence of the `4` pure combinational partial-product lanes (`ll_32`, `lh_34`,
   `hl_34`, `hh_32`, discharged in-process via `shippedAriscaProc` `runExecBatch`),
2. Agreement of the extracted operand wires `(rs1, rs2, mulOp)` across Gold and Silicon, and
3. Unconditional equivalence of the `132`-FF clock/enable/reset shell with the `4` lane outputs
   abstracted as a shared `132`-bit input `m_in` (discharged in-process via `cecFdProc`),

derives **unconditional** `∀ inp st, next_gold = next_impl` across ALL inputs and states
(eliminating `rs1 = rs2 = 0` and `wb.valid = mem.valid = 0` restrictions). -/
theorem mulStage1_uncond_equiv_of_lanes_and_shell {In State Out : Type}
    (rs1Gold rs1Impl rs2Gold rs2Impl : In → State → BitVec 32)
    (opGold opImpl : In → State → BitVec 2)
    (llGold llImpl : BitVec 16 → BitVec 16 → BitVec 32)
    (lhGold lhImpl : BitVec 16 → BitVec 16 → BitVec 2 → BitVec 34)
    (hlGold hlImpl : BitVec 16 → BitVec 16 → BitVec 2 → BitVec 34)
    (hhGold hhImpl : BitVec 16 → BitVec 16 → BitVec 2 → BitVec 32)
    (shellGold shellImpl :
      In → State → (BitVec 32 × BitVec 34 × BitVec 34 × BitVec 32) → Out)
    (hLL : ∀ a b, llGold a b = llImpl a b)
    (hLH : ∀ a b op, lhGold a b op = lhImpl a b op)
    (hHL : ∀ a b op, hlGold a b op = hlImpl a b op)
    (hHH : ∀ a b op, hhGold a b op = hhImpl a b op)
    (hOps : ∀ inp st,
      rs1Gold inp st = rs1Impl inp st ∧
      rs2Gold inp st = rs2Impl inp st ∧
      opGold inp st = opImpl inp st)
    (hShell : ∀ inp st mIn, shellGold inp st mIn = shellImpl inp st mIn) :
    ∀ inp st,
      let aLoG := BitVec.extractLsb' 0 16 (rs1Gold inp st)
      let aHiG := BitVec.extractLsb' 16 16 (rs1Gold inp st)
      let bLoG := BitVec.extractLsb' 0 16 (rs2Gold inp st)
      let bHiG := BitVec.extractLsb' 16 16 (rs2Gold inp st)
      let opG  := opGold inp st
      let aLoI := BitVec.extractLsb' 0 16 (rs1Impl inp st)
      let aHiI := BitVec.extractLsb' 16 16 (rs1Impl inp st)
      let bLoI := BitVec.extractLsb' 0 16 (rs2Impl inp st)
      let bHiI := BitVec.extractLsb' 16 16 (rs2Impl inp st)
      let opI  := opImpl inp st
      shellGold inp st
        (llGold aLoG bLoG, lhGold aLoG bHiG opG, hlGold aHiG bLoG opG, hhGold aHiG bHiG opG) =
      shellImpl inp st
        (llImpl aLoI bLoI, lhImpl aLoI bHiI opI, hlImpl aHiI bLoI opI, hhImpl aHiI bHiI opI) := by
  intro inp st
  obtain ⟨hR1, hR2, hOp⟩ := hOps inp st
  dsimp only
  rw [hR1, hR2, hOp, hLL, hLH, hHL, hHH]
  exact hShell inp st _

/-- Bit-level `AigerSeq.evalComb` specialization of `mulStage1_uncond_equiv_of_lanes_and_shell`:
combines `4` `shippedAriscaProc`-proved combinational AIG lane equalities with a `cecFdProc`-proved
shell equality into full `132`-FF next-state agreement (`<= std3`). -/
theorem mulStage1_evalComb_congr_of_lanes_and_shell {α β : Type}
    (gLL_G gLL_I gLH_G gLH_I gHL_G gHL_I gHH_G gHH_I : AigerSeq)
    (envLL envLH envHL envHH : α → Nat → Bool)
    (shellG shellI : α → List Bool → List Bool → List Bool → List Bool → β)
    (hLL : ∀ iv, gLL_G.evalComb iv = gLL_I.evalComb iv)
    (hLH : ∀ iv, gLH_G.evalComb iv = gLH_I.evalComb iv)
    (hHL : ∀ iv, gHL_G.evalComb iv = gHL_I.evalComb iv)
    (hHH : ∀ iv, gHH_G.evalComb iv = gHH_I.evalComb iv)
    (hShell : ∀ x mLL mLH mHL mHH, shellG x mLL mLH mHL mHH = shellI x mLL mLH mHL mHH) :
    ∀ x,
      shellG x (gLL_G.evalComb (envLL x)) (gLH_G.evalComb (envLH x))
               (gHL_G.evalComb (envHL x)) (gHH_G.evalComb (envHH x)) =
      shellI x (gLL_I.evalComb (envLL x)) (gLH_I.evalComb (envLH x))
               (gHL_I.evalComb (envHL x)) (gHH_I.evalComb (envHH x)) := by
  intro x
  rw [hLL (envLL x), hLH (envLH x), hHL (envHL x), hHH (envHH x)]
  exact hShell x _ _ _ _

end

/-! ## 4. Axiom Hygiene Self-Check (`<= std3`, `0` Custom Axioms) -/

/-- info: 'AriscaBridge.aigPair_evalComb_eq_of_ariscaWasmPost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms aigPair_evalComb_eq_of_ariscaWasmPost

/-- info: 'AriscaBridge.mulStage1_uncond_equiv_of_lanes_and_shell' does not depend on any
axioms -/
#guard_msgs (whitespace := lax) in #print axioms mulStage1_uncond_equiv_of_lanes_and_shell

/-- info: 'AriscaBridge.mulStage1_evalComb_congr_of_lanes_and_shell' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mulStage1_evalComb_congr_of_lanes_and_shell

end AriscaBridge
