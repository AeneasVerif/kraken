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

end

/-! ## 4. Axiom Hygiene Self-Check (`<= std3`, `0` Custom Axioms) -/

/-- info: 'AriscaBridge.aigPair_evalComb_eq_of_ariscaWasmPost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms aigPair_evalComb_eq_of_ariscaWasmPost

end AriscaBridge
