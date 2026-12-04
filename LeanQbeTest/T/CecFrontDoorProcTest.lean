/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Native.CecFrontDoorProc
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Examples.Native.CecFrontDoorProc
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.ExecConfig

/-!
# Arch-Free `CecFrontDoorProc` & Verified `.interp` Tests (`CecFrontDoorProcTest`)

ISA-free (`0` Amd64/Arm64 imports, `<= std3`) test suite for
`LeanQbe.T.Examples.Native.CecFrontDoorProc`:
1. Pure binary AIGER (`L = 0` combinational 2:1 mux + `L > 0` sequential `RMAP1`) fixtures and
   one-shot `<= std3` theorems (`AigerSeq.evalComb`, `FdSeqResult` / `TraceEquiv`, `FdStepSat`,
   `.Returns`, `SizedBytes`, and live `.interp` `interpFlatCallBA`).
2. Strict `#assert_std3` and `#print axioms` audits across all `CecFrontDoorProc` exports and
   test theorems (`<= [propext, Classical.choice, Quot.sound]`, `0` sorry/unsafe/native_decide).
3. `attest`-contract `run_meta` audits: `Std3Guard.ensureStd3ClosedOfType`, `@[interp_realization]`
   registry lookup, `Kernel.isDefEq` O(1) domain check, and `nativeArenaDomSized` validation.
4. Live execution of the `544`-function `cecFdInterpRealization` via compiled `decodeFlatModule` +
   `interpFlatCallBA` (plus differential checks vs `interpFlatCall`) across combinational (`L = 0`),
   sequential (`L = 1` & `L = 2/3` with `RMAP1`), CEX (`10`), and malformed rejects (`0`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecFrontDoorProcTest

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv
open LeanQbe.T.Examples.Native.CecFrontDoorProc

/-! ## 1. Concrete Binary AIGER (`L = 0` Combinational & `L >= 1` Sequential) Fixtures -/

private def u32BytesLE (w : Nat) : List UInt8 :=
  [ UInt8.ofNat (w % 256), UInt8.ofNat ((w / 256) % 256),
    UInt8.ofNat ((w / 65536) % 256), UInt8.ofNat ((w / 16777216) % 256) ]

private def encWords (ws : List Nat) : List UInt8 := ws.flatMap u32BytesLE

private def ascii (cs : List Char) : List UInt8 := cs.map fun c => UInt8.ofNat c.toNat

/-- 2:1 mux binary AIGER (`I = 3, L = 0, O = 1, A = 3`): `(sel & d1) | (~sel & d0)`. -/
def muxGoldAigBs : List UInt8 :=
  ascii ['a','i','g',' ','6',' ','3',' ','0',' ','1',' ','3','\n','1','3','\n'] ++
    [2, 4, 6, 1, 1, 2]

/-- 2:1 mux XOR-encoded binary AIGER (`I = 3, L = 0, O = 1, A = 7`):
`d0 ^ (sel & (d0 ^ d1))`, structurally distinct from `muxGoldAigBs`. -/
def muxImplAigBs : List UInt8 :=
  ascii ['a','i','g',' ','1','0',' ','3',' ','0',' ','1',' ','7','\n','2','0','\n'] ++
    [2, 2, 3, 2, 1, 2, 2, 10, 2, 10, 3, 10, 1, 2]

def muxGoldSeq : AigerSeq :=
  { I := 3, L := 0, O := 1, A := 3, latchNext := #[], latchReset := #[],
    outs := #[13], ands := #[(2, 6), (3, 4), (9, 11)] }

def muxImplSeq : AigerSeq :=
  { I := 3, L := 0, O := 1, A := 7, latchNext := #[], latchReset := #[], outs := #[20],
    ands := #[(4, 6), (5, 7), (9, 11), (2, 12), (4, 14), (5, 15), (17, 19)] }

def muxPackBs : List UInt8 := encodeFdPairPack muxGoldAigBs muxImplAigBs []
def combNvPackBs : List UInt8 := encodeFdPairPack combGoldBs combImplBs []
def combNePackBs : List UInt8 := encodeFdPairPack combGoldBs neImplBs []
def seqNvPackBs : List UInt8 := encodeFdPairPack seqGoldBs seqImplBs seqRmapBs

/-- Sequential gold (`I = 2, L = 2, O = 1, A = 1`) and 3-latch impl with `RMAP1`. -/
def latGoldBs : List UInt8 :=
  ascii ['a','i','g',' ','5',' ','2',' ','2',' ','1',' ','1','\n',
         '1','0',' ','0','\n','7',' ','1','\n','1','0','\n'] ++ [4, 2]

def latImplBs : List UInt8 :=
  ascii ['a','i','g',' ','5',' ','2',' ','3',' ','1',' ','0','\n',
         '6',' ','1','\n','1',' ','1','\n','1','1',' ','1','0','\n','7','\n']

def latRmapBs : List UInt8 := encWords [0x31504D52, 1, 3, 1, 1, 0xFFFFFFFD, 0xFFFFFFFF, 1, 1]
def latPackBs : List UInt8 := encodeFdPairPack latGoldBs latImplBs latRmapBs

/-- Malformed binary AIGER (zero gate RHS literals `< 2`) for negative reject testing. -/
def badAigBs : List UInt8 :=
  ascii ['a','i','g',' ','2',' ','1',' ','0',' ','1',' ','1','\n','4','\n'] ++ [0, 0]

private theorem muxGold_parse : parseAigerSeq muxGoldAigBs = some muxGoldSeq := by t_kernel_rfl
private theorem muxImpl_parse : parseAigerSeq muxImplAigBs = some muxImplSeq := by t_kernel_rfl

private theorem mux_domKitten : cecFdDom cecFdWorkCapKitten #[muxPackBs, []] = true :=
  cecFdDom_comb_of_le (by decide)

/-! ## 2. Machine-Checked `<= std3` Theorems Over `CecFrontDoorProc` -/

/-- Direct `.interp` (`interpFlatCallBA` + `cecFdInterpRealization`) theorem closing universal
combinational `AigerSeq.evalComb` equivalence between the AND-OR and XOR 2:1 muxes (`L = 0`). -/
theorem mux_evalComb_of_interpBA {fm : FlatModule} {fuel : Nat}
    (hdec : decodeFlatModule cecFdInterpRealization.flatNat = some fm)
    (hrun : (interpFlatCallBA fm "cec_fd_check_bytes" (cecFdAbi cecFdWorkCapKitten)
      (inputsToByteArrays #[muxPackBs, []]) fuel).toCallResult = .ok ⟨fdAccept64, #[]⟩) :
    ∀ iv : Nat → Bool, muxGoldSeq.evalComb iv = muxImplSeq.evalComb iv :=
  (cecFdProveCombEquivOfInterpBA cecFdInterpRealization hdec (by decide) (by decide)
    muxGold_parse muxImpl_parse rfl rfl mux_domKitten hrun).2.2

/-- Direct `NativeProc.Returns` theorem closing `muxGoldSeq.evalComb = muxImplSeq.evalComb`. -/
theorem mux_evalComb_of_returns
    (hret : cecFdProcKitten.Returns #[muxPackBs, []] ⟨fdAccept64, #[]⟩) :
    ∀ iv : Nat → Bool, muxGoldSeq.evalComb iv = muxImplSeq.evalComb iv :=
  (cecFdProveCombEquiv (by decide) (by decide) muxGold_parse muxImpl_parse rfl rfl hret).2.2

/-- `SizedBytes` combinational (`L = 0`) theorem over `FullNv` `combGoldBs` vs `combImplBs`. -/
theorem combNv_evalComb_of_sizedPost (sb0 sb1 : SizedBytes) (hsb0 : sb0.toList = combNvPackBs)
    (hpost : cecFdPost (sizedInputs #[sb0, sb1]) ⟨fdAccept64, sizedOutputs #[]⟩) :
    ∀ iv : Nat → Bool, combGoldSeq.evalComb iv = combImplSeq.evalComb iv :=
  (cecFdProveCombEquivOfSized (by decide) (by decide) combGold_parse combImpl_parse rfl rfl
    hsb0 hpost).2.2

/-- Direct `.interp` theorem closing 1-step sequential `TraceEquiv` on `FullNv` `seqGoldBs` vs
`seqImplBs` under explicit `seqRmapBs`. -/
theorem seqNv_traceEquiv_of_interpBA {fm : FlatModule} {fuel : Nat}
    (hdec : decodeFlatModule cecFdInterpRealization.flatNat = some fm)
    (hrun : (interpFlatCallBA fm "cec_fd_check_bytes" (cecFdAbi cecFdWorkCapSmoke)
      (inputsToByteArrays #[seqNvPackBs, []]) fuel).toCallResult = .ok ⟨fdAccept64, #[]⟩) :
    FdSeqResult seqGoldSeq seqImplSeq seqRmap (parseRMap_wf seqRmap_parse) :=
  cecFdProveSeqEquivOfInterpBA cecFdInterpRealization hdec (by decide) (by decide) (by decide)
    seqGold_parse seqImpl_parse seqRmap_parse cecFdDom_nvSeqAccept hrun

/-- Direct `.interp` counterexample theorem (`10#64 → MiterNonEquiv`) on `FullNv` CEX pair. -/
theorem combNv_nonEquiv_of_interpBA {fm : FlatModule} {fuel : Nat}
    (hdec : decodeFlatModule cecFdInterpRealization.flatNat = some fm)
    (hrun : (interpFlatCallBA fm "cec_fd_check_bytes" (cecFdAbi cecFdWorkCapSmoke)
      (inputsToByteArrays #[combNePackBs, neCexHintsBs]) fuel).toCallResult =
      .ok ⟨fdSat64, #[]⟩) :
    FdStepSat combGoldBs neImplBs [] :=
  cecFdProveNonEquivOfInterpBA cecFdInterpRealization hdec (by decide) (by decide) (by decide)
    cecFdDom_nvCombCex hrun

/-- Unconditional machine-free non-vacuity of `cecFdProcKitten` on the 2:1 mux pair. -/
theorem mux_cecFdProc_exists_returns :
    ∃ obs, cecFdProcKitten.Returns #[muxPackBs, []] obs ∧ cecFdPost #[muxPackBs, []] obs :=
  cecFdProc_exists_returns mux_domKitten

/-! ## 3. Strict `#assert_std3` & `#print axioms` Audits -/

#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdUnit
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdUnit_externs
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdUnit_exits
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdInterpRealization
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdInterpRealizationOfChunks
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdAbi
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdDom
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdPost
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFd_callSpec
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdProc_sound
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdProc
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdProcKitten
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdDom_of_len_le
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdDom_pack_of_le
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdDom_comb_of_le
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdDom_nvCombAccept
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdDom_nvCombCex
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdDom_nvSeqAccept
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdProc_consistent
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdProc_exists_returns
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFd_interp_returns
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFd_interpBA_returns
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFd_interpKernel_returns
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFd_interpReal_returns
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.traceEquiv_of_cecFdPost
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.miterNonEquiv_of_cecFdPost
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.combEquiv_of_cecFdPost
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdProveCombEquivOfPost
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdProveCombEquiv
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdProveCombEquivOfSized
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdProveCombEquivOfInterpBA
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdProveSeqEquivOfPost
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdProveSeqEquiv
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdProveSeqEquivOfSized
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdProveSeqEquivOfInterpBA
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdProveNonEquiv
#assert_std3 LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdProveNonEquivOfInterpBA
#assert_std3 mux_evalComb_of_interpBA
#assert_std3 mux_evalComb_of_returns
#assert_std3 combNv_evalComb_of_sizedPost
#assert_std3 seqNv_traceEquiv_of_interpBA
#assert_std3 combNv_nonEquiv_of_interpBA
#assert_std3 mux_cecFdProc_exists_returns

#print axioms LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdProc_sound
#print axioms LeanQbe.T.Examples.Native.CecFrontDoorProc.cecFdProveCombEquivOfInterpBA
#print axioms mux_evalComb_of_interpBA
#print axioms seqNv_traceEquiv_of_interpBA

/-! ## 4. `attest`-Contract Meta Verification (`Std3Guard` + `@[interp_realization]` Registry) -/

run_meta do
  let env := (← Lean.getEnv).setExporting false
  let procDefault := Lean.mkApp (Lean.mkConst ``cecFdProc) (Lean.mkNatLit cecFdWorkCapDefault)
  let procKitten := Lean.mkConst ``cecFdProcKitten
  let unitE := Lean.mkConst ``cecFdUnit
  LeanQbe.T.Native.Std3Guard.ensureStd3ClosedOfType procDefault (Lean.mkConst ``NativeProc)
  LeanQbe.T.Native.Std3Guard.ensureStd3ClosedOfType procKitten (Lean.mkConst ``NativeProc)
  LeanQbe.T.Native.Std3Guard.ensureStd3ClosedOfType (Lean.mkConst ``cecFdInterpRealization)
    (Lean.mkApp (Lean.mkConst ``InterpRealization) unitE)
  let u1 := unitConst? env (Lean.mkApp (Lean.mkConst ``NativeProc.unit) procDefault)
  unless u1 == some ``cecFdUnit do
    throwError "unitConst? failed on `cecFdProc`: got {u1}"
  let u2 := unitConst? env (Lean.mkApp (Lean.mkConst ``NativeProc.unit) procKitten)
  unless u2 == some ``cecFdUnit do
    throwError "unitConst? failed on `cecFdProcKitten`: got {u2}"
  let ir? := findInterpRealization? env ``cecFdUnit
  unless ir? == some ``cecFdInterpRealization do
    throwError "findInterpRealization? failed for `cecFdUnit`: got {ir?}"
  let abiE := Lean.mkApp (Lean.mkConst ``NativeProc.abi) procKitten
  let domE := Lean.mkApp (Lean.mkConst ``NativeProc.dom) procKitten
  let maxE := Lean.mkConst ``maxNativeArenaBytes
  let isLenOnly :=
    (Lean.Kernel.isDefEq env {} domE
      (Lean.mkApp2 (Lean.mkConst ``nativeArenaDom) abiE maxE)) matches .ok true
  unless isLenOnly do
    throwError "cecFdDom is not kernel-defeq to nativeArenaDom (fast lenOnly path broken)"
  let bsE ← mkSizedBytesArray #[ByteArray.mk muxPackBs.toArray, ByteArray.empty]
  kBoolTrue env "nativeArenaDomSized rejected valid 2:1 mux FDP1 payload"
    (Lean.mkApp3 (Lean.mkConst ``nativeArenaDomSized) abiE bsE maxE)

/-! ## 5. Live `.interp` Execution of `544`-Fn `cecFdInterpRealization` -/

meta def checkCecFdInterpRun (label : String) (fm : FlatModule) (workCap : Nat)
    (packBs hintsBs : List UInt8) (wantRc : UInt64) (fuel : Nat := 2000000)
    (checkDiff : Bool := false) : IO Unit := do
  let ins : NativeInputs := #[packBs, hintsBs]
  let inputs := inputsToByteArrays ins
  let abi := cecFdAbi workCap
  let t0 ← IO.monoNanosNow
  let rBA := interpFlatCallBA fm "cec_fd_check_bytes" abi inputs fuel
  let t1 ← IO.monoNanosNow
  let ms := (t1 - t0).toFloat / 1000000.0
  match rBA with
  | .ok rc outs =>
    if rc != wantRc || !outs.isEmpty then
      throw <| IO.userError s!"{label}: expected rc={wantRc} outs=[], got rc={rc} outs={outs.size}"
    if checkDiff then
      let rSpec := interpFlatCall fm "cec_fd_check_bytes" abi ins fuel
      if rBA.toCallResult != rSpec then
        throw <| IO.userError s!"{label}: interpFlatCallBA != interpFlatCall"
    IO.println s!"[cecfd-interp {label}] rc={rc} ({ms} ms)"
  | .outOfFuel => throw <| IO.userError s!"{label}: interpFlatCallBA ran out of fuel ({fuel})"
  | .ub => throw <| IO.userError s!"{label}: interpFlatCallBA hit UB"
  | .badAbi => throw <| IO.userError s!"{label}: interpFlatCallBA returned badAbi"

#eval show IO Unit from do
  let tAll0 ← IO.monoNanosNow
  let some fm := decodeFlatModule cecFdInterpRealization.flatNat
    | throw <| IO.userError "decodeFlatModule cecFdInterpRealization.flatNat failed"
  if fm.fns.size != 544 then
    throw <| IO.userError s!"expected 544 fns in cecFdUnit FlatModule, got {fm.fns.size}"
  -- 1. NV-1 combinational L=0 accept (20) & CEX (10), with differential check vs `interpFlatCall`
  checkCecFdInterpRun "NV-1 Comb L=0 accept" fm cecFdWorkCapSmoke combNvPackBs [] 20
    (checkDiff := true)
  checkCecFdInterpRun "NV-1 Comb CEX_PI" fm cecFdWorkCapSmoke combNePackBs neCexHintsBs 10
    (checkDiff := true)
  -- 2. Real L=0 combinational pair: 2:1 Mux AND-OR vs XOR (Kitten SAT, empty hints -> 20)
  checkCecFdInterpRun "Comb L=0 2:1 Mux (AND-OR vs XOR)" fm cecFdWorkCapKitten muxPackBs [] 20
  -- 3. NV-1 sequential L=1 accept (20) & multi-latch sequential L=2 vs L=3 with RMAP1 (20)
  checkCecFdInterpRun "NV-1 Seq L=1 accept" fm cecFdWorkCapSmoke seqNvPackBs [] 20
    (checkDiff := true)
  checkCecFdInterpRun "Seq L=2/3 RMAP1 (INV+CONST1+FREE)" fm cecFdWorkCapDefault latPackBs [] 20
  -- 4. Malformed FDP1 pack & malformed binary AIGER reject (0)
  checkCecFdInterpRun "Malformed FDP1 reject" fm cecFdWorkCapSmoke [0, 1, 2, 3] [] 0
  checkCecFdInterpRun "Malformed AIGER reject" fm cecFdWorkCapSmoke
    (encodeFdPairPack badAigBs combImplBs []) [] 0
  let tAll1 ← IO.monoNanosNow
  let totalMs := (tAll1 - tAll0).toFloat / 1000000.0
  IO.println s!"[cecfd-interp total] {totalMs} ms (544 fns)"

end LeanQbeTest.T.CecFrontDoorProcTest
