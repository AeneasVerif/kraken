module

public import LeanQbe.T.Arm64.Native.ByteSem
public import LeanQbe.T.Arm64.AsmV2.NativeBridge
public import LeanQbe.T.Examples.Native.AriscaCheck
public import LeanQbe.T.Arm64.Examples.NativeAriscaCheck

/-!
# Closed AArch64 `byteSem` Realizations (`LeanQbe/Claims/Arm64/ByteSem.lean`)

**Assurance Level:** **Assembly** (host-free byte-fetching `stepB` / `ByteSteps` semantics
`Arm64.Native.byteSem` & `LeanQbe.T.Native.{Spec,Portable}`, grounded in the `148` official Arm
`ISA_A64_xml` `<regdiagram>` rows via `ArmXmlKrakenDecodeRel` and `CodeBlobRefinesProg`, with zero
`hbuild` hypotheses).

## Plain-English Claim
* **Standalone `45`-fn pure-C0 ARiSCA ART v1.5 checker (`arisca_check_bytes`, `byteSem`):**
  - `ariscaArm64_byteSem_spec`: closed host-free `CodeImage.Spec` on `ariscaImg.image` (`0` build
    hypotheses, `abiClean` checked, `688 B ≤ 2048 B` stack bound) establishing `(obs.rc = 0#64 ∨
    obs.rc = 20#64) ∧ (obs.rc = 20#64 → ∃ g, parseAig ... = some g ∧ ariscaCircuitProp ... g)`.
  - `ariscaArm64_byteSem_returns_accept_mul2` & `ariscaProc_arm64_returns_accept_mul2`: closed
    operational `ByteSteps` / `NativeProc.Returns` witnesses returning `20#64` on a `2×2`
    unsigned multiplier (`nvMul2AigBytes` / `nvMul2ArtBytes`, `16000 B` scratch).
  - `ariscaArm64_byteSem_returns_reject` & `ariscaProc_arm64_returns_reject`: closed operational
    `ByteSteps` / `NativeProc.Returns` witnesses returning `0#64` on a rejecting ART header
    (`[0, 0, 0, 0]`, `4096 B` scratch).
  - `ariscaArm64_byteSem_consistent`: non-vacuity (`False` is unprovable on admitted inputs).

## Trusted Definitions (TCB)
* `ArmXmlSpec` (`148` official Arm `ISA_A64_xml` rows), `ArmMatchesKraken`,
  `ArmXmlKrakenDecodeRel`, `Arm64PoolSound`, `CodeBlobRefinesProg`, `CodeImage`, `NativeAbi`,
  `NativeDom`, `NativeSem`, `QbeUnit`, `QbeCallSpec`, `NativeProc`, `Realization`, `byteSem`
  (`stepB` / `ByteSteps`), `abiClean`, `Arm64ConformingCall`, `parseAig`, `ariscaCircuitProp`,
  `wordAt`.

## Explicit Non-Claims / Known Gaps
* **Assumption A1 (`CPU = byteSem`):** Physical CPU execution from `img.text` is modeled by
  `Arm64.Native.byteSem` (`stepB`: fetch 4-byte LE word, decode by the `148` official Arm XML
  rows, step by Kraken `Instr.interp`). `abiClean` statically rules out unmodeled `x18` writes and
  `d8–d15`/raw data directives at realization.
* **External OS / Runtime TCB:** `CodeImage` is relocation-free and non-ELF with an inline readable
  literal pool in `.text` (not XOM); OS `mmap`/`mprotect`, W^X enforcement, icache invalidation, C
  ABI FFI shims, toolchain, and microarchitecture/hardware sit outside TCB.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.ByteSem

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Arm64 LeanQbe.T.Arm64.Native
open Kraken.AArch64
open LeanQbe.T.Arm64.AsmV2.NativeBridge LeanQbe.T.Arm64.Examples.NativeAriscaCheck
open LeanQbe.T.Examples.Arisca LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header LeanQbe.T.Examples.Arisca.Proofs.Full
open LeanQbe.T.Examples.Arisca.Proofs.FullNvMem LeanQbe.T.Examples.Arisca.Proofs.FullNv
open LeanQbe.T.Examples.Native.AriscaCheck

public section

section KeyDefinitions

/-- Operational host-free byte-fetching `mayReturn` trace semantics of `Arm64.Native.byteSem`
(fetch 4-byte word from `img.text`, decode by the `148` Arm XML rows, step by Kraken). -/
public theorem byteSem_mayReturn_def (img : CodeImage) (entry : String) (abi : NativeAbi)
    (ins : NativeInputs) (obs : NativeObs) :
    byteSem.mayReturn img entry abi ins obs ↔
      ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
        (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (st' : MachineState),
        baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
        img.text.size < 2 ^ 63 ∧
        img.entry? entry = some off ∧ off < img.text.size ∧
        Arm64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R ∧
        ByteSteps img baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
        st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = obs.rc ∧
        ArenaReadsOuts st'.data.dmem scrBufs abi.outs obs.outs := Iff.rfl

/-- ARiSCA v1.5 circuit property (`spec = 2#32` miter; `spec = 0/1` un/signed multiplier). -/
public theorem ariscaCircuitProp_def (spec : BitVec 32) (g : Aig) :
    ariscaCircuitProp spec g ↔
      if spec = 2#32 then
        g.outs.length % 2 = 0 ∧ 2 ≤ g.outs.length ∧ g.outs.length ≤ 256 ∧
        ∀ ρ : Nat → Bool,
          BitVec.ofNat (g.outs.length / 2) (outSlice g ρ 0 (g.outs.length / 2)) =
          BitVec.ofNat (g.outs.length / 2)
            (outSlice g ρ (g.outs.length / 2) (g.outs.length / 2))
      else
        (spec = 0#32 ∨ spec = 1#32) ∧ ∀ ρ : Nat → Bool,
          BitVec.ofNat g.outs.length (outWord g ρ) =
          BitVec.ofInt g.outs.length (inWord (decide (spec = 1#32)) (g.I / 2) ρ 0) *
          BitVec.ofInt g.outs.length (inWord (decide (spec = 1#32)) (g.I / 2) ρ (g.I / 2)) :=
  Iff.rfl

/-- ARiSCA-bytes postcondition: returns `0`/`20`, and `20` certifies `ariscaCircuitProp`. -/
public theorem ariscaPost_def (ins : NativeInputs) (obs : NativeObs) :
    ariscaPost ins obs ↔
      (obs.rc = 0#64 ∨ obs.rc = 20#64) ∧
      (obs.rc = 20#64 → (h : 1 < ins.size) → ∃ g : Aig,
        parseAig (toNatBytes ins[0]) = some g ∧
        ariscaCircuitProp (BitVec.ofNat 32 (wordAt ins[1] 2)) g) :=
  Iff.rfl

end KeyDefinitions

/-- Closed host-free AArch64 `CodeImage.Spec` (`byteSem`) for standalone `arisca_check_bytes`. -/
public theorem ariscaArm64_byteSem_spec (workLen : Nat := 16000) :
    ariscaImg.image.Spec byteSem (ariscaDom workLen) "arisca_check_bytes"
      (ariscaAbi workLen) ariscaPost :=
  ariscaArm64_spec workLen

/-- Closed host-free AArch64 operational `ByteSteps` `Returns` witness for accepting `2×2` unsigned
multiplier (`rc = 20#64`). -/
public theorem ariscaArm64_byteSem_returns_accept_mul2 :
    ariscaImg.image.Returns byteSem "arisca_check_bytes" (ariscaAbi 16000)
      #[nvMul2AigBytes, nvMul2ArtBytes] { rc := 20#64 } :=
  ariscaArm64_returns_accept_mul2

/-- Closed host-free AArch64 operational `ByteSteps` `Returns` witness for rejecting header
(`rc = 0#64`). -/
public theorem ariscaArm64_byteSem_returns_reject :
    ariscaImg.image.Returns byteSem "arisca_check_bytes" (ariscaAbi 4096)
      #[nvAigBytes, nvArtBytes] { rc := 0#64 } :=
  ariscaArm64_returns_reject

/-- Consistency: no contract of `arisca_check_bytes` is vacuous on admitted inputs (`<= std3`). -/
public theorem ariscaArm64_byteSem_consistent :
    ¬ QbeCallSpec ariscaUnit "arisca_check_bytes" (ariscaAbi 16000) (ariscaDom 16000)
        (fun _ _ => False) :=
  ariscaArm64_consistent

/-- Closed arch-free `NativeProc.Returns` witness for accepting `2×2` unsigned multiplier lifted
from the AArch64 realization. -/
public theorem ariscaProc_arm64_returns_accept_mul2 :
    (ariscaProc 16000).Returns #[nvMul2AigBytes, nvMul2ArtBytes] { rc := 20#64 } :=
  LeanQbe.T.Arm64.Examples.NativeAriscaCheck.ariscaProc_arm64_returns_accept_mul2

/-- Closed arch-free `NativeProc.Returns` witness for rejecting header lifted from the AArch64
realization. -/
public theorem ariscaProc_arm64_returns_reject :
    (ariscaProc 4096).Returns #[nvAigBytes, nvArtBytes] { rc := 0#64 } :=
  LeanQbe.T.Arm64.Examples.NativeAriscaCheck.ariscaProc_arm64_returns_reject

end

/-- info: 'LeanQbe.Claims.Arm64.ByteSem.byteSem_mayReturn_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.ByteSem.byteSem_mayReturn_def
/-- info: 'LeanQbe.Claims.Arm64.ByteSem.ariscaCircuitProp_def'
depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.ByteSem.ariscaCircuitProp_def
/-- info: 'LeanQbe.Claims.Arm64.ByteSem.ariscaPost_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.ByteSem.ariscaPost_def
/-- info: 'LeanQbe.Claims.Arm64.ByteSem.ariscaArm64_byteSem_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.ByteSem.ariscaArm64_byteSem_spec
/-- info: 'LeanQbe.Claims.Arm64.ByteSem.ariscaArm64_byteSem_returns_accept_mul2'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.ByteSem.ariscaArm64_byteSem_returns_accept_mul2
/-- info: 'LeanQbe.Claims.Arm64.ByteSem.ariscaArm64_byteSem_returns_reject'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.ByteSem.ariscaArm64_byteSem_returns_reject
/-- info: 'LeanQbe.Claims.Arm64.ByteSem.ariscaArm64_byteSem_consistent'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.ByteSem.ariscaArm64_byteSem_consistent
/-- info: 'LeanQbe.Claims.Arm64.ByteSem.ariscaProc_arm64_returns_accept_mul2'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.ByteSem.ariscaProc_arm64_returns_accept_mul2
/-- info: 'LeanQbe.Claims.Arm64.ByteSem.ariscaProc_arm64_returns_reject'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.ByteSem.ariscaProc_arm64_returns_reject

end LeanQbe.Claims.Arm64.ByteSem
