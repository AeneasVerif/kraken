module

import LeanQbe.T.Native.InterpArena
import LeanQbe.T.Native.InterpVM
import LeanQbe.T.Native.Interp
import LeanQbe.T.Native.InterpCodec
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Examples.Native.LratBytes
import LeanQbe.T.Examples.Native.Curve25519Limbs
import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
import LeanQbe.T.Examples.Bignum
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.FlatLemmas

meta import Lean
meta import LeanQbe.T.Native.InterpArena
meta import LeanQbe.T.Native.InterpVM
meta import LeanQbe.T.Native.Interp
meta import LeanQbe.T.Native.InterpCodec
meta import LeanQbe.T.Examples.Native.Collatz
meta import LeanQbe.T.Examples.Native.LratBytes
meta import LeanQbe.T.Examples.Native.Curve25519Limbs
meta import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
meta import LeanQbe.T.Examples.Bignum

/-!
# Tests, Zero-Axiom Kernel Proof & Benchmarks for Verified Native Interpreter (`NativeInterpTest`)

ISA-free (`0` Amd64/Arm64 imports, `<= std3`) end-to-end test suite for PR-1:
1. `#assert_std3` audits on all headline PR-1 theorems (`InterpArena`, `Interp`, `InterpCodec`).
2. Zero-axiom `.kernelOnly` proof (`collatz27ReachesOne : collatzReachesOne 200 27`) proved via
   `interpModule_returns ... rfl` and checked strictly `<= std3`.
3. `InterpCodec` roundtrip verification (`decodeFlatModule (encodeModuleToNat M)`),
   sharded `InterpRealization.ofFnChunks` construction, and `Kernel.whnf` reduction
   wall-clock benchmarks across `Collatz`, `Curve25519Limbs`, and `LratBytes`.
4. Differential (`interpFlatCallBA` vs `interpFlatCall`) and throughput benchmarks on
   `Collatz(837799)`, `LratBytes` (`RUP+deletion` accept/reject & `RAT` accept), and all 3
   `Curve25519Limbs` entry points (`mul4x4`, `addMod25519`, `subMod25519`).
-/

set_option autoImplicit false

namespace LeanQbe.T.NativeInterpTest

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Native
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bignum

/-! ## 1. Strict `std3` Audits on Headline PR-1 Theorems -/

#assert_std3 arenaInit_refines
#assert_std3 arenaInit_matchesInputs
#assert_std3 arenaInit_matchesScratch
#assert_std3 arenaInit_noWrap
#assert_std3 arenaInit_arenaMem
#assert_std3 arenaLoad_eq
#assert_std3 arenaStore_eq
#assert_std3 arenaReadOuts_eq

#assert_std3 interpFlatCallBA_eq_interpFlatCall
#assert_std3 interpFlatCallKernel_eq_interpFlatCall
#assert_std3 interpFlatCall_returns
#assert_std3 interpModule_returns
#assert_std3 nativeProc_consistent_closed
#assert_std3 interpModule_exists_returns
#assert_std3 interpFlatCall_exists_of_dom
#assert_std3 interpFlatCallBA_exists_of_dom

#assert_std3 decodeFlatModule_encodeFlatModule
#assert_std3 decodeFlatModule_encodeModuleToNat
#assert_std3 combineFnSliceChunks_eq
#assert_std3 InterpRealization.ofUnit
#assert_std3 InterpRealization.ofEncodedNat
#assert_std3 InterpRealization.ofFnChunks

/-! ## 2. Zero-Axiom `.kernelOnly` Proof Demo (`Collatz(27)`, `0` Extra Axioms) -/

/-- Pure-kernel proof of Collatz reachability for `n = 27` (`111` steps, `fuel = 200`) with
`0` axioms beyond Lean `std3` and ZERO ISA dependencies. -/
theorem collatz27ReachesOne : Collatz.collatzReachesOne 200 27 := by
  have hrun : interpFlatCallKernel (FlatModule.ofModule (Collatz.collatzProc 27 200).unit.mod)
      (Collatz.collatzProc 27 200).fn (Collatz.collatzProc 27 200).abi #[] 4096 =
      .ok { rc := 1#64, outs := #[] } := by
    t_kernel_rfl
  have hret :
      (Collatz.collatzProc 27 200).Returns #[] { rc := 1#64, outs := #[] } :=
    interpModule_returns (P := Collatz.collatzProc 27 200) (ins := #[]) (fuel := 4096)
      rfl (Collatz.collatzDom_empty 27 200) hrun
  exact NativeProc.post_of_returns hret rfl

#assert_std3 collatz27ReachesOne

/-- Codec roundtrip specialization on `Collatz.collatzMod`. -/
theorem collatz_codec_roundtrip :
    decodeFlatModule (encodeModuleToNat Collatz.collatzMod) =
      some (FlatModule.ofModule Collatz.collatzMod) :=
  decodeFlatModule_encodeModuleToNat Collatz.collatzMod

#assert_std3 collatz_codec_roundtrip

/-- Non-vacuous `InterpRealization.ofUnit` witness on `Collatz.collatzUnit`. -/
def collatzInterpReal : InterpRealization Collatz.collatzUnit :=
  InterpRealization.ofUnit Collatz.collatzUnit rfl

#assert_std3 collatzInterpReal

/-- Sharded `combineFnSliceChunks` agrees byte-for-byte with `encodeModuleToNat`
on a 2-shard split of `LratBytes.lratBytesModule`. -/
theorem lrat_sharded_encode_eq :
    let fns := lratBytesModule.fns
    combineFnSliceChunks fns.length
      [encodeFnSliceChunk (fns.take 4), encodeFnSliceChunk (fns.drop 4)] =
    encodeModuleToNat lratBytesModule := by
  dsimp only
  have h : [lratBytesModule.fns.take 4, lratBytesModule.fns.drop 4].flatten =
      lratBytesModule.fns := by
    simp [List.take_append_drop]
  have heq := combineFnSliceChunks_eq [lratBytesModule.fns.take 4, lratBytesModule.fns.drop 4]
  rw [h] at heq
  simpa [List.map_cons, List.map_nil, encodeModuleToNat] using heq

#assert_std3 lrat_sharded_encode_eq

/-- Non-vacuous `InterpRealization.ofFnChunks` witness over sharded `LratBytes` slices. -/
def lratShardedInterpReal : InterpRealization LratBytes.lratUnit :=
  let fns := lratBytesModule.fns
  let c0 := encodeFnSliceChunk (fns.take 4)
  let c1 := encodeFnSliceChunk (fns.drop 4)
  InterpRealization.ofFnChunks LratBytes.lratUnit
    (combineFnSliceChunks fns.length [c0, c1]) rfl
    [(fns.take 4, c0), (fns.drop 4, c1)]
    (by simp [fns, LratBytes.lratUnit, List.take_append_drop])
    (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                    rcases hp with rfl | rfl <;> rfl)
    (by rfl)

#assert_std3 lratShardedInterpReal

/-! ## 3. Kernel-Reducible Codec Defs (`Kernel.whnf` Targets) -/

def collatzEncodedNat : Nat :=
  encodeModuleToNat Collatz.collatzMod

def curveEncodedNat : Nat :=
  encodeModuleToNat Curve25519Limbs.curve25519Mod

def lratEncodedNat : Nat :=
  encodeModuleToNat lratBytesModule

/-! ## 4. Kernel WHNF Benchmarks & Compiled Differential / Throughput Harness -/

meta def benchKernelWhnf (label : String) (declName : Lean.Name) (mod : Module) :
    Lean.Elab.Command.CommandElabM Unit := do
  let env ← Lean.getEnv
  let t0 ← IO.monoNanosNow
  let e ← Lean.Elab.Command.liftCoreM <|
    Lean.ofExceptKernelException (Lean.Kernel.whnf env {} (Lean.mkConst declName))
  let t1 ← IO.monoNanosNow
  let ms := (t1 - t0).toFloat / 1000000.0
  match e with
  | .lit (.natVal n) =>
    match decodeFlatModule n with
    | none =>
      throwError "decodeFlatModule failed for {label}"
    | some fm =>
      let orig := FlatModule.ofModule mod
      if fm.fns.size != orig.fns.size then
        throwError "fn count mismatch for {label}: {fm.fns.size} vs {orig.fns.size}"
      if encodeFlatModule fm != n then
        throwError "re-encode mismatch for {label}"
      let bytes := n.log2 / 8 + 1
      IO.println s!"[codec Kernel.whnf] {label}: {fm.fns.size} fns, {bytes} B, {ms} ms"
  | _ =>
    throwError "Kernel.whnf did not reduce {label} ({declName}) to Nat literal: {e}"

meta def obsOfBA (r : InterpBAResult) : Except String NativeObs :=
  match r with
  | .ok rc outs => .ok ⟨rc.toBitVec, outs.map (·.data.toList)⟩
  | .outOfFuel => .error "outOfFuel"
  | .ub => .error "ub"
  | .badAbi => .error "badAbi"

meta def checkDiffRun (label : String) (fm : FlatModule) (fn : Sym) (abi : NativeAbi)
    (ins : NativeInputs) (fuel : Nat) (iters : Nat := 20) : IO NativeObs := do
  let inputs := inputsToByteArrays ins
  let t0 ← IO.monoNanosNow
  let mut rBA := InterpBAResult.badAbi
  for _ in [0:iters] do
    rBA := interpFlatCallBA fm fn abi inputs fuel
  let t1 ← IO.monoNanosNow
  let baMs := (t1 - t0).toFloat / (1000000.0 * iters.toFloat)
  let t2 ← IO.monoNanosNow
  let rSpec := interpFlatCall fm fn abi ins fuel
  let t3 ← IO.monoNanosNow
  let specMs := (t3 - t2).toFloat / 1000000.0
  if rBA.toCallResult != rSpec then
    throw <| IO.userError s!"{label}: interpFlatCallBA != interpFlatCall"
  match obsOfBA rBA with
  | .error e => throw <| IO.userError s!"{label}: fast VM returned {e}"
  | .ok obs =>
    IO.println s!"[interp {label}] rc={obs.rc.toNat} fastBA={baMs} ms spec={specMs} ms"
    pure obs

#eval show Lean.Elab.Command.CommandElabM Unit from do
  benchKernelWhnf "Collatz" ``collatzEncodedNat Collatz.collatzMod
  benchKernelWhnf "Curve25519Limbs" ``curveEncodedNat Curve25519Limbs.curve25519Mod
  benchKernelWhnf "LratBytes" ``lratEncodedNat lratBytesModule

#eval show IO Unit from do
  let some fmCollatz := decodeFlatModule (encodeModuleToNat Collatz.collatzMod)
    | throw <| IO.userError "decodeFlatModule Collatz failed"
  let some fmLrat := decodeFlatModule (encodeModuleToNat lratBytesModule)
    | throw <| IO.userError "decodeFlatModule LratBytes failed"
  let some fmCurve := decodeFlatModule (encodeModuleToNat Curve25519Limbs.curve25519Mod)
    | throw <| IO.userError "decodeFlatModule Curve25519Limbs failed"

  -- 1. Collatz(837799): 524 Collatz steps
  let obsCol <- checkDiffRun "Collatz(837799)" fmCollatz "collatz_check"
    (Collatz.collatzAbi 837799 1000) #[] 20000 20
  if obsCol.rc != 1#64 then
    throw <| IO.userError s!"Collatz(837799) expected rc=1, got {obsCol.rc.toNat}"

  -- 2. LratBytes: RUP+deletion accept, reject, RAT accept + interpFlatProbeBA
  let obsLratAcc <- checkDiffRun "LratBytes(RUP-accept)" fmLrat "lrat_check_bytes"
    (LratBytes.lratAbi 512) #[nvDimacsBytes, nvLratAcceptBytes] 50000 20
  if obsLratAcc.rc != 1#64 then
    throw <| IO.userError s!"LratBytes RUP-accept expected rc=1, got {obsLratAcc.rc.toNat}"

  let obsLratRej <- checkDiffRun "LratBytes(reject)" fmLrat "lrat_check_bytes"
    (LratBytes.lratAbi 512) #[nvDimacsBytes, nvLratRejectBytes] 50000 20
  if obsLratRej.rc != 0#64 then
    throw <| IO.userError s!"LratBytes reject expected rc=0, got {obsLratRej.rc.toNat}"

  let obsLratRat <- checkDiffRun "LratBytes(RAT-accept)" fmLrat "lrat_check_bytes"
    (LratBytes.lratAbi 1024) #[nvRatDimacsBytes, nvRatAcceptBytes] 50000 20
  if obsLratRat.rc != 1#64 then
    throw <| IO.userError s!"LratBytes RAT-accept expected rc=1, got {obsLratRat.rc.toNat}"

  -- Verify PR-2 probeExec backend `interpFlatProbeBA` reads dynamic scratch slice cleanly
  let probeRes := interpFlatProbeBA fmLrat "lrat_check_bytes" (LratBytes.lratAbi 512)
    (inputsToByteArrays #[nvDimacsBytes, nvLratAcceptBytes]) #[(0, 0, 8)] 50000
  match probeRes with
  | .ok rc slices =>
    if rc != 1 || slices.size != 1 || slices[0]!.size != 8 then
      throw <| IO.userError "interpFlatProbeBA unexpected slice result"
  | _ => throw <| IO.userError "interpFlatProbeBA failed on LratBytes"

  -- 3. Curve25519Limbs: all 3 entry points (`mul4x4`, `addMod25519`, `subMod25519`)
  let a : Nat := 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed - 12345
  let b : Nat := 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff + 98765
  let ins2 := sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]

  let obsMul <- checkDiffRun "Curve25519(mul4x4)" fmCurve "mul4x4_limbs"
    (Curve25519Limbs.curve25519Abi 64) ins2 50000 20
  if obsMul.rc != 1#64 || littleEndian (obsMul.outs[0]!) != a * b then
    throw <| IO.userError "Curve25519 mul4x4 output mismatch"

  let obsAdd <- checkDiffRun "Curve25519(addMod25519)" fmCurve "addMod25519_limbs"
    (Curve25519Limbs.curve25519Abi 32) ins2 50000 20
  if obsAdd.rc != 1#64 ||
      littleEndian (obsAdd.outs[0]!) != (a + b) % p25519 then
    throw <| IO.userError "Curve25519 addMod25519 output mismatch"

  -- Test modular borrow wrap-around: aSmall < b
  let aSmall : Nat := 123456789012345678901234567890
  let insWrap := sizedInputs #[SizedBytes.ofNat 32 aSmall, SizedBytes.ofNat 32 b]
  let obsSub <- checkDiffRun "Curve25519(subMod25519)" fmCurve "subMod25519_limbs"
    (Curve25519Limbs.curve25519Abi 32) insWrap 50000 20
  let expSub := (aSmall + p25519 - b) % p25519
  if obsSub.rc != 1#64 || littleEndian (obsSub.outs[0]!) != expSub then
    throw <| IO.userError "Curve25519 subMod25519 output mismatch"

end LeanQbe.T.NativeInterpTest
