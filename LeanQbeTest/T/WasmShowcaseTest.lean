/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.WasmShowcase.GuestBytes
import LeanQbe.T.Examples.WasmShowcase.GuestAst
import LeanQbe.T.Examples.WasmShowcase.GuestIsoAst
import LeanQbe.T.Examples.WasmShowcase.HostWrapper
import LeanQbe.T.Examples.WasmShowcase.Proofs
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.PrintCpp
meta import LeanQbe.T.Examples.WasmShowcase.GuestBytes
meta import LeanQbe.T.Examples.WasmShowcase.GuestAst
meta import LeanQbe.T.Examples.WasmShowcase.GuestIsoAst
meta import LeanQbe.T.Examples.WasmShowcase.HostWrapper
meta import LeanQbe.T.Examples.WasmShowcase.Proofs
meta import LeanQbe.T.FastInterp.SlotAllocLemmas
meta import LeanQbe.T.PrintCpp

/-!
# Arch-Free Verification & Adversarial Wasm-SFI Tests (`WasmShowcaseTest`)

Verifies:
1. Materialized `lz4CoreWm` (`auxBytes = 0`) & `lz4IsoCoreWm` (`auxBytes = 8`) match live
   `decodeNormalizeWasm` output field-by-field on `lz4GuestWasmBytes`.
2. Closed `lz4ClosedMod` (`11` fns, `0` externs/exits) and `lz4FiMod` (`12` fns) pass acyclic
   checks and C++ pretty-printing (`ppTModule`).
3. Fuel-free verified `FastInterp` (`Pack64` via `lz4Fi_verified6` + `slotAlloc.fuse`)
   differential roundtrip (`lz4_compress_block`, `lz4_decompress_block`, `lz4_roundtrip_check`),
   IEEE CRC32 oracle parity, software malformed-input rejection, AND adversarial OOB / wraparound /
   4 GiB pointer / out-of-fuel SFI trapping (`status ∈ {1, 2}` with host sentinel untouched).
4. Kernel `#print axioms` audit (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.WasmShowcaseTest

open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.FastInterp
open LeanQbe.T.PrintCpp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.WasmShowcase

private meta def modEquiv (a b : Module) : Bool :=
  match ppTModule a, ppTModule b with
  | .ok sa, .ok sb => sa == sb
  | _, _ => false

private meta def matchesDecodedWm (cfg : WNormConfig) (expected : WModule) : Bool :=
  match decodeNormalizeWasm cfg lz4GuestWasmBytes with
  | .error _ => false
  | .ok got =>
    got.types == expected.types &&
    got.funcs.length == expected.funcs.length &&
    (got.funcs.zip expected.funcs).all (fun (a, b) =>
      a.name == b.name && a.typeIdx == b.typeIdx && a.locals == b.locals &&
      a.body.length == b.body.length) &&
    got.memory == expected.memory &&
    got.globals == expected.globals &&
    got.auxBytes == expected.auxBytes &&
    got.auxInits == expected.auxInits &&
    modEquiv (lowerModule got) (lowerModule expected)

#guard lz4TopoMod.fns.length == 6
#guard lz4ClosedMod.fns.length == 11
#guard lz4ClosedMod.externs.isEmpty
#guard lz4ClosedMod.exits.isEmpty
#guard lz4ClosedMod.checkAcyclic
#guard lz4FiMod.fns.length == 12
#guard lz4FiMod.externs.isEmpty
#guard lz4FiMod.exits.isEmpty
#guard (ppTModule lz4ClosedMod).isOk

private meta def crc32Oracle (bs : ByteArray) : UInt32 := Id.run do
  let mut crc : UInt32 := 0xFFFFFFFF
  for i in [:bs.size] do
    crc := crc ^^^ bs[i]!.toUInt32
    for _ in [:8] do
      let mask : UInt32 := if (crc &&& 1) != 0 then 0xEDB88320 else 0
      crc := (crc >>> 1) ^^^ mask
  return crc ^^^ 0xFFFFFFFF

private meta def mkSampleText (n : Nat) : ByteArray := Id.run do
  let pat :=
    "{\"svc\":\"wasm-sfi\",\"level\":\"info\",\"msg\":\"lz4-roundtrip-check\"," ++
    "\"seq\":123456,\"ok\":true}\n"
  let pbytes := pat.toUTF8
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    out := out.push pbytes[i % pbytes.size]!
  return out

private meta def mkSampleBinary (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  let mut x : UInt64 := 0x9E3779B97F4A7C15
  for i in [:n] do
    if i % 64 < 40 then
      out := out.push ((i / 64 * 13 + (i % 11)) % 251).toUInt8
    else
      x := x * 6364136223846793005 + 1442695040888963407
      out := out.push ((x >>> 32) &&& 0xFF).toUInt8
  return out

private meta def canaryBA : ByteArray :=
  ByteArray.mk (Array.replicate 256 0xA5)

private meta def workSizeExact (len1 len2 wasmBytes : Nat) : Nat × Nat :=
  let po := len1 + len2
  let w := ((po + 63) / 64) * 64
  let pad := w - po
  (pad + 64 + wasmBytes, w + 64)

private meta def runPackCase (V : Verified6) (pp : PackedProg)
    (hPreAll : V.Pre = fun _ _ _ => True) (tag : String)
    (op fuel srcOff dstOff dstCap copyOff : UInt64) (payload : ByteArray)
    (readOff readLen : Nat) : IO (UInt32 × UInt32 × ByteArray) := do
  let bs1 := mkLz4FiInput op fuel srcOff dstOff dstCap copyOff payload
  let bs2 := canaryBA
  let (workN, mb) := workSizeExact bs1.size bs2.size 524288
  let hPre : V.Pre bs1.data.toList bs2.data.toList workN := by rw [hPreAll]; trivial
  if hFit : bs1.size + bs2.size + workN < USize.size then
    let (rc, canOut, slice) := runFastInterpPackedWith V pp bs1 bs2 workN hPre hFit
      fun r mem' =>
        let can := mem'.extract bs1.size (bs1.size + bs2.size)
        let sl := if readLen > 0 then mem'.extract (mb + readOff) (mb + readOff + readLen)
                  else ByteArray.empty
        (r, can, sl)
    unless canOut == canaryBA do
      throw <| IO.userError s!"[{tag}] host canary buffer corrupted!"
    let st := (rc >>> 32).toUInt32
    let res := (rc &&& 0xFFFFFFFF).toUInt32
    return (st, res, slice)
  else
    throw <| IO.userError s!"[{tag}] arena exceeds USize.size"

#eval show IO Unit from do
  unless matchesDecodedWm lz4WNormCfg lz4CoreWm do
    throw <| IO.userError "lz4CoreWm mismatch with decodeNormalizeWasm"
  unless matchesDecodedWm lz4IsoWNormCfg lz4IsoCoreWm do
    throw <| IO.userError "lz4IsoCoreWm mismatch with decodeNormalizeWasm"
  match hc : FastInterp.compile lz4FiMod with
  | .error e => throw <| IO.userError s!"FastInterp.compile failed: {reprStr e}"
  | .ok _ =>
    let V0 := lz4Fi_verified6 hc
    let V := V0.slotAlloc.fuse
    let pp := V.pack64
    unless checkPacked V.P pp do
      throw <| IO.userError "checkPacked failed on slotAlloc.fuse"
    let hPreEq : V.Pre = fun _ _ _ => True := rfl
    let txt := mkSampleText 512
    let bin := mkSampleBinary 512
    let fuel : UInt64 := 100000000
    -- 1. CRC32 oracle parity
    for (name, buf) in [("txt", txt), ("bin", bin)] do
      let (st, res, _) ←
        runPackCase V pp hPreEq s!"crc_{name}" 3 fuel 0x10000 0 0 0x10000 buf 0 0
      let exp := crc32Oracle buf
      unless st == 0 && res == exp do
        throw <| IO.userError s!"[crc_{name}] st={st} res={res} != exp={exp}"
    -- 2. Roundtrip check + External compress -> extract -> decompress parity
    for (name, buf) in [("txt", txt), ("bin", bin)] do
      let (stC, clen, comp) ←
        runPackCase V pp hPreEq s!"comp_{name}" 0 fuel 0x10000 0x30000 70000 0x10000
          buf 0x30000 70000
      unless stC == 0 && clen != 0xFFFFFFFF && clen.toNat ≤ 70000 do
        throw <| IO.userError s!"[comp_{name}] bad status={stC} clen={clen}"
      let (stR, rlen, _) ←
        runPackCase V pp hPreEq s!"rt_{name}" 4 fuel 0x10000 0x30000 200000 0x10000 buf 0 0
      unless stR == 0 && rlen == clen do
        throw <| IO.userError s!"[rt_{name}] st={stR} rlen={rlen} != clen={clen}"
      let cslice := comp.extract 0 clen.toNat
      let (stD, dlen, dec) ←
        runPackCase V pp hPreEq s!"dec_{name}" 1 fuel 0x10000 0x50000 4096 0x10000
          cslice 0x50000 buf.size
      unless stD == 0 && dlen.toNat == buf.size && dec == buf do
        throw <| IO.userError s!"[dec_{name}] roundtrip mismatch st={stD} dlen={dlen}"
    -- 4. Safe software rejections (op=1, status=0, res=0xFFFFFFFF)
    let truncLit := ByteArray.mk #[0xF0]
    let (stT, rT, _) ←
      runPackCase V pp hPreEq "sw_trunc" 1 fuel 0x10000 0x50000 4096 0x10000 truncLit 0 0
    unless stT == 0 && rT == 0xFFFFFFFF do
      throw <| IO.userError s!"[sw_trunc] expected (0, 0xFFFFFFFF), got ({stT}, {rT})"
    let zeroOff := ByteArray.mk #[0x10, 0x41, 0x00, 0x00]
    let (stZ, rZ, _) ←
      runPackCase V pp hPreEq "sw_zero_off" 1 fuel 0x10000 0x50000 4096 0x10000 zeroOff 0 0
    unless stZ == 0 && rZ == 0xFFFFFFFF do
      throw <| IO.userError s!"[sw_zero_off] expected (0, 0xFFFFFFFF), got ({stZ}, {rZ})"
    let oobOff := ByteArray.mk #[0x10, 0x41, 0x10, 0x00]
    let (stO, rO, _) ←
      runPackCase V pp hPreEq "sw_oob_off" 1 fuel 0x10000 0x50000 4096 0x10000 oobOff 0 0
    unless stO == 0 && rO == 0xFFFFFFFF do
      throw <| IO.userError s!"[sw_oob_off] expected (0, 0xFFFFFFFF), got ({stO}, {rO})"
    let capOv := ByteArray.mk #[0x50, 0x41, 0x42, 0x43, 0x44, 0x45]
    let (stC2, rC2, _) ←
      runPackCase V pp hPreEq "sw_dcap" 1 fuel 0x10000 0x50000 4 0x10000 capOv 0 0
    unless stC2 == 0 && rC2 == 0xFFFFFFFF do
      throw <| IO.userError s!"[sw_dcap] expected (0, 0xFFFFFFFF), got ({stC2}, {rC2})"
    -- 5. Adversarial SFI traps (status=1) & out-of-fuel (status=2)
    let advWrite := ByteArray.mk #[0x60, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46]
    let (stA1, _, _) ←
      runPackCase V pp hPreEq "adv_oob_write" 2 fuel 0x10000 524285 4096 0x10000 advWrite 0 0
    unless stA1 == 1 do
      throw <| IO.userError s!"[adv_oob_write] expected SFI trap st=1, got {stA1}"
    let advWrap := ByteArray.mk #[0x10, 0x41, 0xFF, 0xFF]
    let (stA2, _, _) ←
      runPackCase V pp hPreEq "adv_u32_wrap" 2 fuel 0x10000 0x1000 4096 0x10000 advWrap 0 0
    unless stA2 == 1 do
      throw <| IO.userError s!"[adv_u32_wrap] expected SFI trap st=1, got {stA2}"
    let smallValid := ByteArray.mk #[0x40, 0x41, 0x42, 0x43, 0x44]
    let (stA3a, _, _) ←
      runPackCase V pp hPreEq "adv_4g_dst" 1 fuel 0x10000 0xFFFFFFF0 64 0x10000 smallValid 0 0
    let (stA3b, _, _) ←
      runPackCase V pp hPreEq "adv_4g_src" 1 fuel 0xFFFFFFFC 0x50000 64 0x10000 smallValid 0 0
    unless stA3a == 1 && stA3b == 1 do
      throw <| IO.userError s!"[adv_4g] expected st=1,1 got ({stA3a}, {stA3b})"
    let (stA4, _, _) ←
      runPackCase V pp hPreEq "adv_oof" 4 5 0x10000 0x30000 200000 0x10000 txt 0 0
    unless stA4 == 2 do
      throw <| IO.userError s!"[adv_oof] expected fuel trap st=2, got {stA4}"

end LeanQbeTest.T.WasmShowcaseTest

/-- info: 'LeanQbe.T.Examples.WasmShowcase.lz4_bytes_semScc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.WasmShowcase.lz4_bytes_semScc

/-- info: 'LeanQbe.T.Examples.WasmShowcase.lz4_iso_bytes_state_semScc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.WasmShowcase.lz4_iso_bytes_state_semScc

/-- info: 'LeanQbe.T.Examples.WasmShowcase.lz4Core_preserves_host_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.WasmShowcase.lz4Core_preserves_host_mem

/-- info: 'LeanQbe.T.Examples.WasmShowcase.lz4IsoCore_preserves_host_mem_state'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.WasmShowcase.lz4IsoCore_preserves_host_mem_state

/-- info: 'LeanQbe.T.Examples.WasmShowcase.lz4ClosedMod_moduleOk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.WasmShowcase.lz4ClosedMod_moduleOk

/-- info: 'LeanQbe.T.Examples.WasmShowcase.lz4Fi_verified6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.WasmShowcase.lz4Fi_verified6

/-- info: 'LeanQbe.T.Examples.WasmShowcase.lz4Fi_packed_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.WasmShowcase.lz4Fi_packed_sound

/-- info: 'LeanQbe.T.Examples.WasmShowcase.lz4Fi_detOutcome_post' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.WasmShowcase.lz4Fi_detOutcome_post
