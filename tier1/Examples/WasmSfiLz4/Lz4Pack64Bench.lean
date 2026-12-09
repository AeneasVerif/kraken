/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.WasmShowcase.HostWrapper
import LeanQbe.T.Examples.WasmShowcase.Proofs
import LeanQbe.T.FastInterp.SlotAllocLemmas

/-!
# Verified FastInterp `Pack64` Benchmark & Differential Oracle (`lz4_pack64_bench`)

Executes `lz4Fi_verified6` (`slotAlloc.fuse.pack64`) natively on 64 KiB JSON and structured
binary payloads (`compress`, `decompress`, `crc32`, `roundtrip_check`), verifies exact CRC32
and roundtrip parity, tests all adversarial OOB/wraparound/OOF traps, and reports compile and
per-operation `Pack64` timings.
-/

set_option autoImplicit false

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.WasmShowcase

private def crc32Oracle (bs : ByteArray) : UInt32 := Id.run do
  let mut crc : UInt32 := 0xFFFFFFFF
  for i in [:bs.size] do
    crc := crc ^^^ bs[i]!.toUInt32
    for _ in [:8] do
      let mask : UInt32 := if (crc &&& 1) != 0 then 0xEDB88320 else 0
      crc := (crc >>> 1) ^^^ mask
  return crc ^^^ 0xFFFFFFFF

private def fillJson64k (n : Nat) : ByteArray := Id.run do
  let verbs : Array String := #["GET", "POST", "PUT", "DELETE"]
  let paths : Array String := #[
    "/api/v1/lz4/block", "/api/v1/wasm/sfi", "/api/v1/healthz", "/api/v1/metrics"
  ]
  let mut out := ByteArray.emptyWithCapacity n
  let mut seq : Nat := 1000
  while out.size < n do
    let v := verbs[seq % 4]!
    let p := paths[(seq / 4) % 4]!
    let ts := 1700000000 + (seq % 128)
    let byts := (seq * 37) % 4096
    let lat := (seq * 13) % 256
    let line :=
      s!"\{\"ts\":{ts},\"method\":\"{v}\",\"path\":\"{p}\",\"ok\":true," ++
      s!"\"bytes\":{byts},\"latency_us\":{lat},\"note\":\"sandbox_verified_qbe_x64\"}\n"
    let lb := line.toUTF8
    let rem := n - out.size
    let take := min rem lb.size
    for k in [:take] do
      out := out.push lb[k]!
    seq := seq + 1
  return out

private def fillBin64k (n : Nat) : ByteArray := Id.run do
  let mut out := Array.mkEmpty n
  let mut rng : UInt32 := 0x9E3779B9
  while out.size < n do
    rng := rng * 1664525 + 1013904223
    let chunk0 := ((rng >>> 26) &&& 63).toNat + 8
    let chunk := min chunk0 (n - out.size)
    let i := out.size
    if (rng &&& 1) == 0 && i ≥ 128 then
      let span := if i < 4096 then i else 4096
      let off0 := (rng >>> 8).toNat % span
      let off := if off0 == 0 then 1 else off0
      for k in [:chunk] do
        out := out.push out[i - off + (k % off)]!
    else
      for _ in [:chunk] do
        rng := rng * 1664525 + 1013904223
        out := out.push (rng >>> 24).toUInt8
  return ByteArray.mk out

private def canaryBA : ByteArray :=
  ByteArray.mk (Array.replicate 256 0xA5)

private def workSizeExact (len1 len2 wasmBytes : Nat) : Nat × Nat :=
  let po := len1 + len2
  let w := ((po + 63) / 64) * 64
  let pad := w - po
  (pad + 64 + wasmBytes, w + 64)

private def msSince (t0 t1 : Nat) : Float :=
  (t1 - t0).toFloat / 1000000.0

private def runPackOnce (V : Verified6) (pp : PackedProg)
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
      throw <| IO.userError s!"[{tag}] host canary buffer corrupted"
    let st := (rc >>> 32).toUInt32
    let res := (rc &&& 0xFFFFFFFF).toUInt32
    return (st, res, slice)
  else
    throw <| IO.userError s!"[{tag}] arena exceeds USize.size"

private def timePackOp (V : Verified6) (pp : PackedProg)
    (hPreAll : V.Pre = fun _ _ _ => True)
    (op fuel srcOff dstOff dstCap copyOff : UInt64) (payload : ByteArray)
    (iters : Nat) : IO (UInt32 × UInt32 × Float × Float) := do
  let bs1 := mkLz4FiInput op fuel srcOff dstOff dstCap copyOff payload
  let bs2 := canaryBA
  let (workN, _) := workSizeExact bs1.size bs2.size 524288
  let hPre : V.Pre bs1.data.toList bs2.data.toList workN := by rw [hPreAll]; trivial
  if hFit : bs1.size + bs2.size + workN < USize.size then
    let tInit0 ← IO.monoNanosNow
    let mut sinkSz : Nat := 0
    for _ in [:iters] do
      let m0 := initMemRawFast bs1 bs2 workN
      sinkSz := sinkSz ^^^ m0.size
    let tInit1 ← IO.monoNanosNow
    let tRun0 ← IO.monoNanosNow
    let mut lastRc : UInt64 := 0
    for _ in [:iters] do
      lastRc := runFastInterpPackedRc V pp bs1 bs2 workN hPre hFit
    let tRun1 ← IO.monoNanosNow
    if sinkSz == 123456789 then IO.println ""
    let st := (lastRc >>> 32).toUInt32
    let res := (lastRc &&& 0xFFFFFFFF).toUInt32
    let initMs := msSince tInit0 tInit1
    let totMs := msSince tRun0 tRun1
    return (st, res, totMs, initMs)
  else
    throw <| IO.userError "arena exceeds USize.size"

public def main (args : List String) : IO Unit := do
  let iters := match args with
    | [s] => s.toNat?.getD 5
    | _ => 5
  let iters := max 1 iters
  let tc0 ← IO.monoNanosNow
  match hc : FastInterp.compile lz4FiMod with
  | .error e => throw <| IO.userError s!"compile error: {reprStr e}"
  | .ok _ =>
    let tc1 ← IO.monoNanosNow
    let V0 := lz4Fi_verified6 hc
    let ts0 ← IO.monoNanosNow
    let Vs := V0.slotAlloc
    let ts1 ← IO.monoNanosNow
    let tf0 ← IO.monoNanosNow
    let V := Vs.fuse
    let tf1 ← IO.monoNanosNow
    let tp0 ← IO.monoNanosNow
    let pp := V.pack64
    let chk := checkPacked V.P pp
    let tp1 ← IO.monoNanosNow
    unless chk do throw <| IO.userError "checkPacked failed"
    IO.println
      (s!"build compile_ms={msSince tc0 tc1} slot_ms={msSince ts0 ts1} " ++
       s!"fuse_ms={msSince tf0 tf1} pack_ms={msSince tp0 tp1} iters={iters}")
    let hPreEq : V.Pre = fun _ _ _ => True := rfl
    let fuel : UInt64 := 100000000
    let json64 := fillJson64k 65536
    let bin64 := fillBin64k 65536
    for (kname, src) in [("json_64k", json64), ("bin_64k", bin64)] do
      let expCrc := crc32Oracle src
      let (stC, clen, compRaw) ←
        runPackOnce V pp hPreEq s!"{kname}_comp" 0 fuel 0x10000 0x30000 70000 0x10000
          src 0x30000 70000
      unless stC == 0 && clen != 0xFFFFFFFF && clen.toNat ≤ 70000 do
        throw <| IO.userError s!"[{kname}] compress failed st={stC} clen={clen}"
      let comp := compRaw.extract 0 clen.toNat
      let (stD, dlen, dec) ←
        runPackOnce V pp hPreEq s!"{kname}_dec" 1 fuel 0x10000 0x50000 65536 0x10000
          comp 0x50000 src.size
      unless stD == 0 && dlen.toNat == src.size && dec == src do
        throw <| IO.userError s!"[{kname}] decompress mismatch st={stD} dlen={dlen}"
      let (stK, crcVal, _) ←
        runPackOnce V pp hPreEq s!"{kname}_crc" 3 fuel 0x10000 0 0 0x10000 src 0 0
      unless stK == 0 && crcVal == expCrc do
        throw <| IO.userError s!"[{kname}] crc32 mismatch got={crcVal} exp={expCrc}"
      let (stR, rlen, _) ←
        runPackOnce V pp hPreEq s!"{kname}_rt" 4 fuel 0x10000 0x30000 200000 0x10000 src 0 0
      unless stR == 0 && rlen == clen do
        throw <| IO.userError s!"[{kname}] roundtrip failed st={stR} rlen={rlen} clen={clen}"
      let (tStC, tClen, msC, initC) ←
        timePackOp V pp hPreEq 0 fuel 0x10000 0x30000 70000 0x10000 src iters
      let (tStD, tDlen, msD, initD) ←
        timePackOp V pp hPreEq 1 fuel 0x10000 0x50000 65536 0x10000 comp iters
      let (tStK, tCrc, msK, initK) ←
        timePackOp V pp hPreEq 3 fuel 0x10000 0 0 0x10000 src iters
      unless tStC == 0 && tClen == clen && tStD == 0 && tDlen == dlen &&
          tStK == 0 && tCrc == expCrc do
        throw <| IO.userError s!"[{kname}] timed op mismatch"
      let compCrc := String.ofList (Nat.toDigits 16 (crc32Oracle comp).toNat)
      let decCrc := String.ofList (Nat.toDigits 16 expCrc.toNat)
      IO.println
        (s!"case={kname}_compress rc={clen} tot_ms={msC} init_ms={initC} " ++
         s!"per_call_ms={msC / iters.toFloat} crc=0x{compCrc}")
      IO.println
        (s!"case={kname}_decompress rc={dlen} tot_ms={msD} init_ms={initD} " ++
         s!"per_call_ms={msD / iters.toFloat} crc=0x{decCrc}")
      IO.println
        (s!"case={kname}_crc32 rc={expCrc} tot_ms={msK} init_ms={initK} " ++
         s!"per_call_ms={msK / iters.toFloat} crc=0x{decCrc}")
    -- Adversarial OOB / wraparound / OOF verification under Pack64
    let advWrite := ByteArray.mk #[0x60, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46]
    let (stA1, _, _) ←
      runPackOnce V pp hPreEq "adv_oob_write" 2 fuel 0x10000 524285 4096 0x10000 advWrite 0 0
    let advWrap := ByteArray.mk #[0x10, 0x41, 0xFF, 0xFF]
    let (stA2, _, _) ←
      runPackOnce V pp hPreEq "adv_u32_wrap" 2 fuel 0x10000 0x1000 4096 0x10000 advWrap 0 0
    let smallValid := ByteArray.mk #[0x40, 0x41, 0x42, 0x43, 0x44]
    let (stA3a, _, _) ←
      runPackOnce V pp hPreEq "adv_4g_dst" 1 fuel 0x10000 0xFFFFFFF0 64 0x10000 smallValid 0 0
    let (stA3b, _, _) ←
      runPackOnce V pp hPreEq "adv_4g_src" 1 fuel 0xFFFFFFFC 0x50000 64 0x10000 smallValid 0 0
    let (stA4, _, _) ←
      runPackOnce V pp hPreEq "adv_oof" 4 10 0x10000 0x30000 200000 0x10000 json64 0 0
    unless stA1 == 1 && stA2 == 1 && stA3a == 1 && stA3b == 1 && stA4 == 2 do
      throw <| IO.userError
        s!"adversarial traps mismatch: ({stA1}, {stA2}, {stA3a}, {stA3b}, {stA4})"
    IO.println "PACK64 64KiB PARITY & ADVERSARIAL SFI TRAPS PASSED"
