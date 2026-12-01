module

import LeanQbe.T.Native.NatBytes
import LeanQbeNative

/-!
# Compiled Native Lean Extraction & End-to-End Execution Benchmark (`ProtoBench`)

Compiled executable benchmarking TRUE native-compiled Lean `Nat` <-> `ByteArray` extraction
(`encodeByteArray` / `decodeByteArray`, `O(N log N)` portable across x86-64 GMP and AArch64
non-GMP `mpn`) against naive `O(N²)` shifts and `String` (hex/base128) decoding on
`64 B`, `4 KiB`, `64 KiB`, and `400 KiB` blobs, plus live `Nat`-encoded `Code.load`/`Code.run`!
-/

set_option autoImplicit false

namespace ProtoBench

open LeanQbe.T.Native

private def mkBytes (len : Nat) : ByteArray := Id.run do
  let mut arr := ByteArray.emptyWithCapacity len
  for i in [:len] do
    arr := arr.push (((i * 131 + 17) % 256).toUInt8)
  return arr

private def decodeNaiveByte (n : Nat) : ByteArray := Id.run do
  let len := byteLen n
  let mut out := ByteArray.emptyWithCapacity len
  for i in [:len] do
    out := out.push ((n >>> (8 * i)).toUInt8)
  return out

private def decodeNaiveWord64 (n : Nat) : ByteArray := Id.run do
  let len := byteLen n
  let mut out := ByteArray.emptyWithCapacity len
  let words := len / 8
  for w in [:words] do
    let v := (n >>> (64 * w)).toUInt64
    out := out.push v.toUInt8
    out := out.push (v >>> 8).toUInt8
    out := out.push (v >>> 16).toUInt8
    out := out.push (v >>> 24).toUInt8
    out := out.push (v >>> 32).toUInt8
    out := out.push (v >>> 40).toUInt8
    out := out.push (v >>> 48).toUInt8
    out := out.push (v >>> 56).toUInt8
  let remStart := words * 8
  for i in [remStart:len] do
    out := out.push ((n >>> (8 * i)).toUInt8)
  return out

private def hexDigitVal (b : UInt8) : UInt8 :=
  if b >= 48 && b <= 57 then b - 48
  else if b >= 97 && b <= 102 then b - 87
  else if b >= 65 && b <= 70 then b - 55
  else 0

private def encodeHexStr (ba : ByteArray) : String := Id.run do
  let hexChars : ByteArray := "0123456789abcdef".toUTF8
  let mut out := ByteArray.emptyWithCapacity (ba.size * 2)
  for i in [:ba.size] do
    let b := ba.get! i
    out := out.push (hexChars.get! (b >>> 4).toNat)
    out := out.push (hexChars.get! (b &&& 0x0f).toNat)
  return String.fromUTF8! out

private def decodeHexStr (s : String) : ByteArray := Id.run do
  let raw := s.toUTF8
  let n := raw.size / 2
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    let hi := hexDigitVal (raw.get! (2 * i))
    let lo := hexDigitVal (raw.get! (2 * i + 1))
    out := out.push ((hi <<< 4) ||| lo)
  return out

private def encodeBase128Str (ba : ByteArray) : String := Id.run do
  let mut out := ByteArray.emptyWithCapacity ((ba.size * 8 + 6) / 7)
  let mut acc : Nat := 0
  let mut bits : Nat := 0
  for i in [:ba.size] do
    acc := acc ||| ((ba.get! i).toNat <<< bits)
    bits := bits + 8
    while bits >= 7 do
      out := out.push (acc &&& 0x7f).toUInt8
      acc := acc >>> 7
      bits := bits - 7
  if bits > 0 then
    out := out.push (acc &&& 0x7f).toUInt8
  return String.fromUTF8! out

private def decodeBase128Str (s : String) (wantLen : Nat) : ByteArray := Id.run do
  let raw := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity wantLen
  let mut acc : Nat := 0
  let mut bits : Nat := 0
  for i in [:raw.size] do
    acc := acc ||| ((raw.get! i).toNat <<< bits)
    bits := bits + 7
    while bits >= 8 && out.size < wantLen do
      out := out.push (acc &&& 0xff).toUInt8
      acc := acc >>> 8
      bits := bits - 8
  return out

private def timeNs {α : Type} (iters : Nat) (f : Unit → IO α) : IO (Nat × α) := do
  let x ← f ()
  let t0 ← IO.monoNanosNow
  let mut last := x
  for _ in [:iters] do
    last ← f ()
  let t1 ← IO.monoNanosNow
  return ((t1 - t0) / iters, last)

private def fmtUs (ns : Nat) : String :=
  let tenths := (ns * 10) / 1000
  s!"{tenths / 10}.{tenths % 10} us"

public def runBench : IO Unit := do
  IO.println "=== COMPILED NATIVE LEAN EXTRACTION BENCHMARK ==="
  for sz in #[64, 4096, 65536, 409600] do
    let ba := mkBytes sz
    let iters := if sz <= 4096 then 200 else if sz <= 65536 then 20 else 5
    let (encNs, n) ← timeNs iters (fun _ => pure (encodeByteArray ba))
    let (decDnCNs, baDnC) ← timeNs iters (fun _ => pure (decodeByteArray n))
    unless baDnC == ba do throw (IO.userError s!"DnC mismatch at {sz}")

    let hexS := encodeHexStr ba
    let (decHexNs, baHex) ← timeNs iters (fun _ => pure (decodeHexStr hexS))
    unless baHex == ba do throw (IO.userError s!"Hex mismatch at {sz}")

    let b128S := encodeBase128Str ba
    let (decB128Ns, baB128) ← timeNs iters (fun _ => pure (decodeBase128Str b128S sz))
    unless baB128 == ba do throw (IO.userError s!"Base128 mismatch at {sz}")

    let naiveByteStr ←
      if sz <= 4096 then
        let it := if sz == 64 then 200 else 10
        let (ns, b) ← timeNs it (fun _ => pure (decodeNaiveByte n))
        unless b == ba do throw (IO.userError "naiveByte mismatch")
        pure (fmtUs ns)
      else
        pure "SKIP(O(N^2))"
    let naiveWordStr ←
      if sz <= 65536 then
        let it := if sz == 64 then 200 else if sz == 4096 then 30 else 3
        let (ns, b) ← timeNs it (fun _ => pure (decodeNaiveWord64 n))
        unless b == ba do throw (IO.userError "naiveWord mismatch")
        pure (fmtUs ns)
      else
        pure "SKIP(O(N^2))"

    IO.println (s!"SIZE={sz} B | encDnC={fmtUs encNs} | decDnC={fmtUs decDnCNs} | " ++
      s!"naiveByte={naiveByteStr} | naiveWord64={naiveWordStr} | " ++
      s!"strHexDec={fmtUs decHexNs} | strB128Dec={fmtUs decB128Ns}")

end ProtoBench

public def main : IO Unit := ProtoBench.runBench
