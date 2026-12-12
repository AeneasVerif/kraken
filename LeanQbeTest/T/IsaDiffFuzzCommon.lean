/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean.Data.Json

/-!
# Shared Arch-Free Hex, Boundary, & JSON CLI Helpers (`IsaDiffFuzzCommon`)

Shared hex-formatting, 64-bit boundary test vectors, and JSON batch-CLI runner used by both
`IsaDiffFuzzX64Test` and `IsaDiffFuzzArm64Test`. Imports zero ISA/Kraken modules.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.IsaDiffFuzzCommon

open Lean

def toHexByte (b : UInt8) : String :=
  let digits := "0123456789abcdef".toList
  let hi := digits[b.toNat / 16]!
  let lo := digits[b.toNat % 16]!
  String.ofList [hi, lo]

def toHexBytes (bs : List UInt8) : String :=
  String.join (bs.map toHexByte)

def hexU32 (w : BitVec 32) : String :=
  let digits := "0123456789abcdef".toList
  let rec go (n : Nat) (k : Nat) (acc : List Char) : String :=
    match k with
    | 0 => String.ofList acc
    | k' + 1 => go (n / 16) k' (digits[n % 16]! :: acc)
  go w.toNat 8 []

def boundary64 : Array UInt64 := #[
  0, 1, 2, 0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0xffff,
  0x7fffffff, 0x80000000, 0xffffffff, 0x100000000,
  0xdeadbeef00000000, 0xdeadbeef80000001, 0x5555555555555555,
  0xaaaaaaaaaaaaaaaa, 0x7fffffffffffffff, 0x8000000000000000,
  0xffffffffffffffff
]

def runJsonArrayCli (handle : Json → IO Json) : IO UInt32 := do
  let stdin ← IO.getStdin
  let raw ← stdin.readToEnd
  let j ← IO.ofExcept (Json.parse raw)
  let arr ← IO.ofExcept (j.getArr?)
  let mut outArr : Array Json := #[]
  for item in arr do
    let res ← handle item
    outArr := outArr.push res
  IO.println (Json.arr outArr).compress
  return 0

def runStrBatchCli (handle : String → IO Json) : IO UInt32 :=
  runJsonArrayCli fun item => do
    let seq ← IO.ofExcept (item.getStr?)
    try
      handle seq
    catch e =>
      pure <| Json.mkObj [("ok", Json.bool false), ("error", Json.str e.toString)]

end LeanQbeTest.T.IsaDiffFuzzCommon
