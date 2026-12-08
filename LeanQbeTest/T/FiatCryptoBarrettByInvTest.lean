/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.FiatCrypto.Barrett.RidiculousFish
import LeanQbe.T.Examples.FiatCrypto.ByInv.Divstep
import LeanQbe.T.Examples.FiatCrypto.BarrettByInvCert
import LeanQbe.T.FlatInterp
import LeanQbe.T.PrintC
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.FiatCrypto.Barrett.RidiculousFish
meta import LeanQbe.T.Examples.FiatCrypto.ByInv.Divstep
meta import LeanQbe.T.Examples.FiatCrypto.BarrettByInvCert
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Native.Std3Guard

/-!
# Differential, `PrintC`, & `<= std3` Verification Tests (`FiatCryptoBarrettByInvTest`)

1. Executable `interpModule` differential tests against Lean `Nat`/`Int` across edge and
   pseudorandom inputs for all 5 kernels (`barrett_reduce32`, `barrett_reduce64`, `mod_u16`,
   `divstep64`, `divstep4`) plus multi-step Bernstein-Yang `divstep` GCD/matrix-invariant checks.
2. Wrapping-safe C99 `PrintC.ppModule` emission check for both `ctBarrettByInvMod` and `modU16Mod`.
3. Strict `<= std3` axiom assertions on every exported pure theorem, WP proof, and `NativeProc`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FiatCryptoBarrettByInvTest

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.FiatCrypto.Barrett
open LeanQbe.T.Examples.FiatCrypto.ByInv
open LeanQbe.T.Examples.FiatCrypto.BarrettByInvCert

private def storeU64Mem (m : Mem 64) (addr v : BitVec 64) : Mem 64 := Id.run do
  let mut acc := m
  for j in [:8] do
    let b : UInt8 := UInt8.ofNat ((v >>> BitVec.ofNat 64 (8 * j)).toNat % 256)
    acc := acc.insert (addr + BitVec.ofNat 64 j) b
  return acc

private def writeLimbsMem (m : Mem 64) (base : BitVec 64) (xs : List (BitVec 64)) : Mem 64 :=
  (xs.zipIdx).foldl (fun acc (v, i) => storeU64Mem acc (base + BitVec.ofNat 64 (8 * i)) v) m

private def readLimbsMem (m : Mem 64) (base : BitVec 64) (n : Nat) : Option (List (BitVec 64)) :=
  (List.range n).mapM fun i => loadVal m i64 (base + BitVec.ofNat 64 (8 * i))

private def intTo4Limbs (z : Int) : List (BitVec 64) :=
  let u : Nat := (z % (2 : Int) ^ 256).toNat
  [BitVec.ofNat 64 (u % 2 ^ 64),
   BitVec.ofNat 64 ((u / 2 ^ 64) % 2 ^ 64),
   BitVec.ofNat 64 ((u / 2 ^ 128) % 2 ^ 64),
   BitVec.ofNat 64 ((u / 2 ^ 192) % 2 ^ 64)]

private def runBarrett32 (n d : Nat) : Bool :=
  let m := barrettMagic 32 d
  let sh := barrettShift d
  match interpModule ctBarrettByInvMod 1000 "barrett_reduce32" [i64, i64, i64, i64] [i64]
      (BitVec.ofNat 64 n, BitVec.ofNat 64 d, BitVec.ofNat 64 m, BitVec.ofNat 64 sh, ()) ∅ with
  | .ok (res, ()) _ => res.toNat == n % d
  | _ => false

private def runBarrett64 (n d : Nat) : Bool :=
  let m := barrettMagic 64 d
  let sh := barrettShift d
  match interpModule ctBarrettByInvMod 1000 "barrett_reduce64" [i64, i64, i64, i64] [i64]
      (BitVec.ofNat 64 n, BitVec.ofNat 64 d, BitVec.ofNat 64 m, BitVec.ofNat 64 sh, ()) ∅ with
  | .ok (res, ()) _ => res.toNat == n % d
  | _ => false

private def runModU16 (n d : Nat) : Bool :=
  match interpModule modU16Mod 1000 "mod_u16" [i64, i64] [i64]
      (BitVec.ofNat 64 n, BitVec.ofNat 64 d, ()) ∅ with
  | .ok (res, ()) _ => res.toNat == n % d
  | _ => false

private def runDivstep64 (d f g : Int) : Bool :=
  let outAddr : BitVec 64 := 0x10000#64
  let m0 := writeLimbsMem ∅ outAddr [0xdead#64, 0xbeef#64]
  match interpModule ctBarrettByInvMod 1000 "divstep64" [i64, i64, i64, i64] [i64]
      (outAddr, BitVec.ofInt 64 d, BitVec.ofInt 64 f, BitVec.ofInt 64 g, ()) m0 with
  | .ok (d1, ()) mEnd =>
    match readLimbsMem mEnd outAddr 2 with
    | some [f1, g1] =>
      let (ed, ef, eg) := divstepSpec d f g
      d1.toInt == ed && f1.toInt == ef && g1.toInt == eg
    | _ => false
  | _ => false

private def runDivstep4 (d f g : Int) : Bool :=
  let outAddr : BitVec 64 := 0x10000#64
  let fAddr : BitVec 64 := 0x20000#64
  let gAddr : BitVec 64 := 0x30000#64
  let m0 := writeLimbsMem ∅ outAddr (List.replicate 8 0x5555#64)
  let m1 := writeLimbsMem m0 fAddr (intTo4Limbs f)
  let m2 := writeLimbsMem m1 gAddr (intTo4Limbs g)
  match interpModule ctBarrettByInvMod 2000 "divstep4" [i64, i64, i64, i64] [i64]
      (outAddr, BitVec.ofInt 64 d, fAddr, gAddr, ()) m2 with
  | .ok (d1, ()) mEnd =>
    match readLimbsMem mEnd outAddr 8 with
    | some outLimbs =>
      let f1 := evalTwosComp4 (outLimbs.take 4)
      let g1 := evalTwosComp4 (outLimbs.drop 4)
      let (ed, ef, eg) := divstepSpec d f g
      d1.toInt == ed && f1 == ef && g1 == eg
    | _ => false
  | _ => false

/-! ## 1. Executable Differential Test Suites (`#eval` fail-closed assertions) -/

#eval do
  -- 1a. `barrett_reduce32` across edge & pseudorandom 32-bit inputs
  let divs32 : List Nat :=
    [2, 3, 4, 5, 7, 15, 16, 17, 255, 256, 257, 65535, 65536, 65537,
     0x7fffffff, 0x80000000, 0x80000001, 0xfffffffe, 0xffffffff]
  let nums32 : List Nat :=
    [0, 1, 2, 3, 4, 7, 255, 256, 65535, 65536, 0x7fffffff, 0x80000000,
     0xdeadbeef, 0xfffffffe, 0xffffffff]
  for d in divs32 do
    for n in nums32 do
      if !runBarrett32 n d then
        throw <| IO.userError s!"barrett_reduce32 mismatch: n={n}, d={d}"
    for k in [0, 1, 2] do
      if d > k then
        if !runBarrett32 (d - k) d then
          throw <| IO.userError s!"barrett_reduce32 boundary mismatch: n={d - k}, d={d}"
  -- 1b. `barrett_reduce64` across edge & full 64-bit boundary inputs (including 2^64 - 1)
  let max64 : Nat := 2 ^ 64 - 1
  let divs64 : List Nat :=
    [2, 3, 4, 5, 19, 255, 256, 65535, 65537, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 32 + 1,
     2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1, max64 - 1, max64]
  let nums64 : List Nat :=
    [0, 1, 2, 3, 19, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1,
     0xdeadbeefcafebabe, max64 - 2, max64 - 1, max64]
  for d in divs64 do
    for n in nums64 do
      if !runBarrett64 n d then
        throw <| IO.userError s!"barrett_reduce64 mismatch: n={n}, d={d}"
  -- 1c. BoringSSL `mod_u16` across edge & pseudorandom inputs (`n < 2^32`, `1 < d < 2^16`)
  let divs16 : List Nat := [2, 3, 4, 5, 7, 15, 16, 17, 255, 256, 257, 32767, 32768, 65534, 65535]
  for d in divs16 do
    for n in nums32 do
      if !runModU16 n d then
        throw <| IO.userError s!"mod_u16 mismatch: n={n}, d={d}"
  -- 1d. `divstep64` across all 4 sign/parity quadrants + multi-step GCD convergence
  let ds : List Int := [-100, -1, 0, 1, 2, 17, (2 : Int) ^ 62 - 5, -((2 : Int) ^ 62) + 5]
  let fs : List Int :=
    [-((2 : Int) ^ 61) + 1, -17, -3, -1, 1, 3, 19, 1000000007, (2 : Int) ^ 61 - 1]
  let gs : List Int :=
    [-((2 : Int) ^ 61) + 3, -18, -17, -2, -1, 0, 1, 2, 17, 42, (2 : Int) ^ 61 - 2]
  for d in ds do
    for f in fs do
      for g in gs do
        if !runDivstep64 d f g then
          throw <| IO.userError s!"divstep64 mismatch: d={d}, f={f}, g={g}"
  -- 1e. `divstep4` (256-bit signed two's complement) across all 4 quadrants & multi-limb carries
  let bigF : List Int :=
    [1, -1, 2 ^ 64 - 1, -(2 ^ 64 - 1), 2 ^ 128 + 3, -(2 ^ 128 + 3),
     2 ^ 253 - 19, -(2 ^ 253 - 19)]
  let bigG : List Int :=
    [0, 1, -1, 2, -2, 2 ^ 64, -(2 ^ 64), 2 ^ 128 - 1, -(2 ^ 128 - 1),
     2 ^ 253 - 37, -(2 ^ 253 - 38)]
  for d in [-5, 0, 1, 9] do
    for f in bigF do
      for g in bigG do
        if !runDivstep4 d f g then
          throw <| IO.userError s!"divstep4 mismatch: d={d}, f={f}, g={g}"
  -- 1f. Multi-step Bernstein-Yang `divstepIter` modular inversion check (`f0 = 10^9 + 7`)
  let (dN, fN, gN, matN) := divstepIter 80 1 1000000007 1234567
  if gN != 0 || (fN != 1 && fN != -1) then
    throw <| IO.userError s!"divstepIter did not converge: d={dN}, f={fN}, g={gN}"
  if (matN.v * 1234567) % 1000000007 != ((2 : Int) ^ 80 * fN) % 1000000007 then
    throw <| IO.userError "divstepIter modinv invariant mismatch"
  -- 1g. `PrintC` wrapping-safe C99 emission check for both modules
  match PrintC.ppModule ctBarrettByInvMod.fns with
  | .error e => throw <| IO.userError s!"PrintC ctBarrettByInvMod failed: {e}"
  | .ok csrc =>
    if (csrc.splitOn "barrett_reduce64").length < 2 || (csrc.splitOn "divstep4").length < 2 then
      throw <| IO.userError "PrintC ctBarrettByInvMod missing expected symbols"
  match PrintC.ppModule modU16Mod.fns with
  | .error e => throw <| IO.userError s!"PrintC modU16Mod failed: {e}"
  | .ok csrc =>
    if (csrc.splitOn "mod_u16").length < 2 then
      throw <| IO.userError "PrintC modU16Mod missing mod_u16"
  IO.println "FiatCryptoBarrettByInvTest: ALL differential & PrintC checks PASSED!"

/-! ## 2. Strict `<= std3` Axiom Assertions -/

#assert_std3 division_algorithm
#assert_std3 barrettReducePure_eq
#assert_std3 modU16Pure_eq
#assert_std3 barrettReduce32_wp
#assert_std3 barrettReduce64_wp
#assert_std3 modU16_wp
#assert_std3 divstep_iter_invariant
#assert_std3 divstep_modinv_corollary
#assert_std3 divstepSpecFull_step_inv
#assert_std3 divstepSat_correct
#assert_std3 divstepSat_correct_full
#assert_std3 divstep64_wp
#assert_std3 divstep4_wp
#assert_std3 ctBarrettByInvUnit
#assert_std3 modU16Unit
#assert_std3 barrettReduce32Proc
#assert_std3 barrettReduce64Proc
#assert_std3 modU16Proc
#assert_std3 divstep64Proc
#assert_std3 divstep4Proc

end LeanQbeTest.T.FiatCryptoBarrettByInvTest
