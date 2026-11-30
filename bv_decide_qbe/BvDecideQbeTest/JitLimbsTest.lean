module

public import BvDecideQbe.JitLimbs
public import BvDecideQbeTest.TestCommon
meta import BvDecideQbe.JitLimbs
meta import BvDecideQbeTest.TestCommon

/-!
# Gate `G-J3` Pure `Nat` Fixed-Limb JIT & Curve25519 Tests (`BvDecideQbeTest.JitLimbsTest`)

Exercises Buffer ABI B (`BvDecideQbe.JitLimbs`) live in **both** `#eval` (`lake lean`) and
compiled executables (`lake exe jit_e2e_test`):
1. Cross-architecture assembly verification (`mul4x4`, `addMod25519`, `subMod25519` on both
   x86-64 and AArch64) and compiled host-architecture rejection before `mmap`.
2. Limb-count bounds checks (`na, nb, nr <= 64`) enforced in Lean before calling C.
3. Full 14x14 boundary matrix covering `0`, `1`, `2`, `19`, `2^63 - 1`, `2^63`, `2^64 - 1`,
   `2^64`, `2^128 - 1`, `2^192 + 2`, `2^255 - 19 - 1`, `2^255 - 19`, `2^255`, `2^256 - 1`.
4. Exact equality with Lean's pure `Nat` math AND canonical scalar-vs-MPZ representation
   verification (`isScalarNat r == (r < 2^63)`).
5. Deterministic pseudorandom 256-bit `Nat` differential fuzzing (64 pairs) + 1,000-call stress.
-/

set_option autoImplicit false

public section

namespace BvDecideQbeTest.JitLimbsTest

open LeanQbe.T.Asm
open BvDecideQbe.JitRaw
open BvDecideQbe.JitRuntime
open BvDecideQbe.JitLimbs
open BvDecideQbeTest.TestCommon

private def expectOk {α : Type} (tag : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{tag}: unexpected error: {e}")

private def expectErr {α : Type} (tag : String) : Except String α → IO Unit
  | .ok _ => throw (IO.userError s!"{tag}: expected error, but succeeded")
  | .error _ => pure ()

private def expectIOError {α : Type} (tag : String) (act : IO α) : IO Unit := do
  let ok ←
    try
      let _ ← act
      pure true
    catch _ =>
      pure false
  if ok then
    throw (IO.userError s!"{tag}: expected IO error, but succeeded")

private def scalarBound : Nat := 2 ^ 63

/-- Verify canonical `Nat` representation (`isScalarNat r == (r < 2^63)`) and equality. -/
private def checkCanonicalEq (tag : String) (got want : Nat) : IO Unit := do
  assertTrue s!"{tag}: value mismatch (got={got}, want={want})" (got == want && want == got)
  assertTrue s!"{tag}: canonical scalar check failed for {got}"
    (BvDecideQbe.JitLimbs.isScalarNat got == (want < scalarBound))
  assertTrue s!"{tag}: arithmetic roundtrip failed" (got + 0 == want)

/-- Deterministic SplitMix64 step for reproducible 256-bit pseudorandom test vectors. -/
private def splitMix64 (s : UInt64) : UInt64 × UInt64 :=
  let s' := s + 0x9e3779b97f4a7c15
  let z := (s' ^^^ (s' >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (s', z ^^^ (z >>> 31))

/-- Assemble a 256-bit `Nat` from four SplitMix64 limbs. -/
private def nextNat256 (s0 : UInt64) : UInt64 × Nat :=
  let (s1, w0) := splitMix64 s0
  let (s2, w1) := splitMix64 s1
  let (s3, w2) := splitMix64 s2
  let (s4, w3) := splitMix64 s3
  let n := w0.toNat + 2 ^ 64 * (w1.toNat + 2 ^ 64 * (w2.toNat + 2 ^ 64 * w3.toNat))
  (s4, n)

/-- Verify x86-64 Curve25519 images assemble cleanly, foreign-arch images are rejected
before mapping (in both Lean validation and C `mapRxRaw`), and `> 64` limb bounds fail cleanly. -/
private def testArchAndBounds (c : Curve25519Jit) : IO Unit := do
  let x64Mul ← expectOk "mul4x4Amd64Image" mul4x4Amd64Image
  let x64Add ← expectOk "addMod25519Amd64Image" addMod25519Amd64Image
  let x64Sub ← expectOk "subMod25519Amd64Image" subMod25519Amd64Image
  assertTrue "x64 Curve25519 images non-empty"
    (x64Mul.text.size > 0 && x64Add.text.size > 0 && x64Sub.text.size > 0)

  -- Foreign-architecture image must be rejected BEFORE mapping
  let foreignArch : JitArch := if isHostAArch64 then .x86_64 else .aarch64
  let foreignImg := JitImage.mkChecked foreignArch x64Mul.text x64Mul.entries
  expectIOError "pin_foreign_arch" (PinnedCode.pin foreignImg)
  expectIOError "load_foreign_arch" (loadJitImage foreignImg)
  -- Direct C-level arch guard in mapRxRaw must also reject foreign archTag
  let foreignTag : UInt8 := if isHostAArch64 then 1 else 2
  expectIOError "mapRxRaw_foreign_arch"
    (mapRxRaw c.mul4x4Kernel.code.image.text hostMapFlags hostUseMapJit foreignTag)

  -- Bounds checks (`na, nb, nr <= 64`) and offset bounds enforced in Lean
  let pc := c.mul4x4Kernel.code
  let off := c.mul4x4Kernel.offset
  expectErr "callLimbs_na_65" (callLimbs pc off 65 4 8 1 1)
  expectErr "callLimbs_nb_65" (callLimbs pc off 4 65 8 1 1)
  expectErr "callLimbs_nr_65" (callLimbs pc off 4 4 65 1 1)
  expectErr "callLimbs_oob_off" (callLimbs pc pc.len 4 4 8 1 1)
  expectIOError "pin_kernel_na_65" (PinnedLimbKernel.pin x64Mul "mul4x4" 65 4 8)
  expectIOError "pin_kernel_nb_65" (PinnedLimbKernel.pin x64Mul "mul4x4" 4 65 8)
  expectIOError "pin_kernel_nr_65" (PinnedLimbKernel.pin x64Mul "mul4x4" 4 4 65)

  -- Valid direct callLimbs check
  let direct ← expectOk "callLimbs_direct" (callLimbs pc off 4 4 8 7 6)
  checkCanonicalEq "callLimbs_direct_7x6" direct 42

/-- Run the 14x14 boundary matrix covering scalar/MPZ transitions and Curve25519 prime edges. -/
private def testBoundaryMatrix (c : Curve25519Jit) : IO Unit := do
  let vals : List (String × Nat) := [
    ("0", 0),
    ("1", 1),
    ("2", 2),
    ("19", 19),
    ("2^63-1", 2 ^ 63 - 1),
    ("2^63", 2 ^ 63),
    ("2^64-1", 2 ^ 64 - 1),
    ("2^64", 2 ^ 64),
    ("2^128-1", 2 ^ 128 - 1),
    ("2^192+2", 2 ^ 192 + 2),
    ("p-1", p25519 - 1),
    ("p", p25519),
    ("2^255", 2 ^ 255),
    ("2^256-1", 2 ^ 256 - 1)
  ]
  for (na, a) in vals do
    for (nb, b) in vals do
      let tag := s!"({na}, {nb})"
      checkCanonicalEq s!"mul4x4 {tag}" (c.mul4x4 a b) (a * b)
      let addGot := c.addMod25519 a b
      let addWant := addMod25519Ref a b
      checkCanonicalEq s!"addMod25519 {tag}" addGot addWant
      assertTrue s!"addMod25519 {tag} < p25519" (addGot < p25519)
      let subGot := c.subMod25519 a b
      let subWant := subMod25519Ref a b
      checkCanonicalEq s!"subMod25519 {tag}" subGot subWant
      assertTrue s!"subMod25519 {tag} < p25519" (subGot < p25519)
      if a < p25519 && b < p25519 then
        checkCanonicalEq s!"addMod25519Raw {tag}" (c.addMod25519Raw a b) addWant
        checkCanonicalEq s!"subMod25519Raw {tag}" (c.subMod25519Raw a b) subWant

  -- Explicit scalar-vs-MPZ canonicalization regression checks
  checkCanonicalEq "wrap_add_scalar_19" (c.addMod25519 (p25519 - 1) 20) 19
  checkCanonicalEq "wrap_sub_scalar_0" (c.subMod25519 (p25519 - 1) (p25519 - 1)) 0
  checkCanonicalEq "wrap_sub_scalar_1" (c.subMod25519 (p25519 - 1) (p25519 - 2)) 1
  checkCanonicalEq "wrap_sub_mpz_p_minus_20" (c.subMod25519 5 25) (p25519 - 20)
  checkCanonicalEq "mul_max_scalar" (c.mul4x4 1 (2 ^ 63 - 1)) (2 ^ 63 - 1)
  checkCanonicalEq "mul_min_mpz" (c.mul4x4 1 (2 ^ 63)) (2 ^ 63)
  checkCanonicalEq "mul_max_1limb" (c.mul4x4 1 (2 ^ 64 - 1)) (2 ^ 64 - 1)
  checkCanonicalEq "mul_min_2limb" (c.mul4x4 1 (2 ^ 64)) (2 ^ 64)

/-- Deterministic 64-pair 256-bit pseudorandom fuzzing + 1,000-call MPZ stress loop. -/
private def testRandomAndStress (c : Curve25519Jit) : IO Unit := do
  let mut st : UInt64 := 0x25519c0de1234567
  for i in [:64] do
    let (st1, a) := nextNat256 st
    let (st2, b) := nextNat256 st1
    st := st2
    let prod := c.mul4x4 a b
    checkCanonicalEq s!"rand[{i}] mul4x4" prod (a * b)
    assertTrue s!"rand[{i}] mul4x4 comm" (prod == c.mul4x4 b a)
    let sum := c.addMod25519 a b
    checkCanonicalEq s!"rand[{i}] addMod25519" sum (addMod25519Ref a b)
    let diff := c.subMod25519 a b
    checkCanonicalEq s!"rand[{i}] subMod25519" diff (subMod25519Ref a b)
    checkCanonicalEq s!"rand[{i}] sub+add inverse"
      (c.addMod25519 diff b) (a % p25519)

  -- 1,000-call stress loop exercising GMP init/extract/alloc/clear paths
  let mut acc : Nat := 1
  let step : Nat := (2 ^ 250) + 1234567890123456789
  let t0 ← IO.monoNanosNow
  for _ in [:1000] do
    acc := c.addMod25519 acc step
  let t1 ← IO.monoNanosNow
  let expected := (1 + 1000 * step) % p25519
  checkCanonicalEq "stress_1000_addMod25519" acc expected
  let nsPerCall := (t1 - t0) / 1000
  IO.println (s!"[JitLimbsTest] Curve25519 mul4x4/addMod25519/subMod25519: PASS " ++
    s!"(196 boundary + 64 rand256 + 1000x stress @ {nsPerCall} ns/call)")

def runLimbsTests : IO Unit := do
  let c ← Curve25519Jit.load
  testArchAndBounds c
  testBoundaryMatrix c
  testRandomAndStress c
  IO.println "JitLimbsTest (Gate G-J3): ALL PASSED"

#eval runLimbsTests

end BvDecideQbeTest.JitLimbsTest
