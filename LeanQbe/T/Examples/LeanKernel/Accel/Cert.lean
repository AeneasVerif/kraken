/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.Lqb0
public import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec
public import LeanQbe.T.Examples.LeanKernel.Accel.EvalFuelFree
public import LeanQbe.T.Examples.LeanKernel.Accel.SfiWrap
public import LeanQbe.T.Examples.LeanKernel.Accel.Det
public import LeanQbe.T.Examples.LeanKernel.Accel.Proofs
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Front Door `S0` Certificate (`Examples/LeanKernel/Accel/Cert`)

Assembles the closed certificate for Shared Front Door `S0` (shared identically by Proven-VM
`CoreVM` in Milestone 1 and Proven-JIT Option J-A in Milestone 2), with zero `Amd64`/`Arm64`
imports and `<= std3` axiom hygiene:

1. **Pure-`Nat` `LQB0` Codec & `SizedBytes` Bridge**:
   `decodeMod0_encodeMod0` and `sizedBytesLen?_iff_native`.
2. **Fuel-Free Trigger & Proof Irrelevance**:
   `evalFuelFree_eq_of_runSafe` and `evalFuelFree_irrel`.
3. **Unconditional Total SFI & Mode-S Native Safety**:
   `sfiWrap_total_safe`, `sfiWrap_idempotent`, `sfiWrap_preserves_ok`, `sfiWrap_reflects_ok`,
   `sfiWrap_wp_iff`, `sfiWrap_evalFuelFree_eq`, `moduleOk_execUnchecked_eq_safe`, and
   `sfiWrap_execUnchecked_eq_safe`.
4. **WP & Singleton Determinism (`WordLoopMem` Pattern)**:
   `soundOutcome_det`, `refInterp_eq_soundInterp`, and `evalFuelFree_eq_soundOutcome`.
5. **Concrete Non-Vacuity Witnesses**:
   - `progCopyXor` (6-register ABI, scratchpad `load64`/`store64`, byte loop, 2-arg `call`/`ret`),
   - `progOobLoad`, `progWraparoundStore`, `progInfiniteRec` (SFI OOB, 64-bit wraparound, and
     call-depth trapping under both `runSafeMod0` and raw `runUnchecked`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Cert

open LeanQbe.T.Examples.LeanKernel.Accel

/-! ## 1. Closed `S0` Front-Door Certificate Bundle -/

@[expose] public section

/-- Closed certificate bundle aggregating every Shared Front Door `S0` theorem required by
downstream `S1` (`LkNat` codec), `CoreVM` (Milestone 1), and Option J-A JIT (Milestone 2). -/
structure LkS0FrontDoorCert : Prop where
  codec_roundtrip :
    ∀ {m : FlatMod0}, EncodableMod m → decodeMod0 (encodeMod0 m) = some m
  sizedBytes_native_bridge :
    ∀ {n L : Nat},
      sizedBytesLen? n = some L ↔
        L < 2 ^ 28 ∧ LeanQbe.T.Native.IsEncodedBytes n ∧ LeanQbe.T.Native.byteLen n = L
  evalFuelFree_eq_of_runSafe :
    ∀ {prog inBuf scrLen e : Nat} {res : Nat × Nat},
      runSafeLqb0 prog inBuf scrLen (2 ^ e) = .ok res →
      ∀ (h : ∃ e', (runSafeLqb0 prog inBuf scrLen (2 ^ e')).isOk),
        evalFuelFree prog inBuf scrLen h = res
  evalFuelFree_irrel :
    ∀ (prog inBuf scrLen : Nat)
      (h₁ h₂ : ∃ e, (runSafeLqb0 prog inBuf scrLen (2 ^ e)).isOk),
      evalFuelFree prog inBuf scrLen h₁ = evalFuelFree prog inBuf scrLen h₂
  sfiWrap_total_safe : ∀ (p : FlatMod0), ModuleOk (sfiWrap p)
  sfiWrap_idempotent : ∀ (p : FlatMod0), sfiWrap (sfiWrap p) = sfiWrap p
  sfiWrap_preserves_ok :
    ∀ (p : FlatMod0) (inBuf scrLen fuel : Nat) (res : Nat × Nat),
      runSafeMod0 p inBuf scrLen fuel = .ok res →
      runSafeMod0 (sfiWrap p) inBuf scrLen (2 * fuel) = .ok res
  sfiWrap_reflects_ok :
    ∀ (p : FlatMod0) (inBuf scrLen fuel : Nat) (res : Nat × Nat),
      runSafeMod0 (sfiWrap p) inBuf scrLen fuel = .ok res →
      runSafeMod0 p inBuf scrLen fuel = .ok res
  sfiWrap_wp_iff :
    ∀ (p : FlatMod0) (inBuf scrLen : Nat) (Q : Nat × Nat → Prop),
      ModCallSpec (sfiWrap p) inBuf scrLen Q ↔ ModCallSpec p inBuf scrLen Q
  sfiWrap_evalFuelFree_eq :
    ∀ {p : FlatMod0}, EncodableMod p → EncodableMod (sfiWrap p) →
      ∀ (inBuf scrLen : Nat)
        (h : ∃ e, (runSafeLqb0 (encodeMod0 p) inBuf scrLen (2 ^ e)).isOk)
        (h' : ∃ e, (runSafeLqb0 (encodeMod0 (sfiWrap p)) inBuf scrLen (2 ^ e)).isOk),
        evalFuelFree (encodeMod0 (sfiWrap p)) inBuf scrLen h' =
          evalFuelFree (encodeMod0 p) inBuf scrLen h
  moduleOk_execUnchecked_eq_safe :
    ∀ {m : FlatMod0}, ModuleOk m → ∀ (inBuf scrLen fuel : Nat),
      runUnchecked m inBuf scrLen fuel = runSafeMod0 m inBuf scrLen fuel
  sfiWrap_execUnchecked_eq_safe :
    ∀ (p : FlatMod0) (inBuf scrLen fuel : Nat),
      runUnchecked (sfiWrap p) inBuf scrLen fuel = runSafeMod0 (sfiWrap p) inBuf scrLen fuel
  soundOutcome_det :
    ∀ {prog inBuf scrLen : Nat} {out₁ out₂ : Nat × Nat},
      (∀ Q, CallSpec prog inBuf scrLen Q → Q out₁) →
      (∀ Q, CallSpec prog inBuf scrLen Q → Q out₂) →
      (∃ y, CallSpec prog inBuf scrLen (Eq y)) →
      out₁ = out₂
  refInterp_eq_soundInterp :
    ∀ (I : SoundInterp) (prog inBuf scrLen : Nat)
      (hsafe : CallSafe prog inBuf scrLen) (hdom : I.Dom prog inBuf scrLen),
      evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
        I.run prog inBuf scrLen hsafe hdom
  evalFuelFree_eq_soundOutcome :
    ∀ {prog inBuf scrLen : Nat} {out : Nat × Nat}
      (h : ∃ e, (runSafeLqb0 prog inBuf scrLen (2 ^ e)).isOk),
      (∀ Q, CallSpec prog inBuf scrLen Q → Q out) →
      out = evalFuelFree prog inBuf scrLen h
  soundFuelInterp_det :
    ∀ (I₁ I₂ : SoundFuelInterp) {prog inBuf scrLen f₁ f₂ : Nat} {out₁ out₂ : Nat × Nat},
      I₁.run prog inBuf scrLen f₁ = .ok out₁ →
      I₂.run prog inBuf scrLen f₂ = .ok out₂ →
      out₁ = out₂
  soundFuelInterp_ok_eq_evalFuelFree :
    ∀ (I : SoundFuelInterp) {prog inBuf scrLen fuel : Nat} {out : Nat × Nat},
      I.run prog inBuf scrLen fuel = .ok out →
      ∀ (h : ∃ e, (runSafeLqb0 prog inBuf scrLen (2 ^ e)).isOk),
        out = evalFuelFree prog inBuf scrLen h

/-! ## 2. Concrete Non-Vacuity Programs -/

/-- End-to-end 6-register ABI program: stores XOR mask `0x5A` in scratchpad (`r4`), loops over
`inBuf` bytes (`r0..r0+r1`), invokes 2-arg helper `fn1(byte, mask) = (byte ^ mask) + 1`, writes
transformed bytes to `outBuf` (`r2`), and returns `rc = inLen`. -/
def progCopyXor : FlatMod0 :=
  { outLen := 4
    maxDepth := 4
    fns :=
      [ { numArgs := 6
          numRegs := 13
          code :=
            [ mkConstLo 7 0x5A
            , mkStore opStore64 4 7
            , mkConstLo 6 0
            , mkConstLo 12 1
            , mkBin opCult 9 6 1
            , mkJnz 9 7
            , mkRet 1
            , mkBin opAdd 8 0 6
            , mkLoad opLoad8 9 8
            , mkLoad opLoad64 10 4
            , mkCall 11 9 2 1
            , mkBin opAdd 8 2 6
            , mkStore opStore8 8 11
            , mkBin opAdd 6 6 12
            , mkJmp 4 ] }
      , { numArgs := 2
          numRegs := 4
          code :=
            [ mkBin opBxor 2 0 1
            , mkConstLo 3 1
            , mkBin opAdd 2 2 3
            , mkRet 2 ] } ] }

/-- Adversarial program performing an out-of-bounds `load8` at `arenaLen = scrPtr + scrLen`. -/
def progOobLoad : FlatMod0 :=
  { outLen := 0
    maxDepth := 1
    fns :=
      [ { numArgs := 6
          numRegs := 8
          code :=
            [ mkBin opAdd 6 4 5
            , mkLoad opLoad8 7 6
            , mkRet 7 ] } ] }

/-- Adversarial program performing a 64-bit wraparound `store64` at `addr = 2^64 - 4`. -/
def progWraparoundStore : FlatMod0 :=
  { outLen := 0
    maxDepth := 1
    fns :=
      [ { numArgs := 6
          numRegs := 8
          code :=
            [ mkConstLo 6 0xFFFFFFFC
            , mkConstHi 6 0xFFFFFFFF
            , mkConstLo 7 42
            , mkStore opStore64 6 7
            , mkRet 7 ] } ] }

/-- Adversarial program recursing infinitely past `maxDepth = 3`. -/
def progInfiniteRec : FlatMod0 :=
  { outLen := 0
    maxDepth := 3
    fns :=
      [ { numArgs := 6
          numRegs := 7
          code :=
            [ mkCall 6 0 0 1
            , mkRet 6 ] }
      , { numArgs := 0
          numRegs := 1
          code :=
            [ mkCall 0 0 0 1
            , mkRet 0 ] } ] }

/-- Completely malformed module (empty function table, invalid header) handled unconditionally
by `sfiWrap` via `trapMod0`. -/
def progMalformed : FlatMod0 :=
  { outLen := maxBufLen + 99
    maxDepth := maxAllowedDepth + 99
    fns := [] }

def sampleInBuf : Nat := encodeBytesNat [0x10, 0x20, 0x30, 0x40]
def sampleOutBuf : Nat := encodeBytesNat [0x4B, 0x7B, 0x6B, 0x1B]

end

/-! ## 3. Closed Certificate Witness & Kernel Non-Vacuity Theorems -/

public section

theorem lkS0FrontDoorCert : LkS0FrontDoorCert where
  codec_roundtrip := fun h => decodeMod0_encodeMod0 h
  sizedBytes_native_bridge := sizedBytesLen?_iff_native
  evalFuelFree_eq_of_runSafe := fun hok h => evalFuelFree_eq_of_runSafe hok h
  evalFuelFree_irrel := evalFuelFree_irrel
  sfiWrap_total_safe := sfiWrap_total_safe
  sfiWrap_idempotent := sfiWrap_idempotent
  sfiWrap_preserves_ok := sfiWrap_preserves_ok
  sfiWrap_reflects_ok := sfiWrap_reflects_ok
  sfiWrap_wp_iff := sfiWrap_wp_iff
  sfiWrap_evalFuelFree_eq := fun hp hw => sfiWrap_evalFuelFree_eq hp hw
  moduleOk_execUnchecked_eq_safe := fun hm => moduleOk_execUnchecked_eq_safe hm
  sfiWrap_execUnchecked_eq_safe := sfiWrap_execUnchecked_eq_safe
  soundOutcome_det := fun hs₁ hs₂ hsingle => soundOutcome_det hs₁ hs₂ hsingle
  refInterp_eq_soundInterp := refInterp_eq_soundInterp
  evalFuelFree_eq_soundOutcome := fun h hs => evalFuelFree_eq_soundOutcome h hs
  soundFuelInterp_det := fun I₁ I₂ => soundFuelInterp_det I₁ I₂
  soundFuelInterp_ok_eq_evalFuelFree := fun I {_ _ _ _ _} hok h =>
    soundFuelInterp_ok_eq_evalFuelFree I hok h

/-- Kernel `Eq.refl` non-vacuity witness for wire-encoded `runSafeLqb0` on `progCopyXor`. -/
theorem nv_progCopyXor_runSafe :
    runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ 6) = .ok (4, sampleOutBuf) := rfl

/-- Zero-axiom constructive witness for `evalFuelFree` on `progCopyXor` (independent of `h`). -/
theorem nv_progCopyXor_evalFuelFree
    (h : ∃ e, (runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ e)).isOk) :
    evalFuelFree (encodeMod0 progCopyXor) sampleInBuf 8 h = (4, sampleOutBuf) :=
  evalFuelFree_eq_of_runSafe nv_progCopyXor_runSafe h

/-- Kernel `Eq.refl` non-vacuity witness for `sfiWrap` + unchecked native execution on
`progCopyXor`. -/
theorem nv_progCopyXor_sfiWrap_unchecked :
    ModuleOk (sfiWrap progCopyXor) ∧
    runUnchecked (sfiWrap progCopyXor) sampleInBuf 8 (2 ^ 7) = .ok (4, sampleOutBuf) :=
  ⟨rfl, rfl⟩

/-- Kernel `Eq.refl` witness that `sfiWrap` traps OOB `load8` under raw `runUnchecked`. -/
theorem nv_progOobLoad_traps :
    ModuleOk (sfiWrap progOobLoad) ∧
    runUnchecked (sfiWrap progOobLoad) (encodeBytesNat [1, 2]) 0 32 = .stuck :=
  ⟨rfl, rfl⟩

/-- Kernel `Eq.refl` witness that `sfiWrap` traps 64-bit wraparound `store64` (`addr = 2^64 - 4`)
under raw `runUnchecked`. -/
theorem nv_progWraparoundStore_traps :
    ModuleOk (sfiWrap progWraparoundStore) ∧
    runUnchecked (sfiWrap progWraparoundStore) (encodeBytesNat [1, 2]) 8 32 = .stuck :=
  ⟨rfl, rfl⟩

/-- Kernel `Eq.refl` witness that `sfiWrap` traps infinite recursion past `maxDepth = 3` under
raw `runUnchecked`. -/
theorem nv_progInfiniteRec_traps :
    ModuleOk (sfiWrap progInfiniteRec) ∧
    runUnchecked (sfiWrap progInfiniteRec) (encodeBytesNat []) 0 64 = .stuck :=
  ⟨rfl, rfl⟩

/-- Kernel `Eq.refl` witness that `sfiWrap` unconditionally sanctifies a completely malformed
module to a `ModuleOk` trapping module. -/
theorem nv_progMalformed_traps :
    ModuleOk (sfiWrap progMalformed) ∧
    runUnchecked (sfiWrap progMalformed) (encodeBytesNat []) 0 16 = .stuck :=
  ⟨rfl, rfl⟩

end

/-! ## 4. `<= std3` Axiom Hygiene Guards -/

#assert_std3 lkS0FrontDoorCert
#assert_std3 evalFuelFree_irrel
#assert_std3 evalFuelFree_ok_witness
#assert_std3 evalFuelFree_eq_of_runSafe
#assert_std3 sfiWrap_total_safe
#assert_std3 sfiWrap_idempotent
#assert_std3 sfiWrap_preserves_ok
#assert_std3 sfiWrap_reflects_ok
#assert_std3 sfiWrap_wp_iff
#assert_std3 sfiWrap_preserves_ok_lqb0
#assert_std3 sfiWrap_evalFuelFree_eq
#assert_std3 encodableMod_sfiWrap_of_headroom
#assert_std3 moduleOk_execUnchecked_eq_safe
#assert_std3 sfiWrap_execUnchecked_eq_safe
#assert_std3 soundOutcome_det
#assert_std3 soundInterp_det
#assert_std3 SoundFuelInterp.sound
#assert_std3 SoundFuelInterp.not_ok_of_not_safe
#assert_std3 soundFuelInterp_det
#assert_std3 soundFuelInterp_ok_eq_evalFuelFree
#assert_std3 refInterp_eq_soundInterp
#assert_std3 evalFuelFree_eq_soundOutcome
#assert_std3 decodeMod0_encodeMod0
#assert_std3 sizedBytesLen?_iff_native
#assert_std3 nv_progCopyXor_runSafe
#assert_std3 nv_progCopyXor_evalFuelFree
#assert_std3 nv_progCopyXor_sfiWrap_unchecked
#assert_std3 nv_progOobLoad_traps
#assert_std3 nv_progWraparoundStore_traps
#assert_std3 nv_progInfiniteRec_traps
#assert_std3 nv_progMalformed_traps

end LeanQbe.T.Examples.LeanKernel.Accel.Cert
