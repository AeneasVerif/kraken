/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ImageData
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Sha512PartCert
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Sha512CodeCert
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Header
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Specs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0SiliconBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0AuditCaveatsProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0EarlyInitProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CfgAndPolicyProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ValidateSound
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0EraseSecretsProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0RustEntryPolicyProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CryptoKat
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CryptoEd25519
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation
import LeanQbe.T.OpsLemmas

/-!
# Baochip-1x `boot0` End-to-End Formal Verification — Public Auditor Entrypoint
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Bao1xBoot0EndToEnd`)

Single top-level public entrypoint composing all `89` verified `Boot0` modules (`88` core +
`Bao1xBoot0EndToEnd`) directly over the exact `93,296`-byte official `v0.10.0` `bao1x-boot0.img`
binary (commit `5397e1b48`, `baobit` `441559d7e1984623ec0a52f60f90240c740b6c41`, load address
`0x6000_0000`, SHA-256 `c16498abcbbdd4d5eadc9cfb9bc2db4087b54bdc98bb3d10a29bd1b30f6ab97f`,
kernel-checked `<= std3` `v0.10.0` SHA-512 `boot0 partition` `a0680a73...47c70fa01` and
`boot0 code only` `563802e7...4c2b4dee2`) under unified M-mode
`Kraken.RISCV.MmioByteSteps .rv32imacM`, bridged to the certified `11,548`-FF Baochip-1x
Quartz/Silicon netlist.

Every theorem is strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`,
zero-`native_decide`, zero-`bv_decide`, and zero-custom-axiom:

0. **`bao1xBoot0_v0100_verified_endToEnd`** — Unified single-theorem entrypoint asserting the
   COMPLETE, UNTRUNCATED conjunction of `Boot0V0100Sha512Certified` (both official `v0.10.0`
   `baobit` SHA-512 digests proved directly inside Lean's kernel over `bao1xBoot0Bytes`) together
   with ALL FOUR headline bundles below (`Boot0SiliconResetCaveatsEarlyInit`,
   `Boot0NonCryptoSecurityEndToEnd`, `Boot0CryptoKatEd25519AndBoot1Abi`, and
   `Boot0EndToEndNonVacuityWitness`).
1. **`bao1xBoot0_silicon_reset_caveats_and_earlyInit`** — Silicon POR reset → `0x6000_0000`,
   full in-netlist M1 peripherals (`CoreUser` sticky lock & 2-trace Hamming-≥2 separation,
   `IrqArray13` W1C & IRQ, `CramsocTimer`, `BothAdaptersHwInv`, `CsrBridgeHwInv` & AW/AR mutex) +
   all 5 M0 `p_axi_*` channels & BOTH write + read handshakes
   (`Boot0SiliconInNetlistAndM0Verified`), 3-aperture AXI4 routing & `Kraken ↔ VexRiscv` decoder
   agreement, `AuditCaveats` discharge, full `EarlyInitComplete`, and `abort` / `_resume_context` /
   all `20` `die_no_std` traps (`TrappedInBoot0`).
2. **`bao1xBoot0_noncrypto_boot_security_endToEnd`** — Whole-binary CFG non-escape
   (`0x6000_6a68: c.jr t0` sole ROM exit), policy dichotomy, `validate_image` soundness,
   `erase_secrets` soundness (`SecretsWipedStrongSpec`), developer-key wipe forcing, and end-to-end
   `rust_entry → jump_to` (`JumpedToBoot1`) / rejection (`TrappedInBoot0`) under trace-specific
   zero-axiom `SigCheckRunContract`.
3. **`bao1xBoot0_crypto_kat_ed25519_and_boot1_abi`** — Full FIPS 180-4 SHA-256/SHA-512 constants &
   KAT, all `13` `COMBOHASH` tables + MMIO driver + poll-loop exec
   (`Boot0CryptoKatAndCombohashVerified`), full `v0.10.0` `bao1x-boot1.img` handoff ABI + `jump_to`
   (`Boot0Boot1HandoffAbiVerified`), all 4 burned-in root keys valid non-small-order Curve25519
   points, conditional Phase-2B RFC 8032 modular composition constructor
   `sigCheckCallContract_mk_rfc8032`, full Curve25519 `.rodata` +
   self-sig + all 5 Ed25519 machine-code gate theorems (`Boot0Ed25519RodataAndGatesVerified`), and
   the Phase-2B Ed25519 machine-code + pure-algebraic RFC 8032 Straus finale bundle
   (`Phase2BEd25519Verified`, incl. `decompress`, `strausCompress`, `scalarMontMul`, `sigTryFrom`,
   `strausVerifyPrehashedStrict`, hardware `COMBOHASH` SHA-256/SHA-512/`Sha512::finalize` drivers,
   full 837-insn `verify_raw`, zero-cryptographic-assumption `SigCheckRunContract`, and crown-jewel
   `rust_entry` RFC 8032 end-to-end boot security).
4. **`bao1xBoot0_endToEnd_nonvacuity_witness`** — Concrete `MmioEnv 32`, concrete `Mem 32`
   (`bao1xBoot0Bytes` at `0x6000_0000` + mapped 2 MiB SRAM, M0/M1 unmapped), live concrete
   `Boot0Steps` executions (`0x6000_0000 → PC_START / PC_RUST_ENTRY → CoreUser`,
   `jump_to → JumpedToBoot1`, `die_no_std → TrappedInBoot0`), `Boot0PolicyExecution.trapped`
   inhabitation, prefix-faithful `Sha512HasherHolds` / `CombohashDigestSegment`, full 192-byte
   `MemHasVerifyingKey` for all 4 root keys, real strict RFC 8032 Ed25519ph signature witness,
   parametric `∀ hRun, SigCheckRunContract boot0ConcreteEnv acceptAllSigOracle hRun`, concrete
   `COMBOHASH` SHA-256/SHA-512/`Sha512::finalize` driver witnesses, and zero-hypothesis concrete
   inhabitation of full `OuterWrapperContracts env` (`outerWrapperContracts_concrete_nonvacuous`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CoreUser
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqArray
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.CorrectnessSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInv
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvConcrete
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.SocBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xChipRams18
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SiliconDatasheetTheorems
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.SocLiveDatasheetSpecs
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Crypto.Sha512.Spec
open LeanQbe.T.Examples.Crypto.Sha256

/-! ## 1. Concrete Non-Vacuity Environment & Memory Witness -/

@[expose] public section

/-- Concrete `MmioEnv 32` simultaneously satisfying `DuartReadyLiveness`, `Timer0PendingLiveness`,
PLL lock readiness (`SYSCTRL + 0x10` bit 0 = 1), and `CombohashDoneLiveness`. -/
def boot0ConcreteEnv : MmioEnv 32 where
  mmioRead _ addr w :=
    if addr == HW_SYSCTRL_BASE + 0x010#32 then BitVec.ofNat w 1
    else if addr == HW_COMBOHASH_BASE + 0x00c#32 then BitVec.ofNat w 1
    else if addr == HW_TIMER0_BASE + 0x18#32 then BitVec.ofNat w 1
    else BitVec.ofNat w 0
  extMip _ := 0#32

/-- Concrete `Mem 32` placing the exact `93,296`-byte `bao1x-boot0.img` at `BOOT0_START`
(`0x6000_0000`) and zero-initialized 2 MiB Main SRAM at `[0x6100_0000, 0x6120_0000)`, leaving all
M0 (`0x4000_0000..0x5FFF_FFFF`) and M1 (`0xE000_0000..0xEFFF_FFFF`) addresses unmapped. -/
def boot0ConcreteDmem : Mem 32 :=
  Mem.storeBytes
    (Mem.storeBytes (∅ : Mem 32) BOOT0_START
      (List.ofFn fun i : Fin bao1xBoot0Size => boot0ByteAt i.val))
    SRAM_BASE (List.replicate (SRAM_TOP.toNat - SRAM_BASE.toNat) 0)

/-- Concrete initial `MmioState 32` at power-on reset (`pc = mtvec = BOOT0_START = 0x6000_0000`)
backed by `boot0ConcreteDmem`. -/
def boot0ConcreteInitState : MmioState 32 where
  mach := ⟨{ regs := ({} : RegFile 32)
           , dmem := boot0ConcreteDmem
           , csrs := ({ mtvec := BOOT0_START } : CsrFile 32) },
           pc64 PC_ENTRY_TRAMP0⟩
  mmioLog := []
  tick := 0

/-- Concrete `MmioState 32` at `PC_JUMP_TO_ENTRY` (`0x6000_6a54`) carrying masked `BOOT1_START`
and burned-in slot `0` (`"bao1"`) tag. -/
def boot0ConcreteJumpState : MmioState 32 :=
  let tag0 := (bao1xBoot0Pubkeys ⟨0, by decide⟩).tag
  { mach := ⟨{ regs := (({} : RegFile 32).set .s3 (BOOT1_START ^^^ tag0)).set .s4 tag0
             , dmem := boot0ConcreteDmem
             , csrs := ({} : CsrFile 32) },
             pc64 PC_JUMP_TO_ENTRY⟩
  , mmioLog := []
  , tick := 0 }

/-- Concrete `MmioState 32` landed inside `rust_entry`'s rejection trap sled
`PC_DIE_SLED_EXHAUST` (`0x6000_5e60`). -/
def boot0ConcreteTrapState : MmioState 32 where
  mach := ⟨{ regs := ({} : RegFile 32), dmem := boot0ConcreteDmem, csrs := ({} : CsrFile 32) },
           pc64 PC_DIE_SLED_EXHAUST⟩
  mmioLog := []
  tick := 0

end -- @[expose] public section

/-! ## 2. Private O(1) Concrete Memory-Layout Lemmas -/

private theorem shift_or_eq_add (a b m : Nat) (hb : b < 2 ^ m) :
    (a <<< m) ||| b = a * 2 ^ m + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hb]
  by_cases hi : i < m
  · have hge : ¬(m ≤ i) := by omega
    simp [hi, hge]
  · have hge : m ≤ i := by omega
    have hb0 : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hge))
    simp [hi, hge, hb0]

private theorem bv_append_toNat_add {n m : Nat} (x : BitVec n) (y : BitVec m) :
    (x ++ y).toNat = x.toNat * 2 ^ m + y.toNat := by
  rw [BitVec.toNat_append]; exact shift_or_eq_add x.toNat y.toNat m y.isLt

private theorem ofBytes_u16_eq (b0 b1 : UInt8) :
    Int.ofBytes [b0, b1] = ((b1.toBitVec ++ b0.toBitVec).toNat : Int) := by
  simp only [Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul, Int.zero_add]
  rw [bv_append_toNat_add]
  have h0 : b0.toBitVec.toNat = b0.toNat := rfl
  have h1 : b1.toBitVec.toNat = b1.toNat := rfl
  rw [h0, h1]; omega

private theorem ofBytes_u32_eq (b0 b1 b2 b3 : UInt8) :
    Int.ofBytes [b0, b1, b2, b3] =
      ((b3.toBitVec ++ (b2.toBitVec ++ (b1.toBitVec ++ b0.toBitVec))).toNat : Int) := by
  simp only [Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul, Int.zero_add]
  rw [bv_append_toNat_add, bv_append_toNat_add, bv_append_toNat_add]
  have h0 : b0.toBitVec.toNat = b0.toNat := rfl
  have h1 : b1.toBitVec.toNat = b1.toNat := rfl
  have h2 : b2.toBitVec.toNat = b2.toNat := rfl
  have h3 : b3.toBitVec.toNat = b3.toNat := rfl
  rw [h0, h1, h2, h3]; omega

private abbrev romBytesList : List UInt8 :=
  List.ofFn fun i : Fin bao1xBoot0Size => boot0ByteAt i.val

private theorem romBytes_len : romBytesList.length = 93296 := by
  rw [List.length_ofFn]; rfl

private theorem romBytes_get (i : Nat) (hi : i < romBytesList.length) :
    romBytesList[i] = boot0ByteAt i := by
  exact List.getElem_ofFn hi

private theorem concreteDmem_sramMapped : SramMapped boot0ConcreteDmem := by
  intro addr hLo hHi
  let bsSram := List.replicate (SRAM_TOP.toNat - SRAM_BASE.toNat) (0 : UInt8)
  have hLen : bsSram.length = SRAM_TOP.toNat - SRAM_BASE.toNat := List.length_replicate
  have hBase : SRAM_BASE.toNat = 0x6100_0000 := by decide
  have hTop : SRAM_TOP.toNat = 0x6120_0000 := by decide
  let idx := addr.toNat - SRAM_BASE.toNat
  have hIdxLt : idx < bsSram.length := by rw [hLen]; omega
  have hAddrEq : addr = SRAM_BASE + BitVec.ofNat 32 idx := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨bsSram[idx], ?_⟩
  rw [hAddrEq]; unfold boot0ConcreteDmem
  exact storeBytes_get?_inside (by rw [hLen]; omega) hIdxLt

private theorem concreteDmem_rom_get (off : Nat) (hOff : off < bao1xBoot0Size) :
    boot0ConcreteDmem.get? (BOOT0_START + BitVec.ofNat 32 off) = some (boot0ByteAt off) := by
  have hSz : bao1xBoot0Size = 93296 := rfl
  have hBoot0 : BOOT0_START.toNat = 0x6000_0000 := by decide
  have hBase : SRAM_BASE.toNat = 0x6100_0000 := by decide
  have hTop : SRAM_TOP.toNat = 0x6120_0000 := by decide
  let bsSram := List.replicate (SRAM_TOP.toNat - SRAM_BASE.toNat) (0 : UInt8)
  have hSramLen : bsSram.length = SRAM_TOP.toNat - SRAM_BASE.toNat := List.length_replicate
  have hOutSram : ∀ j < bsSram.length,
      BOOT0_START + BitVec.ofNat 32 off ≠ SRAM_BASE + BitVec.ofNat 32 j := by
    intro j hj heq
    have hNat := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat] at hNat
    rw [hSramLen] at hj; omega
  unfold boot0ConcreteDmem
  rw [storeBytes_get?_outside (by rw [hSramLen]; omega) hOutSram]
  have hInRom : off < romBytesList.length := by rw [romBytes_len]; omega
  rw [storeBytes_get?_inside (by rw [romBytes_len]; omega) hInRom, romBytes_get off hInRom]

private theorem concreteDmem_layout : Bao1xMmioMemLayout boot0ConcreteDmem := by
  have hSz : bao1xBoot0Size = 93296 := rfl
  have hBoot0 : BOOT0_START.toNat = 0x6000_0000 := by decide
  have hBase : SRAM_BASE.toNat = 0x6100_0000 := by decide
  have hTop : SRAM_TOP.toNat = 0x6120_0000 := by decide
  let bsSram := List.replicate (SRAM_TOP.toNat - SRAM_BASE.toNat) (0 : UInt8)
  have hSramLen : bsSram.length = SRAM_TOP.toNat - SRAM_BASE.toNat := List.length_replicate
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro addr hAp wBytes hw
    have hNotM2 : addr.toNat < 0x6000_0000 ∨ 0x8000_0000 ≤ addr.toNat := by
      have hHi4 : addr.extractLsb' 28 4 = 0x4#4 ∨ addr.extractLsb' 28 4 = 0x5#4 ∨
          addr.extractLsb' 28 4 = 0xE#4 := by
        unfold boot0Aperture at hAp; dsimp only at hAp
        rcases hAp with h | h <;> split at h
        · rename_i hc; simp only [Bool.or_eq_true, beq_iff_eq] at hc
          rcases hc with hc | hc; exact Or.inl hc; exact Or.inr (Or.inl hc)
        · split at h
          · cases h
          · split at h <;> cases h
        · cases h
        · split at h
          · rename_i hc; exact Or.inr (Or.inr (beq_iff_eq.mp hc))
          · split at h <;> cases h
      have hDiv : (addr.extractLsb' 28 4).toNat = (addr.toNat >>> 28) % 16 := by
        rw [BitVec.extractLsb'_toNat]
      have hLt := addr.isLt
      have hMod : addr.toNat / 268435456 % 16 = addr.toNat / 268435456 :=
        Nat.mod_eq_of_lt (by omega)
      rcases hHi4 with h | h | h
      · have hN := congrArg BitVec.toNat h; rw [hDiv, Nat.shiftRight_eq_div_pow] at hN
        change addr.toNat / 268435456 % 16 = 4 at hN; rw [hMod] at hN; omega
      · have hN := congrArg BitVec.toNat h; rw [hDiv, Nat.shiftRight_eq_div_pow] at hN
        change addr.toNat / 268435456 % 16 = 5 at hN; rw [hMod] at hN; omega
      · have hN := congrArg BitVec.toNat h; rw [hDiv, Nat.shiftRight_eq_div_pow] at hN
        change addr.toNat / 268435456 % 16 = 14 at hN; rw [hMod] at hN; omega
    have hNone : boot0ConcreteDmem.get? addr = none := by
      unfold boot0ConcreteDmem
      rw [storeBytes_get?_outside (by rw [hSramLen]; omega) (fun j hj heq => by
            have hN := congrArg BitVec.toNat heq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hN; rw [hSramLen] at hj; omega),
          storeBytes_get?_outside (by rw [romBytes_len]; omega) (fun j hj heq => by
            have hN := congrArg BitVec.toNat heq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hN; rw [romBytes_len] at hj; omega)]
      simp [Std.ExtHashMap.get?_eq_getElem?]
    cases wBytes with
    | zero => omega
    | succ k =>
      rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def, List.range_succ_eq_map]
      simp only [List.map_cons, BitVec.add_zero, hNone, List.mapM_cons, id_eq, Option.bind_eq_bind]
      rfl
  · intro off hOff
    have hB : Mem.loadBytes boot0ConcreteDmem (BOOT0_START + BitVec.ofNat 32 off) 1 =
        some [boot0ByteAt off] :=
      mem_loadBytes_eq_some_of_get? (bs := [boot0ByteAt off]) (fun i hi => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simpa using concreteDmem_rom_get off hOff)
    rw [LeanQbe.T.mem_loadInt_def, hB]; simp [Int.ofBytes]
  · intro off hOff
    have hAdd : ∀ j : Nat, j < 2 →
        BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 j =
          BOOT0_START + BitVec.ofNat 32 (off + j) := fun j _ => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hB : Mem.loadBytes boot0ConcreteDmem (BOOT0_START + BitVec.ofNat 32 off) 2 =
        some [boot0ByteAt off, boot0ByteAt (off + 1)] :=
      mem_loadBytes_eq_some_of_get? (bs := [boot0ByteAt off, boot0ByteAt (off + 1)]) (fun i hi => by
        have hLt : i < 2 := by simpa using hi
        rw [hAdd i hLt]
        match i, hLt with
        | 0, _ => exact concreteDmem_rom_get off (by omega)
        | 1, _ => exact concreteDmem_rom_get (off + 1) (by omega))
    rw [LeanQbe.T.mem_loadInt_def, hB]; simp only [Option.map_some, Option.some.injEq]
    exact ofBytes_u16_eq _ _
  · intro off hOff
    have hAdd : ∀ j : Nat, j < 4 →
        BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 j =
          BOOT0_START + BitVec.ofNat 32 (off + j) := fun j _ => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hB : Mem.loadBytes boot0ConcreteDmem (BOOT0_START + BitVec.ofNat 32 off) 4 =
        some [boot0ByteAt off, boot0ByteAt (off + 1),
              boot0ByteAt (off + 2), boot0ByteAt (off + 3)] :=
      mem_loadBytes_eq_some_of_get?
        (bs := [boot0ByteAt off, boot0ByteAt (off + 1),
                boot0ByteAt (off + 2), boot0ByteAt (off + 3)]) (fun i hi => by
        have hLt : i < 4 := by simpa using hi
        rw [hAdd i hLt]
        match i, hLt with
        | 0, _ => exact concreteDmem_rom_get off (by omega)
        | 1, _ => exact concreteDmem_rom_get (off + 1) (by omega)
        | 2, _ => exact concreteDmem_rom_get (off + 2) (by omega)
        | 3, _ => exact concreteDmem_rom_get (off + 3) (by omega))
    rw [LeanQbe.T.mem_loadInt_def, hB]; simp only [Option.map_some, Option.some.injEq]
    exact ofBytes_u32_eq _ _ _ _

/-! ## 3. Four Auditor-Ready Top-Level Theorems (`<= std3`) -/

public section

/-- **Full In-Netlist M1 Peripherals + 5-Channel M0 `p_axi_*` Pin & Write/Read Handshake Bundle:**
Packages the COMPLETE untruncated conclusions of `baochip1xSilicon_boot0_inNetlist_and_m0_pins`
(in-netlist `CoreUser` sticky lock & 2-trace Hamming-≥2 pin separation, `IrqArray13` W1C & IRQ,
`CramsocTimer`, `BothAdaptersHwInv`, `CsrBridgeHwInv` + AW/AR mutex, all 5 M0 `p_axi_*` channels)
AND BOTH write + read handshakes of `baochip1xSilicon_pAxi_handshakes_adapter0`. -/
structure Boot0SiliconInNetlistAndM0Verified : Prop where
  inNetlistAndM0Pins :
    ∀ {tcbProp : Prop}
      {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                     BitVec Baochip1xState.size × BitVec 2319}
      {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
      {invBit : Fin Baochip1xState.size → Bool}
      (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
      (a0 : BitVec Baochip1xState.size)
      (inputs : Nat → Baochip1xSiliconWrapIn.interp) (ramTrace : Nat → ChipRams18) (k : Nat),
      (∀ t < k, SiliconFunctionalPins (inputs t)) →
      SiliconWithRams18Run siliconStep a0 inputs ramTrace k →
      let bij := Classical.choice hCert.bijection.2.2
      let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
      let stAt := fun t => unpackSiliconState bij invBit (siliconStateAt siliconStep a0 effIn t)
      ((∀ t < k, (inputs t).2.2.1.1 = 0#1) →
        (fdreOf (stAt 0)).1 = 1#1 →
        (∀ t ≤ k,
          (fdreOf (stAt t)).1 = 1#1 ∧
          (coreUserOf (stAt t)).cam = (coreUserOf (stAt 0)).cam ∧
          (coreUserOf (stAt t)).pipe.enable1 = (coreUserOf (stAt 0)).pipe.enable1 ∧
          (coreUserOf (stAt t)).pipe.invertPriv1 = (coreUserOf (stAt 0)).pipe.invertPriv1) ∧
        (∀ t < k,
          siliconOutCoreuserVex (siliconOutAt siliconStep a0 effIn t) =
            (coreUserOf (stAt t)).pipe.coreuserVex ∧
          ((coreUserOf (stAt (t + 1))).pipe.coreuserVex = 0#8 ∨
            CoreUserCodeword (coreUserOf (stAt (t + 1))).pipe.coreuserVex ∨
            (coreUserOf (stAt (t + 1))).pipe.coreuserVex =
              (coreUserOf (stAt t)).pipe.coreuserVex))) ∧
      (∀ (a0B : Bool → BitVec Baochip1xState.size)
         (inputsB : Bool → Nat → Baochip1xSiliconWrapIn.interp)
         (ramTraceB : Bool → Nat → ChipRams18),
        (∀ i t, t < k → SiliconFunctionalPins (inputsB i t)) →
        (∀ i, SiliconWithRams18Run siliconStep (a0B i) (inputsB i) (ramTraceB i) k) →
        ∀ t : Fin k,
          let effB := fun i j => feedChipRams18 (ramTraceB i j) (inputsB i j)
          let s0 := unpackSiliconState bij invBit
            (siliconStateAt siliconStep (a0B false) (effB false) t.val)
          let s1 := unpackSiliconState bij invBit
            (siliconStateAt siliconStep (a0B true)  (effB true)  t.val)
          let o0 := siliconOutCoreuserVex (siliconOutAt siliconStep (a0B false) (effB false) t.val)
          let o1 := siliconOutCoreuserVex (siliconOutAt siliconStep (a0B true)  (effB true)  t.val)
          o0 = (coreUserOf s0).pipe.coreuserVex ∧
          o1 = (coreUserOf s1).pipe.coreuserVex ∧
          (∀ u0 u1 : BitVec 2, u0 ≠ u1 →
            (coreUserOf s0).pipe.coreuserVex =
              (encodeCoreUser (var := QType.interp) (fn := QType.interpFn) (.const u0)).interp →
            (coreUserOf s1).pipe.coreuserVex =
              (encodeCoreUser (var := QType.interp) (fn := QType.interpFn) (.const u1)).interp →
            SocUnitsSpecs.popcount8 (o0 ^^^ o1) ≥ 2)) ∧
      (∀ t < k,
        let bank13 := QVec.getD IrqBankState.default (irqBanksOf (stAt t)) 13
        let csr := bank13.1.1
        let aon := bank13.2.1
        ((eventMgrIrqOut (var := QType.interp) (fn := QType.interpFn)
            (.const csr) (.const aon)).interp = 1#1 ↔ (aon.1 &&& csr.2.2.2.2.1) ≠ 0#16) ∧
        (∀ (rawIrqs : BitVec 16),
          let aon' := (stepEventMgrAon (w := 16) (.const 0#1) (.const 0#16)
            (.const csr) (.const aon) (.const rawIrqs)).interp
          let effIrqs := rawIrqs &&& ~~~0#16
          let softSet := if csr.1.2.1 != 0#1 then csr.1.1 else 0#16
          let clrMask := if csr.2.2.2.1.2.1 != 0#1 then csr.2.2.2.1.1 else 0#16
          let rise := (csr.2.2.1 &&& effIrqs) &&& ~~~aon.2.1
          let fall := (~~~csr.2.2.1 &&& ~~~effIrqs) &&& aon.2.1
          let hwSet := (csr.2.1 &&& (rise ||| fall)) ||| (~~~csr.2.1 &&& effIrqs)
          aon'.2.1 = effIrqs ∧
          aon'.1 = (hwSet ||| softSet) ||| (aon.1 &&& ~~~clrMask) ∧
          (hwSet = 0#16 → softSet = 0#16 → aon'.1 = aon.1 &&& ~~~clrMask))) ∧
      (∀ t < k, (inputs t).2.2.1.1 = 0#1 → (inputs t).1.1 = 1#1 →
        let tm  := cramsocTimerOf (stAt t)
        let tm' := cramsocTimerOf (stAt (t + 1))
        (tm.csr.en = 1#1 → tm.core.value ≠ 0#32 →
          tm'.core.value = tm.core.value - 1#32 ∧ tm'.core.zeroTriggerD = 0#1) ∧
        (tm.csr.en = 1#1 → tm.core.value = 0#32 →
          tm'.core.value = tm.csr.reload ∧ tm'.core.zeroTriggerD = 1#1 ∧
          (tm.core.zeroTriggerD = 0#1 → tm'.core.zeroPending = 1#1)) ∧
        (tm.csr.en = 0#1 → tm'.core.value = tm.csr.load) ∧
        (tm.csr.updateValueRe = 1#1 → tm'.core.valueStatus = tm.core.value)) ∧
      (BothAdaptersHwInv (stAt 0) → ∀ t ≤ k, BothAdaptersHwInv (stAt t)) ∧
      ((CsrBridgeHwInv (csrBridgeOf (stAt 0)) → ∀ t ≤ k, CsrBridgeHwInv (csrBridgeOf (stAt t))) ∧
       (∀ t < k, ∀ (rst : BitVec 1) (bus : CsrBusCore) (datR : BitVec 32),
         let out := CsrBridgeStepOut.ofQ ((csrBridgeFn QType.interp QType.interpFn).interp
           (CsrBridgeStepIn.toQ
             { rst := rst, st := csrBridgeOf (stAt t), bus := bus, datR := datR }))
         ¬(out.rsp.awReady = 1#1 ∧ out.rsp.arReady = 1#1) ∧
         out.rsp.bResp = 0#2 ∧ out.rsp.rResp = 0#2)) ∧
      (∀ t < k,
        let o := siliconOutAt siliconStep a0 effIn t
        siliconOutPAxiAw     o = projSiliconAxiLiteAddr qget((adapter0Of (stAt t)) .wr.mAw) ∧
        siliconOutPAxiW      o = qget((adapter0Of (stAt t)) .wr.mW) ∧
        siliconOutPAxiBready o = qget((adapter0Of (stAt t)) .wr.mBready) ∧
        siliconOutPAxiAr     o = projSiliconAxiLiteAddr qget((adapter0Of (stAt t)) .rd.mAr) ∧
        siliconOutPAxiRready o = qget((adapter0Of (stAt t)) .rd.mRready))
  pAxiHandshakes :
    ∀ {tcbProp : Prop}
      {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                     BitVec Baochip1xState.size × BitVec 2319}
      {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
      {invBit : Fin Baochip1xState.size → Bool}
      (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
      (a0 : BitVec Baochip1xState.size)
      (inputs : Nat → Baochip1xSiliconWrapIn.interp) (ramTrace : Nat → ChipRams18) (k : Nat),
      (∀ t < k, SiliconFunctionalPins (inputs t)) →
      SiliconWithRams18Run siliconStep a0 inputs ramTrace k →
      let bij := Classical.choice hCert.bijection.2.2
      let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
      let stAt := fun t => unpackSiliconState bij invBit (siliconStateAt siliconStep a0 effIn t)
      let outs := fun t => siliconOutAt siliconStep a0 effIn t
      (∀ tAw tW tB, tAw < k → tW < k → tB < k →
        ∀ (addr data : BitVec 32) (strb : BitVec 4) (resp : BitVec 2),
          pAxiWriteHandshakeAt inputs outs tAw tW tB addr data strb resp ↔
          (tAw ≤ tB ∧ tW ≤ tB ∧
           qget((adapter0Of (stAt tAw)) .wr.mAw.valid) = 1#1 ∧
           qget((inputs tAw) .func.pAxiRsp.awready) = 1#1 ∧
           qget((adapter0Of (stAt tAw)) .wr.mAw.addr) = addr ∧
           qget((adapter0Of (stAt tW)) .wr.mW.valid) = 1#1 ∧
           qget((inputs tW) .func.pAxiRsp.wready) = 1#1 ∧
           qget((adapter0Of (stAt tW)) .wr.mW.data) = data ∧
           qget((adapter0Of (stAt tW)) .wr.mW.strb) = strb ∧
           qget((adapter0Of (stAt tB)) .wr.mBready) = 1#1 ∧
           qget((inputs tB) .func.pAxiRsp.b.valid) = 1#1 ∧
           qget((inputs tB) .func.pAxiRsp.b.resp) = resp)) ∧
      (∀ tAr tR, tAr < k → tR < k →
        ∀ (addr data : BitVec 32) (resp : BitVec 2),
          pAxiReadHandshakeAt inputs outs tAr tR addr data resp ↔
          (tAr ≤ tR ∧
           qget((adapter0Of (stAt tAr)) .rd.mAr.valid) = 1#1 ∧
           qget((inputs tAr) .func.pAxiRsp.arready) = 1#1 ∧
           qget((adapter0Of (stAt tAr)) .rd.mAr.addr) = addr ∧
           qget((adapter0Of (stAt tR)) .rd.mRready) = 1#1 ∧
           qget((inputs tR) .func.pAxiRsp.r.valid) = 1#1 ∧
           qget((inputs tR) .func.pAxiRsp.r.data) = data ∧
           qget((inputs tR) .func.pAxiRsp.r.resp) = resp))

/-- Full statement of Headline Theorem 1 (`bao1xBoot0_silicon_reset_caveats_and_earlyInit`). -/
@[expose] def Boot0SiliconResetCaveatsEarlyInit (env : MmioEnv 32) : Prop :=
  -- 1. Silicon POR reset -> `BOOT0_START` (`pc = mtvec = 0x6000_0000`, M-mode)
  (∀ {tcbProp : Prop}
     {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                    BitVec Baochip1xState.size × BitVec 2319}
     {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
     {invBit : Fin Baochip1xState.size → Bool}
     (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
     (a0 : BitVec Baochip1xState.size)
     (inputs : Nat → Baochip1xSiliconWrapIn.interp) (ramTrace : Nat → ChipRams18),
     SiliconFunctionalPins (inputs 0) → qget((inputs 0) .ticks.aclkPos) = 1#1 →
     qget((inputs 0) .func.rst) = 1#1 → qget((inputs 0) .func.trimmingReset) = 0#8 →
     let bij := Classical.choice hCert.bijection.2.2
     let st1 := unpackSiliconState bij invBit
       (siliconStateAt siliconStep a0 (fun j => feedChipRams18 (ramTrace j) (inputs j)) 1)
     let cpu1 := qget(st1.vexCore.cpuAclk)
     CoreBridge.absPc cpu1 = BOOT0_START ∧
     (CoreBridge.absCsrFile qget(cpu1.csrTrap.file)).privilege = .M ∧
     (CoreBridge.absCsrFile qget(cpu1.csrTrap.file)).satp = 0#32 ∧
     (CoreBridge.absCsrFile qget(cpu1.csrTrap.file)).mtvec = BOOT0_START ∧
     CoreResetState cpu1 ∧ BothAdaptersHwInv st1 ∧ CsrBridgeHwInv (csrBridgeOf st1)) ∧
  -- 2. Full in-netlist M1 peripherals + 5-channel M0 `p_axi_*` pins & write+read handshakes
  Boot0SiliconInNetlistAndM0Verified ∧
  -- 3. Aperture routing, Kraken <-> VexRiscv decoder agreement, & `AuditCaveats` discharge
  (∀ pa : BitVec 32,
    ((boot0Aperture pa = .m0 ∨ boot0Aperture pa = .m1) → hwIsIoRange pa = 1#1) ∧
    (boot0Aperture pa = .m2 → hwIsIoRange pa = 0#1)) ∧
  (∀ (w : BitVec 32) (ins : Kraken.RISCV.Instr),
    Kraken.RISCV.decode32 .RV32 w = some ins → DecodeSpecs.rv32LegalEval w = 1#1) ∧
  (∀ (c : BitVec 16) (ins : Kraken.RISCV.Instr),
    Kraken.RISCV.decode16 .RV32 c = some ins →
    DecodeSpecs.rv32LegalEval (DecodeSpecs.rvcDecompEval c) = 1#1) ∧
  boot0AuditCaveats.holds ∧
  -- 4. Full `EarlyInitComplete` (from `0x6000_0000`) + `abort`/`_resume_context`/`20` `die_no_std`
  (∀ st0 (hD : DuartReadyLiveness env) (hT : Timer0PendingLiveness env)
    (hP : ∀ t, env.mmioRead t (HW_SYSCTRL_BASE + 0x010#32) 32 &&& 1#32 = 1#32)
    (hH : CombohashDoneLiveness env) (hPc : st0.mach.pc = pc64 BOOT0_START)
    (hL : Bao1xMmioMemLayout st0.mach.data.dmem) (hS : SramMapped st0.mach.data.dmem),
    EarlyInitGlueRun env st0 hD hT hP hH hPc hL hS →
    ∃ nEnd stEnd, Boot0Steps env nEnd st0 stEnd ∧ stEnd.mach.pc = pc64 0x6000_44b4#32 ∧
      Bao1xMmioMemLayout stEnd.mach.data.dmem ∧ SramMapped stEnd.mach.data.dmem ∧
      EarlyInitComplete stEnd.mach.data.csrs stEnd.mmioLog) ∧
  ((∀ st : MmioState 32, st.mach.pc = pc64 PC_ABORT_HALT → TrappedInBoot0 env st) ∧
   (∀ st : MmioState 32, st.mach.pc = pc64 PC_ABORT → Bao1xMmioMemLayout st.mach.data.dmem →
     TrappedInBoot0 env st) ∧
   (DuartReadyLiveness env →
     ∀ st : MmioState 32, st.mach.pc = pc64 PC_ABORT → Bao1xMmioMemLayout st.mach.data.dmem →
       ∃ n stHalt, Boot0Steps env n st stHalt ∧ stHalt.mach.pc = pc64 PC_ABORT_HALT ∧
         HasMmioEvent stHalt.mmioLog (.write HW_DUART_BASE 0x75#32 32) ∧
         TrappedInBoot0 env stHalt) ∧
   (∀ st : MmioState 32, st.mach.pc = pc64 PC_RESUME_CONTEXT_HALT → TrappedInBoot0 env st) ∧
   (∀ base ∈ dieNoStdSelfLoopBases, ∀ (k : Fin 17) (st : MmioState 32),
     st.mach.pc = pc64 (base + BitVec.ofNat 32 (2 * k.val)) → TrappedInBoot0 env st))

/-- **HEADLINE THEOREM 1 — Silicon POR Reset, In-Netlist Peripherals, M0 Pins, Aperture/Decoder
Bridge, `AuditCaveats` Discharge, & Full `EarlyInitComplete`
(`bao1xBoot0_silicon_reset_caveats_and_earlyInit`, `<= std3`):**
For any certified `11,548`-FF Baochip-1x silicon netlist (`Baochip1xSiliconCorrectness`) and any
`MmioEnv 32`:
1. **POR Reset (`baochip1xSilicon_reset_to_boot0_entry`):** asserting reset with
   `trimmingReset = 0#8` lands directly at `BOOT0_START = 0x6000_0000` (`pc = mtvec = BOOT0_START`,
   M-mode, `satp = 0`, `CoreResetState`, `BothAdaptersHwInv`, `CsrBridgeHwInv`),
2. **Full In-Netlist M1 Peripherals & 5-Channel M0 `p_axi_*` Pin / Write+Read Handshakes:**
   complete untruncated `baochip1xSilicon_boot0_inNetlist_and_m0_pins` (`CoreUser` sticky lock +
   2-trace Hamming-≥2 pin separation, `IrqArray13` W1C & IRQ, `CramsocTimer`, `BothAdaptersHwInv`,
   `CsrBridgeHwInv` + AW/AR mutex, all 5 M0 `p_axi_*` channels) AND both write + read handshakes of
   `baochip1xSilicon_pAxi_handshakes_adapter0` (`Boot0SiliconInNetlistAndM0Verified`),
3. **Aperture Routing, `Kraken ↔ VexRiscv` Decoder Agreement, & `AuditCaveats`:**
   `bao1xBoot0_mmio_aperture_routing`, `bao1xBoot0_decode_agrees_with_vexRiscv`, and
   `bao1xBoot0_discharges_auditCaveats` (`boot0AuditCaveats.holds`, all 6 AMOs pinned to M2 SRAM),
4. **Full `EarlyInitComplete` + `20` `die_no_std` Traps:** `bao1xBoot0_earlyInit_complete`
   establishes all 7 hardware blocks (`RRC`, `CoreUser`, 350 MHz clock, `SramTrim`,
   `IrqAndSensor`, `Timer0`, `HashEngine`) from `0x6000_0000`, and
   `bao1xBoot0_abort_and_die_trapped` permanently traps `abort`, `_resume_context`, and all `20`
   `die_no_std` 17-copy sleds inside `boot0` ROM. -/
theorem bao1xBoot0_silicon_reset_caveats_and_earlyInit (env : MmioEnv 32) :
    Boot0SiliconResetCaveatsEarlyInit env := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, bao1xBoot0_decode_agrees_with_vexRiscv.1,
    bao1xBoot0_decode_agrees_with_vexRiscv.2.2,
    (bao1xBoot0_discharges_auditCaveats env).1, ?_,
    bao1xBoot0_abort_and_die_trapped env⟩
  · intro _ _ _ _ hCert a0 inputs ramTrace hP0 hA0 hR0 hT0
    have h := baochip1xSilicon_reset_to_boot0_entry hCert a0 inputs ramTrace hP0 hA0 hR0 hT0
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · intro _ _ _ _ hCert a0 inputs ramTrace k hPins hRun
    exact baochip1xSilicon_boot0_inNetlist_and_m0_pins hCert a0 inputs ramTrace k hPins hRun
  · intro _ _ _ _ hCert a0 inputs ramTrace k hPins hRun
    exact baochip1xSilicon_pAxi_handshakes_adapter0 hCert a0 inputs ramTrace k hPins hRun
  · intro pa
    have h := bao1xBoot0_mmio_aperture_routing.1 pa
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
  · intro st0 hD hT hP hH hPc hL hS hGlue
    exact bao1xBoot0_earlyInit_complete env st0 hD hT hP hH hPc hL hS hGlue

/-- Full statement of Headline Theorem 2 (`bao1xBoot0_noncrypto_boot_security_endToEnd`). -/
@[expose] def Boot0NonCryptoSecurityEndToEnd
    (env : MmioEnv 32) (oracle : SigCheckOracle) : Prop :=
  -- 1. Whole-binary non-escape (`0x6000_6a68` sole exit; unconditional)
  (∀ {n : Nat} {st0 stEnd : MmioState 32},
    st0.mach.pc = pc64 PC_ENTRY_TRAMP0 →
    inBoot0EntryPc st0.mach.data.csrs.mtvec = true →
    (∀ m s, Boot0Steps env m st0 s → Boot0IndirectDiscipline s) →
    Boot0Steps env n st0 stEnd →
    InBoot0Rom (pc32 stEnd) ∨
    (∃ k stExit stAfter, k < n ∧ Boot0Steps env k st0 stExit ∧
      pc32 stExit = PC_JUMP_TO_JR ∧ Boot0Step env stExit stAfter ∧
      Boot0Steps env (n - (k + 1)) stAfter stEnd)) ∧
  -- 2. Whole-policy dichotomy (`TrappedInBoot0` ∨ `JumpedToBoot1` + `SecretsWipedSpec`)
  (∀ (dmemImg : Mem 32) (devMode : BitVec 32) (stEnd : MmioState 32),
    Boot0PolicyExecution env oracle dmemImg devMode stEnd →
    TrappedInBoot0 env stEnd ∨
    (∃ target hdr k, JumpedToBoot1 stEnd target ∧
      ImageAcceptedUnderKey oracle dmemImg target hdr k ∧
      ((k = DEVELOPER_KEY_SLOT ∨ devMode ≠ 0#32) → SecretsWipedSpec stEnd.mmioLog))) ∧
  -- 3. `validate_image` soundness (under trace-specific `SigCheckRunContract env oracle hRun`)
  (∀ (cfg : Boot0SecConfig) (hdr : SigBlockHeader) (spVal sretPtr retPc : BitVec 32)
     (dmem0 : Mem 32) (st0 stRet : MmioState 32)
     (hRun : ValidateImageRun env cfg hdr spVal sretPtr retPc dmem0 st0 stRet),
     SigCheckRunContract env oracle hRun →
     (∃ N, Boot0Steps env N st0 stRet) ∧
     ∃ k : Fin 4,
       let tag := (bao1xBoot0Pubkeys k).tag
       ImageAcceptedUnderKey oracle dmem0 cfg.imgBase hdr k ∧
       ValidateImageOkResult stRet.mach.data.dmem sretPtr k
         (~~~(BitVec.ofNat 32 k.val)) tag (cfg.imgBase ^^^ tag) ∧
       hdr.signedLen.toNat ≤ (ONEWAY_START - 132#32 - cfg.imgBase).toNat ∧
       0x6000_b858 ≤ (pc32 hRun.stAfterJt).toNat ∧
       (pc32 hRun.stAfterJt).toNat ≤ 0x6000_b8bc ∧
       hRun.arbVal.toNat ≤ hdr.antiRollback.toNat) ∧
  -- 4. `erase_secrets` soundness (`SecretsWipedStrongSpec`; unconditional)
  (∀ (st0 stRet : MmioState 32) (hRun : EraseSecretsRun env st0 stRet),
     (∃ N, Boot0Steps env N st0 stRet) ∧
     SecretsWipedStrongSpec stRet.mmioLog ∧ SecretsWipedSpec stRet.mmioLog ∧
     (∀ i : Fin 8, boot0ByteAt (0x15a80 + 12 * i.val + 1) = 2) ∧
     (pc32 hRun.stAfterOwc = 0x6000_9dfa#32 ↔ hRun.owc85Val.toNat < 15)) ∧
  -- 5. `rust_entry` end-to-end boot handoff (under trace-specific `SigCheckRunContract`)
  (∀ (cfg : Boot0SecConfig) (hdr : SigBlockHeader) (spMain spVal : BitVec 32)
     (dmem0 : Mem 32) (st0 stEnd : MmioState 32)
     (hRun : RustEntryBootRun env cfg hdr spMain spVal dmem0 st0 stEnd),
     SigCheckRunContract env oracle hRun.valRun →
     (∃ N, Boot0Steps env N st0 stEnd) ∧ JumpedToBoot1 stEnd cfg.imgBase ∧
     ∃ k : Fin 4, ImageAcceptedUnderKey oracle dmem0 cfg.imgBase hdr k ∧
       (k.val = DEVELOPER_KEY_SLOT →
         SecretsWipedStrongSpec stEnd.mmioLog ∧ SecretsWipedSpec stEnd.mmioLog)) ∧
  -- 6. `rust_entry` rejection trap (unconditional — no `SigCheckRunContract`)
  (∀ (spMain : BitVec 32) (st0 stTrap : MmioState 32),
     RustEntryRejectRun env spMain st0 stTrap →
     (∃ N, Boot0Steps env N st0 stTrap) ∧ TrappedInBoot0 env stTrap)

/-- **HEADLINE THEOREM 2 — Non-Cryptographic Whole-Binary Boot Security End-to-End
(`bao1xBoot0_noncrypto_boot_security_endToEnd`, `<= std3`):**
Directly on `bao1x-boot0.img` under `Boot0Steps` and trace-specific zero-axiom
`SigCheckRunContract env oracle hRun`:
1. **Whole-Binary CFG Non-Escape:** every trace from `0x6000_0000` (with in-ROM `mtvec`, satisfied
   by POR `mtvec = BOOT0_START`) either remains inside `InBoot0Rom` or exits EXCLUSIVELY through
   `PC_JUMP_TO_JR = 0x6000_6a68` (`c.jr t0`),
2. **Policy Dichotomy:** every `Boot0PolicyExecution` ends in `TrappedInBoot0` OR `JumpedToBoot1`
   on an `ImageAcceptedUnderKey` target with `SecretsWipedSpec` forced on developer key / OWC #85,
3. **`validate_image` Soundness:** every `ValidateImageRun` proves `ImageAcceptedUnderKey` (valid
   header/FC/tag/non-revoked dual-OWC/pubkey/sig), `ValidateImageOkResult`, `signedLen` bound,
   jump-table safety, and ARB check,
4. **`erase_secrets` Soundness:** every `EraseSecretsRun` proves `SecretsWipedStrongSpec`
   (`CoreUserBoot0Init`, `RrcSecModeInit`, all 8 ordered 32-bit `AORAM` zero-writes) +
   `SecretsWipedSpec` + all 8 writable `KEY_SLOTS` + OWC #85 gate,
5. **`rust_entry` End-to-End Boot & Developer-Wipe Policy:** every `RustEntryBootRun` yields ONE
   continuous `Boot0Steps` trace into `JumpedToBoot1 stEnd cfg.imgBase` with `ImageAcceptedUnderKey`
   and `k.val = DEVELOPER_KEY_SLOT → SecretsWipedStrongSpec stEnd.mmioLog ∧ SecretsWipedSpec
   stEnd.mmioLog`, while every `RustEntryRejectRun` lands in `TrappedInBoot0`. -/
theorem bao1xBoot0_noncrypto_boot_security_endToEnd
    (env : MmioEnv 32) (oracle : SigCheckOracle) :
    Boot0NonCryptoSecurityEndToEnd env oracle :=
  ⟨fun hPc0 hMtvec0 hDisc hSteps => bao1xBoot0_whole_binary_nonEscape hPc0 hMtvec0 hDisc hSteps,
   fun dmemImg devMode stEnd hE =>
     bao1xBoot0_policy_dichotomy env oracle dmemImg devMode stEnd hE,
   fun cfg hdr spVal sretPtr retPc dmem0 st0 stRet hRun hSigContract =>
     bao1xBoot0_validate_image_sound env oracle cfg hdr spVal sretPtr retPc
       dmem0 st0 stRet hRun hSigContract,
   fun st0 stRet hRun => bao1xBoot0_erase_secrets_sound env st0 stRet hRun,
   (bao1xBoot0_rustEntry_boot_policy env oracle).1,
   fun spMain st0 stTrap hRej =>
     let h := (bao1xBoot0_rustEntry_boot_policy env oracle).2 spMain st0 stTrap hRej
     ⟨h.1, h.2.2.2.2.2⟩⟩

/-- **Extended Zero-Assumption Phase-2B Ed25519 Machine-Code & Strict Prehashed Finale Bundle:**
Packages the zero-assumption RV32IMAC machine-code theorems for
`CompressedEdwardsY::decompress` (`bao1xBoot0_decompress_correct`),
256-iteration Straus + `EdwardsPoint::compress`
(`bao1xBoot0_verify_raw_straus_compress_zeroAssump`),
`Scalar29::montgomery_mul` mod `edL` (`bao1xBoot0_scalar29_montgomery_mul_mod_L`),
`InternalSignature::try_from` (`bao1xBoot0_internalSignature_tryFrom_correct`), and the
pure-algebraic `ed25519_straus_implies_verify_prehashed_strict` finale bridge. -/
structure Phase2BEd25519ExtendedVerified (env : MmioEnv 32) : Prop where
  decompress : ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
      (spBase outPtr pkPtr ra : BitVec 32)
      (stackW tagInit xInit yInit zInit tInit : Nat → BitVec 32) (pk : Nat → UInt8),
      st.mach.pc = pc64 PC_VERIFYING_KEY_NEW →
      st.mach.data.regs.get .sp = spBase + 2448#32 →
      st.mach.data.regs.get .a0 = outPtr → st.mach.data.regs.get .a1 = pkPtr →
      st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
      spBase.toNat % 4 = 0 → spBase.toNat + 2448 < 2 ^ 32 →
      outPtr.toNat % 4 = 0 → outPtr.toNat + 164 < 2 ^ 32 →
      pkPtr.toNat + 32 ≤ 2 ^ 32 →
      (st.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 612 stackW).asSep ⋆
        (CryptoRegionV2.word outPtr 1 tagInit).asSep ⋆
        ExtPointRegion (outPtr + 4#32) xInit yInit zInit tInit ⋆
        (CryptoRegionV2.byte pkPtr 32 pk).asSep ⋆
        (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
        (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
        (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame) →
      let res := dalekDecompressSpec pk
      let tag : BitVec 32 := if res.1 then 1#32 else 0#32
      let yRaw := leBytesToNat ((List.range 32).map pk) % 2 ^ 255
      let sign := (pk 31).toNat / 128
      ∃ (k : Nat) (st' : MmioState 32) (stackW' xW yW zW tW : Nat → BitVec 32),
        Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
        st'.mach.data.regs.get .sp = spBase + 2448#32 ∧
        (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        (st'.mach.data.dmem =⋆
          (CryptoRegionV2.word spBase 612 stackW').asSep ⋆
          (CryptoRegionV2.word outPtr 1 (fun _ => tag)).asSep ⋆
          ExtPointRegion (outPtr + 4#32) xW yW zW tW ⋆
          (CryptoRegionV2.byte pkPtr 32 pk).asSep ⋆
          (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
          (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
          (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame) ∧
        (res.1 = true →
          Fe2625TightBound (fun i => xW i.val) ∧ Fe2625TightBound (fun i => yW i.val) ∧
          Fe2625TightBound (fun i => zW i.val) ∧ Fe2625TightBound (fun i => tW i.val) ∧
          feVal xW % p25519 = res.2.X ∧ feVal yW % p25519 = res.2.Y ∧
          feVal zW % p25519 = 1 ∧ feVal tW % p25519 = res.2.T ∧
          res.2.Valid ∧ res.2.Z = 1 ∧ res.2.T = feMul res.2.X res.2.Y ∧
          res.2.Y = yRaw % p25519 ∧ (res.2.X ≠ 0 → res.2.X % 2 = sign)) ∧
        (∀ Q, edPointDecode ((List.range 32).map pk) = some Q → tag = 1#32 ∧ res.2 = Q) ∧
        (tag = 1#32 → yRaw < p25519 → ¬(res.2.X = 0 ∧ sign = 1) →
          edPointDecode ((List.range 32).map pk) = some res.2) ∧
        (tag = 1#32 → yRaw < p25519 → ¬edIsSmallOrder res.2 →
          edPointDecode ((List.range 32).map pk) = some res.2)
  strausCompress : ∀ (calWords : Nat), 428 ≤ calWords →
      ∀ (st : MmioState 32) (frame : Mem 32 → Prop) (spCal pOut32 : BitVec 32) (i0 : Nat)
        (aNaf bNaf : Nat → UInt8) (tblA tblB : Nat → BitVec 32) (A B : ExtPoint)
        (calW loW qx0 qy0 qz0 rx0 ry0 rz0 rt0 ex0 ey0 ez0 et0 padW svW : Nat → BitVec 32)
        (outInit : Nat → UInt8),
        A.Valid → B.Valid →
        st.mach.pc = pc64 PC_VERIFY_RAW_INIT →
        st.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * calWords) →
        i0 < 256 → st.mach.data.regs.get .s0 = BitVec.ofNat 32 i0 →
        st.mach.data.regs.get .s2 = pOut32 →
        st.mach.data.regs.get .s6 = (spCal + BitVec.ofNat 32 (4 * calWords)) + 1136#32 →
        st.mach.data.regs.get .s7 = (spCal + BitVec.ofNat 32 (4 * calWords)) + 2416#32 →
        (svW 12).toNat % 2 = 0 →
        (CryptoRegionV2.word spCal calWords calW).Valid →
        spCal.toNat + 4 * calWords < 2 ^ 32 →
        (spCal + BitVec.ofNat 32 (4 * calWords)).toNat % 4 = 0 →
        (spCal + BitVec.ofNat 32 (4 * calWords)).toNat + 4192 < 2 ^ 32 →
        pOut32.toNat % 4 = 0 → pOut32.toNat + 32 < 2 ^ 32 →
        (∀ j < 256, naf5ValidDigit (aNaf j)) → (∀ j < 256, naf5ValidDigit (bNaf j)) →
        (∀ j, i0 < j → j < 256 → i8Val (aNaf j) = 0) →
        (∀ j, i0 < j → j < 256 → i8Val (bNaf j) = 0) →
        (∀ j < 8, NafTable5EntryOk A tblA j) → (∀ j < 8, NafTable5EntryOk B tblB j) →
        (let spF := spCal + BitVec.ofNat 32 (4 * calWords)
         st.mach.data.dmem =⋆
           (CryptoRegionV2.word spCal calWords calW).asSep ⋆
           (CryptoRegionV2.word spF 156 loW).asSep ⋆
           (CryptoRegionV2.byte (spF + 624#32) 256 aNaf).asSep ⋆
           (CryptoRegionV2.byte (spF + 880#32) 256 bNaf).asSep ⋆
           (CryptoRegionV2.word (spF + 1136#32) 320 tblA).asSep ⋆
           (CryptoRegionV2.word (spF + 2416#32) 320 tblB).asSep ⋆
           ProjPointRegion (spF + 3696#32) qx0 qy0 qz0 ⋆
           ExtPointRegion (spF + 3816#32) rx0 ry0 rz0 rt0 ⋆
           ExtPointRegion (spF + 3976#32) ex0 ey0 ez0 et0 ⋆
           (CryptoRegionV2.word (spF + 4136#32) 1 padW).asSep ⋆
           (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆
           (CryptoRegionV2.byte pOut32 32 outInit).asSep ⋆
           (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆ frame) →
        let spF := spCal + BitVec.ofNat 32 (4 * calWords)
        let Qres := strausLoopSpec aNaf bNaf A B i0 edPointNeutral
        let target := edPointAdd (edZMul (nafSum aNaf) A) (edZMul (nafSum bNaf) B)
        ∃ (k : Nat) (stF : MmioState 32) (cW' stkW' : Nat → BitVec 32) (outB : Nat → UInt8),
          Boot0Steps env k st stF ∧ stF.mmioLog = st.mmioLog ∧ stF.mach.pc = pc64 (svW 12) ∧
          stF.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 1048)) ∧
          cal12OfRf stF.mach.data.regs =
            ⟨svW 11, svW 10, svW 9, svW 8, svW 7, svW 6, svW 5, svW 4,
             svW 3, svW 2, svW 1, svW 0⟩ ∧
          (stF.mach.data.dmem =⋆
            (CryptoRegionV2.word spCal calWords cW').asSep ⋆
            (CryptoRegionV2.word spF 1048 stkW').asSep ⋆
            (CryptoRegionV2.byte pOut32 32 outB).asSep ⋆
            (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆ frame) ∧
          (List.range 32).map outB = edPointEncode (projAsExt Qres) ∧
          (List.range 32).map outB = edPointEncode target ∧
          (projAsExt Qres).Valid ∧ (projAsExt Qres).Equiv target
  scalarMontMul : ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
      (spBase pOut pA pB : BitVec 32) (stackW outInit aW bW : Nat → BitVec 32) (ra : BitVec 32),
      st.mach.pc = pc64 0x6000_e164#32 → st.mach.data.regs.get .sp = spBase + 576#32 →
      st.mach.data.regs.get .a0 = pOut → st.mach.data.regs.get .a1 = pA →
      st.mach.data.regs.get .a2 = pB → st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
      (CryptoRegionV2.word spBase 144 stackW).Valid →
      (CryptoRegionV2.word pOut 9 outInit).Valid → pOut.toNat + 36 < 2 ^ 32 →
      (CryptoRegionV2.word pA 9 aW).Valid → (CryptoRegionV2.word pB 9 bW).Valid →
      (∀ i < 9, (aW i).toNat < 2 ^ 29) → (∀ i < 9, (bW i).toNat < 2 ^ 29) →
      scalar29Val (fun i => aW i.val) * scalar29Val (fun i => bW i.val) < edL * 2 ^ 261 →
      (st.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 144 stackW).asSep ⋆
        (CryptoRegionV2.word pOut 9 outInit).asSep ⋆
        (CryptoRegionV2.word pA 9 aW).asSep ⋆
        (CryptoRegionV2.word pB 9 bW).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) →
      let a : Fin 9 → BitVec 32 := fun i => aW i.val
      let b : Fin 9 → BitVec 32 := fun i => bW i.val
      ∃ (k : Nat) (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
        Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
        st'.mach.data.regs.get .sp = spBase + 576#32 ∧
        (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
          st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        (st'.mach.data.dmem =⋆
          (CryptoRegionV2.word spBase 144 stackW').asSep ⋆
          (CryptoRegionV2.word pOut 9 outW).asSep ⋆
          (CryptoRegionV2.word pA 9 aW).asSep ⋆
          (CryptoRegionV2.word pB 9 bW).asSep ⋆
          (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) ∧
        (∀ i : Fin 9, outW i.val = dalekScalarMontMulSpec a b i) ∧
        (∀ i < 9, (outW i).toNat < 2 ^ 29) ∧
        scalar29Val (fun i => outW i.val) < edL ∧
        (2 ^ 261 * scalar29Val (fun i => outW i.val)) % edL =
          (scalar29Val a * scalar29Val b) % edL
  sigTryFrom : ∀ (st : MmioState 32) (frame : Mem 32 → Prop) (spBase sret pSig ra : BitVec 32)
      (stackW : Nat → BitVec 32) (sretInit sigBytes : Nat → UInt8),
      st.mach.pc = pc64 0x6001_1c42#32 → st.mach.data.regs.get .sp = spBase + 672#32 →
      st.mach.data.regs.get .a0 = sret → st.mach.data.regs.get .a1 = pSig →
      st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
      (CryptoRegionV2.word spBase 168 stackW).Valid → spBase.toNat + 672 < 2 ^ 32 →
      sret.toNat % 4 = 0 → sret.toNat + 65 < 2 ^ 32 →
      pSig.toNat % 4 = 0 → pSig.toNat + 64 < 2 ^ 32 →
      (st.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 168 stackW).asSep ⋆
        (CryptoRegionV2.byte sret 65 sretInit).asSep ⋆
        (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) →
      let sBytes : List UInt8 := (List.range 32).map (fun i => sigBytes (32 + i))
      ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32) (sretOut : Nat → UInt8),
        Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
        st'.mach.data.regs.get .sp = spBase + 672#32 ∧
        (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        (st'.mach.data.dmem =⋆
          (CryptoRegionV2.word spBase 168 stackW').asSep ⋆
          (CryptoRegionV2.byte sret 65 sretOut).asSep ⋆
          (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆
          (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) ∧
        sretOut 0 = (if leBytesToNat sBytes < edL then 0 else 1) ∧
        (leBytesToNat sBytes < edL → ∀ i < 64, sretOut (i + 1) = sigBytes i)
  strausVerifyPrehashedStrict : ∀ (pkBytes sigBytes ctx msg : List UInt8) (A R R' : ExtPoint),
      ctx.length ≤ 255 → pkBytes.length = 32 → sigBytes.length = 64 →
      edPointDecode pkBytes = some A → edPointDecode (sigBytes.take 32) = some R →
      ¬ edIsSmallOrder A → ¬ edIsSmallOrder R → leBytesToNat (sigBytes.drop 32) < edL → R'.Valid →
      (let S := leBytesToNat (sigBytes.drop 32)
       let h := leBytesToNat (sha512
         (ed25519phDom2 1 ctx ++ sigBytes.take 32 ++ pkBytes ++ sha512 msg)) % edL
       R'.Equiv (edPointAdd (edScalarmult S edPointBase) (edScalarmult h (edPointNeg A)))) →
      edPointEncode R' = sigBytes.take 32 → ed25519phVerifyStrictSpec pkBytes sigBytes ctx msg

/-- **Phase-2B Grand Finale Bundle — Hardware `COMBOHASH` Drivers, Full 837-Insn `verify_raw`,
& Zero-Cryptographic-Assumption RFC 8032 `validate_image` / `rust_entry` Closure:**
Packages the complete machine-code proofs of all 3 hardware `COMBOHASH` drivers
(`bao1xBoot0_combohash_sha256_compress_block_correct`,
`bao1xBoot0_combohash_sha512_compress_blocks_correct`, `bao1xBoot0_sha512_finalize_correct`),
full 837-insn `VerifyingKey::verify_raw` (`bao1xBoot0_verify_raw_correct`, zero unproved callees),
zero-cryptographic-assumption `bao1xBoot0_sigCheckRunContract_rfc8032_zeroAssump`, and crown-jewel
`bao1xBoot0_rustEntry_rfc8032_endToEnd` (parameterized only over external `CombohashDoneLiveness`,
caller SRAM frame `InSramSpan spVal 1352`, strict-arm `hMsgNoWrap`, and the 3 multi-call-safe
`mmioLog`/`sp`-scoped `FirstReturnSteps` return-uniqueness premises). -/
structure Phase2BEd25519FinaleVerified (env : MmioEnv 32) : Prop where
  combohashSha256 : ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
      (spBase blkPtr ra : BitVec 32) (stackW : Nat → BitVec 32) (blk : List UInt8),
      Bao1xMmioMemLayout st.mach.data.dmem → CombohashDriver.CombohashDoneLiveness env →
      st.mach.pc = pc64 CombohashDriver.PC_SHA256_COMPRESS_BLOCK →
      st.mach.data.regs.get .sp = spBase + 32#32 →
      st.mach.data.regs.get .a0 = HW_COMBOHASH_BASE → st.mach.data.regs.get .a1 = blkPtr →
      st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
      spBase.toNat % 4 = 0 → InSramSpan spBase 32 →
      blkPtr.toNat % 4 = 0 → blkPtr.toNat + 64 < 2 ^ 32 → blk.length = 64 →
      ((CryptoRegionV2.word spBase 8 stackW).asSep ⋆ Eq (blk.At blkPtr) ⋆ frame)
        st.mach.data.dmem →
      ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32)
        (pfx : List (MmioEvent 32)) (vDone : BitVec 32),
        Boot0Steps env k st st' ∧ st'.mmioLog = pfx ++ st.mmioLog ∧
        HasOrderedMmio pfx (CombohashDriver.combohashSha256BlockWrites blk) ∧
        vDone &&& 1#32 = 1#32 ∧ HasMmioEvent pfx (.read CombohashDriver.COMBOHASH_SFR_FR vDone 32) ∧
        HasMmioEvent pfx (.write CombohashDriver.COMBOHASH_SFR_OPT2 0#32 32) ∧
        st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 32#32 ∧
        (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        ((CryptoRegionV2.word spBase 8 stackW').asSep ⋆ Eq (blk.At blkPtr) ⋆ frame)
          st'.mach.data.dmem
  combohashSha512 : ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
      (spBase srcPtr ra : BitVec 32) (nBlocks : Nat)
      (stackW : Nat → BitVec 32) (srcBytes : List UInt8),
      Bao1xMmioMemLayout st.mach.data.dmem → CombohashDriver.CombohashDoneLiveness env →
      st.mach.pc = pc64 CombohashDriver.PC_SHA512_COMPRESS_BLOCKS →
      st.mach.data.regs.get .sp = spBase + 64#32 →
      st.mach.data.regs.get .a0 = HW_COMBOHASH_BASE → st.mach.data.regs.get .a1 = srcPtr →
      st.mach.data.regs.get .a2 = BitVec.ofNat 32 nBlocks →
      st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 → 0 < nBlocks →
      spBase.toNat % 4 = 0 → InSramSpan spBase 64 →
      srcPtr.toNat % 4 = 0 → srcPtr.toNat + 128 * nBlocks < 2 ^ 32 →
      srcBytes.length = 128 * nBlocks →
      ((CryptoRegionV2.word spBase 16 stackW).asSep ⋆ Eq (srcBytes.At srcPtr) ⋆ frame)
        st.mach.data.dmem →
      ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32) (pfx : List (MmioEvent 32)),
        Boot0Steps env k st st' ∧ st'.mmioLog = pfx ++ st.mmioLog ∧
        HasOrderedMmio pfx (CombohashDriver.combohashPrefixWrites srcBytes) ∧
        st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 64#32 ∧
        (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        ((CryptoRegionV2.word spBase 16 stackW').asSep ⋆ Eq (srcBytes.At srcPtr) ⋆ frame)
          st'.mach.data.dmem
  sha512Finalize : ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
      (spBase hasherPtr outPtr ra : BitVec 32) (stackW outW : Nat → BitVec 32)
      (payload : List UInt8),
      Bao1xMmioMemLayout st.mach.data.dmem → CombohashDriver.CombohashDoneLiveness env →
      st.mach.pc = pc64 CombohashDriver.PC_SHA512_FINALIZE →
      st.mach.data.regs.get .sp = spBase + 304#32 →
      st.mach.data.regs.get .a0 = outPtr → st.mach.data.regs.get .a1 = hasherPtr →
      st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
      spBase.toNat % 4 = 0 → InSramSpan spBase 304 →
      hasherPtr.toNat % 4 = 0 → InSramSpan hasherPtr 168 →
      outPtr.toNat % 4 = 0 → InSramSpan outPtr 64 →
      ((CryptoRegionV2.word spBase 76 stackW).asSep ⋆
        Eq ((CombohashDriver.sha512HasherStateBytes payload).At hasherPtr) ⋆
        (CryptoRegionV2.word outPtr 16 outW).asSep ⋆ frame) st.mach.data.dmem →
      ∃ (k : Nat) (st' : MmioState 32) (pfx : List (MmioEvent 32)),
        Boot0Steps env k st st' ∧ st'.mmioLog = pfx ++ st.mmioLog ∧
        HasOrderedMmio pfx (CombohashDriver.combohashBlockStreamWrites
          ((sha512Pad payload).drop (128 * (payload.length / 128)))) ∧
        ((∀ j < 16, ∀ v,
            HasMmioEvent pfx (.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)) v 32) →
            v = CombohashDriver.bytesU32LEAt (sha512 payload) (4 * j)) →
          HasOrderedMmio pfx (CombohashDriver.combohashDigestReadEvents (sha512 payload)) ∧
          CombohashDriver.MemBytesAt st'.mach.data.dmem outPtr (sha512 payload)) ∧
        st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 304#32 ∧
        (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        Bao1xMmioMemLayout st'.mach.data.dmem
  verifyRaw : CombohashDriver.CombohashDoneLiveness env →
      ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
        (spBase pOut vkPtr sigPtr msgPtr ra : BitVec 32) (prehashed : Bool)
        (stackW outInit axW ayW azW atW : Nat → BitVec 32) (pkB sigB : Nat → UInt8)
        (msg : List UInt8) (A : ExtPoint),
        Bao1xMmioMemLayout st.mach.data.dmem → MemReadsBytes st.mach.data.dmem msgPtr msg →
        st.mach.pc = pc64 PC_VERIFY_RAW →
        st.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * 1856) →
        st.mach.data.regs.get .a0 = pOut → st.mach.data.regs.get .a1 = vkPtr →
        st.mach.data.regs.get .a2 = sigPtr →
        st.mach.data.regs.get .a3 = (if prehashed then 1#32 else 0#32) →
        st.mach.data.regs.get .a4 = msgPtr →
        st.mach.data.regs.get .a5 = BitVec.ofNat 32 msg.length →
        st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
        spBase.toNat % 4 = 0 → InSramSpan spBase (4 * 1856) →
        pOut.toNat % 4 = 0 → InSramSpan pOut 32 → vkPtr.toNat + 192 < 2 ^ 32 →
        (vkPtr.toNat + 192 ≤ (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat ∨
         (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat + 32 ≤ vkPtr.toNat) →
        InSramSpan sigPtr 64 → msg.length < 2 ^ 32 → msgPtr.toNat + msg.length < 2 ^ 32 →
        (msg.length = 0 ∨ spBase.toNat + 4 * 1856 ≤ msgPtr.toNat ∨
         msgPtr.toNat + msg.length ≤ spBase.toNat) →
        (128 ≤ msg.length - (if prehashed then 30 else 64) →
          (msgPtr + BitVec.ofNat 32 (if prehashed then 30 else 64)).toNat % 4 = 0) →
        Fe2625Bnd (2 ^ 26) axW → Fe2625Bnd (2 ^ 26) ayW →
        Fe2625Bnd (2 ^ 26) azW → Fe2625Bnd (2 ^ 26) atW →
        feVal axW % p25519 = A.X % p25519 → feVal ayW % p25519 = A.Y % p25519 →
        feVal azW % p25519 = A.Z % p25519 → feVal atW % p25519 = A.T % p25519 →
        leBytesToNat ((List.range 32).map (fun i => sigB (32 + i))) < edL →
        (st.mach.data.dmem =⋆
          (CryptoRegionV2.word spBase 1856 stackW).asSep ⋆
          (CryptoRegionV2.word pOut 8 outInit).asSep ⋆
          VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
          (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆ frame) →
        let pkL : List UInt8 := (List.range 32).map pkB
        let rL : List UInt8 := (List.range 32).map sigB
        let sL : List UInt8 := (List.range 32).map (fun i => sigB (32 + i))
        let domPrefix : List UInt8 := if prehashed then ed25519phDom2 1 [] else []
        let hMsg : List UInt8 := domPrefix ++ rL ++ pkL ++ msg
        ∃ (k : Nat) (st' : MmioState 32) (pfxRd pfxWr : List (MmioEvent 32))
          (rWords stackW' : Nat → BitVec 32) (rCalcB : Nat → UInt8),
          Boot0Steps env k st st' ∧ st'.mmioLog = (pfxRd ++ pfxWr) ++ st.mmioLog ∧
          pfxRd = ((List.range 16).map fun j =>
            MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j))
              (rWords j) 32).reverse ∧
          (∀ a v w, MmioEvent.read a v w ∈ pfxWr → a = CombohashDriver.COMBOHASH_SFR_FR) ∧
          countOpt2Ifstart pfxWr = 1 ∧
          HasOrderedMmio (pfxRd ++ pfxWr)
            (vrSha512StreamWrites prehashed rL pkL msg ++
             (List.range 16).map fun j =>
               MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j))
                 (rWords j) 32) ∧
          st'.mach.pc = pc64 ra ∧
          st'.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * 1856) ∧
          (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
          Bao1xMmioMemLayout st'.mach.data.dmem ∧
          (st'.mach.data.dmem =⋆
            (CryptoRegionV2.word spBase 1856 stackW').asSep ⋆
            (CryptoRegionV2.byte pOut 32 rCalcB).asSep ⋆
            VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
            (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆ frame) ∧
          (CombohashReadsMatch (pfxRd ++ pfxWr) hMsg →
            VerifyRawRCalcSpec prehashed pkL rL sL msg A ((List.range 32).map rCalcB))
  sigCheckRunContractRfc8032 : CombohashDriver.CombohashDoneLiveness env →
      ∀ {cfg : Boot0SecConfig} {hdr : SigBlockHeader} {spVal sretPtr retPc : BitVec 32}
        {dmem0 : Mem 32} {st0 stRet : MmioState 32}
        (hRun : ValidateImageRun env cfg hdr spVal sretPtr retPc dmem0 st0 stRet),
        InSramSpan spVal 1352 →
        (hdr.aadLen ≠ 0#32 →
          (hRun.stSigCall.mach.data.regs.get .a1).toNat +
          (hRun.stSigCall.mach.data.regs.get .a2).toNat < 2 ^ 32) →
        (hRun.disc ≠ 0#32 → ∀ n st', Boot0Steps env n hRun.stFromCall st' →
          st'.mach.pc = pc64 0x6000_ad70#32 → st'.mmioLog = hRun.stFromCall.mmioLog →
          st'.mach.data.regs.get .sp = spVal →
          FirstReturnSteps env n 0x6000_ad70#32 hRun.stFromCall st') →
        (hdr.aadLen = 0#32 → ∀ k st', Boot0Steps env k hRun.stSigCall st' →
          st'.mach.pc = pc64 0x6000_b66a#32 → st'.mach.data.regs.get .sp = spVal →
          (∃ pfx, st'.mmioLog = pfx ++ hRun.stSigCall.mmioLog ∧
            (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 32))) →
          FirstReturnSteps env k 0x6000_b66a#32 hRun.stSigCall st') →
        (hdr.aadLen ≠ 0#32 → ∀ k st', Boot0Steps env k hRun.stSigCall st' →
          st'.mach.pc = pc64 0x6000_b5c4#32 → st'.mach.data.regs.get .sp = spVal →
          (∃ pfx, st'.mmioLog = pfx ++ hRun.stSigCall.mmioLog ∧
            (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 16))) →
          FirstReturnSteps env k 0x6000_b5c4#32 hRun.stSigCall st') →
        SigCheckRunContract env rfc8032Ed25519phOracle hRun
  rustEntryRfc8032EndToEnd : CombohashDriver.CombohashDoneLiveness env →
      ∀ {cfg : Boot0SecConfig} {hdr : SigBlockHeader} {spMain spVal : BitVec 32}
        {dmem0 : Mem 32} {st0 stEnd : MmioState 32}
        (hRun : RustEntryBootRun env cfg hdr spMain spVal dmem0 st0 stEnd),
        InSramSpan spVal 1352 →
        (hdr.aadLen ≠ 0#32 →
          (hRun.valRun.stSigCall.mach.data.regs.get .a1).toNat +
          (hRun.valRun.stSigCall.mach.data.regs.get .a2).toNat < 2 ^ 32) →
        (hRun.valRun.disc ≠ 0#32 → ∀ n st', Boot0Steps env n hRun.valRun.stFromCall st' →
          st'.mach.pc = pc64 0x6000_ad70#32 → st'.mmioLog = hRun.valRun.stFromCall.mmioLog →
          st'.mach.data.regs.get .sp = spVal →
          FirstReturnSteps env n 0x6000_ad70#32 hRun.valRun.stFromCall st') →
        (hdr.aadLen = 0#32 → ∀ k st', Boot0Steps env k hRun.valRun.stSigCall st' →
          st'.mach.pc = pc64 0x6000_b66a#32 → st'.mach.data.regs.get .sp = spVal →
          (∃ pfx, st'.mmioLog = pfx ++ hRun.valRun.stSigCall.mmioLog ∧
            (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 32))) →
          FirstReturnSteps env k 0x6000_b66a#32 hRun.valRun.stSigCall st') →
        (hdr.aadLen ≠ 0#32 → ∀ k st', Boot0Steps env k hRun.valRun.stSigCall st' →
          st'.mach.pc = pc64 0x6000_b5c4#32 → st'.mach.data.regs.get .sp = spVal →
          (∃ pfx, st'.mmioLog = pfx ++ hRun.valRun.stSigCall.mmioLog ∧
            (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 16))) →
          FirstReturnSteps env k 0x6000_b5c4#32 hRun.valRun.stSigCall st') →
        (∃ N : Nat, Boot0Steps env N st0 stEnd) ∧ JumpedToBoot1 stEnd cfg.imgBase ∧
        ∃ k : Fin 4,
          ImageAcceptedUnderKey rfc8032Ed25519phOracle dmem0 cfg.imgBase hdr k ∧
          (k.val = DEVELOPER_KEY_SLOT →
            SecretsWipedStrongSpec stEnd.mmioLog ∧ SecretsWipedSpec stEnd.mmioLog)

/-- **Phase-2B Ed25519 Machine-Code & Zero-Cryptographic-Assumption RFC 8032 Finale Bundle:**
Packages the headline RV32IMAC machine-code theorems on `bao1x-boot0.img` — zero-assumption
`FieldElement2625::{mul, pow22501}`, `EdwardsPoint::is_small_order`,
`Scalar::non_adjacent_form(5)`, `NafLookupTable5::<ProjectiveNielsPoint>::from`, caller-bridged
`FieldElement2625::square` (`square_internal` → `reduce`), `ext`
(`Phase2BEd25519ExtendedVerified`: zero-assumption `decompress`, 256-iteration Straus +
`compress`, `Scalar29::montgomery_mul` mod `edL`, `InternalSignature::try_from`, and
`ed25519_straus_implies_verify_prehashed_strict`), AND `finale` (`Phase2BEd25519FinaleVerified`:
hardware `COMBOHASH` SHA-256/SHA-512/`Sha512::finalize` drivers, full 837-insn `verify_raw`,
zero-cryptographic-assumption `SigCheckRunContract`, and `rust_entry` RFC 8032 end-to-end boot
security) — together with kernel-verified `p25519_prime`, Twisted-Edwards associativity, and the
RFC 8032 Straus finale theorems. -/
structure Phase2BEd25519Verified (env : MmioEnv 32) : Prop where
  fe2625Mul : ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
      (spBase pOut pA pB : BitVec 32) (stackW outInit aW bW : Nat → BitVec 32) (ra : BitVec 32),
      st.mach.pc = pc64 0x6000_f630#32 → st.mach.data.regs.get .sp = spBase + 896#32 →
      st.mach.data.regs.get .a0 = pOut → st.mach.data.regs.get .a1 = pA →
      st.mach.data.regs.get .a2 = pB → st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
      (CryptoRegionV2.word spBase 224 stackW).Valid →
      (CryptoRegionV2.word pOut 10 outInit).Valid →
      (CryptoRegionV2.word pA 10 aW).Valid → (CryptoRegionV2.word pB 10 bW).Valid →
      (∀ i < 10, (aW i).toNat < 2 ^ 27) → (∀ i < 10, (bW i).toNat < 2 ^ 27) →
      (st.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 224 stackW).asSep ⋆
        (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
        (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) →
      let a : Fin 10 → BitVec 32 := fun i => aW i.val
      let b : Fin 10 → BitVec 32 := fun i => bW i.val
      ∃ (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
        Boot0Steps env 1255 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
        st'.mach.data.regs.get .sp = spBase + 896#32 ∧
        (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
          st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        (st'.mach.data.dmem =⋆
          (CryptoRegionV2.word spBase 224 stackW').asSep ⋆
          (CryptoRegionV2.word pOut 10 outW).asSep ⋆
          (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) ∧
        (∀ i : Fin 10, outW i.val = dalekMulSpec a b i) ∧
        fe2625Val (fun i => outW i.val) % p25519 = (fe2625Val a * fe2625Val b) % p25519 ∧
        (∀ i < 10, (outW i).toNat < 2 ^ 26)
  fe2625Square : ∀ (stSq stRed : MmioState 32) (frame frameRed : Mem 32 → Prop)
      (spSq spRed pTmp64 pOut pIn : BitVec 32)
      (stackSqW stackRedW tmpInit outInit inW : Nat → BitVec 32) (raSq raRed : BitVec 32),
      stSq.mach.pc = pc64 0x6001_05d2#32 → stSq.mach.data.regs.get .sp = spSq + 272#32 →
      stSq.mach.data.regs.get .a0 = pTmp64 → stSq.mach.data.regs.get .a1 = pIn →
      stSq.mach.data.regs.get .ra = raSq → raSq.toNat % 2 = 0 →
      (CryptoRegionV2.word spSq 68 stackSqW).Valid →
      (CryptoRegionV2.word pTmp64 20 tmpInit).Valid →
      (CryptoRegionV2.word pIn 10 inW).Valid →
      (CryptoRegionV2.word spRed 8 stackRedW).Valid →
      (CryptoRegionV2.word pOut 10 outInit).Valid →
      Fe2625TightBound (fun i => inW i.val) →
      (stSq.mach.data.dmem =⋆
        (CryptoRegionV2.word spSq 68 stackSqW).asSep ⋆
        (CryptoRegionV2.word pTmp64 20 tmpInit).asSep ⋆
        (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame) →
      stRed.mach.pc = pc64 PC_FE2625_REDUCE → stRed.mach.data.regs.get .sp = spRed + 32#32 →
      stRed.mach.data.regs.get .a0 = pOut → stRed.mach.data.regs.get .a1 = pTmp64 →
      stRed.mach.data.regs.get .ra = raRed → raRed.toNat % 2 = 0 →
      (∀ (stSq' : MmioState 32) (stackSqW' tmpW : Nat → BitVec 32),
        Boot0Steps env 579 stSq stSq' →
        stSq'.mach.pc = pc64 raSq → stSq'.mach.data.regs.get .sp = spSq + 272#32 →
        (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
          stSq'.mach.data.regs.get r = stSq.mach.data.regs.get r) →
        (stSq'.mach.data.dmem =⋆
          (CryptoRegionV2.word spSq 68 stackSqW').asSep ⋆
          (CryptoRegionV2.word pTmp64 20 tmpW).asSep ⋆
          (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame) →
        (∀ i : Fin 10, tmpW (2 * i.val) = u64Lo (dalekSqInternalSpec (fun j => inW j.val) i)) →
        (∀ i : Fin 10, tmpW (2 * i.val + 1) = u64Hi (dalekSqInternalSpec (fun j => inW j.val) i)) →
        ∃ nMid : Nat,
          Boot0Steps env nMid stSq' stRed ∧ stRed.mmioLog = stSq'.mmioLog ∧
          (stRed.mach.data.dmem =⋆
            (CryptoRegionV2.word spRed 8 stackRedW).asSep ⋆
            (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
            (CryptoRegionV2.word pTmp64 20 tmpW).asSep ⋆ frameRed)) →
      ∃ (N : Nat) (stDone : MmioState 32) (stackRedW' outW tmpW' : Nat → BitVec 32),
        Boot0Steps env N stSq stDone ∧ stDone.mmioLog = stSq.mmioLog ∧
        stDone.mach.pc = pc64 raRed ∧ stDone.mach.data.regs.get .sp = spRed + 32#32 ∧
        (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
          stDone.mach.data.regs.get r = stRed.mach.data.regs.get r) ∧
        (stDone.mach.data.dmem =⋆
          (CryptoRegionV2.word spRed 8 stackRedW').asSep ⋆
          (CryptoRegionV2.word pOut 10 outW).asSep ⋆
          (CryptoRegionV2.word pTmp64 20 tmpW').asSep ⋆ frameRed) ∧
        (∀ i : Fin 10, outW i.val = dalekReduceSpec (dalekSqInternalSpec (fun j => inW j.val)) i) ∧
        fe2625Val (fun i => outW i.val) % p25519 =
          (fe2625Val (fun i => inW i.val) * fe2625Val (fun i => inW i.val)) % p25519 ∧
        Fe2625TightBound (fun i => outW i.val) ∧ (∀ i < 10, (outW i).toNat < 2 ^ 26)
  fe2625Pow22501 : ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
      (spBase pOut pIn ra : BitVec 32) (stackW out0Init out1Init inW : Nat → BitVec 32),
      st.mach.pc = pc64 PC_FE2625_POW22501 → st.mach.data.regs.get .sp = spBase + 1712#32 →
      st.mach.data.regs.get .a0 = pOut → st.mach.data.regs.get .a1 = pIn →
      st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
      (CryptoRegionV2.word spBase 428 stackW).Valid →
      pOut.toNat % 4 = 0 → pOut.toNat + 80 < 2 ^ 32 →
      (CryptoRegionV2.word pIn 10 inW).Valid → Fe2625TightBound (fun i => inW i.val) →
      (st.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 428 stackW).asSep ⋆
        (CryptoRegionV2.word pOut 10 out0Init).asSep ⋆
        (CryptoRegionV2.word (pOut + 40#32) 10 out1Init).asSep ⋆
        (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame) →
      let x := fe2625Val (fun i => inW i.val)
      ∃ (n : Nat) (st' : MmioState 32) (stackW' out0 out1 : Nat → BitVec 32),
        Boot0Steps env n st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
        st'.mach.data.regs.get .sp = spBase + 1712#32 ∧
        (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        (st'.mach.data.dmem =⋆
          (CryptoRegionV2.word spBase 428 stackW').asSep ⋆
          (CryptoRegionV2.word pOut 10 out0).asSep ⋆
          (CryptoRegionV2.word (pOut + 40#32) 10 out1).asSep ⋆
          (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame) ∧
        fe2625Val (fun i => out0 i.val) % p25519 = x ^ (2 ^ 250 - 1) % p25519 ∧
        fe2625Val (fun i => out1 i.val) % p25519 = x ^ 11 % p25519 ∧
        Fe2625TightBound (fun i => out0 i.val) ∧ Fe2625TightBound (fun i => out1 i.val)
  edIsSmallOrderCode : ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
      (spBase pIn : BitVec 32) (stackW xW yW zW tW : Nat → BitVec 32) (ra : BitVec 32),
      st.mach.pc = pc64 PC_ED_IS_SMALL_ORDER → st.mach.data.regs.get .sp = spBase + 1632#32 →
      st.mach.data.regs.get .a0 = pIn → st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
      WordNoWrap spBase 408 → ExtPointValid pIn →
      Fe2625Bnd (2 ^ 26) xW → Fe2625Bnd (2 ^ 26) yW → Fe2625Bnd (2 ^ 26) zW →
      (st.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 408 stackW).asSep ⋆
        ExtPointRegion pIn xW yW zW tW ⋆
        (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆ frame) →
      let P : ExtPoint := ⟨feVal xW, feVal yW, feVal zW, feVal tW⟩
      ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32),
        Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
        st'.mach.data.regs.get .sp = spBase + 1632#32 ∧
        (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        (st'.mach.data.dmem =⋆
          (CryptoRegionV2.word spBase 408 stackW').asSep ⋆
          ExtPointRegion pIn xW yW zW tW ⋆
          (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆ frame) ∧
        (st'.mach.data.regs.get .a0 = 0#32 ∨ st'.mach.data.regs.get .a0 = 1#32) ∧
        (st'.mach.data.regs.get .a0 = 1#32 ↔ edIsSmallOrder P)
  scalarNaf5 : ∀ (calWords : Nat), 4 ≤ calWords →
      ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
        (spCal pOut pScalar : BitVec 32) (calW stkW : Nat → BitVec 32)
        (outInit sB : Nat → UInt8) (ra : BitVec 32),
        st.mach.pc = pc64 PC_SCALAR_NAF5 →
        st.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 84)) →
        st.mach.data.regs.get .a0 = pOut → st.mach.data.regs.get .a1 = pScalar →
        st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
        (CryptoRegionV2.word spCal calWords calW).Valid →
        spCal.toNat + 4 * calWords < 2 ^ 32 →
        (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 84 stkW).Valid →
        pOut.toNat % 4 = 0 → pOut.toNat + 256 < 2 ^ 32 →
        pScalar.toNat % 4 = 0 → pScalar.toNat + 32 < 2 ^ 32 →
        leBytesToNat ((List.range 32).map sB) < edL →
        (st.mach.data.dmem =⋆
          (CryptoRegionV2.word spCal calWords calW).asSep ⋆
          (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 84 stkW).asSep ⋆
          (CryptoRegionV2.byte pOut 256 outInit).asSep ⋆
          (CryptoRegionV2.byte pScalar 32 sB).asSep ⋆ frame) →
        ∃ (k : Nat) (st' : MmioState 32) (calW' stkW' : Nat → BitVec 32) (nafOut : Nat → UInt8),
          Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
          st'.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 84)) ∧
          (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
          (st'.mach.data.dmem =⋆
            (CryptoRegionV2.word spCal calWords calW').asSep ⋆
            (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 84 stkW').asSep ⋆
            (CryptoRegionV2.byte pOut 256 nafOut).asSep ⋆
            (CryptoRegionV2.byte pScalar 32 sB).asSep ⋆ frame) ∧
          (∀ j < 256, naf5ValidDigit (nafOut j)) ∧
          (∀ j < 256, i8Val (nafOut j) ≠ 0 → ((i8Val (nafOut j)).natAbs - 1) / 2 < 8) ∧
          nafSum nafOut = (leBytesToNat ((List.range 32).map sB) : Int)
  nafTable5From : ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
      (spBase pOut pP : BitVec 32) (stackW outInit xW yW zW tW : Nat → BitVec 32) (ra : BitVec 32),
      st.mach.pc = pc64 PC_NAF_TABLE5_FROM → st.mach.data.regs.get .sp = spBase + 3232#32 →
      st.mach.data.regs.get .a0 = pOut → st.mach.data.regs.get .a1 = pP →
      st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
      WordNoWrap spBase 808 → WordNoWrap pOut 320 → ExtPointValid pP →
      Fe2625Bnd (2 ^ 26) xW → Fe2625Bnd (2 ^ 26) yW →
      Fe2625Bnd (2 ^ 26) zW → Fe2625Bnd (2 ^ 26) tW →
      (st.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 808 stackW).asSep ⋆
        (CryptoRegionV2.word pOut 320 outInit).asSep ⋆
        ExtPointRegion pP xW yW zW tW ⋆
        (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆ frame) →
      let P : ExtPoint := ⟨feVal xW, feVal yW, feVal zW, feVal tW⟩
      ∃ (k : Nat) (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
        Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
        st'.mach.data.regs.get .sp = spBase + 3232#32 ∧
        (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        (st'.mach.data.dmem =⋆
          (CryptoRegionV2.word spBase 808 stackW').asSep ⋆
          (CryptoRegionV2.word pOut 320 outW).asSep ⋆
          ExtPointRegion pP xW yW zW tW ⋆
          (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆ frame) ∧
        (∀ j < 8, NafTable5EntryOk P outW j)
  p25519Prime : IsPrime p25519
  edPointAddAssoc : ∀ {P Q R : ExtPoint}, P.Valid → Q.Valid → R.Valid →
      (edPointAdd (edPointAdd P Q) R).Equiv (edPointAdd P (edPointAdd Q R))
  strausVerifyPrehashed : ∀ (pkBytes sigBytes ctx msg : List UInt8) (A R' : ExtPoint),
      ctx.length ≤ 255 → pkBytes.length = 32 → sigBytes.length = 64 →
      edPointDecode pkBytes = some A → leBytesToNat (sigBytes.drop 32) < edL → R'.Valid →
      (let S := leBytesToNat (sigBytes.drop 32)
       let h := leBytesToNat (sha512
         (ed25519phDom2 1 ctx ++ sigBytes.take 32 ++ pkBytes ++ sha512 msg)) % edL
       R'.Equiv (edPointAdd (edScalarmult S edPointBase) (edScalarmult h (edPointNeg A)))) →
      edPointEncode R' = sigBytes.take 32 → ed25519phVerifySpec pkBytes sigBytes ctx msg
  strausVerifyStrict : ∀ (pkBytes sigBytes msg : List UInt8) (A R R' : ExtPoint),
      pkBytes.length = 32 → sigBytes.length = 64 →
      edPointDecode pkBytes = some A → edPointDecode (sigBytes.take 32) = some R →
      ¬ edIsSmallOrder A → ¬ edIsSmallOrder R → leBytesToNat (sigBytes.drop 32) < edL → R'.Valid →
      (let S := leBytesToNat (sigBytes.drop 32)
       let h := leBytesToNat (sha512 (sigBytes.take 32 ++ pkBytes ++ msg)) % edL
       R'.Equiv (edPointAdd (edScalarmult S edPointBase) (edScalarmult h (edPointNeg A)))) →
      edPointEncode R' = sigBytes.take 32 → ed25519VerifyStrictSpec pkBytes sigBytes msg
  ext : Phase2BEd25519ExtendedVerified env
  finale : Phase2BEd25519FinaleVerified env

/-- **Full FIPS 180-4 SHA-256/SHA-512 Constants, KAT, 13 `COMBOHASH` Tables, MMIO Driver, &
Poll-Loop Execution Bundle (`Boot0CryptoKatAndCombohashVerified`):**
Packages the COMPLETE untruncated statements of all 12 `Boot0CryptoKat` constant/KAT/MMIO
theorems (zero dropped constants, words, or driver/poll-loop proofs). -/
structure Boot0CryptoKatAndCombohashVerified (env : MmioEnv 32) : Prop where
  sha256Consts :
    boot0ReadU32s 0x145c4 8 = HmacHkdf.H0.toWords ∧
    boot0ReadU32s 0x14664 64 = HmacHkdf.KList ∧
    (∀ i : Fin 8, boot0U32At (0x145c4 + 4 * i.val) = HmacHkdf.H0.toWords.getD i.val 0#32) ∧
    (∀ i : Fin 64, boot0U32At (0x14664 + 4 * i.val) = HmacHkdf.K i.val) ∧
    (∀ t ∈ combohashConstTables,
      (t.name = "SHA256_H" ∨ t.name = "BLK2S_H" ∨ t.name = "BLK3_H") →
      t.rodataOff = 0x145c4 ∧ t.wordCount = 8 ∧
      (∀ i : Fin 8, boot0U32At (t.rodataOff + 4 * i.val) = HmacHkdf.H0.toWords.getD i.val 0#32))
  sha512Consts :
    boot0ReadU64HiLos 0x14764 8 = Sha512.Spec.initState512.toList ∧
    boot0ReadU64HiLos 0x147a4 80 = Sha512.Spec.K512 ∧
    (∀ i : Fin 8,
      let w := Sha512.Spec.initState512.toList.getD i.val 0#64
      boot0U32At (0x14764 + 8 * i.val) = (w >>> 32).setWidth 32 ∧
      boot0U32At (0x14764 + 8 * i.val + 4) = w.setWidth 32 ∧
      boot0U64HiLoAt (0x14764 + 8 * i.val) = w) ∧
    (∀ i : Fin 80,
      let k := Sha512.Spec.k512 i.val
      boot0U32At (0x147a4 + 8 * i.val) = (k >>> 32).setWidth 32 ∧
      boot0U32At (0x147a4 + 8 * i.val + 4) = k.setWidth 32 ∧
      boot0U64HiLoAt (0x147a4 + 8 * i.val) = k) ∧
    (∀ t ∈ combohashConstTables,
      (t.name = "SHA512_H" ∨ t.name = "BLK2B_H") →
      t.rodataOff = 0x14764 ∧ t.wordCount = 16 ∧
      boot0ReadU64HiLos t.rodataOff 8 = Sha512.Spec.initState512.toList)
  sha512Kat :
    boot0Sha512KatInput = sha512KatInput ∧
    boot0Sha512KatInput = asciiToBytes "0NlY  TH3   50Urce   c@n 5et You fr3e" ∧
    Sha512.Spec.sha512 boot0Sha512KatInput = boot0Sha512KatExpected ∧
    BitVec.ofNat 256 (bytesToNatLE (boot0Sha512KatExpected.take 32)) = sha512KatDigestLo256 ∧
    BitVec.ofNat 256 (bytesToNatLE (boot0Sha512KatExpected.drop 32)) = sha512KatDigestHi256 ∧
    boot0Ed25519phDomain = asciiToBytes "SigEd25519 no Ed25519 collisions"
  combohashTables :
    combohashConstTables.length = 13 ∧
    isContiguousDstLayout 0x000 combohashConstTables 0x6b0 = true ∧
    4 * (combohashConstTables.foldl (fun acc t => acc + t.wordCount) 0) = 1712 ∧
    combohashConstTables.foldl (fun acc t => acc + t.wordCount) 0 = 428 ∧
    (∀ i j : Fin 13, i ≠ j →
      let ti := combohashConstTables[i.val]'(i.isLt)
      let tj := combohashConstTables[j.val]'(j.isLt)
      ti.dstOff + 4 * ti.wordCount ≤ tj.dstOff ∨ tj.dstOff + 4 * tj.wordCount ≤ ti.dstOff) ∧
    (∀ t ∈ combohashConstTables,
      t.wordCount > 0 ∧
      t.rodataOff + 4 * t.wordCount ≤ bao1xBoot0Size ∧
      t.dstOff + 4 * t.wordCount ≤ 0x6b0 ∧
      boot0U32At t.rodataOff = t.firstWord ∧
      boot0U32At (t.rodataOff + 4 * (t.wordCount - 1)) = t.lastWord) ∧
    boot0ReadU32s 0x14aac 6 =
      [0x67452301#32, 0xefcdab89#32, 0x98badcfe#32, 0x10325476#32, 0xc3d2e1f0#32, 0x00000000#32] ∧
    boot0ReadU32s 0x14ac4 10 =
      [0x00000000#32, 0x50a28be6#32, 0x5a827999#32, 0x5c4dd124#32, 0x6ed9eba1#32,
       0x6d703ef3#32, 0x8f1bbcdc#32, 0x7a6d76e9#32, 0xa953fd4e#32, 0x00000000#32]
  combohashInitMmio :
    ∀ st : MmioState 32,
      st.mach.pc = pc64 0x6000_3e6c#32 → Bao1xMmioMemLayout st.mach.data.dmem →
      ∃ st', Boot0Steps env 9 st st' ∧ pc32 st' = 0x6000_3ea6#32 ∧
        st'.mach.data.regs.get .a0 = HW_COMBOHASH_BASE ∧
        HasOrderedMmio st'.mmioLog
          [ .write COMBOHASH_SFR_OPT3   0#32                   32
          , .write COMBOHASH_SFR_CRFUNC 0xff#32                32
          , .write COMBOHASH_SFR_FR     COMBOHASH_FR_CLEAR_ALL 32
          , .write COMBOHASH_SFR_AR     COMBOHASH_AR_START     32 ]
  combohashIfstartMmio :
    ∀ (site : Fin 3) (st : MmioState 32),
      st.mach.pc = pc64 (match site with
        | ⟨0, _⟩ => 0x6000_af70#32 | ⟨1, _⟩ => 0x6000_b1d4#32 | ⟨2, _⟩ => 0x6001_2d36#32) →
      Bao1xMmioMemLayout st.mach.data.dmem →
      ∃ st', Boot0Steps env 3 st st' ∧
        HasMmioEvent st'.mmioLog (.write COMBOHASH_SFR_OPT2 COMBOHASH_OPT2_IFSTART 32)
  combohashSha256Trigger :
    ∀ st : MmioState 32,
      st.mach.pc = pc64 0x6001_3ce8#32 → Bao1xMmioMemLayout st.mach.data.dmem →
      st.mach.data.regs.get .s0 = HW_COMBOHASH_BASE →
      ∃ st', Boot0Steps env 10 st st' ∧ pc32 st' = 0x6001_3d08#32 ∧
        st'.mach.data.regs.get .s0 = HW_COMBOHASH_BASE ∧
        HasOrderedMmio st'.mmioLog
          [ .write COMBOHASH_SFR_MSG    0#32                     32
          , .write COMBOHASH_SFR_HOUT   0#32                     32
          , .write COMBOHASH_SFR_OPT1   0#32                     32
          , .write COMBOHASH_SFR_CRFUNC 0#32                     32
          , .write COMBOHASH_SFR_OPT3   COMBOHASH_OPT3_HASH_SWAP 32
          , .write COMBOHASH_SFR_FR     COMBOHASH_FR_CLEAR_ALL   32
          , .write COMBOHASH_SFR_AR     COMBOHASH_AR_START       32 ]
  combohashSha512Setup :
    ∀ st : MmioState 32,
      st.mach.pc = pc64 0x6001_3d40#32 → Bao1xMmioMemLayout st.mach.data.dmem →
      ∃ st', Boot0Steps env 6 st st' ∧ pc32 st' = 0x6001_3d54#32 ∧
        st'.mach.data.regs.get .s3 = HW_SEG_LKEY_MEM + 0x400#32 ∧
        st'.mach.data.regs.get .s5 = 1#32 ∧
        st'.mach.data.regs.get .s6 = COMBOHASH_OPT3_HASH_SWAP ∧
        st'.mach.data.regs.get .s7 = COMBOHASH_FR_CLEAR_ALL ∧
        st'.mach.data.regs.get .s8 = COMBOHASH_AR_START
  combohashSha512Trigger :
    ∀ (st : MmioState 32) (k : Fin 4),
      st.mach.pc = pc64 0x6001_3d70#32 → Bao1xMmioMemLayout st.mach.data.dmem →
      st.mach.data.regs.get .s1 = HW_COMBOHASH_BASE → st.mach.data.regs.get .s5 = 1#32 →
      st.mach.data.regs.get .s6 = COMBOHASH_OPT3_HASH_SWAP →
      st.mach.data.regs.get .s7 = COMBOHASH_FR_CLEAR_ALL →
      st.mach.data.regs.get .s8 = COMBOHASH_AR_START →
      st.mach.data.regs.get .s9 = BitVec.ofNat 32 (k.val + 1) →
      ∃ st', Boot0Steps env 8 st st' ∧ pc32 st' = 0x6001_3d8e#32 ∧
        st'.mach.data.regs.get .s1 = HW_COMBOHASH_BASE ∧
        HasOrderedMmio st'.mmioLog
          [ .write COMBOHASH_SFR_MSG    0#32                     32
          , .write COMBOHASH_SFR_HOUT   0#32                     32
          , .write COMBOHASH_SFR_OPT1   (BitVec.ofNat 32 k.val)  32
          , .write COMBOHASH_SFR_CRFUNC 1#32                     32
          , .write COMBOHASH_SFR_OPT3   COMBOHASH_OPT3_HASH_SWAP 32
          , .write COMBOHASH_SFR_FR     COMBOHASH_FR_CLEAR_ALL   32
          , .write COMBOHASH_SFR_AR     COMBOHASH_AR_START       32 ]
  combohashPostPollClear :
    (∀ st : MmioState 32,
      st.mach.pc = pc64 0x6001_3d0e#32 → Bao1xMmioMemLayout st.mach.data.dmem →
      st.mach.data.regs.get .s0 = HW_COMBOHASH_BASE →
      ∃ st', Boot0Steps env 4 st st' ∧ pc32 st' = 0x6001_3d1a#32 ∧
        HasMmioEvent st'.mmioLog (.write COMBOHASH_SFR_OPT2 0#32 32)) ∧
    (∀ st : MmioState 32,
      st.mach.pc = pc64 0x6001_3d94#32 → Bao1xMmioMemLayout st.mach.data.dmem →
      st.mach.data.regs.get .s1 = HW_COMBOHASH_BASE →
      ∃ st', Boot0Steps env 6 st st' ∧ pc32 st' = 0x6001_3da6#32 ∧
        HasMmioEvent st'.mmioLog (.write COMBOHASH_SFR_OPT2 0#32 32))
  combohashPollExact :
    boot0FetchDecode 0x6000_3ea6#32 = some (2, ⟨.LW .a1 { base := .a0, offset := .int64 12 }⟩) ∧
    boot0FetchDecode 0x6000_3ea8#32 = some (2, ⟨.ANDI .a1 .a1 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6000_3eaa#32 = some (2, ⟨.BEQ .a1 .x0 (.int64 (-4))⟩) ∧
    boot0FetchDecode 0x6001_3d08#32 = some (2, ⟨.LW .a0 { base := .s0, offset := .int64 12 }⟩) ∧
    boot0FetchDecode 0x6001_3d0a#32 = some (2, ⟨.ANDI .a0 .a0 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6001_3d0c#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 (-4))⟩) ∧
    boot0FetchDecode 0x6001_3d8e#32 = some (2, ⟨.LW .a0 { base := .s1, offset := .int64 12 }⟩) ∧
    boot0FetchDecode 0x6001_3d90#32 = some (2, ⟨.ANDI .a0 .a0 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6001_3d92#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 (-4))⟩)
  combohashPollExec :
    ∀ (site : Fin 3) (k : Nat) (st : MmioState 32),
      Bao1xMmioMemLayout st.mach.data.dmem →
      st.mach.pc = pc64 (match site with
        | ⟨0, _⟩ => 0x6000_3ea6#32 | ⟨1, _⟩ => 0x6001_3d08#32 | ⟨2, _⟩ => 0x6001_3d8e#32) →
      st.mach.data.regs.get (match site with
        | ⟨0, _⟩ => .a0 | ⟨1, _⟩ => .s0 | ⟨2, _⟩ => .s1) = HW_COMBOHASH_BASE →
      (∀ i < k, (env.mmioRead (st.tick + 3 * i) COMBOHASH_SFR_FR 32 &&& 1#32) = 0#32) →
      (env.mmioRead (st.tick + 3 * k) COMBOHASH_SFR_FR 32 &&& 1#32) ≠ 0#32 →
      ∃ st', Boot0Steps env (3 * (k + 1)) st st' ∧
        pc32 st' = (match site with
          | ⟨0, _⟩ => 0x6000_3eac#32 | ⟨1, _⟩ => 0x6001_3d0e#32 | ⟨2, _⟩ => 0x6001_3d94#32) ∧
        st'.mach.data.dmem = st.mach.data.dmem ∧
        HasMmioEvent st'.mmioLog
          (.read COMBOHASH_SFR_FR (env.mmioRead (st.tick + 3 * k) COMBOHASH_SFR_FR 32) 32)

/-- **Full Upstream `v0.10.0` `bao1x-boot1.img` Handoff ABI & `jump_to` Execution Bundle:**
Packages the COMPLETE untruncated `bao1xBoot0_boot1_handoff_abi` AND `bao1xBoot0_jumpTo_exec`. -/
structure Boot0Boot1HandoffAbiVerified (env : MmioEnv 32) : Prop where
  handoffAbi :
    (bao1xBoot1Header.magic0 = MAGIC_WORD0 ∧
     bao1xBoot1Header.magic1 = MAGIC_WORD1 ∧
     bao1xBoot1Header.version = BAOCHIP_SIG_VER ∧
     ValidTargetFunctionCode BOOT1_START bao1xBoot1Header.functionCode ∧
     bao1xBoot1Header.aadLen.toNat ≤ SIG_AAD_MAX_LEN ∧
     UNSIGNED_LEN + bao1xBoot1Header.signedLen.toNat = bao1xBoot1Size ∧
     BOOT1_START.toNat + bao1xBoot1Size ≤ LOADER_START.toNat ∧
     bao1xBoot1Header.signedLen.toNat ≤
       RRAM_STORAGE_LEN - ((BOOT1_START.toNat - BOOT0_START.toNat) + UNSIGNED_LEN) ∧
     validateImageJumpTable ⟨2, by decide⟩ = 0x6000_b858#32 ∧
     bao1xBoot1Entry.commitHash = boot0U32At 0x00b4 ∧
     Kraken.RISCV.decode32 .RV32 bao1xBoot1Entry.jalSigBlock = some ⟨.JAL .x0 (.int64 0x300)⟩ ∧
     Kraken.RISCV.decode32 .RV32 bao1xBoot1Entry.jalStatics = some ⟨.JAL .x0 (.int64 0x100)⟩ ∧
     Kraken.RISCV.decode32 .RV32 bao1xBoot1Entry.startInsn0 = some ⟨.LUI .a0 (.int64 0x61200)⟩ ∧
     Kraken.RISCV.decode16 .RV32 bao1xBoot1Entry.startInsn1 = some ⟨.ADD .sp .x0 .a0⟩ ∧
     Kraken.RISCV.decode16 .RV32 bao1xBoot1Entry.startInsn2 = some ⟨.ADDI .sp .sp (.int64 (-4))⟩ ∧
     Kraken.RISCV.decode32 .RV32 bao1xBoot1Entry.startInsn3 = some ⟨.AUIPC .t0 (.int64 0)⟩ ∧
     Kraken.RISCV.decode32 .RV32 bao1xBoot1Entry.startInsn4 = some ⟨.ADDI .t0 .t0 (.int64 18)⟩ ∧
     Kraken.RISCV.decode32 .RV32 bao1xBoot1Entry.startInsn5 = some ⟨.CSRRW .x0 .t0 0x305#12⟩ ∧
     Kraken.RISCV.decode32 .RV32 bao1xBoot1Entry.startInsn6 = some ⟨.JAL .x0 (.int64 0xd66c)⟩) ∧
    (∀ (oracle : SigCheckOracle) (dmem : Mem 32) (k : Fin 4),
      KeyNotRevoked dmem k →
      oracle.validPubkey (bao1xBoot0Pubkeys k).pk →
      oracle.sigAccepted (bao1xBoot0Pubkeys k).pk bao1xBoot1Header.signature
        BOOT1_START bao1xBoot1Header.signedLen bao1xBoot1Header.aadLen dmem →
      ImageAcceptedUnderKey oracle dmem BOOT1_START bao1xBoot1Header k) ∧
    (∀ (env' : MmioEnv 32) (st : MmioState 32) (k : Fin 4),
      st.mach.pc = pc64 PC_JUMP_TO_ENTRY →
      Bao1xMmioMemLayout st.mach.data.dmem →
      st.mach.data.regs.get .s3 = BOOT1_START ^^^ (bao1xBoot0Pubkeys k).tag →
      st.mach.data.regs.get .s4 = (bao1xBoot0Pubkeys k).tag →
      ∃ st', Boot0Steps env' 8 st st' ∧ JumpedToBoot1 st' BOOT1_START)
  jumpToExec :
    ∀ (st : MmioState 32) (target tag : BitVec 32),
      (target = BOOT1_START ∨ target = LOADER_START) →
      st.mach.pc = pc64 PC_JUMP_TO_ENTRY → Bao1xMmioMemLayout st.mach.data.dmem →
      st.mach.data.regs.get .s3 = target ^^^ tag → st.mach.data.regs.get .s4 = tag →
      ∃ st', Boot0Steps env 8 st st' ∧ JumpedToBoot1 st' target ∧
        MmioLogExtends st.mmioLog st'.mmioLog

/-- **Full Curve25519 `.rodata`, Self-Sig Validity, `is_small_order` Call-Graph, & All 4 Ed25519
Machine-Code Gate Bundles (`Boot0Ed25519RodataAndGatesVerified`):**
Packages the COMPLETE untruncated statements of `bao1xBoot0_ed25519_rodata_exact`,
`bao1xBoot0_self_sig_header_and_points_valid`, `bao1xBoot0_is_small_order_calls_exact`,
`bao1xBoot0_scalar_highbit_check_exact`, `bao1xBoot0_verify_prehashed_gates`,
`bao1xBoot0_verify_strict_gates`, and `bao1xBoot0_verify_raw_domain_and_combohash`. -/
structure Boot0Ed25519RodataAndGatesVerified (env : MmioEnv 32) : Prop where
  ed25519Rodata :
    (List.range 32).all
      (fun i => boot0ByteAt (RODATA_ED25519PH_DOM_OFF + i) == ed25519phDomStr.getD i 0) = true ∧
    fe2625Val (boot0Fe2625At RODATA_FE2625_ONE_OFF) = 1 ∧
    fe2625Val (boot0Fe2625At RODATA_EDWARDS_D_OFF) = edD ∧
    fe2625Val (boot0Fe2625At RODATA_EDWARDS_D2_OFF) = ed2D ∧
    fe2625Val (boot0Fe2625At RODATA_SQRT_M1_OFF) = edSqrtM1 ∧
    ExtPoint.mk
      (fe2625Val (boot0Fe2625At RODATA_BASEPOINT_X_OFF))
      (fe2625Val (boot0Fe2625At RODATA_BASEPOINT_Y_OFF))
      (fe2625Val (boot0Fe2625At RODATA_BASEPOINT_Z_OFF))
      (fe2625Val (boot0Fe2625At RODATA_BASEPOINT_T_OFF)) = edPointBase ∧
    scalar29Val (boot0Scalar29At RODATA_BASEPOINT_L_OFF) = edL ∧
    scalar29Val (boot0Scalar29At RODATA_SCALAR29_R_OFF) = 2 ^ 261 % edL ∧
    scalar29Val (boot0Scalar29At RODATA_SCALAR29_RR_OFF) = 2 ^ 522 % edL
  selfSigValid :
    boot0U32At 0x44 = 37#32 ∧ boot0U32At 0x90 = 93164#32 ∧ bao1xBoot0SelfAadBytes.length = 37 ∧
    ∃ A R : ExtPoint,
      edPointDecode (bv256ToLEBytes (bao1xBoot0Pubkeys ⟨0, by decide⟩).pk) = some A ∧
      A.Valid ∧ ¬ edIsSmallOrder A ∧
      edPointDecode (bao1xBoot0SelfSigBytes.take 32) = some R ∧
      R.Valid ∧ edPointEncode R = bao1xBoot0SelfSigBytes.take 32 ∧ ¬ edIsSmallOrder R ∧
      leBytesToNat (bao1xBoot0SelfSigBytes.drop 32) < edL ∧
      (∀ msg : List UInt8,
        let S := leBytesToNat (bao1xBoot0SelfSigBytes.drop 32)
        let pk0 := bv256ToLEBytes (bao1xBoot0Pubkeys ⟨0, by decide⟩).pk
        let h := leBytesToNat (sha512 ([] ++ bao1xBoot0SelfSigBytes.take 32 ++ pk0 ++ msg)) % edL
        (edPointMul8 (edScalarmult S edPointBase)).Equiv
          (edPointAdd (edPointMul8 R) (edPointMul8 (edScalarmult h A))) →
        ed25519VerifyStrictSpec pk0 bao1xBoot0SelfSigBytes msg)
  isSmallOrderCalls :
    boot0CheckTrace
      [(0x6001_1b2a#32, 4, .AUIPC .ra (.int64 0xfffff)),
       (0x6001_1b2e#32, 4, .JALR .ra .ra (.int64 730)),
       (0x6001_1b36#32, 4, .AUIPC .ra (.int64 0xfffff)),
       (0x6001_1b3a#32, 4, .JALR .ra .ra (.int64 642)),
       (0x6001_1b42#32, 4, .AUIPC .ra (.int64 0xfffff)),
       (0x6001_1b46#32, 4, .JALR .ra .ra (.int64 706)),
       (0x6001_1b4e#32, 4, .AUIPC .ra (.int64 0xfffff)),
       (0x6001_1b52#32, 4, .JALR .ra .ra (.int64 618)),
       (0x6001_1b5a#32, 4, .AUIPC .ra (.int64 0xfffff)),
       (0x6001_1b5e#32, 4, .JALR .ra .ra (.int64 682)),
       (0x6001_1b66#32, 4, .AUIPC .ra (.int64 0xfffff)),
       (0x6001_1b6a#32, 4, .JALR .ra .ra (.int64 1028)),
       (0x6001_1b82#32, 4, .LUI .s1 (.int64 0x60017)),
       (0x6001_1b86#32, 4, .ADDI .s1 .s1 (.int64 (-2000))),
       (0x6001_1c12#32, 2, .AND .a0 .a0 .s0),
       (0x6001_1c14#32, 4, .ANDI .a0 .a0 (.int64 255)),
       (0x6001_1c18#32, 4, .AUIPC .ra (.int64 0xffffc)),
       (0x6001_1c1c#32, 4, .JALR .ra .ra (.int64 784)),
       (0x6001_1c20#32, 4, .ANDI .a0 .a0 (.int64 255)),
       (0x6001_1c24#32, 4, .SLTU .a0 .x0 .a0),
       (0x6001_1c40#32, 2, .JALR .x0 .ra (.int64 0))] ∧
    ((0x6001_1b2a#32 + ((0xfffff : Int64).toBitVec.setWidth 32 <<< 12) +
        (730 : Int64).toBitVec.setWidth 32) = 0x6001_0e04#32) ∧
    ((0x6001_1b36#32 + ((0xfffff : Int64).toBitVec.setWidth 32 <<< 12) +
        (642 : Int64).toBitVec.setWidth 32) = 0x6001_0db8#32) ∧
    ((0x6001_1b42#32 + ((0xfffff : Int64).toBitVec.setWidth 32 <<< 12) +
        (706 : Int64).toBitVec.setWidth 32) = 0x6001_0e04#32) ∧
    ((0x6001_1b4e#32 + ((0xfffff : Int64).toBitVec.setWidth 32 <<< 12) +
        (618 : Int64).toBitVec.setWidth 32) = 0x6001_0db8#32) ∧
    ((0x6001_1b5a#32 + ((0xfffff : Int64).toBitVec.setWidth 32 <<< 12) +
        (682 : Int64).toBitVec.setWidth 32) = 0x6001_0e04#32) ∧
    ((0x6001_1b66#32 + ((0xfffff : Int64).toBitVec.setWidth 32 <<< 12) +
        (1028 : Int64).toBitVec.setWidth 32) = 0x6001_0f6a#32) ∧
    (((0x60017 : Int64).toBitVec.setWidth 32 <<< 12) + ((-2000 : Int64).toBitVec.setWidth 32) =
      BOOT0_START + BitVec.ofNat 32 RODATA_FE2625_ONE_OFF) ∧
    ((0x6001_1c18#32 + ((0xffffc : Int64).toBitVec.setWidth 32 <<< 12) +
        (784 : Int64).toBitVec.setWidth 32) = PC_SUBTLE_BLACK_BOX)
  scalarHighbitCheck :
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop)
       (spBase : BitVec 32) (blkStk stkB : Nat → UInt8) (dummy2 : CryptoRegion),
      st.mach.pc = pc64 0x6001_1c9c#32 → st.mach.data.regs.get .sp = spBase →
      (CryptoMem.mk (.byte (spBase - 16#32) 16 blkStk) (.byte spBase 512 stkB) dummy2).Matches
        frame st.mach.data.dmem →
      ∃ st', Boot0Steps env 10 st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 0x6001_1cb0#32 ∧
        ((stkB 487).toNat < 128 → st'.mach.data.regs.get .a0 = 1#32) ∧
        (128 ≤ (stkB 487).toNat → st'.mach.data.regs.get .a0 = 0#32)) ∧
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop)
       (spBase pRet : BitVec 32) (blkStk : Nat → UInt8) (stkW : Nat → BitVec 32)
       (retB : Nat → UInt8) (hb slt : BitVec 32),
      st.mach.pc = pc64 0x6001_2c70#32 → st.mach.data.regs.get .sp = spBase →
      st.mach.data.regs.get .a0 = hb → st.mach.data.regs.get .a1 = slt →
      stkW 78 = pRet → (hb &&& slt) &&& 0xff#32 ≠ 1#32 →
      (CryptoMem.mk (.byte (spBase - 16#32) 16 blkStk) (.word spBase 80 stkW)
        (.byte pRet 65 retB)).Matches frame st.mach.data.dmem →
      ∃ st' retB', Boot0Steps env 14 st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 0x6001_2cc4#32 ∧ retB' 0 = 1 ∧
        ∃ Rest, (st'.mach.data.dmem =⋆ (CryptoRegion.byte pRet 65 retB').asSep ⋆ Rest))
  verifyPrehashedGates :
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop) (spBase : BitVec 32)
       (stkW : Nat → BitVec 32) (d1 d2 : CryptoRegion) (pk ph sig ra : BitVec 32),
      st.mach.pc = pc64 PC_VERIFY_PREHASHED → st.mach.data.regs.get .sp = spBase + 320#32 →
      st.mach.data.regs.get .a0 = pk → st.mach.data.regs.get .a1 = ph →
      st.mach.data.regs.get .a2 = sig → st.mach.data.regs.get .ra = ra →
      (CryptoMem.mk (.word spBase 80 stkW) d1 d2).Matches frame st.mach.data.dmem →
      ∃ st', Boot0Steps env 10 st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 PC_SIG_TRY_FROM ∧ st'.mach.data.regs.get .ra = 0x6000_6c90#32 ∧
        st'.mach.data.regs.get .a0 = spBase + 136#32 ∧ st'.mach.data.regs.get .a1 = sig) ∧
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop) (spBase ra : BitVec 32)
       (stkB : Nat → UInt8) (stkHi : Nat → BitVec 32) (d2 : CryptoRegion),
      st.mach.pc = pc64 0x6000_6c90#32 → st.mach.data.regs.get .sp = spBase → stkB 136 ≠ 0 →
      stkHi 3 = ra → ra.toNat % 2 = 0 →
      (CryptoMem.mk (.byte spBase 304 stkB) (.word (spBase + 304#32) 4 stkHi) d2).Matches
        frame st.mach.data.dmem →
      ∃ st', Boot0Steps env 9 st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 320#32 ∧
        st'.mach.data.regs.get .a0 = 1#32) ∧
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop) (spBase pk : BitVec 32)
       (d0 d1 d2 : CryptoRegion),
      st.mach.pc = pc64 0x6000_6cc8#32 → st.mach.data.regs.get .sp = spBase →
      st.mach.data.regs.get .s0 = pk →
      (CryptoMem.mk d0 d1 d2).Matches frame st.mach.data.dmem →
      ∃ st', Boot0Steps env 8 st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 PC_VERIFY_RAW ∧ st'.mach.data.regs.get .a1 = pk ∧
        st'.mach.data.regs.get .a3 = 1#32 ∧ st'.mach.data.regs.get .a5 = 64#32) ∧
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop) (spBase ra : BitVec 32)
       (stkHi : Nat → BitVec 32) (rCalc rSig : Nat → UInt8),
      st.mach.pc = pc64 0x6000_6cde#32 → st.mach.data.regs.get .sp = spBase →
      stkHi 3 = ra → ra.toNat % 2 = 0 →
      (CryptoMem.mk (.word (spBase + 304#32) 4 stkHi)
        (.byte (spBase + 136#32) 32 rCalc) (.byte (spBase + 8#32) 32 rSig)).Matches
        frame st.mach.data.dmem →
      ∃ k st', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 320#32 ∧
        (st'.mach.data.regs.get .a0 = 0#32 ↔ ∀ i < 32, rCalc i = rSig i))
  verifyStrictGates :
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop) (spBase : BitVec 32)
       (stkW : Nat → BitVec 32) (d1 d2 : CryptoRegion) (pk msg mlen sig ra : BitVec 32),
      st.mach.pc = pc64 PC_VERIFY_STRICT → st.mach.data.regs.get .sp = spBase + 416#32 →
      st.mach.data.regs.get .a0 = pk → st.mach.data.regs.get .a1 = msg →
      st.mach.data.regs.get .a2 = mlen → st.mach.data.regs.get .a3 = sig →
      st.mach.data.regs.get .ra = ra →
      (CryptoMem.mk (.word spBase 104 stkW) d1 d2).Matches frame st.mach.data.dmem →
      ∃ st', Boot0Steps env 12 st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 PC_SIG_TRY_FROM ∧ st'.mach.data.regs.get .ra = 0x6001_383a#32 ∧
        st'.mach.data.regs.get .a1 = sig) ∧
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop) (spBase ra : BitVec 32)
       (stkHi : Nat → BitVec 32) (d1 d2 : CryptoRegion),
      st.mach.pc = pc64 0x6001_388c#32 → st.mach.data.regs.get .sp = spBase →
      stkHi 3 = ra → ra.toNat % 2 = 0 →
      (CryptoMem.mk (.word (spBase + 400#32) 4 stkHi) d1 d2).Matches frame st.mach.data.dmem →
      ∃ st', Boot0Steps env 7 st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 416#32 ∧
        st'.mach.data.regs.get .a0 = 1#32) ∧
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop) (spBase pk msg mlen : BitVec 32)
       (d0 d1 d2 : CryptoRegion),
      st.mach.pc = pc64 0x6001_38a2#32 → st.mach.data.regs.get .sp = spBase →
      st.mach.data.regs.get .s0 = pk → st.mach.data.regs.get .s1 = msg →
      st.mach.data.regs.get .s2 = mlen →
      (CryptoMem.mk d0 d1 d2).Matches frame st.mach.data.dmem →
      ∃ st', Boot0Steps env 8 st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 PC_VERIFY_RAW ∧ st'.mach.data.regs.get .a1 = pk ∧
        st'.mach.data.regs.get .a3 = 0#32 ∧ st'.mach.data.regs.get .a4 = msg ∧
        st'.mach.data.regs.get .a5 = mlen) ∧
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop) (spBase ra : BitVec 32)
       (stkHi : Nat → BitVec 32) (rCalc rSig : Nat → UInt8),
      st.mach.pc = pc64 0x6001_38b6#32 → st.mach.data.regs.get .sp = spBase →
      stkHi 3 = ra → ra.toNat % 2 = 0 →
      (CryptoMem.mk (.word (spBase + 400#32) 4 stkHi)
        (.byte (spBase + 236#32) 32 rCalc) (.byte (spBase + 12#32) 32 rSig)).Matches
        frame st.mach.data.dmem →
      ∃ k st', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 416#32 ∧
        (st'.mach.data.regs.get .a0 = 0#32 ↔ ∀ i < 32, rCalc i = rSig i)) ∧
    (boot0FetchDecode 0x6001_383e#32 = some (2, ⟨.BNE .a0 .x0 (.int64 78)⟩) ∧
     boot0FetchDecode 0x6001_3860#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 44)⟩) ∧
     boot0FetchDecode 0x6001_387c#32 = some (2, ⟨.BNE .a0 .x0 (.int64 16)⟩) ∧
     boot0FetchDecode 0x6001_388a#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 24)⟩) ∧
     boot0CheckTrace [(0x6001_3852#32, 2, .ADDI .a0 .sp (.int64 236)),
                      (0x6001_3854#32, 2, .ADDI .a1 .sp (.int64 12)),
                      (0x6001_3856#32, 4, .AUIPC .ra (.int64 0xffffe)),
                      (0x6001_385a#32, 4, .JALR .ra .ra (.int64 (-1572)))] ∧
     boot0CheckTrace [(0x6001_3872#32, 2, .ADDI .a0 .sp (.int64 76)),
                      (0x6001_3874#32, 4, .AUIPC .ra (.int64 0xffffe)),
                      (0x6001_3878#32, 4, .JALR .ra .ra (.int64 612))] ∧
     boot0CheckTrace [(0x6001_387e#32, 4, .ADDI .a0 .s0 (.int64 32)),
                      (0x6001_3882#32, 4, .AUIPC .ra (.int64 0xffffe)),
                      (0x6001_3886#32, 4, .JALR .ra .ra (.int64 598))])
  verifyRawDomainCombohash :
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop) (spBase : BitVec 32)
       (stkHi : Nat → BitVec 32) (d1 d2 : CryptoRegion),
      st.mach.pc = pc64 PC_VERIFY_RAW → st.mach.data.regs.get .sp = spBase + 256#32 →
      Mem.loadInt st.mach.data.dmem (HW_COMBOHASH_BASE + 0x14#32) 4 = none →
      (∀ stkHi' dmem',
        (CryptoMem.mk (.word (spBase + 204#32) 13 stkHi') d1 d2).Matches frame dmem' →
        Mem.loadInt dmem' (HW_COMBOHASH_BASE + 0x14#32) 4 = none) →
      (CryptoMem.mk (.word (spBase + 204#32) 13 stkHi) d1 d2).Matches frame st.mach.data.dmem →
      ∃ st', Boot0Steps env 27 st st' ∧
        st'.mmioLog = MmioEvent.write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32 :: st.mmioLog ∧
        st'.mach.pc = pc64 0x6001_2d3e#32) ∧
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop) (d0 d1 d2 : CryptoRegion) (pBuf : BitVec 32),
      st.mach.pc = pc64 0x6001_2d7c#32 → st.mach.data.regs.get .s0 ≠ 0#32 →
      st.mach.data.regs.get .s3 = pBuf →
      (CryptoMem.mk d0 d1 d2).Matches frame st.mach.data.dmem →
      ∃ st', Boot0Steps env 7 st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 PC_MEMCPY ∧ st'.mach.data.regs.get .a0 = pBuf ∧
        st'.mach.data.regs.get .a1 = BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF ∧
        st'.mach.data.regs.get .a2 = 32#32 ∧ st'.mach.data.regs.get .ra = 0x6001_2d94#32) ∧
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop) (pCtx : BitVec 32)
       (ctxB : Nat → UInt8) (d1 d2 : CryptoRegion),
      st.mach.pc = pc64 0x6001_2d94#32 → st.mach.data.regs.get .s7 = pCtx →
      (CryptoMem.mk (.byte pCtx 128 ctxB) d1 d2).Matches frame st.mach.data.dmem →
      ∃ st' ctxB', Boot0Steps env 4 st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 0x6001_2da2#32 ∧ st'.mach.data.regs.get .s1 = 34#32 ∧
        ctxB' 64 = 1 ∧
        (CryptoMem.mk (.byte pCtx 128 ctxB') d1 d2).Matches frame st'.mach.data.dmem) ∧
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop) (d0 d1 d2 : CryptoRegion),
      st.mach.pc = pc64 0x6001_2d7c#32 → st.mach.data.regs.get .s0 = 0#32 →
      (CryptoMem.mk d0 d1 d2).Matches frame st.mach.data.dmem →
      ∃ st', Boot0Steps env 2 st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 0x6001_2da2#32 ∧ st'.mach.data.regs.get .s1 = 0#32)

/-- Full statement of Headline Theorem 3 (`bao1xBoot0_crypto_kat_ed25519_and_boot1_abi`). -/
@[expose] def Boot0CryptoKatEd25519AndBoot1Abi (env : MmioEnv 32) : Prop :=
  -- 1. Full FIPS 180-4 SHA-256/SHA-512 constants, KAT, 13 COMBOHASH tables, MMIO driver, & polls
  Boot0CryptoKatAndCombohashVerified env ∧
  -- 2. Full upstream `v0.10.0` `bao1x-boot1.img` handoff ABI & `jump_to` execution
  Boot0Boot1HandoffAbiVerified env ∧
  -- 3. All 4 burned-in root keys valid non-small-order Curve25519 points
  (∀ k : Fin 4,
    rfc8032Ed25519phStrictOracle.validPubkey (bao1xBoot0Pubkeys k).pk ∧
    rfc8032Ed25519phOracle.validPubkey (bao1xBoot0Pubkeys k).pk) ∧
  -- 4. Conditional Phase-2B RFC 8032 modular composition constructor (`SigCheckRunContract`)
  (∀ {cfg : Boot0SecConfig} {hdr : SigBlockHeader} {spVal sretPtr retPc : BitVec 32}
     {dmem0 : Mem 32} {st0 stRet : MmioState 32}
     (hRun : ValidateImageRun env cfg hdr spVal sretPtr retPc dmem0 st0 stRet),
     (ValidLeafCallFrame hRun.stFromCall 0x6000_ad70#32 LEAF_STACK_BYTES →
      DisjointFromStack (hRun.stFromCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
        (spVal + 1040#32) 164 →
      DisjointFromStack (hRun.stFromCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
        (spVal + 1320#32) 32 →
      NormalReturnSteps env hRun.nFrom PC_VERIFYING_KEY_NEW 0x6000_ad70#32
        hRun.stFromCall hRun.stFromRet →
      hRun.stFromCall.mach.data.regs.get .a0 = spVal + 1040#32 →
      hRun.stFromCall.mach.data.regs.get .a1 = spVal + 1320#32 →
      memLoadPk32 hRun.stFromCall.mach.data.dmem (spVal + 1320#32)
        (bao1xBoot0Pubkeys hRun.k).pk →
      memLoadU32 hRun.stFromRet.mach.data.dmem (spVal + 1040#32) hRun.disc →
      hRun.disc ≠ 0#32 →
      (∃ A : ExtPoint, edPointDecode (bv256ToLEBytes (bao1xBoot0Pubkeys hRun.k).pk) = some A) ∧
      ∃ A : ExtPoint,
        edPointDecode (bv256ToLEBytes (bao1xBoot0Pubkeys hRun.k).pk) = some A ∧
        MemHasExtPoint160 hRun.stFromRet.mach.data.dmem (spVal + 1040#32 + 4#32) A) →
     (∀ (payload : List UInt8),
      ValidLeafCallFrame hRun.stSigCall 0x6000_b66a#32 LEAF_STACK_BYTES →
      DisjointFromStack (hRun.stSigCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
        (spVal + 408#32) 192 →
      DisjointFromStack (hRun.stSigCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
        (spVal + 808#32) 168 →
      DisjointFromStack (hRun.stSigCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
        (spVal + 744#32) 64 →
      NormalReturnSteps env hRun.nSig PC_VERIFY_PREHASHED 0x6000_b66a#32
        hRun.stSigCall hRun.stSigRet →
      hRun.stSigCall.mach.data.regs.get .a0 = spVal + 408#32 →
      hRun.stSigCall.mach.data.regs.get .a1 = spVal + 808#32 →
      hRun.stSigCall.mach.data.regs.get .a2 = spVal + 744#32 →
      MemHasVerifyingKey hRun.stSigCall.mach.data.dmem
        (spVal + 408#32) (bao1xBoot0Pubkeys hRun.k).pk →
      memLoadSig64 hRun.stSigCall.mach.data.dmem (spVal + 744#32) hdr.signature →
      Sha512HasherHolds hRun.stSigCall.mmioLog hRun.stSigCall.mach.data.dmem
        (spVal + 808#32) payload →
      CombohashPrehashedConsistent env hRun.nSig hRun.stSigCall hRun.stSigRet payload
        (ed25519phDom2 1 [] ++ (bv512ToLEBytes hdr.signature).take 32 ++
          bv256ToLEBytes (bao1xBoot0Pubkeys hRun.k).pk ++ sha512 payload) →
      hRun.stSigRet.mach.data.regs.get .a0 = 0#32 →
      ed25519phVerifySpec (bv256ToLEBytes (bao1xBoot0Pubkeys hRun.k).pk)
        (bv512ToLEBytes hdr.signature) [] payload) →
     (∀ (msg : List UInt8),
      ValidLeafCallFrame hRun.stSigCall 0x6000_b5c4#32 LEAF_STACK_BYTES →
      DisjointFromStack (hRun.stSigCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
        (spVal + 408#32) 192 →
      DisjointFromStack (hRun.stSigCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
        (hRun.stSigCall.mach.data.regs.get .a1)
        (hRun.stSigCall.mach.data.regs.get .a2).toNat →
      DisjointFromStack (hRun.stSigCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
        (spVal + 744#32) 64 →
      NormalReturnSteps env hRun.nSig PC_VERIFY_STRICT 0x6000_b5c4#32
        hRun.stSigCall hRun.stSigRet →
      hRun.stSigCall.mach.data.regs.get .a0 = spVal + 408#32 →
      hRun.stSigCall.mach.data.regs.get .a3 = spVal + 744#32 →
      MemHasVerifyingKey hRun.stSigCall.mach.data.dmem
        (spVal + 408#32) (bao1xBoot0Pubkeys hRun.k).pk →
      memLoadSig64 hRun.stSigCall.mach.data.dmem (spVal + 744#32) hdr.signature →
      MemBytesAt hRun.stSigCall.mach.data.dmem (hRun.stSigCall.mach.data.regs.get .a1) msg →
      hRun.stSigCall.mach.data.regs.get .a2 = BitVec.ofNat 32 msg.length →
      CombohashStrictConsistent env hRun.nSig hRun.stSigCall hRun.stSigRet
        ((bv512ToLEBytes hdr.signature).take 32 ++
          bv256ToLEBytes (bao1xBoot0Pubkeys hRun.k).pk ++ msg) →
      hRun.stSigRet.mach.data.regs.get .a0 = 0#32 →
      ed25519VerifyStrictSpec (bv256ToLEBytes (bao1xBoot0Pubkeys hRun.k).pk)
        (bv512ToLEBytes hdr.signature) msg) →
     SigCheckRunContract env rfc8032Ed25519phOracle hRun) ∧
  -- 5. Full Curve25519 `.rodata`, self-sig validity, `is_small_order` call-graph, & all 4 gates
  Boot0Ed25519RodataAndGatesVerified env ∧
  -- 6. Phase-2B Ed25519 machine-code proofs & pure-algebraic RFC 8032 Straus finale bundle
  Phase2BEd25519Verified env

/-- **HEADLINE THEOREM 3 — Cryptographic Constants, FIPS 180-4 SHA-512 KAT, RFC 8032 Ed25519ph
Oracle & Conditional Modular Composition Constructor, `curve25519-dalek` Primitives/Gates, &
`bao1x-boot1.img` Handoff ABI (`bao1xBoot0_crypto_kat_ed25519_and_boot1_abi`, `<= std3`):**
1. Full FIPS 180-4 SHA-256 / SHA-512 constants, SHA-512 KAT digest, all 13 `COMBOHASH` constant
   tables (`428` words), MMIO driver, and `COMBOHASH` poll-loop decode + execution in
   `bao1x-boot0.img` (`Boot0CryptoKatAndCombohashVerified`),
2. Full official `v0.10.0` `bao1x-boot1.img` header validity, partition containment, entry
   trampolines, `bao1xBoot0_boot1_handoff_abi`, and `bao1xBoot0_jumpTo_exec`
   (`Boot0Boot1HandoffAbiVerified`),
3. All 4 burned-in Ed25519 root keys verified valid, canonical, non-small-order Curve25519 points
   satisfying `rfc8032Ed25519phStrictOracle.validPubkey` and `rfc8032Ed25519phOracle.validPubkey`,
4. **Conditional Phase-2B RFC 8032 Modular Composition Constructor:** given a concrete
   `ValidateImageRun` `hRun` and the 3 hardware-faithful leaf obligations (164-byte
   `Option<EdwardsPoint>` sret at `PC_VERIFYING_KEY_NEW`, full 192-byte `MemHasVerifyingKey` at
   `PC_VERIFY_PREHASHED`/`PC_VERIFY_STRICT`, `NormalReturnSteps`, prefix-faithful
   `Sha512HasherHolds`, and `CombohashPrehashedConsistent`/`CombohashStrictConsistent`),
   assembles `SigCheckRunContract env rfc8032Ed25519phOracle hRun`,
5. Full Curve25519 `.rodata` (`ONE`/`EDWARDS_D`/`EDWARDS_D2`/`SQRT_M1`/`BASEPOINT`/`edL`/`R`/`RR`),
   self-sig header/point validity, `is_small_order` 3-doubling call-graph cert, and all 4 Ed25519
   machine-code gate theorems (`scalar_highbit_check_exact`, `verify_prehashed_gates`,
   `verify_strict_gates`, `verify_raw_domain_and_combohash`) (`Boot0Ed25519RodataAndGatesVerified`),
6. Phase-2B Ed25519 machine-code proofs & zero-cryptographic-assumption RFC 8032 finale bundle
   (`Phase2BEd25519Verified env`: zero-assumption `mul`, `pow22501`, `is_small_order`,
   `scalar_naf5`, `naf_table5_from`, `decompress`, 256-iter Straus + `compress`,
   `scalar29_montgomery_mul` mod `edL`, `InternalSignature::try_from`, hardware `COMBOHASH`
   SHA-256/SHA-512/`Sha512::finalize` drivers, full 837-insn `verify_raw`,
   zero-cryptographic-assumption `SigCheckRunContract`, and `rust_entry` RFC 8032 end-to-end boot
   security; caller-bridged `square`; and `p25519_prime`, `edPointAdd_assoc`,
   `strausVerifyPrehashed/PrehashedStrict/Strict`). -/
theorem bao1xBoot0_crypto_kat_ed25519_and_boot1_abi (env : MmioEnv 32) :
    Boot0CryptoKatEd25519AndBoot1Abi env := by
  refine ⟨⟨bao1xBoot0_sha256_constants_match_fips180_4,
           bao1xBoot0_sha512_constants_match_fips180_4,
           bao1xBoot0_sha512_kat_matches_fips180_4,
           bao1xBoot0_all_13_combohash_tables_exact,
           bao1xBoot0_combohash_init_mmio env,
           bao1xBoot0_combohash_ifstart_mmio env,
           bao1xBoot0_combohash_sha256_trigger_mmio env,
           bao1xBoot0_combohash_sha512_setup env,
           bao1xBoot0_combohash_sha512_trigger_mmio env,
           bao1xBoot0_combohash_post_poll_clear_ifstart env,
           bao1xBoot0_combohash_poll_loops_exact,
           (fun site => match site with
             | ⟨0, _⟩ => bao1xBoot0_combohash_poll_loops_exec env ⟨0, by decide⟩
             | ⟨1, _⟩ => bao1xBoot0_combohash_poll_loops_exec env ⟨1, by decide⟩
             | ⟨2, _⟩ => bao1xBoot0_combohash_poll_loops_exec env ⟨2, by decide⟩)⟩,
          ⟨bao1xBoot0_boot1_handoff_abi, bao1xBoot0_jumpTo_exec env⟩,
          fun k => by
            obtain ⟨_, _, _, _, _, _, hStrict⟩ := bao1xBoot0_pubkeys_valid_ed25519 k
            exact ⟨hStrict, rfc8032Ed25519phStrictOracle_refines_validPubkey _ hStrict⟩,
          fun hRun hFrom hPh hSt =>
            sigCheckCallContract_mk_rfc8032 hRun
              (fun pk => ∃ A : ExtPoint, edPointDecode (bv256ToLEBytes pk) = some A)
              (fun pk sig payload =>
                ed25519phVerifySpec (bv256ToLEBytes pk) (bv512ToLEBytes sig) [] payload)
              (fun pk sig msg =>
                ed25519VerifyStrictSpec (bv256ToLEBytes pk) (bv512ToLEBytes sig) msg)
              hFrom hPh hSt,
          ⟨bao1xBoot0_ed25519_rodata_exact,
           bao1xBoot0_self_sig_header_and_points_valid,
           bao1xBoot0_is_small_order_calls_exact,
           bao1xBoot0_scalar_highbit_check_exact env,
           bao1xBoot0_verify_prehashed_gates env,
           bao1xBoot0_verify_strict_gates env,
           bao1xBoot0_verify_raw_domain_and_combohash env⟩,
          ⟨bao1xBoot0_fe2625_mul_mod_p25519 env,
           bao1xBoot0_fe2625_square_mod_p25519 env,
           bao1xBoot0_fe2625_pow22501_correct env,
           bao1xBoot0_ed_is_small_order_zeroAssump env,
           bao1xBoot0_scalar_naf5_canonical env,
           bao1xBoot0_naf_table5_from_zeroAssump env,
           p25519_prime,
           fun hP hQ hR => edPointAdd_assoc hP hQ hR,
           ed25519_straus_implies_verify_prehashed,
           ed25519_straus_implies_verify_strict,
           ⟨bao1xBoot0_decompress_correct env,
            bao1xBoot0_verify_raw_straus_compress_zeroAssump env,
            bao1xBoot0_scalar29_montgomery_mul_mod_L env,
            bao1xBoot0_internalSignature_tryFrom_correct env,
            ed25519_straus_implies_verify_prehashed_strict⟩,
           ⟨bao1xBoot0_combohash_sha256_compress_block_correct env,
            bao1xBoot0_combohash_sha512_compress_blocks_correct env,
            bao1xBoot0_sha512_finalize_correct env,
            bao1xBoot0_verify_raw_correct env,
            fun hLive => bao1xBoot0_sigCheckRunContract_rfc8032_zeroAssump hLive,
            fun hLive => bao1xBoot0_rustEntry_rfc8032_endToEnd hLive⟩⟩⟩

/-- Full statement of Headline Theorem 4 (`bao1xBoot0_endToEnd_nonvacuity_witness`). -/
@[expose] def Boot0EndToEndNonVacuityWitness : Prop :=
  Bao1xMmioMemLayout boot0ConcreteDmem ∧
  SramMapped boot0ConcreteDmem ∧
  DuartReadyLiveness boot0ConcreteEnv ∧
  Timer0PendingLiveness boot0ConcreteEnv ∧
  (∀ t : Nat, boot0ConcreteEnv.mmioRead t (HW_SYSCTRL_BASE + 0x010#32) 32 &&& 1#32 = 1#32) ∧
  CombohashDoneLiveness boot0ConcreteEnv ∧
  (∃ stStart, Boot0Steps boot0ConcreteEnv 2 boot0ConcreteInitState stStart ∧
    stStart.mach.pc = pc64 PC_START) ∧
  (∃ n stRust, Boot0Steps boot0ConcreteEnv n boot0ConcreteInitState stRust ∧
    stRust.mach.pc = pc64 PC_RUST_ENTRY ∧
    stRust.mach.data.regs.get .sp = 0x611f_fffc#32 ∧
    stRust.mach.data.csrs.mtvec = PC_ABORT) ∧
  (∃ stBoot1, Boot0Steps boot0ConcreteEnv 8 boot0ConcreteJumpState stBoot1 ∧
    JumpedToBoot1 stBoot1 BOOT1_START) ∧
  TrappedInBoot0 boot0ConcreteEnv boot0ConcreteTrapState ∧
  (∀ k : Fin 4,
    ∃ dmemVk : Mem 32,
      MemHasVerifyingKey dmemVk 0x611f_0000#32 (bao1xBoot0Pubkeys k).pk ∧
      rfc8032Ed25519phStrictOracle.validPubkey (bao1xBoot0Pubkeys k).pk) ∧
  (∃ nCu stCu, Boot0Steps boot0ConcreteEnv nCu boot0ConcreteInitState stCu ∧
    stCu.mach.pc = pc64 0x6000_2c18#32 ∧ RrcSecModeInit stCu.mmioLog ∧
    CoreUserBoot0Init stCu.mmioLog) ∧
  (Boot0PolicyExecution boot0ConcreteEnv rfc8032Ed25519phStrictOracle boot0ConcreteDmem 0#32
    boot0ConcreteTrapState ∧
    (TrappedInBoot0 boot0ConcreteEnv boot0ConcreteTrapState ∨
      ∃ target hdr k, JumpedToBoot1 boot0ConcreteTrapState target ∧
        ImageAcceptedUnderKey rfc8032Ed25519phStrictOracle boot0ConcreteDmem target hdr k ∧
        ((k = DEVELOPER_KEY_SLOT ∨ (0#32 : BitVec 32) ≠ 0#32) →
          SecretsWipedSpec boot0ConcreteTrapState.mmioLog))) ∧
  ((∃ (log : List (MmioEvent 32)) (dmem : Mem 32),
      Sha512HasherHolds log dmem 0x611f_0000#32 []) ∧
   (∃ (log : List (MmioEvent 32)) (dmem : Mem 32),
      Sha512HasherHolds log dmem 0x611f_0000#32 (List.replicate 128 0x61)) ∧
   combohashPrefixWrites (0x61 :: List.replicate 127 0) ≠
     combohashPrefixWrites (0x62 :: List.replicate 127 0) ∧
   (∃ seg : List (MmioEvent 32), CombohashDigestSegment seg (sha512Pad []) [])) ∧
  (rfc8032Ed25519phStrictOracle.validPubkey rfc8032DemoPk ∧
   rfc8032Ed25519phStrictOracle.sigAccepted rfc8032DemoPk rfc8032DemoSig
     BOOT1_START 0#32 0#32 boot0ConcreteDmem ∧
   rfc8032Ed25519phOracle.validPubkey rfc8032DemoPk ∧
   rfc8032Ed25519phOracle.sigAccepted rfc8032DemoPk rfc8032DemoSig
     BOOT1_START 0#32 0#32 boot0ConcreteDmem ∧
   (∃ dmemVk : Mem 32, MemHasVerifyingKey dmemVk 0x611f_0000#32 rfc8032DemoPk)) ∧
  (∀ (cfg : Boot0SecConfig) (hdr : SigBlockHeader) (spVal sretPtr retPc : BitVec 32)
     (dmem0 : Mem 32) (st0 stRet : MmioState 32)
     (hRun : ValidateImageRun boot0ConcreteEnv cfg hdr spVal sretPtr retPc dmem0 st0 stRet),
     SigCheckRunContract boot0ConcreteEnv acceptAllSigOracle hRun) ∧
  (let blk256 := List.replicate 64 (0x61 : UInt8)
   let msg512 := List.replicate 640 (0x42 : UInt8)
   let pay1 : List UInt8 := [0x61, 0x62, 0x63]
   let pay2 : List UInt8 := List.replicate 115 (0x42 : UInt8)
   (∃ env st k st' pfx, CombohashDriver.CombohashDoneLiveness env ∧ Boot0Steps env k st st' ∧
     st'.mmioLog = pfx ++ st.mmioLog ∧
     HasOrderedMmio pfx (CombohashDriver.combohashSha256BlockWrites blk256) ∧
     Bao1xMmioMemLayout st'.mach.data.dmem) ∧
   (∃ env st k st' pfx, CombohashDriver.CombohashDoneLiveness env ∧ Boot0Steps env k st st' ∧
     st'.mmioLog = pfx ++ st.mmioLog ∧
     HasOrderedMmio pfx (CombohashDriver.combohashPrefixWrites msg512) ∧
     Bao1xMmioMemLayout st'.mach.data.dmem) ∧
   (∃ env st k st' pfx, CombohashDriver.CombohashDoneLiveness env ∧ Boot0Steps env k st st' ∧
     st'.mmioLog = pfx ++ st.mmioLog ∧
     HasOrderedMmio pfx (CombohashDriver.combohashBlockStreamWrites ((sha512Pad pay1).drop 0)) ∧
     HasOrderedMmio pfx (CombohashDriver.combohashDigestReadEvents (sha512 pay1)) ∧
     CombohashDriver.MemBytesAt st'.mach.data.dmem (SRAM_BASE + 472#32) (sha512 pay1) ∧
     Bao1xMmioMemLayout st'.mach.data.dmem) ∧
   (∃ env st k st' pfx, CombohashDriver.CombohashDoneLiveness env ∧ Boot0Steps env k st st' ∧
     st'.mmioLog = pfx ++ st.mmioLog ∧
     HasOrderedMmio pfx (CombohashDriver.combohashBlockStreamWrites ((sha512Pad pay2).drop 0)) ∧
     HasOrderedMmio pfx (CombohashDriver.combohashDigestReadEvents (sha512 pay2)) ∧
     CombohashDriver.MemBytesAt st'.mach.data.dmem (SRAM_BASE + 472#32) (sha512 pay2) ∧
     Bao1xMmioMemLayout st'.mach.data.dmem)) ∧
  (∃ env : MmioEnv 32,
    CombohashDriver.CombohashDoneLiveness env ∧
    Nonempty (VerifyRawContract env) ∧
    Nonempty (OuterWrapperContracts env) ∧
    (∀ pfxAfter pfx1 : List (MmioEvent 32),
      let pfx2 := pfxAfter ++ [MmioEvent.write CombohashDriver.COMBOHASH_SFR_OPT2 4#32 32] ++ pfx1
      ((1 ≤ countOpt2Ifstart pfx1 ∨ 1 ≤ countOpt2Ifstart pfxAfter) →
        2 ≤ countOpt2Ifstart pfx2 ∧
        ¬(pfx2 = [] ∨ (countOpt2Ifstart pfx2 = 1 ∧ countDigestReads pfx2 = 32)) ∧
        ¬(pfx2 = [] ∨ (countOpt2Ifstart pfx2 = 1 ∧ countDigestReads pfx2 = 16))) ∧
      ((countDigestReads pfx1 = 0 ∧
        (countDigestReads pfxAfter = 0 ∨ countDigestReads pfxAfter = 8)) →
        ¬(pfx2 = [] ∨ (countOpt2Ifstart pfx2 = 1 ∧ countDigestReads pfx2 = 32)) ∧
        ¬(pfx2 = [] ∨ (countOpt2Ifstart pfx2 = 1 ∧ countDigestReads pfx2 = 16)))))

/-- **HEADLINE THEOREM 4 — Concrete Non-Vacuity Witness
(`bao1xBoot0_endToEnd_nonvacuity_witness`, `<= std3`):**
Proves unconditionally (zero uninstantiated hypotheses!) concrete inhabitation of the memory
layout, liveness predicates, reset trampolines, `0x6000_0000 → CoreUser` early-init segment,
`jump_to` handoff, `die_no_std` trap, `Boot0PolicyExecution.trapped`, prefix-faithful
`Sha512HasherHolds` / `CombohashDigestSegment`, full 192-byte `MemHasVerifyingKey` for all 4
burned-in root keys, and a real valid strict RFC 8032 Ed25519ph signature:
1. `Bao1xMmioMemLayout boot0ConcreteDmem ∧ SramMapped boot0ConcreteDmem`,
2. All 4 hardware liveness predicates (`DuartReadyLiveness`, `Timer0PendingLiveness`, PLL lock,
   `CombohashDoneLiveness`) hold on `boot0ConcreteEnv`,
3. Concrete `Boot0Steps` from `0x6000_0000` (`boot0ConcreteInitState`) reaches `PC_START` in `2`
   steps and `PC_RUST_ENTRY` (`0x6000_2bc2`) with `sp = 0x611f_fffc` and `mtvec = PC_ABORT`,
4. Concrete `8`-step `Boot0Steps` from `boot0ConcreteJumpState` (`0x6000_6a54`) enters
   `JumpedToBoot1 stBoot1 BOOT1_START` (`pc32 = BOOT1_START`, `a0 = KERNEL_START`, `a1 = 0`),
5. `TrappedInBoot0 boot0ConcreteEnv boot0ConcreteTrapState` (`0x6000_5e60`),
6. All 4 burned-in pubkeys satisfy full 192-byte `MemHasVerifyingKey` AND
   `rfc8032Ed25519phStrictOracle.validPubkey`,
7. Zero-gap `0x6000_0000 → 0x6000_2c18` early-init execution (`bao1xBoot0_entry_to_coreUser`
   establishing `RrcSecModeInit ∧ CoreUserBoot0Init` with zero glue hypotheses),
8. Concrete inhabitation of `Boot0PolicyExecution` via its 0-step `.trapped` constructor on
   `boot0ConcreteTrapState` (multi-function `ValidateImageRun` / `EarlyInitGlueRun` /
   `RustEntryBootRun` / `.booted` run records are not existentially instantiated here — only the
   individual entry, early-init-to-`CoreUser`, `jump_to`, and trap segments above are concretely
   executed), prefix-faithful `Sha512HasherHolds` (`[]` & `128` B + prefix sensitivity
   `0x61 ≠ 0x62` + `CombohashDigestSegment`), real strict RFC 8032 Ed25519ph valid signature
   (`rfc8032_strict_sig_nonvacuous`), the parametric implication
   `∀ hRun, SigCheckRunContract boot0ConcreteEnv acceptAllSigOracle hRun` (using
   `acceptAllSigOracle`, distinct from `rfc8032Ed25519phOracle`), concrete `COMBOHASH` SHA-256 /
   SHA-512 / `Sha512::finalize` driver witnesses (`bao1xBoot0_combohash_drivers_nonvacuous`), and
   concrete inhabitation of full `OuterWrapperContracts env`
   (`outerWrapperContracts_concrete_nonvacuous`). -/
theorem bao1xBoot0_endToEnd_nonvacuity_witness :
    Boot0EndToEndNonVacuityWitness := by
  have hDuart : DuartReadyLiveness boot0ConcreteEnv := fun _ =>
    ⟨0, by unfold boot0ConcreteEnv; dsimp only; decide⟩
  have hTimer : Timer0PendingLiveness boot0ConcreteEnv := fun _ =>
    ⟨0, by unfold boot0ConcreteEnv; dsimp only; decide⟩
  have hPll : ∀ t : Nat,
      boot0ConcreteEnv.mmioRead t (HW_SYSCTRL_BASE + 0x010#32) 32 &&& 1#32 = 1#32 :=
    fun _ => by unfold boot0ConcreteEnv; dsimp only; decide
  have hHash : CombohashDoneLiveness boot0ConcreteEnv := fun _ =>
    ⟨0, by unfold boot0ConcreteEnv; dsimp only; decide⟩
  obtain ⟨⟨stStart, hS2, hPcS, _, _⟩, ⟨nR, stRust, hSR, hPcR, hSpR, hMtR, _, _, _, _⟩⟩ :=
    bao1xBoot0_entry_trampolines boot0ConcreteEnv boot0ConcreteInitState
      rfl concreteDmem_layout concreteDmem_sramMapped hDuart
  obtain ⟨nCu, stCu, hSCu, hPcCu, _, _, _, hRrcCu, hCuCu⟩ :=
    bao1xBoot0_entry_to_coreUser boot0ConcreteEnv boot0ConcreteInitState
      hDuart rfl concreteDmem_layout concreteDmem_sramMapped
  have hPolExec : Boot0PolicyExecution boot0ConcreteEnv rfc8032Ed25519phStrictOracle
      boot0ConcreteDmem 0#32 boot0ConcreteTrapState :=
    Boot0PolicyExecution.trapped boot0ConcreteTrapState
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  let tag0 := (bao1xBoot0Pubkeys ⟨0, by decide⟩).tag
  obtain ⟨stBoot1, hJmp, hJumped, _⟩ :=
    bao1xBoot0_jumpTo_exec boot0ConcreteEnv boot0ConcreteJumpState BOOT1_START tag0
      (Or.inl rfl) rfl concreteDmem_layout
      (by dsimp only [boot0ConcreteJumpState]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
      (by dsimp only [boot0ConcreteJumpState]; exact RegFile.get_set_same _ (by decide) _)
  exact ⟨concreteDmem_layout, concreteDmem_sramMapped, hDuart, hTimer, hPll, hHash,
    ⟨stStart, hS2, hPcS⟩, ⟨nR, stRust, hSR, hPcR, hSpR, hMtR⟩,
    ⟨stBoot1, hJmp, hJumped⟩,
    bao1xBoot0_rustEntry_die_trapped boot0ConcreteEnv boot0ConcreteTrapState
      (Or.inr (Or.inl rfl)),
    memHasVerifyingKey_nonvacuous_boot0_pubkeys 0x611f_0000#32,
    ⟨nCu, stCu, hSCu, hPcCu, hRrcCu, hCuCu⟩,
    ⟨hPolExec, bao1xBoot0_policy_dichotomy boot0ConcreteEnv rfc8032Ed25519phStrictOracle
      boot0ConcreteDmem 0#32 boot0ConcreteTrapState hPolExec⟩,
    sha512HasherHolds_nonvacuous_prefix,
    rfc8032_strict_sig_nonvacuous boot0ConcreteDmem,
    fun _ _ _ _ _ _ _ _ hRun => sigCheckCallContract_nonvacuous_acceptAll boot0ConcreteEnv hRun,
    bao1xBoot0_combohash_drivers_nonvacuous,
    outerWrapperContracts_concrete_nonvacuous⟩

/-! ## 4. Unified Official `v0.10.0` Top-Level Verification Theorem (`<= std3`) -/

/-- Exact `v0.10.0` (`5397e1b48`) `bao1x-boot0.img` size + BOTH kernel-proved `baobit` SHA-512
digests (`boot0 partition` 128 KiB and `boot0 code only` `[0x300..93296]`). -/
@[expose] def Boot0V0100Sha512Certified : Prop :=
  bao1xBoot0Bytes.size = 93296 ∧
  sha512 bao1xBoot0PartitionBytes = hexToBytes64 boot0V0100PartitionSha512Hex ∧
  sha512 bao1xBoot0CodeOnlyBytes = hexToBytes64 boot0V0100CodeOnlySha512Hex ∧
  boot0V0100BaobitCommit = "441559d7e1984623ec0a52f60f90240c740b6c41"

/-- **UNIFIED TOP-LEVEL THEOREM — Official `v0.10.0` `bao1x-boot0.img` End-to-End Verification
with Kernel-Checked `baobit` SHA-512 Hashes (`bao1xBoot0_v0100_verified_endToEnd`, `<= std3`):**
Asserts the COMPLETE, UNTRUNCATED conjunction of all 5 verified pillars directly over the exact
`93,296`-byte `bao1xBoot0Bytes` embedded binary (every bullet corresponds 1-to-1 to a full
conjunct with zero dropped sub-theorems):
1. **`Boot0V0100Sha512Certified`** — Exact `v0.10.0` (`5397e1b48`, `baobit`
   `441559d7e1984623ec0a52f60f90240c740b6c41`) size (`93,296` B) + BOTH kernel-checked SHA-512
   digests (`boot0 partition` `a0680a73...47c70fa01` and `boot0 code only` `563802e7...4c2b4dee2`),
2. **`Boot0SiliconResetCaveatsEarlyInit env`** — Full Headline 1: silicon POR reset →
   `0x6000_0000`, full in-netlist M1 peripherals (`CoreUser`, `IrqArray13`, `CramsocTimer`,
   `BothAdaptersHwInv`, `CsrBridgeHwInv`) + 5-channel M0 `p_axi_*` pins & write+read handshakes,
   3-aperture AXI4 routing & `Kraken ↔ VexRiscv` decoder agreement, `AuditCaveats` discharge,
   7-block `EarlyInitComplete`, and `abort` / `_resume_context` / all `20` `die_no_std` traps,
3. **`Boot0NonCryptoSecurityEndToEnd env oracle`** — Full Headline 2: whole-binary CFG non-escape
   (`PC_JUMP_TO_JR = 0x6000_6a68` sole exit), policy dichotomy, standalone `validate_image` &
   `erase_secrets` soundness (`SecretsWipedStrongSpec`), and end-to-end `rust_entry` boot handoff /
   developer-key wipe / rejection trap (parameterized over `(oracle : SigCheckOracle)` and
   trace-specific `SigCheckRunContract`),
4. **`Boot0CryptoKatEd25519AndBoot1Abi env`** — Full Headline 3: full FIPS 180-4 SHA-256/512
   constants & KAT, all 13 `COMBOHASH` tables + MMIO driver + poll-loop exec, full `bao1x-boot1.img`
   handoff ABI + `jump_to`, all 4 burned-in Curve25519 root keys, conditional
   `sigCheckCallContract_mk_rfc8032`, full `.rodata` + self-sig + all 4 Ed25519 machine-code gates
   + `is_small_order` call-graph,
   and `Phase2BEd25519Verified env` (incl. zero-assumption `mul`, `pow22501`, `is_small_order`,
   `scalar_naf5`, `naf_table5_from`, `decompress`, Straus + `compress`, `scalar29_montgomery_mul`
   mod `edL`, `InternalSignature::try_from`, hardware `COMBOHASH` drivers, full 837-insn
   `verify_raw`, zero-cryptographic-assumption `SigCheckRunContract`, `rust_entry` RFC 8032
   end-to-end boot security, caller-bridged `square`, and RFC 8032 Straus finale),
5. **`Boot0EndToEndNonVacuityWitness`** — Full Headline 4: unconditional concrete `Boot0Steps`
   executions (`0x6000_0000 → PC_START / PC_RUST_ENTRY → CoreUser`, `jump_to → JumpedToBoot1`,
   `die_no_std → TrappedInBoot0`), `Boot0PolicyExecution.trapped`, prefix-faithful
   `Sha512HasherHolds`, 192-byte `MemHasVerifyingKey` for all 4 root keys, real strict RFC 8032
   Ed25519ph signature witness, parametric `∀ hRun, SigCheckRunContract ... acceptAllSigOracle`,
   concrete `COMBOHASH` driver witnesses, and full `OuterWrapperContracts env` non-vacuity. -/
theorem bao1xBoot0_v0100_verified_endToEnd
    (env : MmioEnv 32) (oracle : SigCheckOracle) :
    Boot0V0100Sha512Certified ∧
    Boot0SiliconResetCaveatsEarlyInit env ∧
    Boot0NonCryptoSecurityEndToEnd env oracle ∧
    Boot0CryptoKatEd25519AndBoot1Abi env ∧
    Boot0EndToEndNonVacuityWitness :=
  ⟨⟨bao1xBoot0Bytes_size,
    bao1xBoot0_v0100_partition_sha512_exact,
    bao1xBoot0_v0100_codeOnly_sha512_exact,
    rfl⟩,
   bao1xBoot0_silicon_reset_caveats_and_earlyInit env,
   bao1xBoot0_noncrypto_boot_security_endToEnd env oracle,
   bao1xBoot0_crypto_kat_ed25519_and_boot1_abi env,
   bao1xBoot0_endToEnd_nonvacuity_witness⟩

/-! ## 5. Axiom Hygiene Audit (`<= std3`: strictly `[propext, Classical.choice, Quot.sound]`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_v0100_verified_endToEnd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_v0100_verified_endToEnd

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_silicon_reset_caveats_and_earlyInit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_silicon_reset_caveats_and_earlyInit

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_noncrypto_boot_security_endToEnd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_noncrypto_boot_security_endToEnd

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_crypto_kat_ed25519_and_boot1_abi'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_crypto_kat_ed25519_and_boot1_abi

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_endToEnd_nonvacuity_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_endToEnd_nonvacuity_witness

end -- public section

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
