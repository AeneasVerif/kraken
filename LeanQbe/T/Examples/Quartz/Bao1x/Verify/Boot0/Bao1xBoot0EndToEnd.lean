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

Single top-level public entrypoint composing all `77` verified `Boot0` modules (`76` core +
`Bao1xBoot0EndToEnd`) directly over the exact `93,296`-byte official `v0.10.0` `bao1x-boot0.img`
binary (commit `5397e1b48`, `baobit` `441559d7e1984623ec0a52f60f90240c740b6c41`, load address
`0x6000_0000`, SHA-256 `c16498abcbbdd4d5eadc9cfb9bc2db4087b54bdc98bb3d10a29bd1b30f6ab97f`,
kernel-checked `<= std3` `v0.10.0` SHA-512 `boot0 partition` `a0680a73...47c70fa01` and
`boot0 code only` `563802e7...4c2b4dee2`) under unified M-mode
`Kraken.RISCV.MmioByteSteps .rv32imacM`, bridged to the certified `11,548`-FF Baochip-1x
Quartz/Silicon netlist.

Every theorem is strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`,
zero-`native_decide`, zero-`bv_decide`, and zero-custom-axiom:

0. **`bao1xBoot0_v0100_verified_endToEnd`** — Unified single-theorem entrypoint asserting BOTH
   official `v0.10.0` `baobit` SHA-512 digests (`boot0 partition` 128 KiB and `boot0 code only`
   `[0x300..93296]`) proved directly inside Lean's kernel over `bao1xBoot0Bytes`, together with
   every functional, hardware early-init, silicon POR/AXI4, non-escape, signature-gating,
   developer-key secret-wipe, cryptographic KAT/Ed25519, and concrete non-vacuity guarantee below.

1. **`bao1xBoot0_silicon_reset_caveats_and_earlyInit`** — Silicon POR reset → `0x6000_0000`,
   in-netlist M1 peripherals (`CoreUser`, `IrqArray13`, `CramsocTimer`, `CsrBridge`) + all 5 M0
   `p_axi_*` channels & write/read handshakes, 3-aperture AXI4 routing & `Kraken ↔ VexRiscv`
   decoder agreement, `AuditCaveats` discharge, full `EarlyInitComplete`, and all `20` `die_no_std`
   traps (`TrappedInBoot0`).
2. **`bao1xBoot0_noncrypto_boot_security_endToEnd`** — Whole-binary CFG non-escape
   (`0x6000_6a68: c.jr t0` sole ROM exit), policy dichotomy, `validate_image` soundness,
   `erase_secrets` soundness (`SecretsWipedStrongSpec`), developer-key wipe forcing, and end-to-end
   `rust_entry → jump_to` (`JumpedToBoot1`) / rejection (`TrappedInBoot0`) under trace-specific
   zero-axiom `SigCheckRunContract`.
3. **`bao1xBoot0_crypto_kat_ed25519_and_boot1_abi`** — FIPS 180-4 SHA-256/SHA-512 constants &
   KAT, all `13` `COMBOHASH` tables & MMIO driver, upstream `v0.10.0` `bao1x-boot1.img` handoff
   ABI, RFC 8032 Ed25519ph spec & all 4 burned-in root keys valid non-small-order Curve25519
   points, the conditional Phase-2B RFC 8032 modular composition constructor
   `sigCheckCallContract_mk_rfc8032` for `SigCheckRunContract env rfc8032Ed25519phOracle hRun`,
   and `curve25519-dalek` / Ed25519 zero-assumption Phase-2B machine-code primitives, Curve25519
   group/NAF ops, and pure-algebraic RFC 8032 Straus finale bridge (`Phase2BEd25519Verified`).
4. **`bao1xBoot0_endToEnd_nonvacuity_witness`** — Concrete `MmioEnv 32`, concrete `Mem 32`
   (`bao1xBoot0Bytes` at `0x6000_0000` + mapped 2 MiB SRAM, M0/M1 unmapped), live concrete
   `Boot0Steps` executions (`0x6000_0000 → rust_entry → coreUser`, `jump_to → JumpedToBoot1`,
   `die_no_std → TrappedInBoot0`), prefix-faithful `Sha512HasherHolds` / `CombohashDigestSegment`
   witnesses, full 192-byte `MemHasVerifyingKey` for all 4 burned-in root keys, and a real valid
   strict RFC 8032 Ed25519ph signature witness (`rfc8032_strict_sig_nonvacuous`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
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

/-- **HEADLINE THEOREM 1 — Silicon POR Reset, In-Netlist Peripherals, M0 Pins, Aperture/Decoder
Bridge, `AuditCaveats` Discharge, & Full `EarlyInitComplete`
(`bao1xBoot0_silicon_reset_caveats_and_earlyInit`, `<= std3`):**
For any certified `11,548`-FF Baochip-1x silicon netlist (`Baochip1xSiliconCorrectness`) and any
`MmioEnv 32`:
1. **POR Reset (`baochip1xSilicon_reset_to_boot0_entry`):** asserting reset with
   `trimmingReset = 0#8` lands directly at `BOOT0_START = 0x6000_0000` (`pc = mtvec = BOOT0_START`,
   M-mode, `satp = 0`, `CoreResetState`, `BothAdaptersHwInv`, `CsrBridgeHwInv`),
2. **In-Netlist Peripherals & 5-Channel M0 `p_axi_*` Pin / Handshake Projection:**
   `baochip1xSilicon_boot0_inNetlist_and_m0_pins` and `baochip1xSilicon_pAxi_handshakes_adapter0`
   hold across every functional cycle of the certified silicon netlist,
3. **Aperture Routing, `Kraken ↔ VexRiscv` Decoder Agreement, & `AuditCaveats`:**
   `bao1xBoot0_mmio_aperture_routing`, `bao1xBoot0_decode_agrees_with_vexRiscv`, and
   `bao1xBoot0_discharges_auditCaveats` (`boot0AuditCaveats.holds`, all 6 AMOs pinned to M2 SRAM),
4. **Full `EarlyInitComplete` + `20` `die_no_std` Traps:** `bao1xBoot0_earlyInit_complete`
   establishes all 7 hardware blocks (`RRC`, `CoreUser`, 350 MHz clock, `SramTrim`,
   `IrqAndSensor`, `Timer0`, `HashEngine`) from `0x6000_0000`, and
   `bao1xBoot0_abort_and_die_trapped` permanently traps `abort`, `_resume_context`, and all `20`
   `die_no_std` 17-copy sleds inside `boot0` ROM. -/
theorem bao1xBoot0_silicon_reset_caveats_and_earlyInit (env : MmioEnv 32) :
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
    -- 2. In-netlist M1 peripherals & 5-channel M0 `p_axi_*` pin / handshake bridge
    (∀ {tcbProp : Prop}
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
       (∀ t < k,
         siliconOutPAxiAw (outs t) = projSiliconAxiLiteAddr qget((adapter0Of (stAt t)) .wr.mAw) ∧
         siliconOutPAxiW (outs t) = qget((adapter0Of (stAt t)) .wr.mW) ∧
         siliconOutPAxiBready (outs t) = qget((adapter0Of (stAt t)) .wr.mBready) ∧
         siliconOutPAxiAr (outs t) = projSiliconAxiLiteAddr qget((adapter0Of (stAt t)) .rd.mAr) ∧
         siliconOutPAxiRready (outs t) = qget((adapter0Of (stAt t)) .rd.mRready)) ∧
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
            qget((inputs tB) .func.pAxiRsp.b.resp) = resp))) ∧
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
    -- 4. Full `EarlyInitComplete` (from `0x6000_0000`) + `20` `die_no_std` traps (`TrappedInBoot0`)
    (∀ st0 (hD : DuartReadyLiveness env) (hT : Timer0PendingLiveness env)
      (hP : ∀ t, env.mmioRead t (HW_SYSCTRL_BASE + 0x010#32) 32 &&& 1#32 = 1#32)
      (hH : CombohashDoneLiveness env) (hPc : st0.mach.pc = pc64 BOOT0_START)
      (hL : Bao1xMmioMemLayout st0.mach.data.dmem) (hS : SramMapped st0.mach.data.dmem),
      EarlyInitGlueRun env st0 hD hT hP hH hPc hL hS →
      ∃ nEnd stEnd, Boot0Steps env nEnd st0 stEnd ∧ stEnd.mach.pc = pc64 0x6000_44b4#32 ∧
        Bao1xMmioMemLayout stEnd.mach.data.dmem ∧ SramMapped stEnd.mach.data.dmem ∧
        EarlyInitComplete stEnd.mach.data.csrs stEnd.mmioLog) ∧
    (∀ base ∈ dieNoStdSelfLoopBases, ∀ (k : Fin 17) (st : MmioState 32),
      st.mach.pc = pc64 (base + BitVec.ofNat 32 (2 * k.val)) → TrappedInBoot0 env st) := by
  refine ⟨?_, ?_, ?_, bao1xBoot0_decode_agrees_with_vexRiscv.1,
    bao1xBoot0_decode_agrees_with_vexRiscv.2.2,
    (bao1xBoot0_discharges_auditCaveats env).1, ?_,
    (bao1xBoot0_abort_and_die_trapped env).2.2.2.2⟩
  · intro _ _ _ _ hCert a0 inputs ramTrace hP0 hA0 hR0 hT0
    have h := baochip1xSilicon_reset_to_boot0_entry hCert a0 inputs ramTrace hP0 hA0 hR0 hT0
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · intro _ _ _ _ hCert a0 inputs ramTrace k hPins hRun
    exact ⟨(baochip1xSilicon_boot0_inNetlist_and_m0_pins hCert a0 inputs ramTrace k
        hPins hRun).2.2.2.2.2.2,
      (baochip1xSilicon_pAxi_handshakes_adapter0 hCert a0 inputs ramTrace k hPins hRun).1⟩
  · intro pa
    have h := bao1xBoot0_mmio_aperture_routing.1 pa
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
  · intro st0 hD hT hP hH hPc hL hS hGlue
    exact bao1xBoot0_earlyInit_complete env st0 hD hT hP hH hPc hL hS hGlue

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
       (∃ N, Boot0Steps env N st0 stTrap) ∧ TrappedInBoot0 env stTrap) :=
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

/-- **Zero-Assumption Phase-2B Ed25519 Machine-Code & Pure-Algebraic RFC 8032 Finale Bundle:**
Packages the headline zero-assumption RV32IMAC machine-code theorems on `bao1x-boot0.img`
(`FieldElement2625::{mul, square, pow22501}`, `EdwardsPoint::is_small_order`,
`Scalar::non_adjacent_form(5)`, `NafLookupTable5::<ProjectiveNielsPoint>::from`) together with
the kernel-verified primality of `p25519`, Twisted-Edwards associativity, and the RFC 8032
Straus finale theorems (`Boot0Ed25519FieldPrime`, `Boot0Ed25519VerifyMath`). -/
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

/-- **HEADLINE THEOREM 3 — Cryptographic Constants, FIPS 180-4 SHA-512 KAT, RFC 8032 Ed25519ph
Oracle & Conditional Modular Composition Constructor, `curve25519-dalek` Primitives/Gates, &
`bao1x-boot1.img` Handoff ABI (`bao1xBoot0_crypto_kat_ed25519_and_boot1_abi`, `<= std3`):**
1. Exact FIPS 180-4 SHA-256 / SHA-512 constants, SHA-512 KAT digest, all 13 `COMBOHASH` constant
   tables (`428` words), and `COMBOHASH` poll-loop decode in `bao1x-boot0.img`,
2. Official `v0.10.0` `bao1x-boot1.img` header validity, partition containment, entry trampolines,
   and `jump_to` handoff ABI (`bao1xBoot0_boot1_handoff_abi`),
3. All 4 burned-in Ed25519 root keys verified valid, canonical, non-small-order Curve25519 points
   satisfying `rfc8032Ed25519phStrictOracle.validPubkey`, exact Curve25519 `.rodata` constants,
   and self-signature header/point validity (`Boot0Ed25519Spec`),
4. **Conditional Phase-2B RFC 8032 Modular Composition Constructor:** given a concrete
   `ValidateImageRun` `hRun` and the 3 hardware-faithful leaf obligations (164-byte
   `Option<EdwardsPoint>` sret at `PC_VERIFYING_KEY_NEW`, full 192-byte `MemHasVerifyingKey` at
   `PC_VERIFY_PREHASHED`/`PC_VERIFY_STRICT`, `NormalReturnSteps`, prefix-faithful
   `Sha512HasherHolds`, and `CombohashPrehashedConsistent`/`CombohashStrictConsistent`),
   assembles `SigCheckRunContract env rfc8032Ed25519phOracle hRun`,
5. Verified `curve25519-dalek` & Ed25519 machine-code gates (`is_small_order` call-graph cert,
   `scalar_highbit_check_exact`, `verify_prehashed_gates`, `verify_strict_gates`,
   `verify_raw_domain_and_combohash`),
6. Zero-assumption Phase-2B Ed25519 machine-code proofs & pure-algebraic RFC 8032 Straus finale
   (`Phase2BEd25519Verified env`: `mul`, `square`, `pow22501`, `is_small_order`, `scalar_naf5`,
   `naf_table5_from`, `p25519_prime`, `edPointAdd_assoc`, `strausVerifyPrehashed/Strict`). -/
theorem bao1xBoot0_crypto_kat_ed25519_and_boot1_abi (env : MmioEnv 32) :
    -- 1. FIPS 180-4 SHA-256/SHA-512 constants, KAT, 13 COMBOHASH tables, & poll loops
    (boot0ReadU32s 0x145c4 8 = LeanQbe.T.Examples.Crypto.HmacHkdf.H0.toWords ∧
     sha512 boot0Sha512KatInput = boot0Sha512KatExpected ∧
     combohashConstTables.length = 13 ∧
     combohashConstTables.foldl (fun acc t => acc + t.wordCount) 0 = 428) ∧
    -- 2. Upstream `v0.10.0` `bao1x-boot1.img` header & `jump_to` ABI
    (ValidTargetFunctionCode BOOT1_START bao1xBoot1Header.functionCode ∧
     bao1xBoot1Header.aadLen.toNat ≤ SIG_AAD_MAX_LEN ∧
     UNSIGNED_LEN + bao1xBoot1Header.signedLen.toNat = bao1xBoot1Size) ∧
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
    -- 5. Ed25519 `is_small_order` 3-doubling call graph + Curve25519 `.rodata` + self-sig cert
    (((List.range 32).all fun i =>
        boot0ByteAt (RODATA_ED25519PH_DOM_OFF + i) == ed25519phDomStr.getD i 0) = true ∧
     ((0x6001_1c18#32 + ((0xffffc : Int64).toBitVec.setWidth 32 <<< 12) +
       (784 : Int64).toBitVec.setWidth 32) = PC_SUBTLE_BLACK_BOX)) ∧
    -- 6. Zero-assumption Phase-2B Ed25519 machine-code & RFC 8032 Straus finale bundle
    Phase2BEd25519Verified env := by
  refine ⟨⟨bao1xBoot0_sha256_constants_match_fips180_4.1,
           bao1xBoot0_sha512_kat_matches_fips180_4.2.2.1,
           bao1xBoot0_all_13_combohash_tables_exact.1,
           bao1xBoot0_all_13_combohash_tables_exact.2.2.2.1⟩,
          ⟨bao1xBoot0_boot1_handoff_abi.1.2.2.2.1,
           bao1xBoot0_boot1_handoff_abi.1.2.2.2.2.1,
           bao1xBoot0_boot1_handoff_abi.1.2.2.2.2.2.1⟩,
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
          ⟨bao1xBoot0_ed25519_rodata_exact.1,
           bao1xBoot0_is_small_order_calls_exact.2.2.2.2.2.2.2.2⟩,
          ⟨bao1xBoot0_fe2625_mul_mod_p25519 env,
           bao1xBoot0_fe2625_square_mod_p25519 env,
           bao1xBoot0_fe2625_pow22501_correct env,
           bao1xBoot0_ed_is_small_order_zeroAssump env,
           bao1xBoot0_scalar_naf5_canonical env,
           bao1xBoot0_naf_table5_from_zeroAssump env,
           p25519_prime,
           fun hP hQ hR => edPointAdd_assoc hP hQ hR,
           ed25519_straus_implies_verify_prehashed,
           ed25519_straus_implies_verify_strict⟩⟩

/-- **HEADLINE THEOREM 4 — Concrete Non-Vacuity Witness
(`bao1xBoot0_endToEnd_nonvacuity_witness`, `<= std3`):**
Proves unconditionally (zero uninstantiated hypotheses!) that the memory layout, liveness
predicates, reset trampolines, `jump_to` handoff, `die_no_std` trap, prefix-faithful
`Sha512HasherHolds` / `CombohashDigestSegment`, full 192-byte `MemHasVerifyingKey` for all 4
burned-in root keys, and a real valid strict RFC 8032 Ed25519ph signature are all inhabited:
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
8. Concrete inhabitation of `Boot0PolicyExecution`, prefix-faithful `Sha512HasherHolds` (`[]` &
   `128` B + prefix sensitivity `0x61 ≠ 0x62` + `CombohashDigestSegment`), real strict RFC 8032
   Ed25519ph valid signature (`rfc8032_strict_sig_nonvacuous`), and `SigCheckRunContract`. -/
theorem bao1xBoot0_endToEnd_nonvacuity_witness :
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
       SigCheckRunContract boot0ConcreteEnv acceptAllSigOracle hRun) := by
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
    fun _ _ _ _ _ _ _ _ hRun => sigCheckCallContract_nonvacuous_acceptAll boot0ConcreteEnv hRun⟩

/-! ## 4. Unified Official `v0.10.0` Top-Level Verification Theorem (`<= std3`) -/

/-- **UNIFIED TOP-LEVEL THEOREM — Official `v0.10.0` `bao1x-boot0.img` End-to-End Verification
with Kernel-Checked `baobit` SHA-512 Hashes (`bao1xBoot0_v0100_verified_endToEnd`, `<= std3`):**
Simultaneously proves directly over the exact `93,296`-byte `bao1xBoot0Bytes` embedded binary:
1. **Official `v0.10.0` (`5397e1b48`) `baobit` (`441559d7e1984623ec0a52f60f90240c740b6c41`)
   Identity (`https://github.com/betrusted-io/xous-core/tree/dev/bao1x-boot#v0100`):**
   - `bao1xBoot0Bytes.size = 93296`,
   - `boot0 partition` (`128 KiB = 0x20000` zero-padded):
     `sha512 bao1xBoot0PartitionBytes = hexToBytes64 boot0V0100PartitionSha512Hex`
     (`a0680a73...47c70fa01`),
   - `boot0 code only` (`bao1xBoot0Bytes[0x300..93296]`, `92,528` B):
     `sha512 bao1xBoot0CodeOnlyBytes = hexToBytes64 boot0V0100CodeOnlySha512Hex`
     (`563802e7...4c2b4dee2`),
2. **Whole-Binary Non-Escape & Boot Security Policy:**
   - Sole ROM exit is `PC_JUMP_TO_JR = 0x6000_6a68` (`c.jr t0`),
   - Every `Boot0PolicyExecution` either traps forever (`TrappedInBoot0`) or jumps to a valid
     signed target (`JumpedToBoot1` + `ImageAcceptedUnderKey` under one of the 4 non-revoked
     burned-in keys) with `SecretsWipedSpec` forced on `DEVELOPER_KEY_SLOT` (`3`) or `devMode`,
   - End-to-end `rust_entry` boot handoff (`RustEntryBootRun`) yields one continuous `Boot0Steps`
     trace to `JumpedToBoot1` with `ImageAcceptedUnderKey` and `k.val = DEVELOPER_KEY_SLOT →
     SecretsWipedStrongSpec ∧ SecretsWipedSpec`, while `RustEntryRejectRun` traps permanently,
   - Full `validate_image` & `erase_secrets` soundness (`SecretsWipedStrongSpec`),
3. **Hardware Early-Init, Silicon POR Reset, & `AuditCaveats`:**
   - Silicon POR reset lands at `pc = mtvec = 0x6000_0000` (M-mode, `satp = 0`),
   - `AuditCaveats` discharged, 3-aperture AXI4 routing & `Kraken ↔ VexRiscv` decoder agreement,
   - Full 7-block `EarlyInitComplete` (`RRC`, `CoreUser`, 350 MHz clock, `SramTrim`, `IrqAndSensor`,
     `Timer0`, `HashEngine`) from `0x6000_0000`, and all `20` `die_no_std` traps (`TrappedInBoot0`),
4. **Cryptographic KAT, `COMBOHASH`, `boot1` ABI, & 4 Valid Curve25519 Root Keys:**
   - FIPS 180-4 SHA-256/SHA-512 constants & KAT, all 13 `COMBOHASH` tables (`428` words),
     `v0.10.0` `bao1x-boot1.img` handoff ABI, and all 4 burned-in pubkeys valid non-small-order
     Curve25519 points,
5. **Unconditional Concrete Non-Vacuity:**
   - Concrete `boot0ConcreteDmem` (`Bao1xMmioMemLayout ∧ SramMapped`), live concrete `Boot0Steps`
     from `0x6000_0000` → `PC_RUST_ENTRY` → `CoreUser`, concrete `jump_to → JumpedToBoot1`,
     concrete `TrappedInBoot0`, 192-byte `MemHasVerifyingKey` on all 4 root keys, prefix-faithful
     `Sha512HasherHolds`, and real valid strict RFC 8032 Ed25519ph signature witness. -/
theorem bao1xBoot0_v0100_verified_endToEnd
    (env : MmioEnv 32) (oracle : SigCheckOracle) :
    -- 1. Exact `v0.10.0` binary size + BOTH official `baobit` SHA-512 hashes (kernel-proved)
    (bao1xBoot0Bytes.size = 93296 ∧
     sha512 bao1xBoot0PartitionBytes = hexToBytes64 boot0V0100PartitionSha512Hex ∧
     sha512 bao1xBoot0CodeOnlyBytes = hexToBytes64 boot0V0100CodeOnlySha512Hex ∧
     boot0V0100BaobitCommit = "441559d7e1984623ec0a52f60f90240c740b6c41") ∧
    -- 2. Whole-binary non-escape (`0x6000_6a68` sole exit)
    (∀ {n : Nat} {st0 stEnd : MmioState 32},
      st0.mach.pc = pc64 PC_ENTRY_TRAMP0 →
      inBoot0EntryPc st0.mach.data.csrs.mtvec = true →
      (∀ m s, Boot0Steps env m st0 s → Boot0IndirectDiscipline s) →
      Boot0Steps env n st0 stEnd →
      InBoot0Rom (pc32 stEnd) ∨
      (∃ k stExit stAfter, k < n ∧ Boot0Steps env k st0 stExit ∧
        pc32 stExit = PC_JUMP_TO_JR ∧ Boot0Step env stExit stAfter ∧
        Boot0Steps env (n - (k + 1)) stAfter stEnd)) ∧
    -- 3. Whole-policy dichotomy (`TrappedInBoot0` ∨ `JumpedToBoot1` + `SecretsWipedSpec`)
    (∀ (dmemImg : Mem 32) (devMode : BitVec 32) (stEnd : MmioState 32),
      Boot0PolicyExecution env oracle dmemImg devMode stEnd →
      TrappedInBoot0 env stEnd ∨
      (∃ target hdr k, JumpedToBoot1 stEnd target ∧
        ImageAcceptedUnderKey oracle dmemImg target hdr k ∧
        ((k = DEVELOPER_KEY_SLOT ∨ devMode ≠ 0#32) → SecretsWipedSpec stEnd.mmioLog))) ∧
    -- 4. End-to-end `rust_entry` boot handoff + developer-key wipe + rejection trap
    ((∀ (cfg : Boot0SecConfig) (hdr : SigBlockHeader) (spMain spVal : BitVec 32)
        (dmem0 : Mem 32) (st0 stEnd : MmioState 32)
        (hRun : RustEntryBootRun env cfg hdr spMain spVal dmem0 st0 stEnd),
        SigCheckRunContract env oracle hRun.valRun →
        (∃ N, Boot0Steps env N st0 stEnd) ∧ JumpedToBoot1 stEnd cfg.imgBase ∧
        ∃ k : Fin 4, ImageAcceptedUnderKey oracle dmem0 cfg.imgBase hdr k ∧
          (k.val = DEVELOPER_KEY_SLOT →
            SecretsWipedStrongSpec stEnd.mmioLog ∧ SecretsWipedSpec stEnd.mmioLog)) ∧
     (∀ (spMain : BitVec 32) (st0 stTrap : MmioState 32),
        RustEntryRejectRun env spMain st0 stTrap →
        (∃ N, Boot0Steps env N st0 stTrap) ∧ TrappedInBoot0 env stTrap)) ∧
    -- 5. Full 7-block `EarlyInitComplete`, `AuditCaveats`, & all `20` `die_no_std` traps
    (boot0AuditCaveats.holds ∧
     (∀ st0 (hD : DuartReadyLiveness env) (hT : Timer0PendingLiveness env)
        (hP : ∀ t, env.mmioRead t (HW_SYSCTRL_BASE + 0x010#32) 32 &&& 1#32 = 1#32)
        (hH : CombohashDoneLiveness env) (hPc : st0.mach.pc = pc64 BOOT0_START)
        (hL : Bao1xMmioMemLayout st0.mach.data.dmem) (hS : SramMapped st0.mach.data.dmem),
        EarlyInitGlueRun env st0 hD hT hP hH hPc hL hS →
        ∃ nEnd stEnd, Boot0Steps env nEnd st0 stEnd ∧ stEnd.mach.pc = pc64 0x6000_44b4#32 ∧
          Bao1xMmioMemLayout stEnd.mach.data.dmem ∧ SramMapped stEnd.mach.data.dmem ∧
          EarlyInitComplete stEnd.mach.data.csrs stEnd.mmioLog) ∧
     (∀ base ∈ dieNoStdSelfLoopBases, ∀ (k : Fin 17) (st : MmioState 32),
        st.mach.pc = pc64 (base + BitVec.ofNat 32 (2 * k.val)) → TrappedInBoot0 env st)) ∧
    -- 6. Silicon POR reset -> `BOOT0_START` (`pc = mtvec = 0x6000_0000`, M-mode)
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
    -- 7. Crypto KAT, 13 `COMBOHASH` tables, `boot1` ABI, & 4 valid Curve25519 root keys
    (sha512 boot0Sha512KatInput = boot0Sha512KatExpected ∧
     combohashConstTables.length = 13 ∧
     ValidTargetFunctionCode BOOT1_START bao1xBoot1Header.functionCode ∧
     ∀ k : Fin 4, rfc8032Ed25519phStrictOracle.validPubkey (bao1xBoot0Pubkeys k).pk) ∧
    -- 8. Unconditional concrete non-vacuity witness
    (Bao1xMmioMemLayout boot0ConcreteDmem ∧ SramMapped boot0ConcreteDmem ∧
     (∃ stBoot1, Boot0Steps boot0ConcreteEnv 8 boot0ConcreteJumpState stBoot1 ∧
       JumpedToBoot1 stBoot1 BOOT1_START) ∧
     TrappedInBoot0 boot0ConcreteEnv boot0ConcreteTrapState ∧
     rfc8032Ed25519phStrictOracle.sigAccepted rfc8032DemoPk rfc8032DemoSig
       BOOT1_START 0#32 0#32 boot0ConcreteDmem) ∧
    -- 9. Zero-assumption Phase-2B Ed25519 machine-code proofs & RFC 8032 Straus finale
    Phase2BEd25519Verified env := by
  have hSil := bao1xBoot0_silicon_reset_caveats_and_earlyInit env
  have hSec := bao1xBoot0_noncrypto_boot_security_endToEnd env oracle
  have hCry := bao1xBoot0_crypto_kat_ed25519_and_boot1_abi env
  have hNon := bao1xBoot0_endToEnd_nonvacuity_witness
  exact ⟨⟨bao1xBoot0Bytes_size,
          bao1xBoot0_v0100_partition_sha512_exact,
          bao1xBoot0_v0100_codeOnly_sha512_exact,
          rfl⟩,
         hSec.1,
         hSec.2.1,
         ⟨hSec.2.2.2.2.1, hSec.2.2.2.2.2⟩,
         ⟨hSil.2.2.2.2.2.1, hSil.2.2.2.2.2.2.1, hSil.2.2.2.2.2.2.2⟩,
         hSil.1,
         ⟨hCry.1.2.1, hCry.1.2.2.1, hCry.2.1.1, fun k => (hCry.2.2.1 k).1⟩,
         ⟨hNon.1, hNon.2.1, hNon.2.2.2.2.2.2.2.2.1, hNon.2.2.2.2.2.2.2.2.2.1,
          hNon.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1⟩,
         hCry.2.2.2.2.2⟩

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
