/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.ByteSem
public import Kraken.RISCV.MmioSem
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ImageData
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Header

/-!
# Baochip-1x `boot0` Specifications over Unified `Kraken.RISCV.MmioSem`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Specs`)

Zero duplicated ISA semantics! All instruction decoding and execution come directly from
`Kraken.RISCV.stepB Config.rv32imacM bao1xBoot0Bytes BOOT0_START` composed with
`Kraken.RISCV.MmioSem.MmioByteStep` / `MmioByteSteps`.

Defines:
1. **Baochip-1x 3-Aperture Address Classification & MMIO Discipline (`Boot0Aperture`,
   `Bao1xMmioLayout`):**
   - `M0` (`0x4000_0000..0x5FFF_FFFF`) and `M1` (`0xE000_0000..0xEFFF_FFFF`) are unmapped in
     `dmem`, so every M0/M1 load/store automatically emits `Kraken.RISCV.MmioEvent.{read,write}`!
   - `[BOOT0_START, BOOT0_END)` in `dmem` matches the exact `93,296` bytes of `bao1x-boot0.img`.
2. **Register-Exact Hardware Initialization Specifications (`EarlyInitComplete`):**
   - External M0 (`p_axi_*`): `RRC` security mode, 350 MHz (348 MHz) `SYSCTRL` CGU + PLL +
     `AO_SYSCTRL` PMU trims + `UDMA_CTRL`, `CORESUB_SRAMTRM`, `GLUECHAIN` + `SENSORC` + `MESH`,
     `SCERAM` 13-table `COMBOHASH` round constants + `COMBOHASH` `Init` + `MFSM_DONE` poll.
   - Internal M1 (`cram_axi` `CsrSubsys`): `CoreUser` Boot0 ASID LUT + enable (`0xE000_2000`),
     `IrqArray13` all-armed (`0xE000_9000`), `CramsocTimer` `timer0` 1 ms @ 350 MHz (`0xE001_C000`).
   - Internal CPU CSRs (`Kraken.RISCV.CsrFile 32`): `mstatus.MIE`, `mie.MEIE`, `mim` (`0xbc0`)
     bit 13 (`IRQARRAY13_IRQ`), `mtvec`.
3. **Non-Cryptographic & Cryptographic Boot Security Specifications:**
   - `TrappedInBoot0` (inescapable halt inside `boot0` ROM: `abort` or `die_no_std`),
   - `JumpedToBoot1` (`pc ∈ {BOOT1_START, LOADER_START}`, `a0 = KERNEL_START`, `a1 = 0`),
   - `KeyNotRevoked` (BOTH primary OWC `124 + k` and dupe OWC `76 + k` equal `0`),
   - `SigCheckOracle` (clean zero-axiom parameterized predicate over the Ed25519 leaf calls
     `VerifyingKey::from_bytes` `0x6001_1232`, `verify_prehashed` `0x6000_6c72`, `verify_strict`
     `0x6001_3816` — keeps Priority-1 non-crypto boot flow completely separate from Priority-2
     crypto proofs while staying strictly `<= std3`!),
   - `SecretsWipedSpec` (`erase_secrets` `0x6000_978e` completed before `jump_to`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV

@[expose] public section

/-! ## 1. Aliases to Unified `Kraken.RISCV` M-Mode Execution on `bao1x-boot0.img` -/

/-- Baochip-1x M-mode `Kraken.RISCV.Config` (`RV32IMAC` + `Zicsr` + `Zifencei` + `M`-mode +
Bao1x `cflush.d.l1`). -/
abbrev bao1xCfg : Kraken.RISCV.Config := Kraken.RISCV.Config.rv32imacM

/-- Single step of `bao1x-boot0.img` directly under `Kraken.RISCV.MmioByteStep .rv32imacM`.
Models in-M-mode execution (matching `boot0`, which runs exclusively in M-mode); an out-of-model
`MRET` with `mstatus.MPP ≠ 3` is stuck (`evalEffectsMmio = none`, never fabricating a trap). -/
abbrev Boot0Step (env : MmioEnv 32) (st st' : MmioState 32) : Prop :=
  MmioByteStep bao1xCfg bao1xBoot0Bytes BOOT0_START env st st'

/-- Multi-step execution of `bao1x-boot0.img` under `Kraken.RISCV.MmioByteSteps .rv32imacM`. -/
abbrev Boot0Steps (env : MmioEnv 32) (n : Nat) (st st' : MmioState 32) : Prop :=
  MmioByteSteps bao1xCfg bao1xBoot0Bytes BOOT0_START env n st st'

/-- Extract 32-bit architectural PC from a `Kraken.RISCV.MachineState 32`. -/
def pc32 (st : MmioState 32) : BitVec 32 :=
  st.mach.pc.toBitVec.setWidth 32

/-- Convert a 32-bit physical address to Kraken's zero-extended `Int64` PC. -/
def pc64 (a : BitVec 32) : Int64 :=
  Int64.ofBitVec (a.zeroExtend 64)

/-- Exact Baochip-1x AXI4 crossbar aperture classification (matching `Arch/Soc/AddrMap.lean`). -/
inductive Boot0Aperture where
  | m0     -- 0x4000_0000..0x5FFF_FFFF (external `p_axi_*` AXI4-Lite peripherals)
  | m1     -- 0xE000_0000..0xEFFF_FFFF (internal `CsrSubsys`: CoreUser, IrqArray, Timer0)
  | m2     -- 0x6000_0000..0x7FFF_FFFF (RRAM, OWC, KeySlots, IFR, Main SRAM)
  | decerr -- unmapped
  deriving DecidableEq, Repr

/-- Classify a 32-bit physical address into Baochip-1x's 3 AXI4 crossbar apertures. -/
def boot0Aperture (pa : BitVec 32) : Boot0Aperture :=
  let hi4 := pa.extractLsb' 28 4
  if hi4 == 0x4#4 || hi4 == 0x5#4 then .m0
  else if hi4 == 0xE#4 then .m1
  else if hi4 == 0x6#4 || hi4 == 0x7#4 then .m2
  else .decerr

/-- Predicate that `pc` lies inside `bao1x-boot0.img` ROM (`[0x6000_0000, 0x6001_6c70)`). -/
def InBoot0Rom (pc : BitVec 32) : Prop :=
  BOOT0_START.toNat ≤ pc.toNat ∧ pc.toNat < BOOT0_START.toNat + bao1xBoot0Size

/-- Baochip-1x memory-map discipline on Kraken's `dmem : Mem 32`:
1. Every M0 (`0x4000_0000..0x5FFF_FFFF`) and M1 (`0xE000_0000..0xEFFF_FFFF`) address is unmapped
   in `dmem` (so Kraken automatically routes loads/stores through `.nonmem_load`/`.nonmem_store`
   into `MmioEvent`s!),
2. `[BOOT0_START, BOOT0_START + bao1xBoot0Size)` is mapped in `dmem` with the exact bytes of
   `bao1x-boot0.img`. -/
def Bao1xMmioMemLayout (dmem : Mem 32) : Prop :=
  (∀ addr : BitVec 32, (boot0Aperture addr = .m0 ∨ boot0Aperture addr = .m1) →
    ∀ wBytes, wBytes > 0 → Mem.loadInt dmem addr wBytes = none) ∧
  (∀ off < bao1xBoot0Size,
    Mem.loadInt dmem (BOOT0_START + BitVec.ofNat 32 off) 1 =
      some ((boot0ByteAt off).toNat : Int)) ∧
  (∀ off, off + 2 ≤ bao1xBoot0Size →
    Mem.loadInt dmem (BOOT0_START + BitVec.ofNat 32 off) 2 =
      some ((boot0U16At off).toNat : Int)) ∧
  (∀ off, off + 4 ≤ bao1xBoot0Size →
    Mem.loadInt dmem (BOOT0_START + BitVec.ofNat 32 off) 4 =
      some ((boot0U32At off).toNat : Int))

/-! ## 2. MMIO Event-Log Predicates & Hardware Initialization Specifications -/

/-- Event `ev` occurred in `log`. -/
def HasMmioEvent (log : List (MmioEvent 32)) (ev : MmioEvent 32) : Prop :=
  ev ∈ log

/-- Ordered chronological sequence of MMIO events `[e₁, ..., eₖ]` appeared inside `log`
(recall `log` is stored newest-at-head). -/
def HasOrderedMmio (log : List (MmioEvent 32)) : List (MmioEvent 32) → Prop
  | []      => True
  | [e]     => e ∈ log
  | e :: es =>
    ∃ pfx sfx, log = pfx ++ e :: sfx ∧ HasOrderedMmio pfx es

/-- **1. RRAM Controller Security Mode (`RrcSecModeInit`):**
`RRC.SFR_RRCCR` (`0x4000_0000`, M0) written with `SECURITY_MODE = 0xFC00`. -/
def RrcSecModeInit (log : List (MmioEvent 32)) : Prop :=
  HasMmioEvent log (.write HW_RRC_BASE RRC_SECURITY_MODE 32)

/-- **2. On-Chip `CoreUser` Boot0 Initialization (`CoreUserBoot0Init`):**
M1 CSR bank `2` (`0xE000_2000`, inside `cram_axi`!) configured by `Coreuser::set()`:
- `USERVALUE` (`0xE000_2010`) zeroed & populated (`asid 0 → Boot0`, `asid 3 → Fw0`, others `Fw1`),
- `MAP_LO` (`0xE000_2008`) & `MAP_HI` (`0xE000_200c`) populated,
- `CONTROL` (`0xE000_2000`) written with `ENABLE` (bit 0) = `1`. -/
def CoreUserBoot0Init (log : List (MmioEvent 32)) : Prop :=
  HasMmioEvent log (.write (HW_COREUSER_BASE + 0x10#32) 0#32 32) ∧
  (∃ v, HasMmioEvent log (.write (HW_COREUSER_BASE + 0x08#32) v 32)) ∧
  (∃ v, HasMmioEvent log (.write (HW_COREUSER_BASE + 0x0c#32) v 32)) ∧
  (∃ v, v &&& 1#32 = 1#32 ∧ HasMmioEvent log (.write HW_COREUSER_BASE v 32))

/-- **3. External Clock & 350 MHz (348 MHz) PLL Initialization (`ClockInit350Mhz`):**
Exact `SYSCTRL` (`0x4004_0000`), `AO_SYSCTRL` (`0x4006_0000`), and `UDMA_CTRL` (`0x5010_0000`)
M0 `p_axi_*` write sequence from `early_init` + `init_clock_asic_350mhz()`, plus `check_pll()`
verifying `SFR_CGUSEL0 & 1 == 1`. -/
def ClockInit350Mhz (log : List (MmioEvent 32)) : Prop :=
  HasOrderedMmio log
    [ -- Early conservative dividers + ungate + commit
      .write (HW_SYSCTRL_BASE + 0x014#32) 0x7f7f#32 32
    , .write (HW_SYSCTRL_BASE + 0x018#32) 0x7f7f#32 32
    , .write (HW_SYSCTRL_BASE + 0x01c#32) 0x3f7f#32 32
    , .write (HW_SYSCTRL_BASE + 0x020#32) 0x1f3f#32 32
    , .write (HW_SYSCTRL_BASE + 0x024#32) 0x0f1f#32 32
    , .write (HW_SYSCTRL_BASE + 0x060#32) 0x00ff#32 32
    , .write (HW_SYSCTRL_BASE + 0x064#32) 0x00ff#32 32
    , .write (HW_SYSCTRL_BASE + 0x068#32) 0x00ff#32 32
    , .write (HW_SYSCTRL_BASE + 0x06c#32) 0x00ff#32 32
    , .write (HW_SYSCTRL_BASE + 0x02c#32) 0x0032#32 32
      -- 350 MHz 16:8:4:2:1 dividers + gates + AO PMU trims
    , .write (HW_SYSCTRL_BASE + 0x014#32) 0x3f7f#32 32
    , .write (HW_SYSCTRL_BASE + 0x018#32) 0x3f7f#32 32
    , .write (HW_SYSCTRL_BASE + 0x01c#32) 0x1f3f#32 32
    , .write (HW_SYSCTRL_BASE + 0x020#32) 0x0f1f#32 32
    , .write (HW_SYSCTRL_BASE + 0x024#32) 0x070f#32 32
    , .write (HW_SYSCTRL_BASE + 0x03c#32) 0x0000_9191#32 32
    , .write (HW_SYSCTRL_BASE + 0x060#32) 0x0000#32 32
    , .write (HW_SYSCTRL_BASE + 0x064#32) 0x0002#32 32
    , .write (HW_SYSCTRL_BASE + 0x068#32) 0x0090#32 32
    , .write (HW_SYSCTRL_BASE + 0x06c#32) 0x0080#32 32
    , .write (HW_SYSCTRL_BASE + 0x02c#32) 0x0032#32 32
    , .write (HW_AO_SYSCTRL_BASE + 0x020#32) 0x0842_0420#32 32
    , .write (HW_AO_SYSCTRL_BASE + 0x024#32) 0x0000_0002#32 32
    , .write (HW_SYSCTRL_BASE + 0x090#32) 0x0057#32 32
      -- Switch to XOSC + double PLL config + switch to PLL + UDMA CG
    , .write (HW_SYSCTRL_BASE + 0x030#32) 0x0001#32 32
    , .write (HW_SYSCTRL_BASE + 0x054#32) 48#32 32
    , .write (HW_SYSCTRL_BASE + 0x02c#32) 0x0032#32 32
    , .write (HW_SYSCTRL_BASE + 0x010#32) 0x0000#32 32
    , .write (HW_SYSCTRL_BASE + 0x02c#32) 0x0032#32 32
    , .write (HW_SYSCTRL_BASE + 0x0a0#32) 0x3057#32 32
    , .write (HW_SYSCTRL_BASE + 0x0a4#32) 0x0080_0000#32 32
    , .write (HW_SYSCTRL_BASE + 0x0a8#32) 0x3311#32 32
    , .write (HW_SYSCTRL_BASE + 0x0ac#32) 0x0053#32 32
    , .write (HW_SYSCTRL_BASE + 0x090#32) 0x0032#32 32
    , .write (HW_SYSCTRL_BASE + 0x010#32) 0x0001#32 32
    , .write (HW_SYSCTRL_BASE + 0x02c#32) 0x0032#32 32
    , .write HW_UDMA_CTRL_BASE 0#32 32 ] ∧
  (∃ v, v &&& 1#32 = 1#32 ∧ HasMmioEvent log (.read (HW_SYSCTRL_BASE + 0x010#32) v 32))

/-- **4. External SRAM Trim & Parity Alarms (`SramTrimInit`):**
`CORESUB_SRAMTRM.SFR_SRAM0 = 0x8` (1 wait state) and `SFR_RAMSEC = 0xF` (parity alarms). -/
def SramTrimInit (log : List (MmioEvent 32)) : Prop :=
  HasMmioEvent log (.write (HW_CORESUB_SRAMTRM_BASE + 0x00c#32) 0x8#32 32) ∧
  HasMmioEvent log (.write (HW_CORESUB_SRAMTRM_BASE + 0x030#32) 0xf#32 32)

/-- **5. Interrupts & Reactive Sensor/Mesh Arming (`IrqAndSensorInit`):**
- On-chip CPU CSRs (`Kraken.RISCV.CsrFile 32`): `mstatus.MIE` (bit 3) = 1, `mie.MEIE` (bit 11) = 1,
  VexRiscv `mim` (`0xbc0`) bit 13 (`IRQARRAY13_IRQ`) = 1.
- On-chip M1 `IrqArray13` (`0xE000_9000`, bank 9): `EV_EDGE_TRIGGERED`, `EV_POLARITY`,
  `EV_PENDING`, `EV_ENABLE` all written with `0xFFFF_FFFF`.
- External M0 `GLUECHAIN`, `SENSORC`, `MESH` configured. -/
def IrqAndSensorInit (csrs : CsrFile 32) (log : List (MmioEvent 32)) : Prop :=
  csrs.mstatus &&& 0x8#32 = 0x8#32 ∧
  csrs.mie &&& 0x800#32 = 0x800#32 ∧
  csrs.mim &&& IRQARRAY13_IRQ_BIT = IRQARRAY13_IRQ_BIT ∧
  HasOrderedMmio log
    [ .write (HW_IRQARRAY13_BASE + 0x004#32) 0xffff_ffff#32 32
    , .write (HW_IRQARRAY13_BASE + 0x008#32) 0xffff_ffff#32 32
    , .write (HW_IRQARRAY13_BASE + 0x010#32) 0xffff_ffff#32 32
    , .write (HW_IRQARRAY13_BASE + 0x014#32) 0xffff_ffff#32 32 ] ∧
  HasOrderedMmio log
    [ .write (HW_SENSORC_BASE + 0x00c#32) 0x3f#32 32
    , .write (HW_SENSORC_BASE + 0x000#32) 0#32 32
    , .write (HW_SENSORC_BASE + 0x04c#32) 0x1ff#32 32
    , .write (HW_SENSORC_BASE + 0x018#32) 0xc#32 32
    , .write (HW_SENSORC_BASE + 0x010#32) 0#32 32 ] ∧
  HasOrderedMmio log
    [ .write (HW_MESH_BASE + 0x010#32) 0#32 32
    , .write (HW_MESH_BASE + 0x014#32) 0#32 32
    , .write (HW_MESH_BASE + 0x000#32) 0xa5a5_a5a5#32 32
    , .write (HW_MESH_BASE + 0x004#32) 0x5a5a_5a5a#32 32 ]

/-- **6. On-Chip `CramsocTimer` (`timer0`) Initialization (`Timer0Init`):**
M1 CSR bank `28` (`0xE001_C000`): `EV_ENABLE = 0`, `EV_PENDING = 1`, `EN = 0`, `LOAD = 0`,
`RELOAD = 350_000` (1 ms @ 350 MHz), `EN = 1`. -/
def Timer0Init (log : List (MmioEvent 32)) : Prop :=
  HasOrderedMmio log
    [ .write (HW_TIMER0_BASE + 0x01c#32) 0#32 32
    , .write (HW_TIMER0_BASE + 0x018#32) 1#32 32
    , .write (HW_TIMER0_BASE + 0x008#32) 0#32 32
    , .write (HW_TIMER0_BASE + 0x000#32) 0#32 32
    , .write (HW_TIMER0_BASE + 0x004#32) TIMER0_RELOAD_1MS 32
    , .write (HW_TIMER0_BASE + 0x008#32) 1#32 32 ]

/-- **7. External Hardware Hash Engine Constants & `Init` (`HashEngineInit`):**
1. All `428` round-constant words (`1,712` bytes across all `13` tables in `combohashConstTables`)
   written into `HW_SEG_LKEY_MEM` (`0x4002_0000..0x4002_06b0`),
2. `COMBOHASH` (`0x4002_b000`) `Init` sequence (`OPT3=0`, `CRFUNC=0xff`, `FR=0xf`, `AR=0x5a`),
3. Polled `SFR_FR` with `MFSM_DONE` (bit 0) = `1`. -/
def HashEngineInit (log : List (MmioEvent 32)) : Prop :=
  (∀ t ∈ combohashConstTables,
    ∀ i < t.wordCount,
      HasMmioEvent log
        (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (t.dstOff + 4 * i))
                (boot0U32At (t.rodataOff + 4 * i)) 32)) ∧
  HasOrderedMmio log
    [ .write (HW_COMBOHASH_BASE + 0x018#32) 0#32 32
    , .write (HW_COMBOHASH_BASE + 0x000#32) 0xff#32 32
    , .write (HW_COMBOHASH_BASE + 0x00c#32) 0xf#32 32
    , .write (HW_COMBOHASH_BASE + 0x004#32) 0x5a#32 32 ] ∧
  (∃ v, v &&& 1#32 = 1#32 ∧ HasMmioEvent log (.read (HW_COMBOHASH_BASE + 0x00c#32) v 32))

/-- **Complete Hardware Initialization Bundle (`EarlyInitComplete`):**
Every internal (M1 `CsrSubsys` + CPU CSRs) AND external (M0 `p_axi_*`) hardware block initialized
by `bao1x-boot0.img` before jumping to `boot1`. -/
structure EarlyInitComplete (csrs : CsrFile 32) (log : List (MmioEvent 32)) : Prop where
  rrcSecMode   : RrcSecModeInit log
  coreUser     : CoreUserBoot0Init log
  clock350Mhz  : ClockInit350Mhz log
  sramTrim     : SramTrimInit log
  irqAndSensor : IrqAndSensorInit csrs log
  timer0       : Timer0Init log
  hashEngine   : HashEngineInit log

/-! ## 3. Non-Cryptographic Boot Flow & Security Specifications -/

/-- Parsed `SignatureInFlash` header fields read from `dmem` at `imgBase`. -/
structure SigBlockHeader where
  signature    : BitVec 512   -- 64 bytes at offset 0x04
  aadLen       : BitVec 32    -- offset 0x44
  version      : BitVec 32    -- offset 0x84
  magic0       : BitVec 32    -- offset 0x88
  magic1       : BitVec 32    -- offset 0x8c
  signedLen    : BitVec 32    -- offset 0x90
  functionCode : BitVec 32    -- offset 0x94
  antiRollback : BitVec 32    -- offset 0x98
  deriving DecidableEq, Repr

/-- **Zero-Axiom Signature-Check Call Oracle (`SigCheckOracle`):**
Separates Priority-1 non-cryptographic boot-flow verification from Priority-2 cryptographic
verification with **zero Lean axioms** (`<= std3`):
- In Phase 1 (non-crypto boot flow), `SigCheckOracle` is simply a parameter asserting what
  `VerifyingKey::from_bytes` (`0x6001_1232`) and `verify_prehashed` (`0x6000_6c72`) /
  `verify_strict` (`0x6001_3816`) return when called on
  `(pk, sig, imgBase, signedLen, aadLen, dmem)`.
- In Phase 2 (crypto stretch goal), `SigCheckOracle` is instantiated/discharged against our
  formal RFC 8032 Ed25519 / FIPS 180-4 SHA-512 specifications! -/
structure SigCheckOracle where
  validPubkey : BitVec 256 → Prop
  sigAccepted : BitVec 256 → BitVec 512 → BitVec 32 → BitVec 32 → BitVec 32 → Mem 32 → Prop

/-- Expected `FunctionCode` domain separator per `boot0` target partition. -/
def ValidTargetFunctionCode (target : BitVec 32) (fc : BitVec 32) : Prop :=
  if target = BOOT0_START then fc = 1#32
  else if target = BOOT1_START then fc = 2#32 ∨ fc = 3#32
  else if target = LOADER_START then fc = 2#32 ∨ fc = 3#32 ∨ fc = 6#32 ∨ fc = 7#32
  else False

/-- Key slot `k : Fin 4` is NOT revoked in `dmem`: BOTH primary OWC `124 + k` (`0x603d_af80 + 32k`)
AND duplicate OWC `76 + k` (`0x603d_a980 + 32k`) read as `0`. -/
def KeyNotRevoked (dmem : Mem 32) (k : Fin 4) : Prop :=
  Mem.loadInt dmem (owcAddr (OWC_BOOT0_REV_BASE + k.val)) 4 = some 0 ∧
  Mem.loadInt dmem (owcAddr (OWC_BOOT0_REV_DUPE_BASE + k.val)) 4 = some 0

/-- Full non-crypto + oracle signature-check acceptance condition for target partition `imgBase`
under burned-in key slot `k : Fin 4`. -/
def ImageAcceptedUnderKey (oracle : SigCheckOracle)
    (dmem : Mem 32) (imgBase : BitVec 32) (hdr : SigBlockHeader) (k : Fin 4) : Prop :=
  let slot := bao1xBoot0Pubkeys k
  hdr.magic0 = MAGIC_WORD0 ∧
  hdr.magic1 = MAGIC_WORD1 ∧
  hdr.version = BAOCHIP_SIG_VER ∧
  ValidTargetFunctionCode imgBase hdr.functionCode ∧
  slot.tag ≠ 0#32 ∧
  KeyNotRevoked dmem k ∧
  oracle.validPubkey slot.pk ∧
  oracle.sigAccepted slot.pk hdr.signature imgBase hdr.signedLen hdr.aadLen dmem

/-- **Secret Wipe Completion Predicate (`SecretsWipedSpec`):**
Dynamically verified MMIO effects of `erase_secrets` (`0x6000_978e`) executed before `jump_to`:
1. Re-asserted `Coreuser::set()` (M1 `0xE000_2000`),
2. Zeroized Backup RAM `AORAM` (`0x5030_0000`, M0) — strengthened to all 8 ordered 32-bit zero
   writes + `RrcSecModeInit` in `Boot0EraseSecretsProof.SecretsWipedStrongSpec`.
*(Note: the subsequent RRAM `KEY_SLOTS` overwrite loop with `ERASE_VALUE` `0x03`, `ERASE_PROOF`
copy into `AORAM`, and `DEVELOPER_MODE` OWC 85 increment are statically certified at the `.rodata`
and call-site decode level in `bao1xBoot0_eraseSecrets_sites_exact`, while the OWC 85 `< 15`
branch gate itself is dynamically verified in `Boot0EraseSecretsProof`.)* -/
def SecretsWipedSpec (log : List (MmioEvent 32)) : Prop :=
  CoreUserBoot0Init log ∧
  (∃ w, HasMmioEvent log (.write HW_AORAM_MEM 0#32 w))

/-- **`TrappedInBoot0`:** Execution is permanently trapped inside `bao1x-boot0.img` ROM (`abort`
`0x6000_0484` or any `die_no_std` 17-copy self-loop): for EVERY future step count `m`, PC stays
inside `boot0` ROM and ZERO external code ever executes. -/
def TrappedInBoot0 (env : MmioEnv 32) (st : MmioState 32) : Prop :=
  InBoot0Rom (pc32 st) ∧
  ∀ (m : Nat) (st' : MmioState 32), Boot0Steps env m st st' → InBoot0Rom (pc32 st')

/-- **`JumpedToBoot1`:** Execution exited `bao1x-boot0.img` via `jump_to` (`0x6000_6a68: c.jr t0`)
directly to valid next-stage entry `target ∈ {BOOT1_START, LOADER_START}` with `a0 = KERNEL_START`
(`0x6009_fd00`) and `a1 = 0`. -/
def JumpedToBoot1 (st : MmioState 32) (target : BitVec 32) : Prop :=
  (target = BOOT1_START ∨ target = LOADER_START) ∧
  pc32 st = target ∧
  st.mach.data.regs.get .a0 = KERNEL_START ∧
  st.mach.data.regs.get .a1 = 0#32

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
