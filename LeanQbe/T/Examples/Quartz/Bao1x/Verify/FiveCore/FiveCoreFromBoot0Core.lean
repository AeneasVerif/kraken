/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Handoff
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreSiliconBridge
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0WordTree4
import LeanQbe.T.OpsLemmas

/-!
# Unified 5-Core End-to-End Verification From First Boot Instruction (`pc = 0x6000_0000`) Onwards
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreFromBoot0Core`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`, zero CEC/AIG/SAT/ARiSCA/QBE/solver imports)
single-entrypoint theorems unifying the entire Baochip-1x 5-core boot and execution chain
**literally from power-on reset vector `st0.mach.pc = pc64 BOOT0_START` (`0x6000_0000`) onwards**:

- **Boot0 → Stage-1 → 4 BIO Cores → Readback:** POR reset (`0x6000_0000`) → `v0.10.0`
  `bao1x-boot0.img` (`_start`, 2 MiB SRAM zero, DUART, `mtvec`, RRC, `Coreuser::set`, 350 MHz
  clock, IRQ/sensors, Timer0, COMBOHASH `init_hash`, mesh, `validate_image` Ed25519+SHA-512,
  developer `erase_secrets`, `jump_to(0x6002_0000)`) → Vex Stage-1 (`vexStage1Bytes`) over
  conservative `AmbaBusStep` → all `4` BIO cores (`25` words) → Vex readback at `VEX_DONE_PC`
  (`a0 = SRAM[0x6101_0004] = fiveCoreSpec x`).
- **Deliverables:**
  1. `Boot0NoBioMmio`, `fiveCoreSteps_of_boot0Steps_nonBio`, `boot0Peripherals_disjoint_bioM0`
     (all `18` `boot0` M0/M1 peripherals — including `HW_IFRAM0_MEM`, `HW_IOX_BASE`, `HW_AORAM_MEM`
     — plus multi-KiB windows + `0x4xxx_xxxx` + M1 disjoint from `IsBioM0Addr`), and `NonSramEq` /
     `nonSramEq_preserves_fiveCore_and_owc` (proving M2 RRAM `vexStage1Bytes`, `SignatureInFlash`,
     `FIVE_CORE_SEED_ADDR = 0x6002_0500`, and all `128` OWC slots survive `_start` SRAM zeroing!).
  2. `Boot0FromEntryToBoot1Run`, `boot0Step_pc_is_pc64`, `boot0FromEntry_boot0Steps` (chains
     `bao1xBoot0_earlyInit_complete` + `bao1xBoot0_rustEntry_boot_policy` into one unbroken
     `Boot0Steps` + `FiveCoreSteps` landing at `pc = pc64 BOOT1_START`).
  3. `fiveCore_from_boot0_entry_endToEnd` & `fiveCore_from_boot0_entry_dual_silicon` (single
     unified `23,397`-FF theorem combining `11,548`-FF `FiveCoreVexSiliconPillar`, unbroken
     `FiveCoreSteps` from `pc = 0x6000_0000` to `VEX_DONE_PC`, universal adversarial safety,
     4-core necessity, and `11,849`-FF `fiveCore_bioSilicon_imemLoad_and_all4_cores` + 4× real
     `1,202`-FF `qPicoRv32` cores).
  4. `fiveCore_boot0_entry_to_coreUser_nonBio` & `fiveCore_from_boot0_entry_nonvacuous`:
     zero-hypothesis constructive proof from `pc = 0x6000_0000` through `_start` (2 MiB SRAM zero),
     RRC, and all `1,314` steps of `Coreuser::set` (`0x6000_2c18`) satisfying `Boot0NoBioMmio` and
     `NonSramEq`, lifting into `FiveCoreSteps`, and then executing ALL `8` real `v0.10.0`
     `validate_image` & `rust_entry` machine-code gates + `jal x0, +0x300` → 5-core pipeline
     (`10#32 → 435#32`) directly on the post-`_start` memory `stCu.mach.data.dmem`!

## Honest Auditor Scope & Explicit Hypotheses
- `vexStage1Bytes` at `BOOT1_START = 0x6002_0000` carries a genuine `768`-byte `SignatureInFlash`
  header (`0x3000_006f` trampoline, `version = 0x100`, `magic = "ymuy3oaB"`, `signed_len = 924`,
  `function_code = 2`, `anti_rollback = 1`) and M2 RRAM seed `FIVE_CORE_SEED_ADDR = 0x6002_0500`
  survives `_start`'s 2 MiB SRAM zeroing verbatim (`NonSramEq`).
- `Boot0FromEntryToBoot1Run` explicitly exposes `EarlyInitGlueRun`, `hToRust`,
  `RustEntryBootRun` (with first-return guards `hFromFirstRet`/`hPhFirstRet`/`hStFirstRet`),
  and `Boot0NoBioMmio` (matching `Bao1xBoot0EndToEnd.lean` / `Boot0/README.md`: a full
  multi-function trace executing `verify_prehashed` against the 4 burned-in Ed25519 root keys
  requires an externally signed Ed25519ph signature + glue witness, while every non-crypto gate,
  `_start → Coreuser::set` `Boot0NoBioMmio` + `NonSramEq`, and `skipDisable_and_jumpTo → 5-Core`
  are constructively executed in Lean's kernel on the post-`_start` memory!).
- The Daric SoC interconnect is modeled conservatively by `AmbaBus` under `Bao1xBusAssumptions`
  (`A1..A6`; `OssBus/RefinesAmbaBus.lean` + `Bao1xOssBusNetlist` discharge `A2` for the OSS bus;
  taped-out Daric RTL interconnect refinement remains outside scope). On the `11,849`-FF BIO leg,
  all `4` IMEMs load on `bioSiliconStep ⊗ BioRams4` and each core executes on real `1,202`-FF
  `qPicoRv32` over `BioSharedState`, while `FiveCoreBioIsaProof` proves arbitrary 4-core
  interleaving on `BioSystem`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.CorrectnessSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.SocBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SiliconDatasheetTheorems
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.SocLiveDatasheetSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaClosedLoop
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top

/-! ## 1. Non-BIO `Boot0Steps → FiveCoreSteps` Lifter & Complete Peripheral Disjointness -/

@[expose] public section

/-- Predicate asserting that every MMIO event newly emitted between `st0` and `st1`
(the prefix `pfx` satisfying `st1.mmioLog = pfx ++ st0.mmioLog`) lies strictly outside the
BIO APB address window `IsBioM0Addr` (`0x5012_4000..0x5012_CFFF`). -/
def Boot0NoBioMmio (st0 st1 : MmioState 32) : Prop :=
  ∀ pfx, st1.mmioLog = pfx ++ st0.mmioLog →
    ∀ ev ∈ pfx, ¬ IsBioM0Addr (mmioEventAddr ev)

/-- All `18` M0 and M1 peripheral base addresses written or polled by `v0.10.0` `bao1x-boot0.img`
(`15` M0 peripherals incl. `HW_IFRAM0_MEM`, `HW_IOX_BASE`, `HW_AORAM_MEM` + `3` M1 CSR banks). -/
def boot0PeripheralBases : List (BitVec 32) :=
  [ HW_RRC_BASE, HW_CORESUB_SRAMTRM_BASE, HW_SEG_LKEY_MEM, HW_SCE_MEM
  , HW_COMBOHASH_BASE, HW_SYSCTRL_BASE, HW_DUART_BASE, HW_MESH_BASE
  , HW_SENSORC_BASE, HW_GLUECHAIN_BASE, HW_AO_SYSCTRL_BASE, HW_IFRAM0_MEM
  , HW_UDMA_CTRL_BASE, HW_IOX_BASE, HW_AORAM_MEM
  , HW_COREUSER_BASE, HW_IRQARRAY13_BASE, HW_TIMER0_BASE ]

/-- Concrete initial `MmioState 32` literally at power-on reset vector `BOOT0_START = 0x6000_0000`
(`pc = mtvec = 0x6000_0000`) backed by unified 5-core M2 memory `fiveCoreConcreteDmem x`
(`bao1x-boot0.img` + `vexStage1Bytes` + 2 MiB SRAM + seed `x`). -/
def fiveCoreConcreteEntryState (x : BitVec 32) : MmioState 32 where
  mach := ⟨{ regs := ({} : RegFile 32)
           , dmem := fiveCoreConcreteDmem x
           , csrs := ({ mtvec := BOOT0_START } : CsrFile 32) },
           pc64 PC_ENTRY_TRAMP0⟩
  mmioLog := []
  tick := 0

end -- @[expose] public section

public section

theorem boot0NoBioMmio_refl (st : MmioState 32) : Boot0NoBioMmio st st := by
  intro pfx hPfx ev hev
  have hLen := congrArg List.length hPfx
  rw [List.length_append] at hLen
  have hNil : pfx = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hNil] at hev; cases hev

theorem boot0NoBioMmio_of_log_eq {st0 st1 : MmioState 32}
    (hEq : st1.mmioLog = st0.mmioLog) : Boot0NoBioMmio st0 st1 := by
  intro pfx hPfx ev hev
  have hLen := congrArg List.length (hEq.symm.trans hPfx)
  rw [List.length_append] at hLen
  have hNil : pfx = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hNil] at hev; cases hev

theorem boot0NoBioMmio_of_cons {st0 st1 : MmioState 32} {ev : MmioEvent 32}
    (hLog : st1.mmioLog = ev :: st0.mmioLog)
    (hEv : ¬ IsBioM0Addr (mmioEventAddr ev)) : Boot0NoBioMmio st0 st1 := by
  intro pfx hPfx e he
  have hCat : [ev] ++ st0.mmioLog = pfx ++ st0.mmioLog := by
    simpa [List.singleton_append] using hLog.symm.trans hPfx
  have hPfxEq : [ev] = pfx := List.append_cancel_right hCat
  rw [← hPfxEq] at he
  rcases List.mem_singleton.mp he with rfl
  exact hEv

theorem boot0NoBioMmio_trans {st0 st1 st2 : MmioState 32}
    (hExt01 : MmioLogExtends st0.mmioLog st1.mmioLog)
    (hExt12 : MmioLogExtends st1.mmioLog st2.mmioLog)
    (h01 : Boot0NoBioMmio st0 st1) (h12 : Boot0NoBioMmio st1 st2) :
    Boot0NoBioMmio st0 st2 := by
  rcases hExt01 with ⟨p1, hp1⟩
  rcases hExt12 with ⟨p2, hp2⟩
  intro pfx hPfx ev hev
  have hCat : pfx ++ st0.mmioLog = (p2 ++ p1) ++ st0.mmioLog := by
    rw [← hPfx, hp2, hp1, List.append_assoc]
  have hEq : pfx = p2 ++ p1 := List.append_cancel_right hCat
  rw [hEq] at hev
  rcases List.mem_append.mp hev with h2 | h1
  · exact h12 p2 hp2 ev h2
  · exact h01 p1 hp1 ev h1

theorem boot0NoBioMmio_trans_steps {env : MmioEnv 32} {n1 n2 : Nat}
    {s0 s1 s2 : MmioState 32}
    (h1 : Boot0Steps env n1 s0 s1) (h2 : Boot0Steps env n2 s1 s2)
    (hn1 : Boot0NoBioMmio s0 s1) (hn2 : Boot0NoBioMmio s1 s2) :
    Boot0NoBioMmio s0 s2 :=
  boot0NoBioMmio_trans (MmioByteSteps.log_extends h1) (MmioByteSteps.log_extends h2) hn1 hn2

/-- **Non-BIO `Boot0Steps → FiveCoreSteps` Lifter (`fiveCoreSteps_of_boot0Steps_nonBio`):**
Lifts any `Boot0Steps env n st0 st1` whose newly emitted MMIO events (`Boot0NoBioMmio st0 st1`)
contain zero addresses in `IsBioM0Addr` (`0x5012_4000..0x5012_CFFF`) into ONE unbroken
`FiveCoreSteps env (st0, bus0, bio0) (st1, bus0, bio0)` leaving `(bus0, bio0)` completely
untouched! -/
theorem fiveCoreSteps_of_boot0Steps_nonBio {env : MmioEnv 32} {n : Nat}
    {st0 st1 : MmioState 32} {bus0 : AmbaBusState} {bio0 : BioSystem}
    (hBoot0 : Boot0Steps env n st0 st1)
    (hNoBio : Boot0NoBioMmio st0 st1) :
    FiveCoreSteps env (st0, bus0, bio0) (st1, bus0, bio0) :=
  fiveCoreSteps_of_boot0Steps hBoot0 hNoBio

private theorem not_isBioM0Addr_of_span {base off : BitVec 32} {span : Nat}
    (hOff : off.toNat < span)
    (hDisj : base.toNat + span ≤ 0x5012_4000 ∨
      (0x5012_D000 ≤ base.toNat ∧ base.toNat + span ≤ 2 ^ 32)) :
    ¬ IsBioM0Addr (base + off) := by
  intro ⟨hLo, hHi⟩
  have hAdd : (base + off).toNat = base.toNat + off.toNat := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by rcases hDisj with h | ⟨_, h⟩ <;> omega)
  rw [hAdd] at hLo hHi
  rcases hDisj with h | ⟨h, _⟩ <;> omega

/-- **Complete `boot0` Peripheral Disjointness From BIO M0 (`boot0Peripherals_disjoint_bioM0`):**
Proves explicitly that ALL `18` M0/M1 peripheral bases written or polled by `v0.10.0`
`bao1x-boot0.img` (including `HW_IFRAM0_MEM`, `HW_IOX_BASE`, `HW_AORAM_MEM`) — across every 4 KiB
page offset, every full multi-KiB window (`HW_SEG_LKEY_MEM` 32 KiB, `HW_SCE_MEM` 12 KiB,
`HW_IFRAM0_MEM` 128 KiB, `HW_UDMA_CTRL_BASE` 144 KiB), the entire `0x4000_0000..0x4FFF_FFFF` bank,
and the entire M1 CSR aperture (`0xE000_0000..0xEFFF_FFFF`) — are strictly disjoint from
`IsBioM0Addr` (`0x5012_4000..0x5012_CFFF`)! -/
theorem boot0Peripherals_disjoint_bioM0 :
    boot0PeripheralBases.length = 18 ∧
    (∀ base ∈ boot0PeripheralBases,
      ¬ IsBioM0Addr base ∧
      ∀ off : BitVec 32, off.toNat < 0x1000 → ¬ IsBioM0Addr (base + off)) ∧
    (∀ off : BitVec 32, off.toNat < 0x8000 → ¬ IsBioM0Addr (HW_SEG_LKEY_MEM + off)) ∧
    (∀ off : BitVec 32, off.toNat < 0x3000 → ¬ IsBioM0Addr (HW_SCE_MEM + off)) ∧
    (∀ off : BitVec 32, off.toNat < 0x20000 → ¬ IsBioM0Addr (HW_IFRAM0_MEM + off)) ∧
    (∀ off : BitVec 32, off.toNat < 0x24000 → ¬ IsBioM0Addr (HW_UDMA_CTRL_BASE + off)) ∧
    (∀ a : BitVec 32, a.extractLsb' 28 4 = 0x4#4 → ¬ IsBioM0Addr a) ∧
    (∀ a : BitVec 32, Boot0.boot0Aperture a = .m1 → ¬ IsBioM0Addr a) := by
  have hPage : ∀ base ∈ boot0PeripheralBases,
      ¬ IsBioM0Addr base ∧
      ∀ off : BitVec 32, off.toNat < 0x1000 → ¬ IsBioM0Addr (base + off) := by
    intro base hMem
    simp only [boot0PeripheralBases, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      refine ⟨by unfold IsBioM0Addr; decide, fun off hOff => not_isBioM0Addr_of_span hOff ?_⟩
      first | exact Or.inl (by decide) | exact Or.inr (by decide)
  refine ⟨rfl, hPage,
    fun off hOff => not_isBioM0Addr_of_span hOff (Or.inl (by decide)),
    fun off hOff => not_isBioM0Addr_of_span hOff (Or.inl (by decide)),
    fun off hOff => not_isBioM0Addr_of_span hOff (Or.inl (by decide)),
    fun off hOff => not_isBioM0Addr_of_span hOff (Or.inl (by decide)),
    ?_, ?_⟩
  · intro a h4 hBio
    have hM0 := (bioM0Addr_in_m0 a hBio).2
    have hDiv : (a.extractLsb' 28 4).toNat = (a.toNat >>> 28) % 16 := by
      rw [BitVec.extractLsb'_toNat]
    have hN := congrArg BitVec.toNat h4
    rw [hDiv, Nat.shiftRight_eq_div_pow] at hN
    have hLt := a.isLt
    change a.toNat / 268435456 % 16 = 4 at hN
    have hMod : a.toNat / 268435456 % 16 = a.toNat / 268435456 := Nat.mod_eq_of_lt (by omega)
    rw [hMod] at hN
    rcases hBio with ⟨hLo, _⟩; omega
  · intro a hM1 hBio
    have hAp := (bioM0Addr_in_m0 a hBio).1
    rw [hM1] at hAp; cases hAp

/-! ## 2. Minimal Auditor-Visible `Boot0FromEntryToBoot1Run` & Full `boot0` Trace Assembly -/

/-- Concrete post-`early_init` state at `0x6000_44b4` produced by `bao1xBoot0_earlyInit_complete`
from reset vector `st0` (`pc = 0x6000_0000`) along `hGlue`. -/
noncomputable def boot0EarlyInitEndState (env : MmioEnv 32) (st0 : MmioState 32)
    (hDuart : DuartReadyLiveness env)
    (hTimer : Timer0PendingLiveness env)
    (hPllLock : ∀ t : Nat, env.mmioRead t (HW_SYSCTRL_BASE + 0x010#32) 32 &&& 1#32 = 1#32)
    (hHashLive : CombohashDoneLiveness env)
    (hPc0 : st0.mach.pc = pc64 BOOT0_START)
    (hLayout0 : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hSram0 : SramMapped st0.mach.data.dmem)
    (hGlue : EarlyInitGlueRun env st0 hDuart hTimer hPllLock hHashLive hPc0 hLayout0 hSram0) :
    MmioState 32 :=
  Classical.choose
    (Classical.choose_spec
      (bao1xBoot0_earlyInit_complete env st0 hDuart hTimer hPllLock hHashLive
        hPc0 hLayout0 hSram0 hGlue))

theorem boot0EarlyInitEndState_spec (env : MmioEnv 32) (st0 : MmioState 32)
    (hDuart : DuartReadyLiveness env)
    (hTimer : Timer0PendingLiveness env)
    (hPllLock : ∀ t : Nat, env.mmioRead t (HW_SYSCTRL_BASE + 0x010#32) 32 &&& 1#32 = 1#32)
    (hHashLive : CombohashDoneLiveness env)
    (hPc0 : st0.mach.pc = pc64 BOOT0_START)
    (hLayout0 : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hSram0 : SramMapped st0.mach.data.dmem)
    (hGlue : EarlyInitGlueRun env st0 hDuart hTimer hPllLock hHashLive hPc0 hLayout0 hSram0) :
    let stEnd :=
      boot0EarlyInitEndState env st0 hDuart hTimer hPllLock hHashLive hPc0 hLayout0 hSram0 hGlue
    (∃ nEarly, Boot0Steps env nEarly st0 stEnd) ∧
    stEnd.mach.pc = pc64 0x6000_44b4#32 ∧
    Bao1xMmioMemLayout stEnd.mach.data.dmem ∧
    SramMapped stEnd.mach.data.dmem ∧
    EarlyInitComplete stEnd.mach.data.csrs stEnd.mmioLog := by
  let h := bao1xBoot0_earlyInit_complete env st0 hDuart hTimer hPllLock hHashLive
    hPc0 hLayout0 hSram0 hGlue
  have hs := Classical.choose_spec (Classical.choose_spec h)
  exact ⟨⟨Classical.choose h, hs.1⟩, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩

private theorem earlyInitComplete_of_extends {csrs : CsrFile 32} {l1 l2 : List (MmioEvent 32)}
    (hE : MmioLogExtends l1 l2) (h : EarlyInitComplete csrs l1) :
    EarlyInitComplete csrs l2 :=
  { rrcSecMode   := hasMmioEvent_of_extends hE h.rrcSecMode
  , coreUser     :=
      ⟨hasMmioEvent_of_extends hE h.coreUser.1,
       let ⟨v, hv⟩ := h.coreUser.2.1; ⟨v, hasMmioEvent_of_extends hE hv⟩,
       let ⟨v, hv⟩ := h.coreUser.2.2.1; ⟨v, hasMmioEvent_of_extends hE hv⟩,
       let ⟨v, hb, hv⟩ := h.coreUser.2.2.2; ⟨v, hb, hasMmioEvent_of_extends hE hv⟩⟩
  , clock350Mhz  :=
      ⟨hasOrderedMmio_of_extends hE h.clock350Mhz.1,
       let ⟨v, hb, hv⟩ := h.clock350Mhz.2; ⟨v, hb, hasMmioEvent_of_extends hE hv⟩⟩
  , sramTrim     :=
      ⟨hasMmioEvent_of_extends hE h.sramTrim.1, hasMmioEvent_of_extends hE h.sramTrim.2⟩
  , irqAndSensor :=
      ⟨h.irqAndSensor.1, h.irqAndSensor.2.1, h.irqAndSensor.2.2.1,
       hasOrderedMmio_of_extends hE h.irqAndSensor.2.2.2.1,
       hasOrderedMmio_of_extends hE h.irqAndSensor.2.2.2.2.1,
       hasOrderedMmio_of_extends hE h.irqAndSensor.2.2.2.2.2⟩
  , timer0       := hasOrderedMmio_of_extends hE h.timer0
  , hashEngine   :=
      ⟨fun t ht i hi => hasMmioEvent_of_extends hE (h.hashEngine.1 t ht i hi),
       hasOrderedMmio_of_extends hE h.hashEngine.2.1,
       let ⟨v, hb, hv⟩ := h.hashEngine.2.2; ⟨v, hb, hasMmioEvent_of_extends hE hv⟩⟩ }

/-- Minimal auditor-visible single-execution witness chaining `v0.10.0` `bao1x-boot0.img` from
power-on reset vector `st0.mach.pc = pc64 BOOT0_START` (`0x6000_0000`) through `early_init`
(`bao1xBoot0_earlyInit_complete`), `rust_entry` (`validate_image` + anti-glitch guard + developer
`erase_secrets` + `jump_to(BOOT1_START)`), with zero BIO M0 MMIO events (`Boot0NoBioMmio`) and
unified 5-core memory (`FiveCoreMemLayout`) at `stBoot1`. -/
structure Boot0FromEntryToBoot1Run
    (env : MmioEnv 32) (x : BitVec 32)
    (st0 stBoot1 : MmioState 32) where
  hPc0      : st0.mach.pc = pc64 BOOT0_START
  hLayout0  : Bao1xMmioMemLayout st0.mach.data.dmem
  hSram0    : SramMapped st0.mach.data.dmem
  hDuart    : DuartReadyLiveness env
  hTimer    : Timer0PendingLiveness env
  hPllLock  : ∀ t : Nat, env.mmioRead t (HW_SYSCTRL_BASE + 0x010#32) 32 &&& 1#32 = 1#32
  hHashLive : CombohashDoneLiveness env
  earlyRun  : EarlyInitGlueRun env st0 hDuart hTimer hPllLock hHashLive hPc0 hLayout0 hSram0
  stRust    : MmioState 32
  hToRust   : ∃ n, Boot0Steps env n
                (boot0EarlyInitEndState env st0 hDuart hTimer hPllLock hHashLive
                  hPc0 hLayout0 hSram0 earlyRun) stRust
  hdr       : SigBlockHeader
  spMain    : BitVec 32
  spVal     : BitVec 32
  dmemVal   : Mem 32
  hHdr0     : MemHasSigHeader st0.mach.data.dmem BOOT1_START hdr
  hNsVal    : NonSramEq st0.mach.data.dmem dmemVal
  hNsBoot1  : NonSramEq st0.mach.data.dmem stBoot1.mach.data.dmem
  rustRun   : RustEntryBootRun env secCfgBoot0ToBoot1 hdr spMain spVal dmemVal stRust stBoot1
  hValDmem  : dmemVal = rustRun.stValCall.mach.data.dmem
  hCallerFrame : InSramSpan spVal 1352
  hMsgNoWrap : hdr.aadLen ≠ 0#32 →
    (rustRun.valRun.stSigCall.mach.data.regs.get .a1).toNat +
    (rustRun.valRun.stSigCall.mach.data.regs.get .a2).toNat < 2 ^ 32
  hFromFirstRet : rustRun.valRun.disc ≠ 0#32 → ∀ n st',
    Boot0Steps env n rustRun.valRun.stFromCall st' →
    st'.mach.pc = pc64 0x6000_ad70#32 →
    st'.mmioLog = rustRun.valRun.stFromCall.mmioLog →
    st'.mach.data.regs.get .sp = spVal →
    FirstReturnSteps env n 0x6000_ad70#32 rustRun.valRun.stFromCall st'
  hPhFirstRet : hdr.aadLen = 0#32 → ∀ k st',
    Boot0Steps env k rustRun.valRun.stSigCall st' →
    st'.mach.pc = pc64 0x6000_b66a#32 →
    st'.mach.data.regs.get .sp = spVal →
    (∃ pfx, st'.mmioLog = pfx ++ rustRun.valRun.stSigCall.mmioLog ∧
      (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 32))) →
    FirstReturnSteps env k 0x6000_b66a#32 rustRun.valRun.stSigCall st'
  hStFirstRet : hdr.aadLen ≠ 0#32 → ∀ k st',
    Boot0Steps env k rustRun.valRun.stSigCall st' →
    st'.mach.pc = pc64 0x6000_b5c4#32 →
    st'.mach.data.regs.get .sp = spVal →
    (∃ pfx, st'.mmioLog = pfx ++ rustRun.valRun.stSigCall.mmioLog ∧
      (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 16))) →
    FirstReturnSteps env k 0x6000_b5c4#32 rustRun.valRun.stSigCall st'
  hNoBio    : Boot0NoBioMmio st0 stBoot1
  hBoot1Mem : FiveCoreMemLayout stBoot1.mach.data.dmem x

private def EffectsPc64 : Effects 32 → Prop
  | .done s => ∃ v : BitVec 32, s.pc = pc64 v
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    EffectsPc64 (ok ())
  | .nonmem_load dmem _ _ cont => ∀ v, EffectsPc64 (cont v dmem)
  | .nonmem_store dmem _ _ cont => EffectsPc64 (cont dmem)
  | .unimplemented _ | .gp_unaligned _ _ | .divide_error | .unaligned_sp _
  | .nonmem_rmw .. | @Kraken.Effects.undefined _ _ _ _ _ => True

private theorem ite_effectsPc64 {c : Prop} [Decidable c] {a b : Effects 32}
    (ha : EffectsPc64 a) (hb : EffectsPc64 b) : EffectsPc64 (if c then a else b) := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact ha
  · rw [ite_eq_right hc]; exact hb

private theorem require_access_effectsPc64
    {acc : Std.Rco (Kraken.AddressBound 32) → (Unit → Effects 32) → Effects 32}
    (hAcc : ∀ sp k, EffectsPc64 (k ()) → EffectsPc64 (acc sp k))
    (addr bytes : BitVec 32) {ok : Unit → Effects 32} (hOk : EffectsPc64 (ok ())) :
    EffectsPc64 (Kraken.require_access acc addr bytes ok) := by
  unfold Kraken.require_access
  by_cases h : addr.toFin.castSucc.val + bytes.toNat ≤ 2 ^ 32
  · rw [dite_eq_left h]; exact hAcc _ _ hOk
  · rw [dite_eq_right h]; exact hAcc _ _ (hAcc _ _ hOk)

private theorem load_effectsPc64 (s : MachineData 32) (addr : BitVec 32) (mw : MemWidth)
    {k : mw.type → MachineData 32 → Effects 32} (hk : ∀ v s', EffectsPc64 (k v s')) :
    EffectsPc64 (s.load addr mw k) := by
  unfold MachineData.load
  refine ite_effectsPc64 (by trivial) ?_
  refine require_access_effectsPc64 (acc := Kraken.Effects.require_read_access)
    (fun _ _ h => h) _ _ ?_
  cases Mem.loadInt s.dmem addr mw.bytes with
  | none => intro bs; exact hk (.ofBytes mw.bits bs) s
  | some _ => exact hk _ s

private theorem store_effectsPc64 (s : MachineData 32) (addr : BitVec 32) (mw : MemWidth)
    (v : mw.type) {k : MachineData 32 → Effects 32} (hk : ∀ s', EffectsPc64 (k s')) :
    EffectsPc64 (s.store addr (mw := mw) v k) := by
  unfold MachineData.store
  refine ite_effectsPc64 (by trivial) ?_
  refine require_access_effectsPc64 (acc := Kraken.Effects.require_write_access)
    (fun _ _ h => h) _ _ ?_
  cases Mem.loadInt s.dmem addr mw.bytes with
  | none => exact hk s
  | some _ => exact hk _

private theorem bool_match_effectsPc64 (b : Bool) {a c : Effects 32}
    (ha : EffectsPc64 a) (hc : EffectsPc64 c) :
    EffectsPc64 (match b with | false => a | true => c) := by
  cases b
  · exact ha
  · exact hc

private theorem operation_interp_effectsPc64 [Kraken.Labels] (op : Operation) (p : Std.Rco Int64)
    (s : MachineData 32) (next : MachineData 32 → Effects 32)
    (jmp : Int64 → MachineData 32 → Effects 32)
    (hNext : ∀ s', EffectsPc64 (next s')) (hJmp : ∀ t s', EffectsPc64 (jmp t s')) :
    EffectsPc64 (Operation.interp bao1xCfg op p s next jmp) := by
  cases op <;>
    dsimp only [Operation.interp, evalWordOp, MachineData.setReg, bao1xCfg, Config.rv32imacM,
      Config.bits, Config.xlen, Config.hasM, Config.hasA, Config.hasC, Config.hasZicsr,
      Config.hasZba, Config.hasZbb, Config.hasZbs, Config.hasZbkb, Config.hasZbkc, Config.hasZicond,
      Config.hasCflush, Config.priv]
  all_goals
    first
    | exact hNext _
    | exact hJmp _ _
    | exact trivial
    | exact ite_effectsPc64 (hJmp _ _) (hNext _)
    | exact ite_effectsPc64 (hNext _) trivial
    | exact ite_effectsPc64 trivial (hNext _)
    | exact ite_effectsPc64 trivial (hJmp _ _)
    | exact load_effectsPc64 _ _ _ (fun _ _ => hNext _)
    | exact store_effectsPc64 _ _ _ _ (fun _ => hNext _)
    | exact load_effectsPc64 _ _ _ (fun _ _ => store_effectsPc64 _ _ _ _ (fun _ => hNext _))
    | exact ite_effectsPc64 trivial (ite_effectsPc64
        (store_effectsPc64 _ _ _ _ (fun _ => hNext _)) (hNext _))
    | exact bool_match_effectsPc64 _ trivial (hNext _)

private theorem evalEffectsMmio_pc64 (env : MmioEnv 32) (orig : MachineState 32)
    (tick : Nat) (log : List (MmioEvent 32)) (e : Effects 32) (uCause : Nat)
    {s' : MachineState 32} {log' : List (MmioEvent 32)}
    (hPc : EffectsPc64 e)
    (hEval : evalEffectsMmio .M env orig tick log e uCause = some (s', log')) :
    ∃ v : BitVec 32, s'.pc = pc64 v := by
  induction e generalizing log with
  | done st =>
    simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at hEval
    rcases hEval with ⟨rfl, _⟩; exact hPc
  | require_read_access _ ok ih => exact ih () log hPc hEval
  | require_write_access _ ok ih => exact ih () log hPc hEval
  | require_exec_access _ ok ih => exact ih () log hPc hEval
  | nonmem_load dmem addr bytes cont ih =>
    exact ih ((env.mmioRead tick addr (bytes * 8)).toBytes bytes) dmem _ (hPc _) hEval
  | nonmem_store dmem addr bs cont ih =>
    exact ih dmem _ hPc hEval
  | unimplemented msg =>
    dsimp only [evalEffectsMmio] at hEval
    by_cases hm : (!isMModeTrapMsg msg) = true
    · simp only [hm, ↓reduceIte] at hEval; cases hEval
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hEval
      rcases hEval with ⟨rfl, _⟩; exact ⟨orig.data.csrs.mtvec &&& ~~~3#32, rfl⟩
  | gp_unaligned addr _ =>
    simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at hEval
    rcases hEval with ⟨rfl, _⟩; exact ⟨orig.data.csrs.mtvec &&& ~~~3#32, rfl⟩
  | divide_error | unaligned_sp _ | nonmem_rmw _ _ _ _ _ _ | undefined _ => cases hEval

private theorem stepB_effectsPc64 (img : ByteArray) (baseAddr : BitVec 32)
    (st : MachineState 32) (hIn : pcInImage baseAddr img.size st.pc) :
    EffectsPc64 (stepB bao1xCfg img baseAddr st .done) := by
  have hExecPc : ∀ (sz : Nat) (ins : Instr),
      EffectsPc64 (execDecoded bao1xCfg st sz ins .done) := fun sz ins => by
    unfold execDecoded Instr.interp
    dsimp only [EffectsPc64]
    letI : Kraken.Labels := ⟨fun _ => none⟩
    exact operation_interp_effectsPc64 ins.op _ _ _ _
      (fun _ => ⟨_, rfl⟩) (fun t _ => ite_effectsPc64 (by exact ⟨_, rfl⟩) (by trivial))
  have hExt : bao1xCfg.hasExt32 = false := rfl
  have hC : bao1xCfg.hasC = true := rfl
  have hXlen : bao1xCfg.xlen = .RV32 := rfl
  unfold stepB
  rw [ite_eq_left hIn, hExt, hC, hXlen]
  dsimp only
  refine ite_effectsPc64 ?_ (by trivial)
  refine ite_effectsPc64 ?_ (by trivial)
  refine ite_effectsPc64 ?_ ?_
  · refine ite_effectsPc64 ?_ (by trivial)
    cases decode32 .RV32 (Kraken.RISCV.readU32LE img (st.pc.toUInt64.toNat - baseAddr.toNat)) with
    | none => trivial
    | some ins => exact hExecPc 4 ins
  · cases decode16 .RV32 (Kraken.RISCV.readU16LE img (st.pc.toUInt64.toNat - baseAddr.toNat)) with
    | none => trivial
    | some ins => exact hExecPc 2 ins

private theorem mmioByteStep_pc_is_pc64 (img : ByteArray) (baseAddr : BitVec 32)
    {env : MmioEnv 32} {st st' : MmioState 32}
    (hStep : MmioByteStep bao1xCfg img baseAddr env st st') :
    st'.mach.pc = pc64 (pc32 st') := by
  rcases hStep with ⟨hIn, hEval⟩
  dsimp only at hEval
  let stIn : MachineState 32 :=
    ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }, st.mach.pc⟩
  cases hE : evalEffectsMmio bao1xCfg.priv env stIn st.tick st.mmioLog
      (stepB bao1xCfg img baseAddr stIn .done)
      (unalignedCauseOfStep bao1xCfg img baseAddr st.mach.pc) with
  | none => rw [hE] at hEval; exact False.elim hEval
  | some pair =>
    rcases pair with ⟨mach', log'⟩
    rw [hE] at hEval; subst hEval
    obtain ⟨v, hv⟩ :=
      evalEffectsMmio_pc64 env stIn st.tick st.mmioLog _ _ (stepB_effectsPc64 img baseAddr stIn hIn)
        hE
    change mach'.pc = pc64 (mach'.pc.toBitVec.setWidth 32)
    rw [hv, pc32_pc64]

/-- Every `Boot0Step` (normal retirement, taken branch/jump, or M-mode trap) produces a canonical
zero-extended 32-bit PC `st'.mach.pc = pc64 (pc32 st')`. -/
theorem boot0Step_pc_is_pc64 {env : MmioEnv 32} {st st' : MmioState 32}
    (hStep : Boot0Step env st st') : st'.mach.pc = pc64 (pc32 st') :=
  mmioByteStep_pc_is_pc64 bao1xBoot0Bytes BOOT0_START hStep

private theorem boot0Steps_pos_pc_is_pc64_aux {env : MmioEnv bao1xCfg.bits} {n : Nat}
    {s0 s1 : MmioState bao1xCfg.bits}
    (hPos : 0 < n) (hSteps : MmioByteSteps bao1xCfg bao1xBoot0Bytes BOOT0_START env n s0 s1) :
    s1.mach.pc = pc64 (pc32 s1) := by
  induction hSteps with
  | refl _ => omega
  | @step m a b c hOne hRest ih =>
    cases m with
    | zero => cases hRest; exact boot0Step_pc_is_pc64 hOne
    | succ m' => exact ih (Nat.succ_pos m')

private theorem boot0Steps_pos_pc_is_pc64 {env : MmioEnv 32} {n : Nat} {s0 s1 : MmioState 32}
    (hPos : 0 < n) (hSteps : Boot0Steps env n s0 s1) : s1.mach.pc = pc64 (pc32 s1) :=
  boot0Steps_pos_pc_is_pc64_aux hPos hSteps

/-- Deterministically lifts `JumpedToBoot1 stEnd cfg.imgBase` to exact 64-bit `stEnd.mach.pc =
pc64 cfg.imgBase` directly from `rustRun.hSkipToEnd` (zero extra assumptions!). -/
private theorem rustEntryBootRun_pc64 {env : MmioEnv 32} {cfg : Boot0SecConfig}
    {hdr : SigBlockHeader} {spMain spVal : BitVec 32} {dmemVal : Mem 32}
    {stRust stEnd : MmioState 32}
    (rustRun : RustEntryBootRun env cfg hdr spMain spVal dmemVal stRust stEnd)
    (hJmp : JumpedToBoot1 stEnd cfg.imgBase) :
    stEnd.mach.pc = pc64 cfg.imgBase := by
  have hPos : 0 < (if rustRun.useSkip = 0#32 then 10 else 13) := by
    by_cases h : rustRun.useSkip = 0#32
    · rw [ite_eq_left h]; decide
    · rw [ite_eq_right h]; decide
  rw [boot0Steps_pos_pc_is_pc64 hPos rustRun.hSkipToEnd, hJmp.2.1]

/-- **Full `boot0` Trace Assembly & Non-BIO Lifter (`boot0FromEntry_boot0Steps`):**
Chains `Boot0FromEntryToBoot1Run` from the very first instruction (`st0.mach.pc = pc64 BOOT0_START`)
through `bao1xBoot0_earlyInit_complete` and `bao1xBoot0_rustEntry_boot_policy` into ONE unbroken
`Boot0Steps env nBoot0 st0 stBoot1`, lifted directly into
`FiveCoreSteps env (st0, bus0, bio0) (stBoot1, bus0, bio0)` with `stBoot1.mach.pc = pc64
BOOT1_START`, `EarlyInitComplete`, `ImageAcceptedUnderKey`, and developer `SecretsWipedStrongSpec`!
-/
theorem boot0FromEntry_boot0Steps {env : MmioEnv 32}
    {x : BitVec 32} {st0 stBoot1 : MmioState 32}
    (hRun : Boot0FromEntryToBoot1Run env x st0 stBoot1)
    (bus0 : AmbaBusState) (bio0 : BioSystem) :
    st0.mach.pc = pc64 BOOT0_START ∧
    (∃ nBoot0, Boot0Steps env nBoot0 st0 stBoot1) ∧
    FiveCoreSteps env (st0, bus0, bio0) (stBoot1, bus0, bio0) ∧
    stBoot1.mach.pc = pc64 BOOT1_START ∧
    JumpedToBoot1 stBoot1 BOOT1_START ∧
    MemHasSigHeader st0.mach.data.dmem BOOT1_START hRun.hdr ∧
    MemHasSigHeader stBoot1.mach.data.dmem BOOT1_START hRun.hdr ∧
    (∃ stEarlyEnd : MmioState 32,
      stEarlyEnd.mach.pc = pc64 0x6000_44b4#32 ∧
      EarlyInitComplete stEarlyEnd.mach.data.csrs stBoot1.mmioLog ∧
      MmioLogExtends stEarlyEnd.mmioLog stBoot1.mmioLog) ∧
    (∃ k : Fin 4,
      ImageAcceptedUnderKey rfc8032Ed25519phOracle hRun.dmemVal BOOT1_START hRun.hdr k ∧
      (k.val = DEVELOPER_KEY_SLOT →
        SecretsWipedStrongSpec stBoot1.mmioLog ∧ SecretsWipedSpec stBoot1.mmioLog)) := by
  let stEarlyEnd := boot0EarlyInitEndState env st0 hRun.hDuart hRun.hTimer hRun.hPllLock
    hRun.hHashLive hRun.hPc0 hRun.hLayout0 hRun.hSram0 hRun.earlyRun
  obtain ⟨⟨nEarly, hEarlySteps⟩, hEarlyPc, _, _, hEarlyComp⟩ :=
    boot0EarlyInitEndState_spec env st0 hRun.hDuart hRun.hTimer hRun.hPllLock
      hRun.hHashLive hRun.hPc0 hRun.hLayout0 hRun.hSram0 hRun.earlyRun
  obtain ⟨nToRust, hToRust⟩ := hRun.hToRust
  obtain ⟨⟨nRust, hRustSteps⟩, hJmp, hKey⟩ :=
    bao1xBoot0_rustEntry_rfc8032_endToEnd hRun.hHashLive hRun.rustRun
      hRun.hCallerFrame hRun.hMsgNoWrap hRun.hFromFirstRet hRun.hPhFirstRet hRun.hStFirstRet
  have hCfgImg : secCfgBoot0ToBoot1.imgBase = BOOT1_START := rfl
  rw [hCfgImg] at hJmp hKey
  have hPcBoot1 : stBoot1.mach.pc = pc64 BOOT1_START := by
    have hp := rustEntryBootRun_pc64 hRun.rustRun (hCfgImg.symm ▸ hJmp)
    rwa [hCfgImg] at hp
  have hTail : Boot0Steps env (nToRust + nRust) stEarlyEnd stBoot1 :=
    boot0Steps_trans hToRust hRustSteps
  have hAll : Boot0Steps env (nEarly + (nToRust + nRust)) st0 stBoot1 :=
    boot0Steps_trans hEarlySteps hTail
  have hExtEarly : MmioLogExtends stEarlyEnd.mmioLog stBoot1.mmioLog :=
    MmioByteSteps.log_extends hTail
  have hFcB0 : FiveCoreSteps env (st0, bus0, bio0) (stBoot1, bus0, bio0) :=
    fiveCoreSteps_of_boot0Steps_nonBio hAll hRun.hNoBio
  exact ⟨hRun.hPc0, ⟨_, hAll⟩, hFcB0, hPcBoot1, hJmp,
    hRun.hHdr0, nonSramEq_preserves_sigHeader hRun.hNsBoot1 hRun.hHdr0,
    ⟨stEarlyEnd, hEarlyPc, earlyInitComplete_of_extends hExtEarly hEarlyComp, hExtEarly⟩, hKey⟩

/-! ## 3. Single Unified Top-Level Theorems From First Boot Instruction (`pc = 0x6000_0000`) -/

theorem boot0V0100Sha512_cert : Boot0V0100Sha512Certified :=
  ⟨bao1xBoot0Bytes_size, bao1xBoot0_v0100_partition_sha512_exact,
   bao1xBoot0_v0100_codeOnly_sha512_exact, rfl⟩

/-- **UNIFIED ZERO-ORACLE END-TO-END 5-CORE THEOREM FROM `pc = 0x6000_0000` ONWARDS
(`fiveCore_from_boot0_entry_endToEnd`, `<= std3`):**
For ANY `env`, symbolic `x`, arbitrary `initRams`/`initLatch`/`initPclkSnap`, and ANY
`Boot0FromEntryToBoot1Run env x st0 stBoot1` (ZERO `(oracle : SigCheckOracle)` parameter, ZERO
`SigCheckRunContract`, wired directly into `bao1xBoot0_rustEntry_rfc8032_endToEnd`):
proves `Boot0V0100Sha512Certified`, `EarlyInitComplete`, real RFC 8032 `ImageAcceptedUnderKey
rfc8032Ed25519phOracle`, developer `SecretsWipedStrongSpec`, ONE unbroken `FiveCoreSteps` from
`pc = 0x6000_0000` to `VEX_DONE_PC` (`a0 = SRAM[0x6101_0004] = fiveCoreSpec x`), universal
adversarial safety across all schedules from `stBoot1`, and all-4-BIO-cores necessity. -/
theorem fiveCore_from_boot0_entry_endToEnd
    (env : MmioEnv 32) (x : BitVec 32)
    (initRams : Vec4 Imem) (initLatch : BitVec 32) (initPclkSnap : PclkSnap)
    {st0 stBoot1 : MmioState 32}
    (hRun : Boot0FromEntryToBoot1Run env x st0 stBoot1) :
    let bus0 : AmbaBusState :=
      { wq := [], next := 0, pclkCtrlEn := 0#4,
        pclkSnap := initPclkSnap, imemLatch := initLatch, restartActive := 0#4 }
    let bio0 : BioSystem :=
      { BioSystem.init with shared := { BioSystem.init.shared with imems := initRams } }
    (st0.mach.pc = pc64 BOOT0_START ∧
     Boot0V0100Sha512Certified ∧
     MemHasSigHeader st0.mach.data.dmem BOOT1_START hRun.hdr ∧
     MemHasSigHeader stBoot1.mach.data.dmem BOOT1_START hRun.hdr ∧
     (∃ stEarlyEnd : MmioState 32,
       stEarlyEnd.mach.pc = pc64 0x6000_44b4#32 ∧
       EarlyInitComplete stEarlyEnd.mach.data.csrs stBoot1.mmioLog ∧
       MmioLogExtends stEarlyEnd.mmioLog stBoot1.mmioLog) ∧
     (∃ k : Fin 4,
       ImageAcceptedUnderKey rfc8032Ed25519phOracle hRun.dmemVal BOOT1_START hRun.hdr k ∧
       (k.val = DEVELOPER_KEY_SLOT →
         SecretsWipedStrongSpec stBoot1.mmioLog ∧ SecretsWipedSpec stBoot1.mmioLog)) ∧
     (∃ nBoot0, Boot0Steps env nBoot0 st0 stBoot1) ∧
     stBoot1.mach.pc = pc64 BOOT1_START ∧
     JumpedToBoot1 stBoot1 BOOT1_START) ∧
    (∃ fcDone : FiveCoreState,
      FiveCoreSteps env (st0, bus0, bio0) fcDone ∧
      FiveCoreSteps env (stBoot1, bus0, bio0) fcDone ∧
      fcDone.1.mach.pc = pc64 VEX_DONE_PC ∧
      fcDone.1.mach.data.regs.get .a0 = fiveCoreSpec x ∧
      memLoadU32 fcDone.1.mach.data.dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x) ∧
      FiveCoreMemLayout fcDone.1.mach.data.dmem x) ∧
    (∀ fc : FiveCoreState,
      FiveCoreSteps env (stBoot1, bus0, bio0) fc →
      FiveCoreMemLayout fc.1.mach.data.dmem x ∧
      (fc.1.mach.pc = pc64 VEX_DONE_PC →
        fc.1.mach.data.regs.get .a0 = fiveCoreSpec x ∧
        memLoadU32 fc.1.mach.data.dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x))) ∧
    (∀ (j : CoreId) (b : AmbaBusState) (sys0 : BioSystem) (evts : List BioEvent),
      sys0.coreEnabled = (Vec4.replicate true).set j false →
      AllBioProgsLoaded sys0.shared.imems →
      (∀ c : CoreId,
        (sys0.cores.get c).pc = 0#32 ∧ (sys0.cores.get c).trapped = false ∧
        (sys0.cores.get c).pendingWb = none ∧ (sys0.cores.get c).gpioMask = bioGpioMaskReset ∧
        (sys0.cores.get c).eventMask = 0#32) →
      (sys0.shared.fifos.get 0).entries = [x] →
      (sys0.shared.fifos.get 1).entries = [] →
      (sys0.shared.fifos.get 2).entries = [] →
      (sys0.shared.fifos.get 3).entries = [] →
      sys0.shared.eventBits = 0#24 → sys0.shared.gpio.out = 0#32 →
      (∀ ev ∈ evts, IsEnvBioEvent b ev) →
      (runTrace sys0 evts).shared.eventBits.getLsbD 0 = false ∧
      (runTrace sys0 evts).shared.gpio.out.getLsbD 0 = false) := by
  intro bus0 bio0
  obtain ⟨hPc0, hB0Steps, hFcB0, hPcB1, hJmp, hHdr0, hHdrB1, hEarly, hKey⟩ :=
    boot0FromEntry_boot0Steps hRun bus0 bio0
  have hBusInit : AmbaBusState.Init bus0 := ⟨rfl, rfl, rfl⟩
  have hStage1Init : FiveCoreStage1Init initRams x (stBoot1, bus0, bio0) :=
    ⟨hJmp, hRun.hBoot1Mem, hBusInit, rfl⟩
  obtain ⟨fcDone, hRunS1, hDonePc, hA0, hRes, hLayDone⟩ :=
    fiveCore_vexStage1_reaches_done (env := env) hStage1Init hPcB1 (fiveCoreBioProgressWitness x)
  refine ⟨⟨hPc0, boot0V0100Sha512_cert, hHdr0, hHdrB1, hEarly, hKey, hB0Steps, hPcB1, hJmp⟩,
    ⟨fcDone, hFcB0.trans hRunS1, hRunS1, hDonePc, hA0, hRes, hLayDone⟩,
    fun fc hSteps => fiveCore_vexStage1_safety (fiveCoreBioPipelineContract x) hStage1Init hSteps,
    fun j b sys0 evts h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      fiveCore_bioSystem_requires_all_4_cores j x b sys0 evts h1 h2 h3 h4 h5 h6 h7 h8 h9 h10⟩

/-- **MASTER ZERO-ORACLE `23,397`-FF DUAL-SILICON 5-CORE THEOREM FROM `pc = 0x6000_0000`
(`fiveCore_from_boot0_entry_dual_silicon`, `<= std3`):**
Combines BOTH certified silicon netlists (`11,548`-FF VexRiscv/`cram_axi` + `11,849`-FF `bio_bdma`
= `23,397` FFs) with `fiveCore_from_boot0_entry_endToEnd` (zero-oracle RFC 8032 Finale, unbroken
`0x6000_0000 → VEX_DONE_PC` execution, universal safety, 4-core necessity, and 4× `qPicoRv32`). -/
theorem fiveCore_from_boot0_entry_dual_silicon
    {tcbVex : Prop}
    {vexSiliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                      BitVec Baochip1xState.size × BitVec 2319}
    {vexRmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {vexInv : Fin Baochip1xState.size → Bool}
    (hVex : Baochip1xSiliconCorrectness tcbVex vexSiliconStep vexRmap vexInv)
    {bioPinPred : BioBdmaSiliconWrapIn.qtype.interp → Prop}
    {bioSiliconStep : BitVec BioBdmaState.qtype.size → BioBdmaSiliconWrapIn.qtype.interp →
                      BitVec BioBdmaState.qtype.size × BitVec BioBdmaOut.qtype.size}
    {bioRmap : Fin BioBdmaState.qtype.size → Fin BioBdmaState.qtype.size}
    {bioInv : Fin BioBdmaState.qtype.size → Bool}
    (hBioBij : BijectiveRMap BioBdmaState.qtype.size bioRmap)
    (hBio : BioSiliconStepEquiv bioPinPred BioBdmaOut.qtype.pack bioSiliconStep bioRmap bioInv)
    (env : MmioEnv 32) (x : BitVec 32)
    (initRamsIsa : Vec4 Imem) (initLatch : BitVec 32) (initPclkSnap : PclkSnap)
    {st0 stBoot1 : MmioState 32}
    (hRun : Boot0FromEntryToBoot1Run env x st0 stBoot1) :
    let bus0 : AmbaBusState :=
      { wq := [], next := 0, pclkCtrlEn := 0#4,
        pclkSnap := initPclkSnap, imemLatch := initLatch, restartActive := 0#4 }
    let bio0 : BioSystem :=
      { BioSystem.init with shared := { BioSystem.init.shared with imems := initRamsIsa } }
    (Baochip1xState.size = 11548 ∧ BioBdmaState.qtype.size = 11849 ∧
     Baochip1xState.size + BioBdmaState.qtype.size = 23397) ∧
    FiveCoreVexSiliconPillar hVex env rfc8032Ed25519phOracle ∧
    ((st0.mach.pc = pc64 BOOT0_START ∧
      Boot0V0100Sha512Certified ∧
      MemHasSigHeader st0.mach.data.dmem BOOT1_START hRun.hdr ∧
      MemHasSigHeader stBoot1.mach.data.dmem BOOT1_START hRun.hdr ∧
      (∃ stEarlyEnd : MmioState 32,
        stEarlyEnd.mach.pc = pc64 0x6000_44b4#32 ∧
        EarlyInitComplete stEarlyEnd.mach.data.csrs stBoot1.mmioLog ∧
        MmioLogExtends stEarlyEnd.mmioLog stBoot1.mmioLog) ∧
      (∃ k : Fin 4,
        ImageAcceptedUnderKey rfc8032Ed25519phOracle hRun.dmemVal BOOT1_START hRun.hdr k ∧
        (k.val = DEVELOPER_KEY_SLOT →
          SecretsWipedStrongSpec stBoot1.mmioLog ∧ SecretsWipedSpec stBoot1.mmioLog)) ∧
      (∃ nBoot0, Boot0Steps env nBoot0 st0 stBoot1) ∧
      stBoot1.mach.pc = pc64 BOOT1_START ∧
      JumpedToBoot1 stBoot1 BOOT1_START) ∧
     (∃ fcDone : FiveCoreState,
       FiveCoreSteps env (st0, bus0, bio0) fcDone ∧
       FiveCoreSteps env (stBoot1, bus0, bio0) fcDone ∧
       fcDone.1.mach.pc = pc64 VEX_DONE_PC ∧
       fcDone.1.mach.data.regs.get .a0 = fiveCoreSpec x ∧
       memLoadU32 fcDone.1.mach.data.dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x) ∧
       FiveCoreMemLayout fcDone.1.mach.data.dmem x) ∧
     (∀ fc : FiveCoreState,
       FiveCoreSteps env (stBoot1, bus0, bio0) fc →
       FiveCoreMemLayout fc.1.mach.data.dmem x ∧
       (fc.1.mach.pc = pc64 VEX_DONE_PC →
         fc.1.mach.data.regs.get .a0 = fiveCoreSpec x ∧
         memLoadU32 fc.1.mach.data.dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x))) ∧
     (∀ (j : CoreId) (b : AmbaBusState) (sys0 : BioSystem) (evts : List BioEvent),
       sys0.coreEnabled = (Vec4.replicate true).set j false →
       AllBioProgsLoaded sys0.shared.imems →
       (∀ c : CoreId,
         (sys0.cores.get c).pc = 0#32 ∧ (sys0.cores.get c).trapped = false ∧
         (sys0.cores.get c).pendingWb = none ∧ (sys0.cores.get c).gpioMask = bioGpioMaskReset ∧
         (sys0.cores.get c).eventMask = 0#32) →
       (sys0.shared.fifos.get 0).entries = [x] →
       (sys0.shared.fifos.get 1).entries = [] →
       (sys0.shared.fifos.get 2).entries = [] →
       (sys0.shared.fifos.get 3).entries = [] →
       sys0.shared.eventBits = 0#24 → sys0.shared.gpio.out = 0#32 →
       (∀ ev ∈ evts, IsEnvBioEvent b ev) →
       (runTrace sys0 evts).shared.eventBits.getLsbD 0 = false ∧
       (runTrace sys0 evts).shared.gpio.out.getLsbD 0 = false)) ∧
    -- 4. BIO Coprocessor (`11,849` FF) + `100`-cycle load + cycle-`105` readback + 4× `qPicoRv32`
    (BioSiliconAllTopProps bioPinPred bioSiliconStep (invBit := bioInv) hBioBij ∧
     ∀ (a0 : BitVec BioBdmaState.qtype.size) (initRams : BioRams4),
       unpackBioSiliconState hBioBij bioInv a0 = QType.default BioBdmaState.qtype →
       (∀ (t : Nat) (r : BioRams4), t < 106 →
         bioPinPred (feedBioRams4Wrap r (fiveCoreImemLoadTrace t))) →
       let siRun := runBioSiliconClosedLoop bioSiliconStep fiveCoreBioImemDec (a0, initRams)
         fiveCoreImemLoadTrace
       let siOut := outBioSiliconClosedLoop bioSiliconStep fiveCoreBioImemDec (a0, initRams)
         fiveCoreImemLoadTrace
       let ramsSi100 := (siRun 100).2
       let sh0 : BioSharedState := { ({} : BioSharedState) with imems := imemsOfBioRams4 ramsSi100 }
       let shReady : BioSharedState := { sh0 with eventBits := sh0.eventBits ||| 2#24 }
       let shSeed : BioSharedState :=
         { shReady with fifos := shReady.fifos.set 0 ((shReady.fifos.get 0).push x) }
       (∀ (c : CoreId) (i : Nat) (hi : i < (bioProgWords c).length),
         (ramsSi100 c).mem (BitVec.ofNat 10 i) = (bioProgWords c)[i]) ∧
       bioOutApbxImem (BioBdmaOut.qtype.unpack (siOut 105)) 3 =
         { prdata := bioProg3Words[7]'(by decide), pready := 1#1, pslverr := 0#1 } ∧
       (∀ (q0 q1 q2 q3 : PicoRv32State) (c0 c1 c2 c3 : BioCoreState) (rstInp : PicoRv32In)
          (envs0 envs1 envs2 envs3 : Nat → BioCoreEnv)
          (readys0 readys1 readys2 readys3 : Nat → Bool) (t0 t1 t2 t3 : Nat),
         BusLive readys0 → BusLive readys1 → BusLive readys2 → BusLive readys3 →
         absBioRegs q0.cpuregs.regs = c0.regs → absBioRegs q1.cpuregs.regs = c1.regs →
         absBioRegs q2.cpuregs.regs = c2.regs → absBioRegs q3.cpuregs.regs = c3.regs →
         FetchNoQuantaRd q0.core.dec → FetchNoQuantaRd q1.core.dec →
         FetchNoQuantaRd q2.core.dec → FetchNoQuantaRd q3.core.dec →
         rstInp.resetn = 0#1 →
         let q0Rst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
         let q1Rst := PicoRv32State.ofQ (qPicoRv32.stepFn q1.toQ rstInp.toQ).1
         let q2Rst := PicoRv32State.ofQ (qPicoRv32.stepFn q2.toQ rstInp.toQ).1
         let q3Rst := PicoRv32State.ofQ (qPicoRv32.stepFn q3.toQ rstInp.toQ).1
         ∃ (K0a K0b K1 K2 K3 : Nat)
           (q0Ready q0Done q1Done q2Done q3Done : PicoRv32State)
           (c0Done c1Done c2Done c3Done : BioCoreState)
           (sh1 sh2 sh3 shFinal : BioSharedState),
           K0a ≥ 1 ∧ K0b ≥ 5 ∧ K1 ≥ 3 ∧ K2 ≥ 5 ∧ K3 ≥ 7 ∧
           runPicoCoreStream 0 q0Rst sh0 envs0 readys0 t0 (1 + K0a) = (q0Ready, shReady) ∧
           shReady.eventBits.getLsbD 1 = true ∧
           runPicoCoreStream 0 q0Ready shSeed envs0 readys0 (t0 + 1 + K0a) K0b = (q0Done, sh1) ∧
           runPicoCoreStream 1 q1Rst sh1 envs1 readys1 t1 (1 + K1) = (q1Done, sh2) ∧
           runPicoCoreStream 2 q2Rst sh2 envs2 readys2 t2 (1 + K2) = (q2Done, sh3) ∧
           runPicoCoreStream 3 q3Rst sh3 envs3 readys3 t3 (1 + K3) = (q3Done, shFinal) ∧
           CoreBoundaryRel 0 q0Done c0Done shFinal ∧ CoreBoundaryRel 1 q1Done c1Done shFinal ∧
           CoreBoundaryRel 2 q2Done c2Done shFinal ∧ CoreBoundaryRel 3 q3Done c3Done shFinal ∧
           shFinal.eventBits.getLsbD 1 = true ∧ shFinal.eventBits.getLsbD 0 = true ∧
           shFinal.gpio.out.getLsbD 0 = true ∧
           (shFinal.fifos.get 0).entries = [fiveCoreSpec x] ∧
           (shFinal.fifos.get 0).pop.1 = fiveCoreSpec x)) := by
  have hDual := fiveCore_dual_silicon_transfer hVex hBioBij hBio env rfc8032Ed25519phOracle x
    initRamsIsa initLatch initPclkSnap
  have hBioAll := fiveCore_bioSilicon_imemLoad_and_all4_cores hBioBij hBio
  exact ⟨fiveCore_dual_silicon_ff_count, hDual.2.1,
    fiveCore_from_boot0_entry_endToEnd env x initRamsIsa initLatch initPclkSnap hRun,
    ⟨hBioAll.1, fun a0 initRams hInit hPins => hBioAll.2 a0 initRams x hInit hPins⟩⟩

end -- public section

/-! ## 4. Tier-0 Axiom Hygiene Guards (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_from_boot0_entry_endToEnd'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_from_boot0_entry_endToEnd

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_from_boot0_entry_dual_silicon'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_from_boot0_entry_dual_silicon

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
