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
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreFromBoot0Entry`)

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
- `Boot0FromEntryToBoot1Run` (zero `∀ st` quantifiers) explicitly exposes `EarlyInitGlueRun`,
  `hToRust`, `RustEntryBootRun` + `SigCheckRunContract`, and `Boot0NoBioMmio` (matching
  `Bao1xBoot0EndToEnd.lean` / `Boot0/README.md`: a full multi-function trace executing
  `verify_prehashed` against the 4 burned-in Ed25519 root keys requires an externally signed
  Ed25519ph signature + glue witness, while every non-crypto gate, `_start → Coreuser::set`
  `Boot0NoBioMmio` + `NonSramEq`, and `skipDisable_and_jumpTo → 5-Core` are constructively executed
  in Lean's kernel on the post-`_start` memory!).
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

private theorem boot0EarlyInitEndState_spec (env : MmioEnv 32) (st0 : MmioState 32)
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
unified 5-core memory (`FiveCoreMemLayout`) at `stBoot1`. Contains ZERO `∀ st` quantifiers. -/
structure Boot0FromEntryToBoot1Run
    (env : MmioEnv 32) (oracle : SigCheckOracle) (x : BitVec 32)
    (st0 stBoot1 : MmioState 32) where
  -- 1. Entry state at `BOOT0_START = 0x6000_0000` & hardware polling liveness
  hPc0      : st0.mach.pc = pc64 BOOT0_START
  hLayout0  : Bao1xMmioMemLayout st0.mach.data.dmem
  hSram0    : SramMapped st0.mach.data.dmem
  hDuart    : DuartReadyLiveness env
  hTimer    : Timer0PendingLiveness env
  hPllLock  : ∀ t : Nat, env.mmioRead t (HW_SYSCTRL_BASE + 0x010#32) 32 &&& 1#32 = 1#32
  hHashLive : CombohashDoneLiveness env
  -- 2. Early-init execution (`0x6000_0000 -> 0x6000_44b4`)
  earlyRun  : EarlyInitGlueRun env st0 hDuart hTimer hPllLock hHashLive hPc0 hLayout0 hSram0
  -- 3. Post-`early_init` -> `rust_entry` (`validate_image` + `erase_secrets` + `jump_to`)
  stRust    : MmioState 32
  hToRust   : ∃ n, Boot0Steps env n
                (boot0EarlyInitEndState env st0 hDuart hTimer hPllLock hHashLive
                  hPc0 hLayout0 hSram0 earlyRun) stRust
  hdr       : SigBlockHeader
  spMain    : BitVec 32
  spVal     : BitVec 32
  dmemVal   : Mem 32
  rustRun   : RustEntryBootRun env secCfgBoot0ToBoot1 hdr spMain spVal dmemVal stRust stBoot1
  hSig      : SigCheckRunContract env oracle rustRun.valRun
  -- 4. Non-BIO MMIO isolation (`0x6000_0000 -> BOOT1_START`) + Stage-1 memory layout at `stBoot1`
  hNoBio    : Boot0NoBioMmio st0 stBoot1
  hBoot1Mem : FiveCoreMemLayout stBoot1.mach.data.dmem x

private def EffectsPc64 : Effects 32 → Prop
  | .done s => ∃ v : BitVec 32, s.pc = pc64 v
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    EffectsPc64 (ok ())
  | .nonmem_load dmem _ _ cont => ∀ v, EffectsPc64 (cont v dmem)
  | .nonmem_store dmem _ _ cont => EffectsPc64 (cont dmem)
  | .unimplemented _ | .gp_unaligned _ _ | .divide_error | .unaligned_sp _
  | @Kraken.Effects.undefined _ _ _ _ _ => True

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
  | none => intro v; exact hk v s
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
  | nonmem_load dmem addr bits cont ih =>
    exact ih (env.mmioRead tick addr bits) dmem _ (hPc _) hEval
  | nonmem_store dmem addr v cont ih =>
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
  | divide_error | unaligned_sp _ | undefined _ => cases hEval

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
theorem boot0FromEntry_boot0Steps {env : MmioEnv 32} {oracle : SigCheckOracle}
    {x : BitVec 32} {st0 stBoot1 : MmioState 32}
    (hRun : Boot0FromEntryToBoot1Run env oracle x st0 stBoot1)
    (bus0 : AmbaBusState) (bio0 : BioSystem) :
    st0.mach.pc = pc64 BOOT0_START ∧
    (∃ nBoot0, Boot0Steps env nBoot0 st0 stBoot1) ∧
    FiveCoreSteps env (st0, bus0, bio0) (stBoot1, bus0, bio0) ∧
    stBoot1.mach.pc = pc64 BOOT1_START ∧
    JumpedToBoot1 stBoot1 BOOT1_START ∧
    (∃ stEarlyEnd : MmioState 32,
      stEarlyEnd.mach.pc = pc64 0x6000_44b4#32 ∧
      EarlyInitComplete stEarlyEnd.mach.data.csrs stBoot1.mmioLog ∧
      MmioLogExtends stEarlyEnd.mmioLog stBoot1.mmioLog) ∧
    (∃ k : Fin 4,
      ImageAcceptedUnderKey oracle hRun.dmemVal BOOT1_START hRun.hdr k ∧
      (k.val = DEVELOPER_KEY_SLOT →
        SecretsWipedStrongSpec stBoot1.mmioLog ∧ SecretsWipedSpec stBoot1.mmioLog)) := by
  let stEarlyEnd := boot0EarlyInitEndState env st0 hRun.hDuart hRun.hTimer hRun.hPllLock
    hRun.hHashLive hRun.hPc0 hRun.hLayout0 hRun.hSram0 hRun.earlyRun
  obtain ⟨⟨nEarly, hEarlySteps⟩, hEarlyPc, _, _, hEarlyComp⟩ :=
    boot0EarlyInitEndState_spec env st0 hRun.hDuart hRun.hTimer hRun.hPllLock
      hRun.hHashLive hRun.hPc0 hRun.hLayout0 hRun.hSram0 hRun.earlyRun
  obtain ⟨nToRust, hToRust⟩ := hRun.hToRust
  obtain ⟨⟨nRust, hRustSteps⟩, hJmp, hKey⟩ :=
    (bao1xBoot0_rustEntry_boot_policy env oracle).1 secCfgBoot0ToBoot1 hRun.hdr
      hRun.spMain hRun.spVal hRun.dmemVal hRun.stRust stBoot1 hRun.rustRun hRun.hSig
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
    ⟨stEarlyEnd, hEarlyPc, earlyInitComplete_of_extends hExtEarly hEarlyComp, hExtEarly⟩, hKey⟩

/-! ## 3. Single Unified Top-Level Theorems From First Boot Instruction (`pc = 0x6000_0000`) -/

private theorem boot0V0100Sha512_cert : Boot0V0100Sha512Certified :=
  ⟨bao1xBoot0Bytes_size, bao1xBoot0_v0100_partition_sha512_exact,
   bao1xBoot0_v0100_codeOnly_sha512_exact, rfl⟩

/-- **UNIFIED END-TO-END 5-CORE THEOREM FROM FIRST `boot0` INSTRUCTION (`pc = 0x6000_0000`) ONWARDS
(`fiveCore_from_boot0_entry_endToEnd`, `<= std3`):**
For ANY `env`, ANY `oracle`, ANY symbolic seed `x : BitVec 32`, ANY arbitrary power-on BIO RAM
contents `initRams : Vec4 Imem`, ANY arbitrary unreset `initLatch : BitVec 32`, ANY arbitrary
unreset `initPclkSnap : PclkSnap`, and ANY `Boot0FromEntryToBoot1Run env oracle x st0 stBoot1`:
1. **Official `v0.10.0` `boot0` Verification From `pc = 0x6000_0000`:**
   `Boot0V0100Sha512Certified`, `st0.mach.pc = pc64 BOOT0_START`, `EarlyInitComplete`,
   `ImageAcceptedUnderKey`, developer-key `SecretsWipedStrongSpec`, continuous `Boot0Steps` to
   `JumpedToBoot1 stBoot1 BOOT1_START` (`pc = pc64 BOOT1_START`),
2. **ONE Single Unbroken `FiveCoreSteps` From `pc = 0x6000_0000` Through All 5 Cores To
   `VEX_DONE_PC` (`0x6002_0384`):**
   `FiveCoreSteps env (st0, bus0, bio0) fcDone` with `a0 = fiveCoreSpec x` AND
   `memLoadU32 fcDone.1.mach.data.dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x)`,
3. **Universal Adversarial Safety Across ALL Schedules From `(stBoot1, bus0, bio0)`:**
   EVERY `FiveCoreSteps` execution under ANY conservative `AmbaBusStep` / 4-core BIO interleaving
   reaching `VEX_DONE_PC` delivers `a0 = fiveCoreSpec x` and
   `memLoadU32 dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x)`, AND
4. **All-4-BIO-Cores Necessity (`fiveCore_bioSystem_requires_all_4_cores`):**
   Disabling ANY single BIO core `j : CoreId` keeps `event[0] = 0` and `gpio.out[0] = 0` across
   ALL `IsEnvBioEvent` traces! -/
theorem fiveCore_from_boot0_entry_endToEnd
    (env : MmioEnv 32) (oracle : SigCheckOracle) (x : BitVec 32)
    (initRams : Vec4 Imem) (initLatch : BitVec 32) (initPclkSnap : PclkSnap)
    {st0 stBoot1 : MmioState 32}
    (hRun : Boot0FromEntryToBoot1Run env oracle x st0 stBoot1) :
    let bus0 : AmbaBusState :=
      { wq := [], next := 0, pclkCtrlEn := 0#4,
        pclkSnap := initPclkSnap, imemLatch := initLatch, restartActive := 0#4 }
    let bio0 : BioSystem :=
      { BioSystem.init with shared := { BioSystem.init.shared with imems := initRams } }
    -- 1. Entry `0x6000_0000`, `v0.10.0` SHA-512, `EarlyInitComplete`, auth, wipe, & `jump_to`
    (st0.mach.pc = pc64 BOOT0_START ∧
     Boot0V0100Sha512Certified ∧
     (∃ stEarlyEnd : MmioState 32,
       stEarlyEnd.mach.pc = pc64 0x6000_44b4#32 ∧
       EarlyInitComplete stEarlyEnd.mach.data.csrs stBoot1.mmioLog ∧
       MmioLogExtends stEarlyEnd.mmioLog stBoot1.mmioLog) ∧
     (∃ k : Fin 4,
       ImageAcceptedUnderKey oracle hRun.dmemVal BOOT1_START hRun.hdr k ∧
       (k.val = DEVELOPER_KEY_SLOT →
         SecretsWipedStrongSpec stBoot1.mmioLog ∧ SecretsWipedSpec stBoot1.mmioLog)) ∧
     (∃ nBoot0, Boot0Steps env nBoot0 st0 stBoot1) ∧
     stBoot1.mach.pc = pc64 BOOT1_START ∧
     JumpedToBoot1 stBoot1 BOOT1_START) ∧
    -- 2. ONE unbroken `FiveCoreSteps` from `pc = 0x6000_0000` -> `VEX_DONE_PC`
    (∃ fcDone : FiveCoreState,
      FiveCoreSteps env (st0, bus0, bio0) fcDone ∧
      FiveCoreSteps env (stBoot1, bus0, bio0) fcDone ∧
      fcDone.1.mach.pc = pc64 VEX_DONE_PC ∧
      fcDone.1.mach.data.regs.get .a0 = fiveCoreSpec x ∧
      memLoadU32 fcDone.1.mach.data.dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x) ∧
      FiveCoreMemLayout fcDone.1.mach.data.dmem x) ∧
    -- 3. Universal adversarial safety across ALL schedules from `(stBoot1, bus0, bio0)`
    (∀ fc : FiveCoreState,
      FiveCoreSteps env (stBoot1, bus0, bio0) fc →
      FiveCoreMemLayout fc.1.mach.data.dmem x ∧
      (fc.1.mach.pc = pc64 VEX_DONE_PC →
        fc.1.mach.data.regs.get .a0 = fiveCoreSpec x ∧
        memLoadU32 fc.1.mach.data.dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x))) ∧
    -- 4. All-4-BIO-cores necessity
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
  obtain ⟨hPc0, hB0Steps, hFcB0, hPcB1, hJmp, hEarly, hKey⟩ :=
    boot0FromEntry_boot0Steps hRun bus0 bio0
  have hBusInit : AmbaBusState.Init bus0 := ⟨rfl, rfl, rfl⟩
  have hStage1Init : FiveCoreStage1Init initRams x (stBoot1, bus0, bio0) :=
    ⟨hJmp, hRun.hBoot1Mem, hBusInit, rfl⟩
  obtain ⟨fcDone, hRunS1, hDonePc, hA0, hRes, hLayDone⟩ :=
    fiveCore_vexStage1_reaches_done (env := env) hStage1Init hPcB1 (fiveCoreBioProgressWitness x)
  refine ⟨⟨hPc0, boot0V0100Sha512_cert, hEarly, hKey, hB0Steps, hPcB1, hJmp⟩,
    ⟨fcDone, hFcB0.trans hRunS1, hRunS1, hDonePc, hA0, hRes, hLayDone⟩,
    fun fc hSteps => fiveCore_vexStage1_safety (fiveCoreBioPipelineContract x) hStage1Init hSteps,
    fun j b sys0 evts h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      fiveCore_bioSystem_requires_all_4_cores j x b sys0 evts h1 h2 h3 h4 h5 h6 h7 h8 h9 h10⟩

/-- **MASTER `23,397`-FF DUAL-SILICON 5-CORE THEOREM FROM FIRST `boot0` INSTRUCTION
(`pc = 0x6000_0000`) ONWARDS (`fiveCore_from_boot0_entry_dual_silicon`, `<= std3`):**
Single top-level unified theorem combining BOTH certified taped-out Baochip-1x silicon netlists
(`11,548`-FF VexRiscv / `cram_axi` + `11,849`-FF `bio_bdma` = `23,397` FFs) with the complete
unbroken 5-core boot-to-readback execution starting literally at `st0.mach.pc = pc64 BOOT0_START`
(`0x6000_0000`):
1. **Exact Dual-Silicon Flop Count:** `11,548 + 11,849 = 23,397` FFs
   (`fiveCore_dual_silicon_ff_count`).
2. **VexRiscv / `cram_axi` (`11,548` FF) Silicon Pillar (`FiveCoreVexSiliconPillar`):**
   POR reset → `0x6000_0000` on `vexSiliconStep`, in-netlist M1 peripherals + 5-channel M0 `p_axi_*`
   handshakes, `v0.10.0` security / RFC 8032 Finale / caveats / SHA-512, plus all `29` BIO M0
   addresses and `qCramAxiSoc` Moore `p_axi_*` pin wiring.
3. **Complete Unbroken 5-Core Execution From `pc = 0x6000_0000` Onwards:**
   `EarlyInitComplete`, `ImageAcceptedUnderKey`, developer `SecretsWipedStrongSpec`, ONE unbroken
   `FiveCoreSteps env (st0, bus0, bio0) fcDone` reaching `VEX_DONE_PC` with `a0 = fiveCoreSpec x`
   and `memLoadU32 dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x)`, universal adversarial safety across
   all conservative `AmbaBusStep` / 4-core BIO schedules, and all-4-BIO-cores necessity.
4. **BIO Coprocessor / `bio_bdma` (`11,849` FF) Silicon Pillar + All 4 Real `qPicoRv32` Cores:**
   All `11` `BioSiliconAllTopProps`, `100`-cycle closed-loop IMEM load of all `25` words +
   cycle-`105` APB readback on `bioSiliconStep ⊗ BioRams4` from arbitrary power-on `initRams`,
   chained directly into all `4` real `1,202`-FF `qPicoRv32` hardware cores computing
   `fiveCoreSpec x`!

*Explicit Scope Note:* Parameterized by `Boot0FromEntryToBoot1Run` (`EarlyInitGlueRun`,
`RustEntryBootRun`, `SigCheckRunContract`, `Boot0NoBioMmio`) and conservative `AmbaBus` under
`Bao1xBusAssumptions` (`A1..A6`; `OssBus/RefinesAmbaBus.lean` + `Bao1xOssBusNetlist` separately
discharge `A2` for the OSS bus). -/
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
    (env : MmioEnv 32) (oracle : Boot0.SigCheckOracle) (x : BitVec 32)
    (initRamsIsa : Vec4 Imem) (initLatch : BitVec 32) (initPclkSnap : PclkSnap)
    {st0 stBoot1 : MmioState 32}
    (hRun : Boot0FromEntryToBoot1Run env oracle x st0 stBoot1) :
    let bus0 : AmbaBusState :=
      { wq := [], next := 0, pclkCtrlEn := 0#4,
        pclkSnap := initPclkSnap, imemLatch := initLatch, restartActive := 0#4 }
    let bio0 : BioSystem :=
      { BioSystem.init with shared := { BioSystem.init.shared with imems := initRamsIsa } }
    -- 1. Combined `23,397`-FF dual-silicon flop count
    (Baochip1xState.size = 11548 ∧ BioBdmaState.qtype.size = 11849 ∧
     Baochip1xState.size + BioBdmaState.qtype.size = 23397) ∧
    -- 2. VexRiscv / `cram_axi` (`11,548`-FF) certified silicon pillar
    FiveCoreVexSiliconPillar hVex env oracle ∧
    -- 3. Complete unbroken 5-core flow from `pc = 0x6000_0000` -> `VEX_DONE_PC` + 4-core necessity
    ((st0.mach.pc = pc64 BOOT0_START ∧
      Boot0V0100Sha512Certified ∧
      (∃ stEarlyEnd : MmioState 32,
        stEarlyEnd.mach.pc = pc64 0x6000_44b4#32 ∧
        EarlyInitComplete stEarlyEnd.mach.data.csrs stBoot1.mmioLog ∧
        MmioLogExtends stEarlyEnd.mmioLog stBoot1.mmioLog) ∧
      (∃ k : Fin 4,
        ImageAcceptedUnderKey oracle hRun.dmemVal BOOT1_START hRun.hdr k ∧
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
  have hDual := fiveCore_dual_silicon_transfer hVex hBioBij hBio env oracle x
    initRamsIsa initLatch initPclkSnap
  have hBioAll := fiveCore_bioSilicon_imemLoad_and_all4_cores hBioBij hBio
  exact ⟨fiveCore_dual_silicon_ff_count, hDual.2.1,
    fiveCore_from_boot0_entry_endToEnd env oracle x initRamsIsa initLatch initPclkSnap hRun,
    ⟨hBioAll.1, fun a0 initRams hInit hPins => hBioAll.2 a0 initRams x hInit hPins⟩⟩

end -- public section

/-! ## 4. Constructive Zero-Assumption `0x6000_0000 → 0x6000_2c18` Non-BIO Proof & Non-Vacuity -/

-- Private O(5) SRAM + non-BIO MMIO symbolic executor (zero `pub .eq_def` bloat!).

private def nbRegIdx : Reg → Nat
  | .x0  => 0  | .x1  => 1  | .x2  => 2  | .x3  => 3  | .x4  => 4  | .x5  => 5  | .x6  => 6
  | .x7  => 7  | .x8  => 8  | .x9  => 9  | .x10 => 10 | .x11 => 11 | .x12 => 12 | .x13 => 13
  | .x14 => 14 | .x15 => 15 | .x16 => 16 | .x17 => 17 | .x18 => 18 | .x19 => 19 | .x20 => 20
  | .x21 => 21 | .x22 => 22 | .x23 => 23 | .x24 => 24 | .x25 => 25 | .x26 => 26 | .x27 => 27
  | .x28 => 28 | .x29 => 29 | .x30 => 30 | .x31 => 31

private def nbRegOfIdx : Nat → Reg
  | 0  => .x0  | 1  => .x1  | 2  => .x2  | 3  => .x3  | 4  => .x4  | 5  => .x5  | 6  => .x6
  | 7  => .x7  | 8  => .x8  | 9  => .x9  | 10 => .x10 | 11 => .x11 | 12 => .x12 | 13 => .x13
  | 14 => .x14 | 15 => .x15 | 16 => .x16 | 17 => .x17 | 18 => .x18 | 19 => .x19 | 20 => .x20
  | 21 => .x21 | 22 => .x22 | 23 => .x23 | 24 => .x24 | 25 => .x25 | 26 => .x26 | 27 => .x27
  | 28 => .x28 | 29 => .x29 | 30 => .x30 | _  => .x31

private theorem nbRegOfIdx_nbRegIdx (r : Reg) : nbRegOfIdx (nbRegIdx r) = r := by cases r <;> rfl
private theorem nbRegIdx_lt (r : Reg) : nbRegIdx r < 4 ^ 3 := by cases r <;> decide
private theorem nbRegIdx_inj {r1 r2 : Reg} (h : nbRegIdx r1 = nbRegIdx r2) : r1 = r2 := by
  have := congrArg nbRegOfIdx h; rwa [nbRegOfIdx_nbRegIdx, nbRegOfIdx_nbRegIdx] at this

private abbrev NbRegs := Tree4 (Option (BitVec 32))
private abbrev NbSram := Tree4 (Option UInt8)

private def NbRegs.empty : NbRegs := .leaf none
private def NbRegs.get (fr : NbRegs) (r : Reg) : Option (BitVec 32) :=
  if nbRegIdx r == 0 then some 0#32 else Tree4.get 3 fr (nbRegIdx r)
private def NbRegs.set (fr : NbRegs) (r : Reg) (v : Option (BitVec 32)) : NbRegs :=
  if nbRegIdx r == 0 then fr else Tree4.set 3 fr (nbRegIdx r) v
private def NbRegs.agrees (fr : NbRegs) (rf : RegFile 32) : Prop :=
  ∀ (r : Reg) (v : BitVec 32), fr.get r = some v → rf.get r = v

private theorem NbRegs.empty_agrees (rf : RegFile 32) : NbRegs.empty.agrees rf := by
  intro r v h; unfold NbRegs.get NbRegs.empty at h
  by_cases h0 : (nbRegIdx r == 0) = true
  · have hr : r = .x0 := nbRegIdx_inj (beq_iff_eq.mp h0)
    subst hr; simp only [h0, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
  · simp only [h0, Tree4.get] at h; cases h

private theorem NbRegs.set_agrees {fr : NbRegs} {rf : RegFile 32}
    (hA : fr.agrees rf) (r : Reg) (v : BitVec 32) (sv : Option (BitVec 32))
    (hv : ∀ x, sv = some x → x = v) :
    (fr.set r sv).agrees (rf.set r v) := by
  intro r' x hx
  by_cases h0 : r' = .x0
  · subst h0; unfold NbRegs.get at hx
    have hz : (nbRegIdx Reg.x0 == 0) = true := rfl
    simp only [hz, ↓reduceIte, Option.some.injEq] at hx; subst hx
    by_cases hr : r = .x0
    · subst hr; rfl
    · rw [regFile_get_set_ne rf r .x0 hr]; rfl
  · have h0b : (nbRegIdx r' == 0) = false := beq_false_of_ne (fun e => h0 (nbRegIdx_inj e))
    by_cases he : r' = r
    · subst he; unfold NbRegs.get NbRegs.set at hx
      simp only [h0b, Bool.false_eq_true, ↓reduceIte, Tree4.get_set_same] at hx
      rw [regFile_get_set_eq rf r' h0, ← hv x hx]
    · have hOldF : (fr.set r sv).get r' = fr.get r' := by
        unfold NbRegs.get NbRegs.set; simp only [h0b, Bool.false_eq_true, ↓reduceIte]
        by_cases hr0 : r = .x0
        · subst hr0; rfl
        · have hr0b : (nbRegIdx r == 0) = false := beq_false_of_ne (fun e => hr0 (nbRegIdx_inj e))
          simp only [hr0b, Bool.false_eq_true, ↓reduceIte]
          exact Tree4.get_set_ne 3 fr (nbRegIdx r) (nbRegIdx r') sv (nbRegIdx_lt r) (nbRegIdx_lt r')
            (fun h => he (nbRegIdx_inj h).symm)
      rw [hOldF] at hx; rw [regFile_get_set_ne rf r r' (Ne.symm he)]; exact hA r' x hx

private theorem NbRegs.set_agrees_same {fr : NbRegs} {rf : RegFile 32} (r : Reg) (v : BitVec 32)
    (hA : fr.agrees rf) (hrv : rf.get r = v) : (fr.set r (some v)).agrees rf := by
  have h1 := NbRegs.set_agrees hA r v (some v) (fun _ h => (Option.some.inj h).symm)
  intro r' x hx; have h2 := h1 r' x hx
  by_cases he : r' = r
  · subst he
    by_cases h0 : r' = .x0
    · subst h0; rw [← h2]; rfl
    · rw [regFile_get_set_eq rf r' h0] at h2; exact hrv.trans h2
  · rw [regFile_get_set_ne rf r r' (Ne.symm he)] at h2; exact h2

private def NbSram.empty : NbSram := .leaf none

private def nbSramSetBytes (t : NbSram) (off : Nat) : List (Option UInt8) → NbSram
  | [] => t
  | b :: bs => nbSramSetBytes (t.set 5 off b) (off + 1) bs

private def nbSramSetWord32 (t : NbSram) (off : Nat) (v : Option (BitVec 32)) : NbSram :=
  match v with
  | some x => nbSramSetBytes t off ((Int.toBytes 4 x.toInt).map some)
  | none   => nbSramSetBytes t off [none, none, none, none]

private def nbSramGetWord32 (t : NbSram) (off : Nat) : Option (BitVec 32) :=
  match t.get 5 off, t.get 5 (off + 1), t.get 5 (off + 2), t.get 5 (off + 3) with
  | some b0, some b1, some b2, some b3 => some (BitVec.ofInt 32 (Int.ofBytes [b0, b1, b2, b3]))
  | _, _, _, _ => none

private def NbSram.agrees (base : BitVec 32) (t : NbSram) (dmem : Mem 32) : Prop :=
  ∀ (off : Nat) (b : UInt8), off < 1024 → t.get 5 off = some b →
    dmem.get? (base + BitVec.ofNat 32 off) = some b

private theorem nbSram_agrees_empty (base : BitVec 32) (dmem : Mem 32) :
    NbSram.agrees base NbSram.empty dmem := fun _ _ _ h => by cases h

private theorem nbSram_agrees_set_byte {base : BitVec 32} {t : NbSram} {dmem : Mem 32}
    (hSpanBase : InSramSpan base 1024) (hA : NbSram.agrees base t dmem)
    {off : Nat} (hoff : off < 1024) (v : BitVec 8) (sv : Option UInt8)
    (hv : ∀ b, sv = some b → b = (Int.toBytes 1 v.toInt)[0]'(by simp [Int.toBytes_length])) :
    NbSram.agrees base (t.set 5 off sv)
      (Mem.storeInt dmem (base + BitVec.ofNat 32 off) 1 v.toInt) := by
  intro j b hj hget
  have h1024 : 1024 = 4 ^ 5 := by decide
  rw [LeanQbe.T.mem_storeInt_def]
  have hlen : (Int.toBytes 1 v.toInt).length ≤ 2 ^ 32 := by rw [Int.toBytes_length]; decide
  by_cases he : j = off
  · subst he; rw [Tree4.get_set_same] at hget; have hb := hv b hget
    simpa [hb] using storeBytes_get?_inside (m := dmem) (a := base + BitVec.ofNat 32 j)
      (bs := Int.toBytes 1 v.toInt) hlen (i := 0) (by simp [Int.toBytes_length])
  · rw [Tree4.get_set_ne 5 t off j sv (by omega) (by omega) (Ne.symm he)] at hget
    rw [storeBytes_get?_outside hlen]
    · exact hA j b hj hget
    · intro idx hidx heq
      rw [Int.toBytes_length] at hidx
      have hidx0 : idx = 0 := by omega
      subst hidx0; simp only [BitVec.add_zero] at heq
      have hTo := congrArg BitVec.toNat heq
      have hNW1 : base.toNat + j < 2 ^ 32 := by
        have := sram_top_lt_pow32; have := hSpanBase.2; omega
      have hNW2 : base.toNat + off < 2 ^ 32 := by
        have := sram_top_lt_pow32; have := hSpanBase.2; omega
      rw [bv32_add_ofNat_toNat hNW1, bv32_add_ofNat_toNat hNW2] at hTo; omega

private theorem nb_list_len4 {α : Type} {l : List α} (h : l.length = 4) :
    ∃ b0 b1 b2 b3, l = [b0, b1, b2, b3] := by
  rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨b0, b1, b2, b3, rfl⟩

private theorem nbSramSet4_get (t : NbSram) (off j : Nat) (a0 a1 a2 a3 : Option UInt8)
    (hoff : off + 4 ≤ 1024) (hj : j < 1024) :
    (nbSramSetBytes t off [a0, a1, a2, a3]).get 5 j =
      if j = off then a0 else if j = off + 1 then a1
      else if j = off + 2 then a2 else if j = off + 3 then a3 else t.get 5 j := by
  have h4p : 4 ^ 5 = 1024 := by decide
  simp only [nbSramSetBytes]
  by_cases h3 : j = off + 3
  · subst h3; simp [Tree4.get_set_same]
  · rw [Tree4.get_set_ne 5 _ (off + 3) j _ (by omega) (by omega) (Ne.symm h3)]
    by_cases h2 : j = off + 2
    · subst h2; simp [Tree4.get_set_same]
    · rw [Tree4.get_set_ne 5 _ (off + 2) j _ (by omega) (by omega) (Ne.symm h2)]
      by_cases h1 : j = off + 1
      · subst h1; simp [Tree4.get_set_same]
      · rw [Tree4.get_set_ne 5 _ (off + 1) j _ (by omega) (by omega) (Ne.symm h1)]
        by_cases h0 : j = off
        · subst h0; simp [Tree4.get_set_same]
        · rw [Tree4.get_set_ne 5 _ off j _ (by omega) (by omega) (Ne.symm h0)]
          simp [h0, h1, h2, h3]

private theorem nbSram_agrees_set_word32 {base : BitVec 32} {t : NbSram} {dmem : Mem 32}
    (hSpanBase : InSramSpan base 1024) (hA : NbSram.agrees base t dmem)
    {off : Nat} (hoff : off + 4 ≤ 1024) (v : BitVec 32) (sv : Option (BitVec 32))
    (hv : ∀ x, sv = some x → x = v) :
    NbSram.agrees base (nbSramSetWord32 t off sv)
      (Mem.storeInt dmem (base + BitVec.ofNat 32 off) 4 v.toInt) := by
  intro j b hj hget
  rw [LeanQbe.T.mem_storeInt_def]
  have hlen4 : (Int.toBytes 4 v.toInt).length = 4 := Int.toBytes_length 4 v.toInt
  have hlen : (Int.toBytes 4 v.toInt).length ≤ 2 ^ 32 := by omega
  by_cases hIn : off ≤ j ∧ j < off + 4
  · have hOffEq : base + BitVec.ofNat 32 j =
        (base + BitVec.ofNat 32 off) + BitVec.ofNat 32 (j - off) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    rw [hOffEq, storeBytes_get?_inside hlen (by omega)]
    have h0123 : j = off ∨ j = off + 1 ∨ j = off + 2 ∨ j = off + 3 := by omega
    cases sv with
    | none =>
      simp only [nbSramSetWord32] at hget
      rw [nbSramSet4_get t off j none none none none hoff hj] at hget
      rcases h0123 with rfl | rfl | rfl | rfl <;> simp at hget
    | some x =>
      have hxv := hv x rfl; subst hxv
      obtain ⟨b0, b1, b2, b3, hBs⟩ := nb_list_len4 hlen4
      simp only [nbSramSetWord32, hBs, List.map_cons, List.map_nil] at hget
      rw [nbSramSet4_get t off j (some b0) (some b1) (some b2) (some b3) hoff hj] at hget
      rcases h0123 with rfl | rfl | rfl | rfl <;>
        (simp at hget; subst hget; rw [← List.getElem?_eq_getElem (by omega), hBs]; simp)
  · have hOut : ∀ idx < (Int.toBytes 4 v.toInt).length,
        base + BitVec.ofNat 32 j ≠ (base + BitVec.ofNat 32 off) + BitVec.ofNat 32 idx := by
      intro idx hidx heq; rw [hlen4] at hidx
      have hTo := congrArg BitVec.toNat heq
      have hNW1 : base.toNat + j < 2 ^ 32 := by
        have := sram_top_lt_pow32; have := hSpanBase.2; omega
      have hNW2 : base.toNat + (off + idx) < 2 ^ 32 := by
        have := sram_top_lt_pow32; have := hSpanBase.2; omega
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv32_add_ofNat_toNat hNW1,
        bv32_add_ofNat_toNat hNW2] at hTo; omega
    rw [storeBytes_get?_outside hlen hOut]
    have hNe : ∀ a0 a1 a2 a3, (nbSramSetBytes t off [a0, a1, a2, a3]).get 5 j = t.get 5 j := by
      intro a0 a1 a2 a3; rw [nbSramSet4_get t off j a0 a1 a2 a3 hoff hj]
      simp [show j ≠ off by omega, show j ≠ off + 1 by omega,
        show j ≠ off + 2 by omega, show j ≠ off + 3 by omega]
    cases sv with
    | none => simp only [nbSramSetWord32] at hget; rw [hNe] at hget; exact hA j b hj hget
    | some x =>
      have hxv := hv x rfl; subst hxv
      obtain ⟨b0, b1, b2, b3, hBs⟩ := nb_list_len4 hlen4
      simp only [nbSramSetWord32, hBs, List.map_cons, List.map_nil] at hget
      rw [hNe] at hget; exact hA j b hj hget

private theorem nbSram_getWord32_sound {base : BitVec 32} {t : NbSram} {dmem : Mem 32}
    (hA : NbSram.agrees base t dmem) {off : Nat} (hoff : off + 4 ≤ 1024)
    {x : BitVec 32} (hGet : nbSramGetWord32 t off = some x) :
    ∃ raw : Int, Mem.loadInt dmem (base + BitVec.ofNat 32 off) 4 = some raw ∧
      BitVec.ofInt 32 raw = x := by
  unfold nbSramGetWord32 at hGet
  cases h0 : t.get 5 off with
  | none => rw [h0] at hGet; cases hGet
  | some b0 =>
    cases h1 : t.get 5 (off + 1) with
    | none => rw [h0, h1] at hGet; cases hGet
    | some b1 =>
      cases h2 : t.get 5 (off + 2) with
      | none => rw [h0, h1, h2] at hGet; cases hGet
      | some b2 =>
        cases h3 : t.get 5 (off + 3) with
        | none => rw [h0, h1, h2, h3] at hGet; cases hGet
        | some b3 =>
          rw [h0, h1, h2, h3] at hGet; injection hGet with hx
          have hAll : ∀ (i : Nat) (hi : i < ([b0, b1, b2, b3] : List UInt8).length),
              dmem.get? ((base + BitVec.ofNat 32 off) + BitVec.ofNat 32 i) =
                some ([b0, b1, b2, b3])[i] := by
            intro i hi; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            have h0123 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at hi; omega
            rcases h0123 with rfl | rfl | rfl | rfl
            · simp only [Nat.add_zero]; exact hA off b0 (by omega) h0
            · exact hA (off + 1) b1 (by omega) h1
            · exact hA (off + 2) b2 (by omega) h2
            · exact hA (off + 3) b3 (by omega) h3
          have hLb : Mem.loadBytes dmem (base + BitVec.ofNat 32 off) 4 = some [b0, b1, b2, b3] :=
            mem_loadBytes_eq_some_of_get? hAll
          refine ⟨Int.ofBytes [b0, b1, b2, b3], ?_, hx⟩
          rw [LeanQbe.T.mem_loadInt_def, hLb]; rfl

private structure NbSymState where
  frameBase : BitVec 32
  pc        : BitVec 32
  regs      : NbRegs
  sram      : NbSram := NbSram.empty

private def NbSymState.matches (sym : NbSymState) (st : MmioState 32) : Prop :=
  st.mach.pc = pc64 sym.pc ∧
  sym.regs.agrees st.mach.data.regs ∧
  NbSram.agrees sym.frameBase sym.sram st.mach.data.dmem

private def nbOptBin (f : BitVec 32 → BitVec 32 → BitVec 32) :
    Option (BitVec 32) → Option (BitVec 32) → Option (BitVec 32)
  | some a, some b => some (f a b)
  | _, _           => none

private def nbExecOp (r8 : Nat → UInt8) (r32 : Nat → BitVec 32)
    (sz : Nat) (op : Operation) (sym : NbSymState) : Option NbSymState :=
  let nextPc := sym.pc + BitVec.ofNat 32 sz
  let r := sym.regs
  let fb := sym.frameBase
  let br (cond : Bool) (imm : Int64) :=
    let dst := sym.pc + imm.toBitVec.setWidth 32
    if cond then (if dst.toNat % 2 = 0 then some { sym with pc := dst } else none)
    else some { sym with pc := nextPc }
  match op with
  | .LUI rd (.int64 imm) =>
    some { sym with pc := nextPc, regs := r.set rd (some ((imm.toBitVec.setWidth 32) <<< 12)) }
  | .AUIPC rd (.int64 imm) =>
    some { sym with
      pc := nextPc, regs := r.set rd (some (sym.pc + ((imm.toBitVec.setWidth 32) <<< 12))) }
  | .JAL rd (.int64 imm) =>
    let dst := sym.pc + imm.toBitVec.setWidth 32
    if dst.toNat % 2 = 0 then some { sym with pc := dst, regs := r.set rd (some nextPc) } else none
  | .JALR rd rs1 (.int64 imm) =>
    match r.get rs1 with
    | some base =>
      let dst := (base + imm.toBitVec.setWidth 32) &&& ~~~1#32
      if dst.toNat % 2 = 0 then some { sym with pc := dst, regs := r.set rd (some nextPc) }
      else none
    | none => none
  | .BEQ r1 r2 (.int64 imm) =>
    match r.get r1, r.get r2 with | some a, some b => br (a == b) imm | _, _ => none
  | .BNE r1 r2 (.int64 imm) =>
    match r.get r1, r.get r2 with | some a, some b => br (a != b) imm | _, _ => none
  | .BLTU r1 r2 (.int64 imm) =>
    match r.get r1, r.get r2 with | some a, some b => br (a.ult b) imm | _, _ => none
  | .BGEU r1 r2 (.int64 imm) =>
    match r.get r1, r.get r2 with | some a, some b => br (!a.ult b) imm | _, _ => none
  | .ADDI rd rs1 (.int64 imm) =>
    some { sym with
      pc := nextPc, regs := r.set rd ((r.get rs1).map (· + imm.toBitVec.setWidth 32)) }
  | .XORI rd rs1 (.int64 imm) =>
    some { sym with
      pc := nextPc, regs := r.set rd ((r.get rs1).map (· ^^^ imm.toBitVec.setWidth 32)) }
  | .ORI rd rs1 (.int64 imm) =>
    some { sym with
      pc := nextPc, regs := r.set rd ((r.get rs1).map (· ||| imm.toBitVec.setWidth 32)) }
  | .ANDI rd rs1 (.int64 imm) =>
    some { sym with
      pc := nextPc, regs := r.set rd ((r.get rs1).map (· &&& imm.toBitVec.setWidth 32)) }
  | .SLLI rd rs1 sh =>
    if sh < 32 then
      some { sym with
        pc := nextPc, regs := r.set rd ((r.get rs1).map (fun (x : BitVec 32) => x <<< sh)) }
    else none
  | .ADD rd rs1 rs2 =>
    some { sym with pc := nextPc, regs := r.set rd (nbOptBin (· + ·) (r.get rs1) (r.get rs2)) }
  | .SUB rd rs1 rs2 =>
    some { sym with pc := nextPc, regs := r.set rd (nbOptBin (· - ·) (r.get rs1) (r.get rs2)) }
  | .SLL rd rs1 rs2 =>
    some { sym with
      pc := nextPc
      regs := r.set rd (nbOptBin (fun a b => a <<< (b.toNat % 32)) (r.get rs1) (r.get rs2)) }
  | .OR rd rs1 rs2 =>
    some { sym with pc := nextPc, regs := r.set rd (nbOptBin (· ||| ·) (r.get rs1) (r.get rs2)) }
  | .AND rd rs1 rs2 =>
    some { sym with pc := nextPc, regs := r.set rd (nbOptBin (· &&& ·) (r.get rs1) (r.get rs2)) }
  | .CSRRW rd _ csr =>
    if isTrackedCsr csr then some { sym with pc := nextPc, regs := r.set rd none } else none
  | .SW rs2 { base := breg, offset := .int64 imm } =>
    match r.get breg with
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      if isAligned .W32 addr then
        if boot0Aperture addr == .m0 || boot0Aperture addr == .m1 then
          if !isBioM0AddrB addr then some { sym with pc := nextPc } else none
        else if fb.toNat ≤ addr.toNat ∧ addr.toNat + 4 ≤ fb.toNat + 1024 then
          some { sym with
            pc := nextPc, sram := nbSramSetWord32 sym.sram (addr.toNat - fb.toNat) (r.get rs2) }
        else none
      else none
    | none => none
  | .SB rs2 { base := breg, offset := .int64 imm } =>
    match r.get breg with
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      if fb.toNat ≤ addr.toNat ∧ addr.toNat + 1 ≤ fb.toNat + 1024 then
        let sv : Option UInt8 := (r.get rs2).map (fun v => (v.setWidth 8).toNat.toUInt8)
        some { sym with pc := nextPc, sram := sym.sram.set 5 (addr.toNat - fb.toNat) sv }
      else none
    | none => none
  | .LW rd { base := breg, offset := .int64 imm } =>
    match r.get breg with
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      if isAligned .W32 addr then
        if boot0Aperture addr == .m0 || boot0Aperture addr == .m1 then
          if !isBioM0AddrB addr then some { sym with pc := nextPc, regs := r.set rd none } else none
        else if BOOT0_START.toNat ≤ addr.toNat ∧
          addr.toNat + 4 ≤ BOOT0_START.toNat + bao1xBoot0Size then
          some { sym with
            pc := nextPc, regs := r.set rd (some (r32 (addr.toNat - BOOT0_START.toNat))) }
        else if fb.toNat ≤ addr.toNat ∧ addr.toNat + 4 ≤ fb.toNat + 1024 then
          some { sym with
            pc := nextPc, regs := r.set rd (nbSramGetWord32 sym.sram (addr.toNat - fb.toNat)) }
        else none
      else none
    | none => none
  | .LBU rd { base := breg, offset := .int64 imm } =>
    match r.get breg with
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      if BOOT0_START.toNat ≤ addr.toNat ∧ addr.toNat < BOOT0_START.toNat + bao1xBoot0Size then
        some { sym with
          pc := nextPc
          regs := r.set rd (some ((r8 (addr.toNat - BOOT0_START.toNat)).toBitVec.zeroExtend 32)) }
      else if fb.toNat ≤ addr.toNat ∧ addr.toNat + 1 ≤ fb.toNat + 1024 then
        some { sym with
          pc := nextPc
          regs := r.set rd
            ((sym.sram.get 5 (addr.toNat - fb.toNat)).map (fun b => b.toBitVec.zeroExtend 32)) }
      else none
    | none => none
  | _ => none

private def nbStep (sym : NbSymState) : Option NbSymState :=
  match boot0FetchDecode sym.pc with
  | none => none
  | some (sz, ⟨op⟩) => nbExecOp boot0ByteAt boot0U32At sz op sym

private def nbForceSram (fb pc : BitVec 32) (r : NbRegs) : NbSram → NbSymState
  | .leaf v => ⟨fb, pc, r, .leaf v⟩
  | .node a b c d => ⟨fb, pc, r, .node a b c d⟩

private def nbForceMk (fb pc : BitVec 32) (r : NbRegs) (sram : NbSram) : NbSymState :=
  match r with
  | .leaf v => nbForceSram fb pc (.leaf v) sram
  | .node a b c d => nbForceSram fb pc (.node a b c d) sram

private theorem nbForceMk_eq (fb pc : BitVec 32) (r : NbRegs) (sram : NbSram) :
    nbForceMk fb pc r sram = ⟨fb, pc, r, sram⟩ := by
  cases r <;> cases sram <;> rfl

private def nbStepStrict : NbSymState → Option NbSymState
  | ⟨fb, pc, r, sram⟩ =>
    match nbStep ⟨fb, pc, r, sram⟩ with
    | none => none
    | some ⟨fb', pc', r', sram'⟩ => some (nbForceMk fb' pc' r' sram')

private theorem nbStepStrict_eq (s : NbSymState) : nbStepStrict s = nbStep s := by
  cases s; unfold nbStepStrict; dsimp only
  cases h : nbStep _ with
  | none => rfl
  | some s' => cases s'; dsimp only; rw [nbForceMk_eq]

private def nbStepsFast : Nat → Nat → NbSymState → Option NbSymState
  | 0, n, sym     => if n == 0 then some sym else none
  | f + 1, n, sym =>
    if n == 0 then some sym
    else if n == 1 then nbStepStrict sym
    else
      let half := n / 2
      match nbStepsFast f half sym with
      | none      => none
      | some sym1 => nbStepsFast f (n - half) sym1

private theorem nb_optMap_l {f : BitVec 32 → BitVec 32 → BitVec 32} {oa : Option (BitVec 32)}
    {a c : BitVec 32} (ha : ∀ x, oa = some x → x = a) :
    ∀ y, oa.map (f · c) = some y → y = f a c :=
  optMap_sound (f := (f · c)) ha

private theorem nb_optBin_sound {f : BitVec 32 → BitVec 32 → BitVec 32}
    {oa ob : Option (BitVec 32)} {a b : BitVec 32}
    (ha : ∀ x, oa = some x → x = a) (hb : ∀ x, ob = some x → x = b) :
    ∀ y, nbOptBin f oa ob = some y → y = f a b := by
  intro y hy; cases oa with
  | none => cases hy
  | some x1 =>
    cases ob with
    | none => cases hy
    | some x2 => simp only [nbOptBin, Option.some.injEq] at hy; rw [← hy, ha x1 rfl, hb x2 rfl]

private theorem nb_int_toBytes1_get0 (v : BitVec 32) :
    (Int.toBytes 1 (v.setWidth 8).toInt)[0]'(by simp [Int.toBytes_length]) =
      (v.setWidth 8).toNat.toUInt8 := by
  have h1 : Int.toBytes 1 (v.setWidth 8).toInt = [((v.setWidth 8).toInt.take 8).toNat.toUInt8] :=
    rfl
  simp only [h1, List.getElem_cons_zero]; congr 1; unfold Int.take
  have hlt := (v.setWidth 8).isLt
  have htoInt : (v.setWidth 8).toInt =
      if (v.setWidth 8).toNat < 128 then ((v.setWidth 8).toNat : Int)
      else ((v.setWidth 8).toNat : Int) - 256 := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  rw [htoInt]; split <;> omega

private theorem not_isBioM0Addr_of_bang (a : BitVec 32) (h : (!isBioM0AddrB a) = true) :
    ¬ IsBioM0Addr a := by
  intro hBio
  have ht := (isBioM0AddrB_eq_true a).mpr hBio
  rw [ht] at h; cases h

private theorem nb_ap_m0_m1 {a : BitVec 32}
    (h : (boot0Aperture a == .m0 || boot0Aperture a == .m1) = true) :
    boot0Aperture a = .m0 ∨ boot0Aperture a = .m1 := by
  rcases (Bool.or_eq_true _ _).mp h with h0 | h1
  · exact Or.inl (beq_iff_eq.mp h0)
  · exact Or.inr (beq_iff_eq.mp h1)

private theorem nb_sram_win {fb addr : BitVec 32} {w : Nat}
    (hSpan : InSramSpan fb 1024) (hLo : fb.toNat ≤ addr.toNat)
    (hHi : addr.toNat + w ≤ fb.toNat + 1024) :
    InSramSpan addr w ∧
    addr.toNat - fb.toNat + w ≤ 1024 ∧
    fb + BitVec.ofNat 32 (addr.toNat - fb.toNat) = addr := by
  have hSb1 : SRAM_BASE.toNat ≤ fb.toNat := hSpan.1
  have hSb2 : fb.toNat + 1024 ≤ SRAM_TOP.toNat := hSpan.2
  have hTop : SRAM_TOP.toNat < 2 ^ 32 := sram_top_lt_pow32
  refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [bv32_add_ofNat_toNat (by omega), Nat.add_sub_of_le hLo]

private theorem nbStep_sound_mem (env : MmioEnv 32) {sym sym' : NbSymState} {st : MmioState 32}
    {sz : Nat} {op : Operation}
    (hSpanBase : InSramSpan sym.frameBase 1024)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hSram : SramMapped st.mach.data.dmem)
    (hMatch : sym.matches st)
    (hd : boot0FetchDecode sym.pc = some (sz, ⟨op⟩))
    (hMemOp : match op with | .SW _ _ | .SB _ _ | .LW _ _ | .LBU _ _ => True | _ => False)
    (hStep : nbExecOp boot0ByteAt boot0U32At sz op sym = some sym') :
    sym'.frameBase = sym.frameBase ∧
    ∃ st', Boot0Step env st st' ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      SramMapped st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      sym'.matches st' ∧
      Boot0NoBioMmio st st' := by
  unfold nbExecOp at hStep
  cases op with
  | SW rs2 dst =>
    rcases dst with ⟨breg, off⟩; cases off with
    | int64 imm =>
      dsimp only at hStep
      cases hB : sym.regs.get breg with
      | none => rw [hB] at hStep; cases hStep
      | some base =>
        rw [hB] at hStep; dsimp only at hStep
        let addr := base + imm.toBitVec.setWidth 32
        split at hStep
        · rename_i hAl
          have hRsB := hMatch.2.1 breg base hB
          split at hStep
          · rename_i hApB
            split at hStep
            · rename_i hNotBio; injection hStep with hEq; subst hEq
              obtain ⟨st', hS, hPc', hD', hR', _, hL', _⟩ :=
                boot0Step_mmio_sw_ex (env := env) hLayout hMatch.1 hd (addr := addr)
                  (val := st.mach.data.regs.get rs2) (by rw [hRsB]) rfl hAl (nb_ap_m0_m1 hApB)
              exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
                hD'.symm ▸ nonSramEq_refl _,
                ⟨hPc', (by rw [hR']; exact hMatch.2.1), hD'.symm ▸ hMatch.2.2⟩,
                boot0NoBioMmio_of_cons hL' (not_isBioM0Addr_of_bang addr hNotBio)⟩
            · cases hStep
          · split at hStep
            · rename_i hInWin; injection hStep with hEq; subst hEq
              obtain ⟨hSpanAddr, hOffLe, hAddrEq⟩ := nb_sram_win hSpanBase hInWin.1 hInWin.2
              obtain ⟨st', hS, hPc', hD', hR', _, hL', _⟩ :=
                boot0Step_sram_sw_ex (env := env) hSram hMatch.1 hd (addr := addr)
                  (val := st.mach.data.regs.get rs2) (by rw [hRsB]) rfl hAl hSpanAddr
              have hAgr' : NbSram.agrees sym.frameBase
                  (nbSramSetWord32 sym.sram (addr.toNat - sym.frameBase.toNat) (sym.regs.get rs2))
                  st'.mach.data.dmem := by
                have hStepA := nbSram_agrees_set_word32 hSpanBase hMatch.2.2
                  (off := addr.toNat - sym.frameBase.toNat) hOffLe
                  (st.mach.data.regs.get rs2) (sym.regs.get rs2)
                  (fun x hx => (hMatch.2.1 rs2 x hx).symm)
                rw [hAddrEq] at hStepA; rw [hD']; exact hStepA
              exact ⟨rfl, st', hS, hD'.symm ▸ sram_storeInt_preserves_layout hLayout hSpanAddr _,
                hD'.symm ▸ sram_storeInt_preserves_sramMapped hSram addr 4 (by decide) _,
                hD'.symm ▸ nonSramEq_storeInt_sram hSpanAddr _,
                ⟨hPc', (by rw [hR']; exact hMatch.2.1), hAgr'⟩, boot0NoBioMmio_of_log_eq hL'⟩
            · cases hStep
        · cases hStep
    | _ => cases hStep
  | SB rs2 dst =>
    rcases dst with ⟨breg, off⟩; cases off with
    | int64 imm =>
      dsimp only at hStep
      cases hB : sym.regs.get breg with
      | none => rw [hB] at hStep; cases hStep
      | some base =>
        rw [hB] at hStep; dsimp only at hStep
        let addr := base + imm.toBitVec.setWidth 32
        split at hStep
        · rename_i hInWin; injection hStep with hEq; subst hEq
          have hRsB := hMatch.2.1 breg base hB
          obtain ⟨hSpanAddr, hOffLe, hAddrEq⟩ := nb_sram_win hSpanBase hInWin.1 hInWin.2
          obtain ⟨st', hS, hPc', hD', hR', _, hL', _⟩ :=
            boot0Step_sram_sb_ex (env := env) hSram hMatch.1 hd (addr := addr)
              (val := st.mach.data.regs.get rs2) (by rw [hRsB]) rfl hSpanAddr
          have hAgr' : NbSram.agrees sym.frameBase
              (sym.sram.set 5 (addr.toNat - sym.frameBase.toNat)
                ((sym.regs.get rs2).map (fun v => (v.setWidth 8).toNat.toUInt8)))
              st'.mach.data.dmem := by
            have hStepA := nbSram_agrees_set_byte hSpanBase hMatch.2.2
              (off := addr.toNat - sym.frameBase.toNat) (Nat.lt_of_succ_le hOffLe)
              ((st.mach.data.regs.get rs2).setWidth 8)
              ((sym.regs.get rs2).map (fun v => (v.setWidth 8).toNat.toUInt8)) (fun b hb => by
                cases hRs2 : sym.regs.get rs2 with
                | none => rw [hRs2] at hb; cases hb
                | some x =>
                  rw [hRs2] at hb; simp only [Option.map_some, Option.some.injEq] at hb
                  rw [← hb, ← hMatch.2.1 rs2 x hRs2, nb_int_toBytes1_get0])
            rw [hAddrEq] at hStepA; rw [hD']; exact hStepA
          exact ⟨rfl, st', hS, hD'.symm ▸ sram_storeInt_preserves_layout hLayout hSpanAddr _,
            hD'.symm ▸ sram_storeInt_preserves_sramMapped hSram addr 1 (by decide) _,
            hD'.symm ▸ nonSramEq_storeInt_sram hSpanAddr _,
            ⟨hPc', (by rw [hR']; exact hMatch.2.1), hAgr'⟩, boot0NoBioMmio_of_log_eq hL'⟩
        · cases hStep
    | _ => cases hStep
  | LW rd src =>
    rcases src with ⟨breg, off⟩; cases off with
    | int64 imm =>
      dsimp only at hStep
      cases hB : sym.regs.get breg with
      | none => rw [hB] at hStep; cases hStep
      | some base =>
        rw [hB] at hStep; dsimp only at hStep
        let addr := base + imm.toBitVec.setWidth 32
        split at hStep
        · rename_i hAl
          have hRsB := hMatch.2.1 breg base hB
          split at hStep
          · rename_i hApB
            split at hStep
            · rename_i hNotBio; injection hStep with hEq; subst hEq
              obtain ⟨st', hS, hPc', hD', hR', _, hL', _⟩ :=
                boot0Step_mmio_lw_ex (env := env) hLayout hMatch.1 hd (addr := addr)
                  (by rw [hRsB]) hAl (nb_ap_m0_m1 hApB)
              exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
                hD'.symm ▸ nonSramEq_refl _,
                ⟨hPc', hR'.symm ▸ NbRegs.set_agrees hMatch.2.1 rd _ none (fun _ h => by cases h),
                  hD'.symm ▸ hMatch.2.2⟩,
                boot0NoBioMmio_of_cons hL' (not_isBioM0Addr_of_bang addr hNotBio)⟩
            · cases hStep
          · split at hStep
            · rename_i hRom; injection hStep with hEq; subst hEq
              obtain ⟨st', hS, hPc', hD', hR', _, hL', _⟩ :=
                boot0Step_rom_lw_ex (env := env) hLayout hMatch.1 hd (addr := addr)
                  (by rw [hRsB]) hAl hRom.1 hRom.2
              exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
                hD'.symm ▸ nonSramEq_refl _,
                ⟨hPc', hR'.symm ▸ NbRegs.set_agrees hMatch.2.1 rd _ _
                  (fun _ h => (Option.some.inj h).symm), hD'.symm ▸ hMatch.2.2⟩,
                boot0NoBioMmio_of_log_eq hL'⟩
            · split at hStep
              · rename_i hInWin; injection hStep with hEq; subst hEq
                obtain ⟨hSpanAddr, hOffLe, hAddrEq⟩ := nb_sram_win hSpanBase hInWin.1 hInWin.2
                obtain ⟨raw, hRaw⟩ := sram_loadInt_isSome hSram hSpanAddr
                obtain ⟨st', hS, hPc', hD', hR', _, hL', _⟩ :=
                  boot0Step_mem_lw_ex (env := env) hMatch.1 hd (addr := addr) (raw := raw)
                    (by rw [hRsB]) hAl hRaw
                have hSv : ∀ x,
                    nbSramGetWord32 sym.sram (addr.toNat - sym.frameBase.toNat) = some x →
                      x = BitVec.ofInt 32 raw := by
                  intro x hx
                  obtain ⟨raw', hRaw', hEqX⟩ :=
                    nbSram_getWord32_sound hMatch.2.2 (off := addr.toNat - sym.frameBase.toNat)
                      hOffLe hx
                  rw [hAddrEq, hRaw] at hRaw'; injection hRaw' with hRR; rw [← hEqX, hRR]
                exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
                  hD'.symm ▸ nonSramEq_refl _,
                  ⟨hPc', (by rw [hR']; exact NbRegs.set_agrees hMatch.2.1 rd _ _ hSv),
                    hD'.symm ▸ hMatch.2.2⟩, boot0NoBioMmio_of_log_eq hL'⟩
              · cases hStep
        · cases hStep
    | _ => cases hStep
  | LBU rd src =>
    rcases src with ⟨breg, off⟩; cases off with
    | int64 imm =>
      dsimp only at hStep
      cases hB : sym.regs.get breg with
      | none => rw [hB] at hStep; cases hStep
      | some base =>
        rw [hB] at hStep; dsimp only at hStep
        let addr := base + imm.toBitVec.setWidth 32
        have hRsB := hMatch.2.1 breg base hB
        split at hStep
        · rename_i hRom; injection hStep with hEq; subst hEq
          have hRom1 : BOOT0_START.toNat ≤ addr.toNat := hRom.1
          have hRom2 : addr.toNat < BOOT0_START.toNat + bao1xBoot0Size := hRom.2
          have hAddrEq : BOOT0_START + BitVec.ofNat 32 (addr.toNat - BOOT0_START.toNat) = addr := by
            apply BitVec.eq_of_toNat_eq
            have hSub : (addr.toNat - BOOT0_START.toNat) % 2 ^ 32 =
                addr.toNat - BOOT0_START.toNat := Nat.mod_eq_of_lt (by omega)
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, hSub, Nat.add_sub_of_le hRom1,
                Nat.mod_eq_of_lt addr.isLt]
          have hLd0 := hLayout.2.1 (addr.toNat - BOOT0_START.toNat) (by omega)
          rw [hAddrEq] at hLd0
          obtain ⟨st', hS, hPc', hD', hR', _, hL', _⟩ :=
            boot0Step_mem_lbu_ex (env := env) hMatch.1 hd (addr := addr) (by rw [hRsB]) hLd0
          exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram, hD'.symm ▸ nonSramEq_refl _,
            ⟨hPc', hR'.symm ▸ NbRegs.set_agrees hMatch.2.1 rd _ _
              (fun _ h => (Option.some.inj h).symm), hD'.symm ▸ hMatch.2.2⟩,
            boot0NoBioMmio_of_log_eq hL'⟩
        · split at hStep
          · rename_i hInWin; injection hStep with hEq; subst hEq
            obtain ⟨hSpanAddr, hOffLe, hAddrEq⟩ := nb_sram_win hSpanBase hInWin.1 hInWin.2
            have hS2 : addr.toNat + 1 ≤ SRAM_TOP.toNat := hSpanAddr.2
            obtain ⟨b, hb⟩ := hSram addr hSpanAddr.1 (by omega)
            have hLb : Mem.loadBytes st.mach.data.dmem addr 1 = some [b] := by
              rw [LeanQbe.T.mem_loadBytes_def]
              simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, hb,
                List.mapM_cons, id_eq, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
                Option.bind_some]
            have hLd : Mem.loadInt st.mach.data.dmem addr 1 = some (b.toNat : Int) := by
              rw [LeanQbe.T.mem_loadInt_def, hLb]; simp [Int.ofBytes]
            obtain ⟨st', hS, hPc', hD', hR', _, hL', _⟩ :=
              boot0Step_mem_lbu_ex (env := env) hMatch.1 hd (addr := addr) (by rw [hRsB]) hLd
            have hSv : ∀ x,
                (sym.sram.get 5 (addr.toNat - sym.frameBase.toNat)).map
                  (fun y => y.toBitVec.zeroExtend 32) = some x →
                  x = b.toBitVec.zeroExtend 32 := by
              intro x hx
              cases hg : sym.sram.get 5 (addr.toNat - sym.frameBase.toNat) with
              | none => rw [hg] at hx; cases hx
              | some b' =>
                rw [hg] at hx; simp only [Option.map_some, Option.some.injEq] at hx
                have hb' := hMatch.2.2 (addr.toNat - sym.frameBase.toNat) b'
                  (Nat.lt_of_succ_le hOffLe) hg
                rw [hAddrEq, hb] at hb'; injection hb' with hbb; rw [← hx, hbb]
            exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram, hD'.symm ▸ nonSramEq_refl _,
              ⟨hPc', (by rw [hR']; exact NbRegs.set_agrees hMatch.2.1 rd _ _ hSv),
                hD'.symm ▸ hMatch.2.2⟩, boot0NoBioMmio_of_log_eq hL'⟩
          · cases hStep
    | _ => cases hStep
  | _ => exact False.elim hMemOp

private theorem nbBranchStep_sound (env : MmioEnv 32) {sym sym' : NbSymState} {st : MmioState 32}
    {sz : Nat} {cond : Bool} {tgt : BitVec 32}
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hSram : SramMapped st.mach.data.dmem) (hMatch : sym.matches st)
    (hStepEx : (cond = true → tgt.toNat % 2 = 0) →
      ∃ st', Boot0Step env st st' ∧
        st'.mach.pc = pc64 (if cond then tgt else sym.pc + BitVec.ofNat 32 sz) ∧
        st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mach.data.regs = st.mach.data.regs ∧
        st'.mach.data.csrs = { st.mach.data.csrs with mip := env.extMip st.tick } ∧
        st'.mmioLog = st.mmioLog ∧ st'.tick = st.tick + 1)
    (hStep : (if cond then (if tgt.toNat % 2 = 0 then some { sym with pc := tgt } else none)
              else some { sym with pc := sym.pc + BitVec.ofNat 32 sz }) = some sym') :
    sym'.frameBase = sym.frameBase ∧
    ∃ st', Boot0Step env st st' ∧ Bao1xMmioMemLayout st'.mach.data.dmem ∧
      SramMapped st'.mach.data.dmem ∧ NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      sym'.matches st' ∧ Boot0NoBioMmio st st' := by
  cases cond with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
    obtain ⟨st', hS, hPc', hD', hR', _, hL', _⟩ := hStepEx (fun h => by cases h)
    exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram, hD'.symm ▸ nonSramEq_refl _,
      ⟨hPc', (by rw [hR']; exact hMatch.2.1), hD'.symm ▸ hMatch.2.2⟩, boot0NoBioMmio_of_log_eq hL'⟩
  | true =>
    simp only [↓reduceIte] at hStep; split at hStep
    · rename_i hAl; injection hStep with hEq; subst hEq
      obtain ⟨st', hS, hPc', hD', hR', _, hL', _⟩ := hStepEx (fun _ => hAl)
      exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram, hD'.symm ▸ nonSramEq_refl _,
        ⟨hPc', (by rw [hR']; exact hMatch.2.1), hD'.symm ▸ hMatch.2.2⟩,
        boot0NoBioMmio_of_log_eq hL'⟩
    · cases hStep

private theorem nbStep_sound (env : MmioEnv 32) {sym sym' : NbSymState} {st : MmioState 32}
    (hSpanBase : InSramSpan sym.frameBase 1024)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hSram : SramMapped st.mach.data.dmem)
    (hMatch : sym.matches st) (hStep : nbStep sym = some sym') :
    sym'.frameBase = sym.frameBase ∧
    ∃ st', Boot0Step env st st' ∧ Bao1xMmioMemLayout st'.mach.data.dmem ∧
      SramMapped st'.mach.data.dmem ∧ NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      sym'.matches st' ∧ Boot0NoBioMmio st st' := by
  unfold nbStep at hStep
  cases hd : boot0FetchDecode sym.pc with
  | none => rw [hd] at hStep; cases hStep
  | some pair =>
    rcases pair with ⟨sz, ⟨op⟩⟩; rw [hd] at hStep
    have hPure : ∀ (rd : Reg) (v : BitVec 32) (sv : Option (BitVec 32)),
        (∀ x, sv = some x → x = v) →
        sym' = { sym with pc := sym.pc + BitVec.ofNat 32 sz, regs := sym.regs.set rd sv } →
        (∀ uCause, evalEffectsMmio bao1xCfg.priv env
          ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
            pc64 sym.pc⟩ st.tick st.mmioLog
          (execDecoded bao1xCfg
            ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
              pc64 sym.pc⟩ sz ⟨op⟩ .done) uCause =
          some (⟨{ st.mach.data with
                    regs := st.mach.data.regs.set rd v,
                    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                 pc64 (sym.pc + BitVec.ofNat 32 sz)⟩, st.mmioLog)) →
        sym'.frameBase = sym.frameBase ∧
        ∃ st', Boot0Step env st st' ∧ Bao1xMmioMemLayout st'.mach.data.dmem ∧
          SramMapped st'.mach.data.dmem ∧ NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
          sym'.matches st' ∧ Boot0NoBioMmio st st' := by
      intro rd v sv hv hEq hEv; subst hEq
      exact ⟨rfl, _, boot0Step_of_eval hMatch.1 hd hEv, hLayout, hSram, nonSramEq_refl _,
        ⟨rfl, NbRegs.set_agrees hMatch.2.1 rd v sv hv, hMatch.2.2⟩, boot0NoBioMmio_refl st⟩
    unfold nbExecOp at hStep
    cases op with
    | LUI rd imm =>
      cases imm with
      | int64 i =>
        injection hStep with hEq
        refine hPure rd ((i.toBitVec.setWidth 32) <<< 12) _
          (fun _ h => (Option.some.inj h).symm) hEq.symm (fun _ => by
            unfold execDecoded Instr.interp Operation.interp MachineData.setReg
            dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
            have hSe : ((i.toBitVec.setWidth 32) <<< 12).signExtend 32 =
                (i.toBitVec.setWidth 32) <<< 12 := by
              apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]
            rw [hSe, pc64_add_nat])
      | _ => cases hStep
    | AUIPC rd imm =>
      cases imm with
      | int64 i =>
        injection hStep with hEq
        refine hPure rd (sym.pc + ((i.toBitVec.setWidth 32) <<< 12)) _
          (fun _ h => (Option.some.inj h).symm) hEq.symm (fun _ => by
            unfold execDecoded Instr.interp Operation.interp MachineData.setReg
            dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
            have hSe : ((i.toBitVec.setWidth 32) <<< 12).signExtend 32 =
                (i.toBitVec.setWidth 32) <<< 12 := by
              apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]
            rw [pc32_pc64, hSe]; rfl)
      | _ => cases hStep
    | JAL rd target =>
      cases target with
      | int64 imm =>
        dsimp only at hStep; split at hStep
        · rename_i hAl; injection hStep with hEq; subst hEq
          obtain ⟨st', hS, hPc', hD', hR', _, hL', _⟩ :=
            boot0Step_jal_ex (env := env) hMatch.1 hd
              (tgt := sym.pc + imm.toBitVec.setWidth 32) rfl hAl
          exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram, hD'.symm ▸ nonSramEq_refl _,
            ⟨hPc', hR'.symm ▸ NbRegs.set_agrees hMatch.2.1 rd _ _
              (fun _ h => (Option.some.inj h).symm), hD'.symm ▸ hMatch.2.2⟩,
            boot0NoBioMmio_of_log_eq hL'⟩
        · cases hStep
      | _ => cases hStep
    | JALR rd rs1 off =>
      cases off with
      | int64 imm =>
        dsimp only at hStep
        cases hB : sym.regs.get rs1 with
        | none => rw [hB] at hStep; cases hStep
        | some base =>
          rw [hB] at hStep; dsimp only at hStep; split at hStep
          · rename_i hAl; injection hStep with hEq; subst hEq
            obtain ⟨st', hS, hPc', hD', hR', _, hL', _⟩ :=
              boot0Step_jalr_ex (env := env) hMatch.1 hd
                (tgt := (base + imm.toBitVec.setWidth 32) &&& ~~~1#32)
                (by rw [hMatch.2.1 rs1 base hB]) hAl
            exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram, hD'.symm ▸ nonSramEq_refl _,
              ⟨hPc', hR'.symm ▸ NbRegs.set_agrees hMatch.2.1 rd _ _
                (fun _ h => (Option.some.inj h).symm), hD'.symm ▸ hMatch.2.2⟩,
              boot0NoBioMmio_of_log_eq hL'⟩
          · cases hStep
      | _ => cases hStep
    | BEQ r1 r2 target | BNE r1 r2 target | BLTU r1 r2 target | BGEU r1 r2 target =>
      cases target with
      | int64 imm =>
        dsimp only at hStep; cases h1 : sym.regs.get r1 <;> rw [h1] at hStep
        · cases hStep
        · rename_i a; cases h2 : sym.regs.get r2 <;> rw [h2] at hStep
          · cases hStep
          · rename_i b; exact nbBranchStep_sound env hLayout hSram hMatch (fun hAl =>
              boot0Step_branch_ex (env := env) hMatch.1 hd
                (tgt := sym.pc + imm.toBitVec.setWidth 32)
                ⟨by rw [hMatch.2.1 r1 a h1, hMatch.2.1 r2 b h2], rfl⟩ hAl) hStep
      | _ => cases hStep
    | ADDI rd rs1 imm | XORI rd rs1 imm | ORI rd rs1 imm | ANDI rd rs1 imm =>
      cases imm with
      | int64 i =>
        injection hStep with hEq
        refine hPure rd _ _ (nb_optMap_l (fun x hx => (hMatch.2.1 rs1 x hx).symm)) hEq.symm
          (fun _ => by
            unfold execDecoded Instr.interp Operation.interp MachineData.setReg
            dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
            rw [pc64_add_nat])
      | _ => cases hStep
    | SLLI rd rs1 sh =>
      dsimp only at hStep; split at hStep
      · rename_i hSh; injection hStep with hEq
        refine hPure rd _ _ (optMap_sound _ (fun x hx => (hMatch.2.1 rs1 x hx).symm)) hEq.symm
          (fun _ => by
            unfold execDecoded Instr.interp Operation.interp MachineData.setReg
            dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]
            rw [decide_eq_true hSh]; dsimp only [evalEffectsMmio]; rw [pc64_add_nat])
      · cases hStep
    | ADD rd rs1 rs2 | SUB rd rs1 rs2 | SLL rd rs1 rs2 | OR rd rs1 rs2 | AND rd rs1 rs2 =>
      injection hStep with hEq
      refine hPure rd _ _ (nb_optBin_sound (fun x hx => (hMatch.2.1 rs1 x hx).symm)
        (fun x hx => (hMatch.2.1 rs2 x hx).symm)) hEq.symm (fun _ => by
          unfold execDecoded Instr.interp Operation.interp MachineData.setReg
          dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [pc64_add_nat])
    | CSRRW rd rs1 csr =>
      dsimp only at hStep; split at hStep
      · rename_i hTr; injection hStep with hEq; subst hEq
        obtain ⟨st', hS, hPc', hD', hR', _, hL', _⟩ :=
          boot0Step_csrrw_ex (env := env) hMatch.1 hd hTr
        exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram, hD'.symm ▸ nonSramEq_refl _,
          ⟨hPc', hR'.symm ▸ NbRegs.set_agrees hMatch.2.1 rd _ none (fun _ h => by cases h),
            hD'.symm ▸ hMatch.2.2⟩, boot0NoBioMmio_of_log_eq hL'⟩
      · cases hStep
    | SW _ _ | SB _ _ | LW _ _ | LBU _ _ =>
      exact nbStep_sound_mem env hSpanBase hLayout hSram hMatch hd trivial hStep
    | _ => cases hStep

private theorem nbStepsFast_sound (env : MmioEnv 32) :
    ∀ (fuel n : Nat) {sym sym' : NbSymState} {st : MmioState 32},
      InSramSpan sym.frameBase 1024 → Bao1xMmioMemLayout st.mach.data.dmem →
      SramMapped st.mach.data.dmem → sym.matches st →
      nbStepsFast fuel n sym = some sym' →
      sym'.frameBase = sym.frameBase ∧
      ∃ st', Boot0Steps env n st st' ∧ Bao1xMmioMemLayout st'.mach.data.dmem ∧
        SramMapped st'.mach.data.dmem ∧ NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
        sym'.matches st' ∧ Boot0NoBioMmio st st'
  | 0, n, sym, sym', st, _, hLayout, hSram, hMatch, hSteps => by
    unfold nbStepsFast at hSteps
    by_cases h0 : (n == 0) = true
    · have hn0 : n = 0 := beq_iff_eq.mp h0; subst hn0
      simp only [h0, ↓reduceIte, Option.some.injEq] at hSteps; subst hSteps
      exact ⟨rfl, st, .refl (cfg := bao1xCfg) st, hLayout, hSram, nonSramEq_refl _, hMatch,
        boot0NoBioMmio_refl st⟩
    · simp only [h0] at hSteps; cases hSteps
  | f + 1, n, sym, sym', st, hSpan, hLayout, hSram, hMatch, hSteps => by
    unfold nbStepsFast at hSteps
    by_cases h0 : (n == 0) = true
    · have hn0 : n = 0 := beq_iff_eq.mp h0; subst hn0
      simp only [h0, ↓reduceIte, Option.some.injEq] at hSteps; subst hSteps
      exact ⟨rfl, st, .refl (cfg := bao1xCfg) st, hLayout, hSram, nonSramEq_refl _, hMatch,
        boot0NoBioMmio_refl st⟩
    · simp only [h0] at hSteps
      by_cases h1 : (n == 1) = true
      · have hn1 : n = 1 := beq_iff_eq.mp h1; subst hn1
        simp only [h1, ↓reduceIte, nbStepStrict_eq] at hSteps
        obtain ⟨hFb1, st1, hS1, hL1, hSr1, hNs1, hM1, hNb1⟩ :=
          nbStep_sound env hSpan hLayout hSram hMatch hSteps
        exact ⟨hFb1, st1, .step hS1 (.refl (cfg := bao1xCfg) st1), hL1, hSr1, hNs1, hM1, hNb1⟩
      · simp only [h1] at hSteps
        cases hL : nbStepsFast f (n / 2) sym with
        | none => rw [hL] at hSteps; cases hSteps
        | some sym1 =>
          rw [hL] at hSteps
          obtain ⟨hFb1, st1, hS1, hL1, hSr1, hNs1, hM1, hNb1⟩ :=
            nbStepsFast_sound env f (n / 2) hSpan hLayout hSram hMatch hL
          obtain ⟨hFb2, st2, hS2, hL2, hSr2, hNs2, hM2, hNb2⟩ :=
            nbStepsFast_sound env f (n - n / 2) (hFb1.symm ▸ hSpan) hL1 hSr1 hM1 hSteps
          have hSum : n / 2 + (n - n / 2) = n := Nat.add_sub_of_le (Nat.div_le_self n 2)
          exact ⟨hFb2.trans hFb1, st2, hSum ▸ boot0Steps_trans hS1 hS2, hL2, hSr2,
            nonSramEq_trans hNs1 hNs2, hM2, boot0NoBioMmio_trans_steps hS1 hS2 hNb1 hNb2⟩

-- `_start` SRAM zero loop (`0x6000_040c..0x6000_0416`, zero MMIO) and DUART `'Z'` loop
-- (`0x6000_0436..0x6000_0448`, touches only `HW_DUART_BASE` & `HW_DUART_BASE + 8`)

private theorem nb_sram_zero_loop (env : MmioEnv 32) :
    ∀ (k : Nat) (st : MmioState 32),
      k ≤ 0x80000 → k > 0 →
      st.mach.pc = pc64 0x6000_040c#32 →
      Bao1xMmioMemLayout st.mach.data.dmem →
      SramMapped st.mach.data.dmem →
      st.mach.data.regs.get .t0 = BitVec.ofNat 32 (0x6120_0000 - 4 * k) →
      st.mach.data.regs.get .t2 = 0x6120_0000#32 →
      st.mach.data.regs.get .a0 = 0x6120_0000#32 →
      ∃ st', Boot0Steps env (3 * k) st st' ∧
        st'.mach.pc = pc64 0x6000_0416#32 ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        SramMapped st'.mach.data.dmem ∧
        NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
        st'.mach.data.regs.get .a0 = 0x6120_0000#32 ∧
        st'.mmioLog = st.mmioLog := by
  intro k; induction k with
  | zero => intro _ _ hgt; omega
  | succ m ih =>
    intro st hle _ hPc hLayout hSram ht0 ht2 ha0
    let addr : BitVec 32 := BitVec.ofNat 32 (0x6120_0000 - 4 * (m + 1))
    have hAddrNat : addr.toNat = 0x6120_0000 - 4 * (m + 1) := by
      dsimp only [addr]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hSpan : InSramSpan addr 4 := by
      have hB : SRAM_BASE.toNat = 0x6100_0000 := by decide
      have hT : SRAM_TOP.toNat = 0x6120_0000 := by decide
      exact ⟨by omega, by omega⟩
    have hAl : isAligned .W32 addr = true := by
      unfold isAligned; rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.extractLsb'_toNat, hAddrNat]; change (0x6120_0000 - 4 * (m + 1)) % 4 = 0; omega
    obtain ⟨st1, hS0, hPc1, hD1, hR1, _, hL1, _⟩ :=
      boot0Step_sram_sw_ex (env := env) hSram hPc
        (by decide : boot0FetchDecode 0x6000_040c#32 =
          some (4, ⟨.SW .x0 { base := .t0, offset := .int64 0 }⟩))
        (addr := addr) (val := 0#32) (by rw [ht0]; simp [addr]) rfl hAl hSpan
    obtain ⟨st2, hS1, hPc2, hD2, hR2, _, hL2, _⟩ :=
      boot0Step_addi_ex (env := env) (by rw [hPc1]; rfl)
        (by decide : boot0FetchDecode 0x6000_0410#32 = some (2, ⟨.ADDI .t0 .t0 (.int64 4)⟩))
    have hNextT0 : st2.mach.data.regs.get .t0 = BitVec.ofNat 32 (0x6120_0000 - 4 * m) := by
      rw [hR2, regFile_get_set_eq _ .t0 (by decide), hR1, ht0]
      have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
      rw [h4]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hT2 : st2.mach.data.regs.get .t2 = 0x6120_0000#32 := by
      rw [hR2, regFile_get_set_ne _ .t0 .t2 (by decide), hR1]; exact ht2
    have hA0 : st2.mach.data.regs.get .a0 = 0x6120_0000#32 := by
      rw [hR2, regFile_get_set_ne _ .t0 .a0 (by decide), hR1]; exact ha0
    have hLayout2 : Bao1xMmioMemLayout st2.mach.data.dmem :=
      hD2.symm ▸ hD1.symm ▸ sram_storeInt_preserves_layout hLayout hSpan _
    have hSram2 : SramMapped st2.mach.data.dmem :=
      hD2.symm ▸ hD1.symm ▸ sram_storeInt_preserves_sramMapped hSram addr 4 (by decide) _
    have hNs2 : NonSramEq st.mach.data.dmem st2.mach.data.dmem :=
      hD2.symm ▸ hD1.symm ▸ nonSramEq_storeInt_sram hSpan _
    have hDec2 : boot0FetchDecode 0x6000_0412#32 =
        some (4, ⟨.BLTU .t0 .t2 (.int64 (-6))⟩) := by decide
    cases m with
    | zero =>
      have hCond : (st2.mach.data.regs.get .t0).ult (st2.mach.data.regs.get .t2) = false := by
        rw [hNextT0, hT2]; decide
      obtain ⟨st3, hS2, hPc3, hD3, hR3, _, hL3, _⟩ :=
        boot0Step_branch_ex (env := env) (by rw [hPc2]; rfl) hDec2
          (cond := false) (tgt := 0x6000_040c#32) ⟨hCond.symm, by decide⟩ (fun h => by cases h)
      exact ⟨st3, .step hS0 (.step hS1 (.step hS2 (.refl _))), by rw [hPc3]; rfl,
        hD3.symm ▸ hLayout2, hD3.symm ▸ hSram2, hD3.symm ▸ hNs2,
        by rw [hR3]; exact hA0, (hL3.trans hL2).trans hL1⟩
    | succ m' =>
      have hCond : (st2.mach.data.regs.get .t0).ult (st2.mach.data.regs.get .t2) = true := by
        rw [hNextT0, hT2]; unfold BitVec.ult; rw [BitVec.toNat_ofNat]
        have h1 : (0x6120_0000 - 4 * (m' + 1)) % 2 ^ 32 = 0x6120_0000 - 4 * (m' + 1) :=
          Nat.mod_eq_of_lt (by omega)
        have h2 : (0x6120_0000#32).toNat = 0x6120_0000 := by decide
        rw [h1, h2]; exact decide_eq_true (by omega)
      obtain ⟨st3, hS2, hPc3, hD3, hR3, _, hL3, _⟩ :=
        boot0Step_branch_ex (env := env) (by rw [hPc2]; rfl) hDec2
          (cond := true) (tgt := 0x6000_040c#32) ⟨hCond.symm, by decide⟩ (fun _ => by decide)
      obtain ⟨stEnd, hRest, hPcE, hLE, hSE, hNsE, hA0E, hLogE⟩ :=
        ih st3 (by omega) (Nat.succ_pos m') (by rw [hPc3]; rfl) (hD3.symm ▸ hLayout2)
          (hD3.symm ▸ hSram2) (by rw [hR3]; exact hNextT0) (by rw [hR3]; exact hT2)
          (by rw [hR3]; exact hA0)
      exact ⟨stEnd, .step hS0 (.step hS1 (.step hS2 hRest)), hPcE, hLE, hSE,
        nonSramEq_trans (hD3.symm ▸ hNs2) hNsE, hA0E, hLogE.trans ((hL3.trans hL2).trans hL1)⟩

private theorem nb_duart_poll_loop (env : MmioEnv 32) :
    ∀ (k : Nat) (st : MmioState 32),
      env.mmioRead (st.tick + 2 * k) (HW_DUART_BASE + 8#32) 32 = 0#32 →
      st.mach.pc = pc64 0x6000_043a#32 → Bao1xMmioMemLayout st.mach.data.dmem →
      SramMapped st.mach.data.dmem → st.mach.data.regs.get .t0 = HW_DUART_BASE →
      ∃ n st', Boot0Steps env n st st' ∧ st'.mach.pc = pc64 0x6000_0442#32 ∧
        st'.mach.data.dmem = st.mach.data.dmem ∧
        st'.mach.data.regs.get .t0 = HW_DUART_BASE ∧
        st'.mach.data.regs.get .t1 = st.mach.data.regs.get .t1 ∧
        st'.mach.data.regs.get .t2 = st.mach.data.regs.get .t2 ∧
        st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧ Boot0NoBioMmio st st' := by
  have hDec0 : boot0FetchDecode 0x6000_043a#32 =
      some (4, ⟨.LW .t3 { base := .t0, offset := .int64 8 }⟩) := by decide
  have hDec1 : boot0FetchDecode 0x6000_043e#32 = some (4, ⟨.BNE .x0 .t3 (.int64 (-4))⟩) := by decide
  have hDuartNotBio : ¬ IsBioM0Addr (HW_DUART_BASE + 8#32) := by unfold IsBioM0Addr; decide
  have hExit : ∀ (st : MmioState 32),
      env.mmioRead st.tick (HW_DUART_BASE + 8#32) 32 = 0#32 →
      st.mach.pc = pc64 0x6000_043a#32 → Bao1xMmioMemLayout st.mach.data.dmem →
      SramMapped st.mach.data.dmem → st.mach.data.regs.get .t0 = HW_DUART_BASE →
      ∃ n st', Boot0Steps env n st st' ∧ st'.mach.pc = pc64 0x6000_0442#32 ∧
        st'.mach.data.dmem = st.mach.data.dmem ∧
        st'.mach.data.regs.get .t0 = HW_DUART_BASE ∧
        st'.mach.data.regs.get .t1 = st.mach.data.regs.get .t1 ∧
        st'.mach.data.regs.get .t2 = st.mach.data.regs.get .t2 ∧
        st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧ Boot0NoBioMmio st st' := by
    intro st h0 hPc hLayout _ ht0
    obtain ⟨st1, hS0, hPc1, hD1, hR1, _, hL1, _⟩ :=
      boot0Step_mmio_lw_ex (env := env) hLayout hPc hDec0 (addr := HW_DUART_BASE + 8#32)
        (by rw [ht0]; decide) (by decide) (Or.inl (by decide))
    have hRv0 : st1.mach.data.regs.get .t3 = 0#32 := by
      rw [hR1, regFile_get_set_eq _ .t3 (by decide)]; exact h0
    obtain ⟨st2, hS1, hPc2, hD2, hR2, _, hL2, _⟩ :=
      boot0Step_branch_ex (env := env) (by rw [hPc1]; rfl) hDec1 (cond := false)
        (tgt := 0x6000_043a#32) ⟨by rw [RegFile.get_x0, hRv0]; decide, by decide⟩
        (fun h => by cases h)
    exact ⟨2, st2, .step hS0 (.step hS1 (.refl _)), by rw [hPc2]; rfl, hD2.trans hD1,
      by rw [hR2, hR1, regFile_get_set_ne _ .t3 .t0 (by decide)]; exact ht0,
      by rw [hR2, hR1, regFile_get_set_ne _ .t3 .t1 (by decide)],
      by rw [hR2, hR1, regFile_get_set_ne _ .t3 .t2 (by decide)],
      by rw [hR2, hR1, regFile_get_set_ne _ .t3 .sp (by decide)],
      boot0NoBioMmio_of_cons (hL2.trans hL1) hDuartNotBio⟩
  intro k; induction k with
  | zero => intro st h0 hPc hL hS ht0; exact hExit st (by simpa using h0) hPc hL hS ht0
  | succ k' ih =>
    intro st hk hPc hLayout hSram ht0
    by_cases hZero : env.mmioRead st.tick (HW_DUART_BASE + 8#32) 32 = 0#32
    · exact hExit st hZero hPc hLayout hSram ht0
    · obtain ⟨st1, hS0, hPc1, hD1, hR1, _, hL1, hT1⟩ :=
        boot0Step_mmio_lw_ex (env := env) hLayout hPc hDec0 (addr := HW_DUART_BASE + 8#32)
          (by rw [ht0]; decide) (by decide) (Or.inl (by decide))
      have hCond : (st1.mach.data.regs.get .x0 != st1.mach.data.regs.get .t3) = true := by
        rw [hR1, regFile_get_set_eq _ .t3 (by decide)]; exact bne_iff_ne.mpr (Ne.symm hZero)
      obtain ⟨st2, hS1, hPc2, hD2, hR2, _, hL2, hT2⟩ :=
        boot0Step_branch_ex (env := env) (by rw [hPc1]; rfl) hDec1 (cond := true)
          (tgt := 0x6000_043a#32) ⟨hCond.symm, by decide⟩ (fun _ => by decide)
      have hk' : env.mmioRead (st2.tick + 2 * k') (HW_DUART_BASE + 8#32) 32 = 0#32 := by
        simpa [hT2, hT1, Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk
      obtain ⟨n, st', hRest, hPc', hD', ht0', ht1', ht2', hsp', hNb'⟩ :=
        ih st2 hk' (by rw [hPc2]; rfl) (hD2.symm ▸ hD1.symm ▸ hLayout) (hD2.symm ▸ hD1.symm ▸ hSram)
          (by rw [hR2, hR1, regFile_get_set_ne _ .t3 .t0 (by decide)]; exact ht0)
      have hS02 : Boot0Steps env 2 st st2 := .step hS0 (.step hS1 (.refl _))
      exact ⟨n + 2, st', .step hS0 (.step hS1 hRest), hPc', hD'.trans (hD2.trans hD1), ht0',
        ht1'.trans (by rw [hR2, hR1, regFile_get_set_ne _ .t3 .t1 (by decide)]),
        ht2'.trans (by rw [hR2, hR1, regFile_get_set_ne _ .t3 .t2 (by decide)]),
        hsp'.trans (by rw [hR2, hR1, regFile_get_set_ne _ .t3 .sp (by decide)]),
        boot0NoBioMmio_trans_steps hS02 hRest
          (boot0NoBioMmio_of_cons (hL2.trans hL1) hDuartNotBio) hNb'⟩

private theorem nb_duart_z_loop (env : MmioEnv 32) (hLive : DuartReadyLiveness env) :
    ∀ (rem : Nat) (st : MmioState 32),
      0 < rem → rem ≤ 4 → st.mach.pc = pc64 0x6000_0436#32 →
      Bao1xMmioMemLayout st.mach.data.dmem → SramMapped st.mach.data.dmem →
      st.mach.data.regs.get .t0 = HW_DUART_BASE → st.mach.data.regs.get .t1 = 0x5a#32 →
      st.mach.data.regs.get .t2 = BitVec.ofNat 32 rem → st.mach.data.regs.get .sp = 0x611f_fffc#32 →
      ∃ n st', Boot0Steps env n st st' ∧ st'.mach.pc = pc64 0x6000_0448#32 ∧
        st'.mach.data.dmem = st.mach.data.dmem ∧
        st'.mach.data.regs.get .sp = 0x611f_fffc#32 ∧ Boot0NoBioMmio st st' := by
  have hDec0 : boot0FetchDecode 0x6000_0436#32 =
      some (4, ⟨.SW .t1 { base := .t0, offset := .int64 0 }⟩) := by decide
  have hDec2 : boot0FetchDecode 0x6000_0442#32 =
      some (2, ⟨.ADDI .t2 .t2 (.int64 (-1))⟩) := by decide
  have hDec3 : boot0FetchDecode 0x6000_0444#32 =
      some (4, ⟨.BNE .x0 .t2 (.int64 (-14))⟩) := by decide
  have hDuart0 : ¬ IsBioM0Addr HW_DUART_BASE := by unfold IsBioM0Addr; decide
  intro rem; induction rem with
  | zero => intro _ h0; omega
  | succ r ih =>
    intro st _ hle hPc hLayout hSram ht0 ht1 ht2 hsp
    obtain ⟨st1, hS0, hPc1, hD1, hR1, _, hL1, _⟩ :=
      boot0Step_mmio_sw_ex (env := env) hLayout hPc hDec0 (addr := HW_DUART_BASE) (val := 0x5a#32)
        (by rw [ht0]; decide) ht1 (by decide) (Or.inl (by decide))
    obtain ⟨kPoll, hkPoll⟩ := hLive st1.tick
    obtain ⟨nPoll, st2, hPoll, hPc2, hD2, ht0_2, ht1_2, ht2_2, hsp_2, hNbPoll⟩ :=
      nb_duart_poll_loop env kPoll st1 hkPoll (by rw [hPc1]; rfl) (hD1.symm ▸ hLayout)
        (hD1.symm ▸ hSram) (by rw [hR1]; exact ht0)
    obtain ⟨st3, hS2', hPc3, hD3, hR3, _, hL3, _⟩ :=
      boot0Step_addi_ex (env := env) hPc2 hDec2
    have hNextT2 : st3.mach.data.regs.get .t2 = BitVec.ofNat 32 r := by
      rw [hR3, regFile_get_set_eq _ .t2 (by decide), ht2_2, hR1, ht2]; exact bv32_add_neg1_succ r
    have hT0_3 : st3.mach.data.regs.get .t0 = HW_DUART_BASE := by
      rw [hR3, regFile_get_set_ne _ .t2 .t0 (by decide)]; exact ht0_2
    have hT1_3 : st3.mach.data.regs.get .t1 = 0x5a#32 := by
      rw [hR3, regFile_get_set_ne _ .t2 .t1 (by decide), ht1_2, hR1]; exact ht1
    have hSp_3 : st3.mach.data.regs.get .sp = 0x611f_fffc#32 := by
      rw [hR3, regFile_get_set_ne _ .t2 .sp (by decide), hsp_2, hR1]; exact hsp
    have hD30 : st3.mach.data.dmem = st.mach.data.dmem := hD3.trans (hD2.trans hD1)
    have hS01 : Boot0Steps env 1 st st1 := .step hS0 (.refl _)
    have hS02 : Boot0Steps env (1 + nPoll) st st2 := boot0Steps_trans hS01 hPoll
    have hNb02 : Boot0NoBioMmio st st2 :=
      boot0NoBioMmio_trans_steps hS01 hPoll (boot0NoBioMmio_of_cons hL1 hDuart0) hNbPoll
    have hS23 : Boot0Steps env 1 st2 st3 := .step hS2' (.refl _)
    have hS03 : Boot0Steps env (1 + nPoll + 1) st st3 := boot0Steps_trans hS02 hS23
    have hNb03 : Boot0NoBioMmio st st3 :=
      boot0NoBioMmio_trans_steps hS02 hS23 hNb02 (boot0NoBioMmio_of_log_eq hL3)
    cases r with
    | zero =>
      have hCond : (0#32 != st3.mach.data.regs.get .t2) = false := by rw [hNextT2]; decide
      obtain ⟨st4, hS3, hPc4, hD4, hR4, _, hL4, _⟩ :=
        boot0Step_branch_ex (env := env) (by rw [hPc3]; rfl) hDec3 (cond := false)
          (tgt := 0x6000_0436#32) ⟨hCond.symm, by decide⟩ (fun h => by cases h)
      have hS34 : Boot0Steps env 1 st3 st4 := .step hS3 (.refl _)
      exact ⟨_, st4, boot0Steps_trans hS03 hS34, by rw [hPc4]; rfl, hD4.trans hD30,
        by rw [hR4]; exact hSp_3,
        boot0NoBioMmio_trans_steps hS03 hS34 hNb03 (boot0NoBioMmio_of_log_eq hL4)⟩
    | succ r' =>
      have hCond : (0#32 != st3.mach.data.regs.get .t2) = true := by
        rw [hNextT2]; apply bne_iff_ne.mpr
        intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat] at this; simp at this; omega
      obtain ⟨st4, hS3, hPc4, hD4, hR4, _, hL4, _⟩ :=
        boot0Step_branch_ex (env := env) (by rw [hPc3]; rfl) hDec3 (cond := true)
          (tgt := 0x6000_0436#32) ⟨hCond.symm, by decide⟩ (fun _ => by decide)
      have hD40 : st4.mach.data.dmem = st.mach.data.dmem := hD4.trans hD30
      obtain ⟨nRest, stEnd, hRest, hPcE, hDE, hSpE, hNbRest⟩ :=
        ih st4 (Nat.succ_pos r') (by omega) (by rw [hPc4]; rfl) (hD40.symm ▸ hLayout)
          (hD40.symm ▸ hSram) (by rw [hR4]; exact hT0_3) (by rw [hR4]; exact hT1_3)
          (by rw [hR4]; exact hNextT2) (by rw [hR4]; exact hSp_3)
      have hS34 : Boot0Steps env 1 st3 st4 := .step hS3 (.refl _)
      have hS04 : Boot0Steps env _ st st4 := boot0Steps_trans hS03 hS34
      have hNb04 : Boot0NoBioMmio st st4 :=
        boot0NoBioMmio_trans_steps hS03 hS34 hNb03 (boot0NoBioMmio_of_log_eq hL4)
      exact ⟨_, stEnd, boot0Steps_trans hS04 hRest, hPcE, hDE.trans hD40, hSpE,
        boot0NoBioMmio_trans_steps hS04 hRest hNb04 hNbRest⟩

-- Concrete `rfl` symbolic checks for each straight-line / `Coreuser::set` segment (`0x6000_0400`)
private def NB_PROLOGUE_BASE : BitVec 32 := 0x611f_fc00#32
private def NB_COREUSER_BASE : BitVec 32 := 0x611f_f660#32

private def nbStartPreSym : NbSymState :=
  { frameBase := NB_PROLOGUE_BASE, pc := PC_START, regs := NbRegs.empty }

private theorem nb_start_pre_exec :
    (nbStepsFast 3 4 nbStartPreSym).map
      (fun s => (s.pc, s.regs.get .t0, s.regs.get .t2, s.regs.get .a0)) =
      some (0x6000_040c#32, some 0x6100_0000#32, some 0x6120_0000#32, some 0x6120_0000#32) := by
  rfl

private def nbStartDuartSym : NbSymState :=
  { frameBase := NB_PROLOGUE_BASE
  , pc := 0x6000_0416#32
  , regs := NbRegs.empty.set .a0 (some 0x6120_0000#32) }

private theorem nb_start_duart_exec :
    (nbStepsFast 5 10 nbStartDuartSym).map
      (fun s => (s.pc, s.regs.get .t0, s.regs.get .t1, s.regs.get .t2, s.regs.get .sp)) =
      some (0x6000_0436#32, some HW_DUART_BASE, some 0x5a#32, some 4#32, some 0x611f_fffc#32) := by
  rfl

private def nbStartEndSym : NbSymState :=
  { frameBase := NB_PROLOGUE_BASE
  , pc := 0x6000_0448#32
  , regs := NbRegs.empty.set .sp (some 0x611f_fffc#32) }

private theorem nb_start_end_exec :
    (nbStepsFast 3 4 nbStartEndSym).map (fun s => (s.pc, s.regs.get .sp)) =
      some (PC_RUST_ENTRY, some 0x611f_fffc#32) := by
  rfl

private def nbPrologueRrcSym : NbSymState :=
  { frameBase := NB_PROLOGUE_BASE
  , pc := PC_RUST_ENTRY
  , regs := NbRegs.empty.set .sp (some 0x611f_fffc#32) }

private theorem nb_prologue_rrc_exec :
    (nbStepsFast 6 18 nbPrologueRrcSym).map (fun s => (s.pc, s.regs.get .sp)) =
      some (0x6000_2c08#32, some 0x611f_f9cc#32) := by
  rfl

private def nbCoreUserStartSym : NbSymState :=
  { frameBase := NB_COREUSER_BASE
  , pc := 0x6000_2c08#32
  , regs := NbRegs.empty.set .sp (some 0x611f_f9cc#32) }

private theorem nb_coreUser_body_exec :
    (nbStepsFast 12 1304 nbCoreUserStartSym).map
      (fun s => (s.pc, s.regs.get .t0, s.regs.get .sp, s.sram.get 5 872, s.sram.get 5 873,
                 s.sram.get 5 874, s.sram.get 5 875)) =
      some (0x6000_81da#32, some HW_COREUSER_BASE, some 0x611f_f67c#32,
            some (0x18 : UInt8), some (0x2c : UInt8), some (0x00 : UInt8), some (0x60 : UInt8)) :=
  rfl

private def nbCoreUserEpSym : NbSymState :=
  { frameBase := NB_COREUSER_BASE
  , pc := 0x6000_81e6#32
  , regs := NbRegs.empty.set .sp (some 0x611f_f67c#32)
  , sram := nbSramSetWord32 NbSram.empty 872 (some 0x6000_2c18#32) }

private theorem nb_coreUser_epilogue_exec :
    (nbStepsFast 4 7 nbCoreUserEpSym).map (fun s => (s.pc, s.regs.get .sp)) =
      some (0x6000_2c18#32, some 0x611f_f9cc#32) := by
  rfl

private theorem nb_coreUser_nonBio (env : MmioEnv 32) (st0 : MmioState 32)
    (hPc0 : st0.mach.pc = pc64 0x6000_2c08#32) (hSp0 : st0.mach.data.regs.get .sp = 0x611f_f9cc#32)
    (hLayout : Bao1xMmioMemLayout st0.mach.data.dmem) (hSram : SramMapped st0.mach.data.dmem) :
    ∃ stCu, Boot0Steps env 1314 st0 stCu ∧ stCu.mach.pc = pc64 0x6000_2c18#32 ∧
      stCu.mach.data.regs.get .sp = 0x611f_f9cc#32 ∧ Bao1xMmioMemLayout stCu.mach.data.dmem ∧
      SramMapped stCu.mach.data.dmem ∧ NonSramEq st0.mach.data.dmem stCu.mach.data.dmem ∧
      Boot0NoBioMmio st0 stCu ∧ CoreUserBoot0Init stCu.mmioLog := by
  have hSpan : InSramSpan NB_COREUSER_BASE 1024 := by unfold InSramSpan NB_COREUSER_BASE; decide
  have hM0 : nbCoreUserStartSym.matches st0 :=
    ⟨hPc0, NbRegs.set_agrees_same .sp _ (NbRegs.empty_agrees _) hSp0, nbSram_agrees_empty _ _⟩
  cases hExec : nbStepsFast 12 1304 nbCoreUserStartSym with
  | none => have hc := nb_coreUser_body_exec; rw [hExec] at hc; cases hc
  | some sym1 =>
    have hObs : (sym1.pc, sym1.regs.get .t0, sym1.regs.get .sp,
        sym1.sram.get 5 872, sym1.sram.get 5 873, sym1.sram.get 5 874, sym1.sram.get 5 875) =
        (0x6000_81da#32, some HW_COREUSER_BASE, some 0x611f_f67c#32,
         some (0x18 : UInt8), some (0x2c : UInt8), some (0x00 : UInt8), some (0x60 : UInt8)) := by
      have hc := nb_coreUser_body_exec; rw [hExec] at hc; exact Option.some.inj hc
    obtain ⟨hFb1, st1, hSteps1, hL1, hSr1, hNs1, hM1, hNb1⟩ :=
      nbStepsFast_sound env 12 1304 hSpan hLayout hSram hM0 hExec
    have hPc1 : st1.mach.pc = pc64 0x6000_81da#32 := by
      have hp : sym1.pc = 0x6000_81da#32 := congrArg Prod.fst hObs; rw [hM1.1, hp]
    have ht0_1 : st1.mach.data.regs.get .t0 = HW_COREUSER_BASE :=
      hM1.2.1 .t0 _ (congrArg (fun x => x.2.1) hObs)
    have hsp_1 : st1.mach.data.regs.get .sp = 0x611f_f67c#32 :=
      hM1.2.1 .sp _ (congrArg (fun x => x.2.2.1) hObs)
    have hCuNotBio : ¬ IsBioM0Addr HW_COREUSER_BASE := by unfold IsBioM0Addr; decide
    obtain ⟨st2, hS2, hPc2, hD2, hR2, _, hL2, _⟩ :=
      boot0Step_mmio_lw_ex (env := env) hL1 hPc1
        (by decide : boot0FetchDecode 0x6000_81da#32 =
          some (4, ⟨.LW .a0 { base := .t0, offset := .int64 0 }⟩))
        (addr := HW_COREUSER_BASE) (by rw [ht0_1]; decide) (by decide) (Or.inr (by decide))
    obtain ⟨st3, hS3, hPc3, hD3, hR3, _, hL3, _⟩ :=
      boot0Step_ori_ex (env := env) (by rw [hPc2]; rfl)
        (by decide : boot0FetchDecode 0x6000_81de#32 = some (4, ⟨.ORI .a0 .a0 (.int64 1)⟩))
    have ht0_3 : st3.mach.data.regs.get .t0 = HW_COREUSER_BASE := by
      rw [hR3, regFile_get_set_ne _ .a0 .t0 (by decide), hR2,
          regFile_get_set_ne _ .a0 .t0 (by decide), ht0_1]
    obtain ⟨st4, hS4, hPc4, hD4, hR4, _, hL4, _⟩ :=
      boot0Step_mmio_sw_ex (env := env) (hD3.symm ▸ hD2.symm ▸ hL1) (by rw [hPc3]; rfl)
        (by decide : boot0FetchDecode 0x6000_81e2#32 =
          some (4, ⟨.SW .a0 { base := .t0, offset := .int64 0 }⟩))
        (addr := HW_COREUSER_BASE) (val := st3.mach.data.regs.get .a0)
        (by rw [ht0_3]; decide) rfl (by decide) (Or.inr (by decide))
    have hD41 : st4.mach.data.dmem = st1.mach.data.dmem := (hD4.trans hD3).trans hD2
    have hSp4 : st4.mach.data.regs.get .sp = 0x611f_f67c#32 := by
      rw [hR4, hR3, regFile_get_set_ne _ .a0 .sp (by decide), hR2,
          regFile_get_set_ne _ .a0 .sp (by decide), hsp_1]
    have hS14 : Boot0Steps env 3 st1 st4 := .step hS2 (.step hS3 (.step hS4 (.refl _)))
    have hNb14 : Boot0NoBioMmio st1 st4 :=
      boot0NoBioMmio_trans ⟨[_], hL3.trans hL2⟩ ⟨[_], hL4⟩
        (boot0NoBioMmio_of_cons (hL3.trans hL2) hCuNotBio)
        (boot0NoBioMmio_of_cons hL4 hCuNotBio)
    have hSramRa4 : NbSram.agrees NB_COREUSER_BASE
        (nbSramSetWord32 NbSram.empty 872 (some 0x6000_2c18#32)) st4.mach.data.dmem := by
      rw [hD41]; have hAgr1 := hM1.2.2; rw [hFb1] at hAgr1
      have htb : Int.toBytes 4 (0x6000_2c18#32).toInt = [0x18, 0x2c, 0x00, 0x60] := by decide
      intro off b hoff hg
      simp only [nbSramSetWord32, htb, List.map_cons, List.map_nil] at hg
      rw [nbSramSet4_get NbSram.empty 872 off (some 0x18) (some 0x2c) (some 0x00) (some 0x60)
        (by decide) hoff] at hg
      by_cases h0 : off = 872
      · subst h0; simp at hg; rw [← hg]
        exact hAgr1 872 0x18 (by decide) (congrArg (fun x => x.2.2.2.1) hObs)
      · by_cases h1 : off = 873
        · subst h1; simp at hg; rw [← hg]
          exact hAgr1 873 0x2c (by decide) (congrArg (fun x => x.2.2.2.2.1) hObs)
        · by_cases h2 : off = 874
          · subst h2; simp at hg; rw [← hg]
            exact hAgr1 874 0x00 (by decide) (congrArg (fun x => x.2.2.2.2.2.1) hObs)
          · by_cases h3 : off = 875
            · subst h3; simp at hg; rw [← hg]
              exact hAgr1 875 0x60 (by decide) (congrArg (fun x => x.2.2.2.2.2.2) hObs)
            · simp [h0, h1, h2, h3, NbSram.empty, Tree4.get] at hg
    cases hEp : nbStepsFast 4 7 nbCoreUserEpSym with
    | none => have hc := nb_coreUser_epilogue_exec; rw [hEp] at hc; cases hc
    | some symEnd =>
      have hObsEp : (symEnd.pc, symEnd.regs.get .sp) = (0x6000_2c18#32, some 0x611f_f9cc#32) := by
        have hc := nb_coreUser_epilogue_exec; rw [hEp] at hc; exact Option.some.inj hc
      obtain ⟨_, stEnd, hStepsEp, hLEnd, hSrEnd, hNsEp, hMEnd, hNbEp⟩ :=
        nbStepsFast_sound env 4 7 hSpan (hD41.symm ▸ hL1) (hD41.symm ▸ hSr1)
          ⟨by rw [hPc4]; rfl, NbRegs.set_agrees_same .sp _ (NbRegs.empty_agrees _) hSp4, hSramRa4⟩
          hEp
      have hSteps04 := boot0Steps_trans hSteps1 hS14
      have hNb04 := boot0NoBioMmio_trans_steps hSteps1 hS14 hNb1 hNb14
      have hStepsAll : Boot0Steps env 1314 st0 stEnd := boot0Steps_trans hSteps04 hStepsEp
      have hNbAll := boot0NoBioMmio_trans_steps hSteps04 hStepsEp hNb04 hNbEp
      obtain ⟨stCuRef, hRefSteps, _, _, _, _, _, _, hCuInit⟩ :=
        bao1xBoot0_coreUser_set_init env st0 hPc0 hSp0 hLayout hSram
      have hDet := MmioByteSteps.deterministic hStepsAll hRefSteps
      have hPcEnd : stEnd.mach.pc = pc64 0x6000_2c18#32 := by
        have hp : symEnd.pc = 0x6000_2c18#32 := congrArg Prod.fst hObsEp; rw [hMEnd.1, hp]
      exact ⟨stEnd, hStepsAll, hPcEnd,
        hMEnd.2.1 .sp _ (congrArg Prod.snd hObsEp), hLEnd, hSrEnd,
        nonSramEq_trans (hD41.symm ▸ hNs1) hNsEp, hNbAll, hDet ▸ hCuInit⟩

public section

/-- **CONSTRUCTIVE ZERO-ASSUMPTION `0x6000_0000 → 0x6000_2c18` NON-BIO EXECUTION, NON-SRAM FRAMING,
& `FiveCoreSteps` LIFT (`fiveCore_boot0_entry_to_coreUser_nonBio`, `<= std3`):**
For EVERY `env` with `DuartReadyLiveness env`, EVERY initial state `st0` literally at power-on
reset vector `st0.mach.pc = pc64 BOOT0_START` (`0x6000_0000`) with `Bao1xMmioMemLayout` and
`SramMapped`, and EVERY `(bus0, bio0)` (even adversarially dirty!), proves **constructively with
ZERO `EarlyInitGlueRun` or `Boot0NoBioMmio` hypothesis** that real machine-code execution of
`v0.10.0` `bao1x-boot0.img` through reset trampolines, `_start` (`1,572,864`-step 2 MiB SRAM zero +
DUART + `mtvec`), `rust_entry` prologue + `RRC = 0xFC00`, and ALL `1,314` instructions of
`Coreuser::set` (`0x6000_2c18`) emits ZERO BIO M0 MMIO events (`Boot0NoBioMmio st0 stCu`),
preserves ALL non-SRAM memory verbatim (`NonSramEq st0.mach.data.dmem stCu.mach.data.dmem` — so
`vexStage1Bytes`, `SignatureInFlash`, `FIVE_CORE_SEED_ADDR = 0x6002_0500`, and all `128` OWC slots
survive `_start`'s 2 MiB SRAM zeroing!), establishes `RrcSecModeInit` & `CoreUserBoot0Init`, and
lifts directly into ONE unbroken `FiveCoreSteps env (st0, bus0, bio0) (stCu, bus0, bio0)`! -/
theorem fiveCore_boot0_entry_to_coreUser_nonBio
    (env : MmioEnv 32) (st0 : MmioState 32) (bus0 : AmbaBusState) (bio0 : BioSystem)
    (hDuart : DuartReadyLiveness env)
    (hPc0 : st0.mach.pc = pc64 BOOT0_START)
    (hLayout0 : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hSram0 : SramMapped st0.mach.data.dmem) :
    ∃ nCu stCu,
      Boot0Steps env nCu st0 stCu ∧
      Boot0NoBioMmio st0 stCu ∧
      FiveCoreSteps env (st0, bus0, bio0) (stCu, bus0, bio0) ∧
      stCu.mach.pc = pc64 0x6000_2c18#32 ∧
      stCu.mach.data.regs.get .sp = 0x611f_f9cc#32 ∧
      Bao1xMmioMemLayout stCu.mach.data.dmem ∧
      SramMapped stCu.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem stCu.mach.data.dmem ∧
      RrcSecModeInit stCu.mmioLog ∧
      CoreUserBoot0Init stCu.mmioLog := by
  have hSpanP : InSramSpan NB_PROLOGUE_BASE 1024 := by unfold InSramSpan NB_PROLOGUE_BASE; decide
  obtain ⟨stStart, hSteps2, hPcStart, hDStart, hLogStart⟩ :=
    (bao1xBoot0_entry_trampolines env st0 hPc0 hLayout0 hSram0 hDuart).1
  have hNbStart : Boot0NoBioMmio st0 stStart := boot0NoBioMmio_of_log_eq hLogStart
  cases hPreE : nbStepsFast 3 4 nbStartPreSym with
  | none => have hc := nb_start_pre_exec; rw [hPreE] at hc; cases hc
  | some symPre =>
    have hObsPre : (symPre.pc, symPre.regs.get .t0, symPre.regs.get .t2, symPre.regs.get .a0) =
        (0x6000_040c#32, some 0x6100_0000#32, some 0x6120_0000#32, some 0x6120_0000#32) := by
      have hc := nb_start_pre_exec; rw [hPreE] at hc; exact Option.some.inj hc
    obtain ⟨_, stPre, hStepsPre, hLPre, hSPre, hNsPre, hMPre, hNbPre⟩ :=
      nbStepsFast_sound env 3 4 hSpanP (hDStart.symm ▸ hLayout0) (hDStart.symm ▸ hSram0)
        ⟨hPcStart, NbRegs.empty_agrees _, nbSram_agrees_empty _ _⟩ hPreE
    obtain ⟨stZero, hStepsZero, hPcZero, hLZero, hSZero, hNsZero, hA0Zero, hLogZero⟩ :=
      nb_sram_zero_loop env 0x80000 stPre (Nat.le_refl _) (by decide)
        (by have hp : symPre.pc = 0x6000_040c#32 := congrArg Prod.fst hObsPre; rw [hMPre.1, hp])
        hLPre hSPre
        (hMPre.2.1 .t0 _ (congrArg (fun x => x.2.1) hObsPre))
        (hMPre.2.1 .t2 _ (congrArg (fun x => x.2.2.1) hObsPre))
        (hMPre.2.1 .a0 _ (congrArg (fun x => x.2.2.2) hObsPre))
    cases hDuE : nbStepsFast 5 10 nbStartDuartSym with
    | none => have hc := nb_start_duart_exec; rw [hDuE] at hc; cases hc
    | some symDu =>
      have hObsDu : (symDu.pc, symDu.regs.get .t0, symDu.regs.get .t1, symDu.regs.get .t2,
          symDu.regs.get .sp) =
          (0x6000_0436#32, some HW_DUART_BASE, some 0x5a#32, some 4#32, some 0x611f_fffc#32) := by
        have hc := nb_start_duart_exec; rw [hDuE] at hc; exact Option.some.inj hc
      obtain ⟨_, stDu, hStepsDu, hLDu, hSDu, hNsDu, hMDu, hNbDu⟩ :=
        nbStepsFast_sound env 5 10 hSpanP hLZero hSZero
          ⟨hPcZero, NbRegs.set_agrees_same .a0 _ (NbRegs.empty_agrees _) hA0Zero,
            nbSram_agrees_empty _ _⟩ hDuE
      obtain ⟨nZ, stZ, hStepsZ, hPcZ, hDZ, hSpZ, hNbZ⟩ :=
        nb_duart_z_loop env hDuart 4 stDu (by decide) (Nat.le_refl _)
          (by have hp : symDu.pc = 0x6000_0436#32 := congrArg Prod.fst hObsDu; rw [hMDu.1, hp])
          hLDu hSDu
          (hMDu.2.1 .t0 _ (congrArg (fun x => x.2.1) hObsDu))
          (hMDu.2.1 .t1 _ (congrArg (fun x => x.2.2.1) hObsDu))
          (hMDu.2.1 .t2 _ (congrArg (fun x => x.2.2.2.1) hObsDu))
          (hMDu.2.1 .sp _ (congrArg (fun x => x.2.2.2.2) hObsDu))
      cases hEndE : nbStepsFast 3 4 nbStartEndSym with
      | none => have hc := nb_start_end_exec; rw [hEndE] at hc; cases hc
      | some symEnd =>
        have hObsEnd : (symEnd.pc, symEnd.regs.get .sp) = (PC_RUST_ENTRY, some 0x611f_fffc#32) := by
          have hc := nb_start_end_exec; rw [hEndE] at hc; exact Option.some.inj hc
        obtain ⟨_, stRust, hStepsEnd, hLRust, hSRust, hNsEnd, hMRust, hNbEnd⟩ :=
          nbStepsFast_sound env 3 4 hSpanP (hDZ.symm ▸ hLDu) (hDZ.symm ▸ hSDu)
            ⟨hPcZ, NbRegs.set_agrees_same .sp _ (NbRegs.empty_agrees _) hSpZ,
              nbSram_agrees_empty _ _⟩ hEndE
        have hPcRust : stRust.mach.pc = pc64 PC_RUST_ENTRY := by
          have hp : symEnd.pc = PC_RUST_ENTRY := congrArg Prod.fst hObsEnd; rw [hMRust.1, hp]
        have hSpRust : stRust.mach.data.regs.get .sp = 0x611f_fffc#32 :=
          hMRust.2.1 .sp _ (congrArg Prod.snd hObsEnd)
        cases hRrcE : nbStepsFast 6 18 nbPrologueRrcSym with
        | none => have hc := nb_prologue_rrc_exec; rw [hRrcE] at hc; cases hc
        | some symRrc =>
          have hObsRrc : (symRrc.pc, symRrc.regs.get .sp) =
              (0x6000_2c08#32, some 0x611f_f9cc#32) := by
            have hc := nb_prologue_rrc_exec; rw [hRrcE] at hc; exact Option.some.inj hc
          obtain ⟨_, stRrc, hStepsRrc, hLRrc, hSRrc, hNsRrc, hMRrc, hNbRrc⟩ :=
            nbStepsFast_sound env 6 18 hSpanP hLRust hSRust
              ⟨hPcRust, NbRegs.set_agrees_same .sp _ (NbRegs.empty_agrees _) hSpRust,
                nbSram_agrees_empty _ _⟩ hRrcE
          obtain ⟨stRrcRef, _, hRefRrc, _, _, _, _, _, _, hRrcInit⟩ :=
            (bao1xBoot0_rrc_secMode_init env).2 stRust hPcRust hSpRust hLRust hSRust
          have hRrcDet := MmioByteSteps.deterministic hStepsRrc hRefRrc
          have hRrcAt : RrcSecModeInit stRrc.mmioLog := hRrcDet ▸ hRrcInit
          have hPcRrc : stRrc.mach.pc = pc64 0x6000_2c08#32 := by
            have hp : symRrc.pc = 0x6000_2c08#32 := congrArg Prod.fst hObsRrc; rw [hMRrc.1, hp]
          obtain ⟨stCu, hStepsCu, hPcCu, hSpCu, hLCu, hSCu, hNsCu, hNbCu, hCuInit⟩ :=
            nb_coreUser_nonBio env stRrc hPcRrc
              (hMRrc.2.1 .sp _ (congrArg Prod.snd hObsRrc)) hLRrc hSRrc
          have h0_Zero := boot0Steps_trans (boot0Steps_trans hSteps2 hStepsPre) hStepsZero
          have hNb0_Zero := boot0NoBioMmio_trans_steps (boot0Steps_trans hSteps2 hStepsPre)
            hStepsZero (boot0NoBioMmio_trans_steps hSteps2 hStepsPre hNbStart hNbPre)
            (boot0NoBioMmio_of_log_eq hLogZero)
          have h0_Z := boot0Steps_trans (boot0Steps_trans h0_Zero hStepsDu) hStepsZ
          have hNb0_Z := boot0NoBioMmio_trans_steps (boot0Steps_trans h0_Zero hStepsDu) hStepsZ
            (boot0NoBioMmio_trans_steps h0_Zero hStepsDu hNb0_Zero hNbDu) hNbZ
          have h0_Rrc := boot0Steps_trans (boot0Steps_trans h0_Z hStepsEnd) hStepsRrc
          have hNb0_Rrc := boot0NoBioMmio_trans_steps (boot0Steps_trans h0_Z hStepsEnd) hStepsRrc
            (boot0NoBioMmio_trans_steps h0_Z hStepsEnd hNb0_Z hNbEnd) hNbRrc
          have h0_Cu := boot0Steps_trans h0_Rrc hStepsCu
          have hNb0_Cu := boot0NoBioMmio_trans_steps h0_Rrc hStepsCu hNb0_Rrc hNbCu
          have hNsAll : NonSramEq st0.mach.data.dmem stCu.mach.data.dmem :=
            nonSramEq_trans (hDStart.symm ▸ nonSramEq_refl _)
              (nonSramEq_trans hNsPre (nonSramEq_trans hNsZero
                (nonSramEq_trans hNsDu (nonSramEq_trans (hDZ.symm ▸ nonSramEq_refl _)
                  (nonSramEq_trans hNsEnd (nonSramEq_trans hNsRrc hNsCu))))))
          exact ⟨_, stCu, h0_Cu, hNb0_Cu, fiveCoreSteps_of_boot0Steps_nonBio h0_Cu hNb0_Cu,
            hPcCu, hSpCu, hLCu, hSCu, hNsAll,
            hasMmioEvent_of_extends (MmioByteSteps.log_extends hStepsCu) hRrcAt, hCuInit⟩

/-- `fiveCoreConcreteEnv` satisfies `DuartReadyLiveness` immediately at `k = 0`. -/
theorem fiveCoreConcreteEnv_duartLive : DuartReadyLiveness fiveCoreConcreteEnv :=
  fun _ => ⟨0, by unfold fiveCoreConcreteEnv; rfl⟩

/-- **ZERO-HYPOTHESIS CONSTRUCTIVE NON-VACUITY WITNESS FROM `pc = 0x6000_0000`
(`fiveCore_from_boot0_entry_nonvacuous`, `<= std3`):**
Jointly exhibits with ZERO uninstantiated hypotheses:
1. **Live `boot0` Reset Entry (`0x6000_0000 → 0x6000_2c18`) + Non-SRAM Survival + All `8`
   `validate_image`/`rust_entry` Machine-Code Gates + Full 5-Core Pipeline (`10#32 → 435#32`)
   Executed Directly on Post-`_start` Memory `stCu.mach.data.dmem`:**
   Starting literally at `stEntry := fiveCoreConcreteEntryState 10#32` (`pc = 0x6000_0000`) with
   adversarially dirty `fiveCoreAdvBusInit` & `fiveCoreAdvBioInit`, executes `> 1.57M` instructions
   of `v0.10.0` `bao1x-boot0.img` (`_start` + 2 MiB SRAM zero + DUART + RRC + `Coreuser::set`),
   proves `Boot0NoBioMmio` and `NonSramEq` (so `FiveCoreMemLayout`, `FIVE_CORE_SEED_ADDR = 10#32`,
   `MemHasSigHeader ... vexStage1SigHeader`, and all `128` zero OWC slots survive `_start`!),
   AND THEN directly on `stCu.mach.data.dmem` executes ALL `8` real `v0.10.0` `validate_image` &
   `rust_entry` machine-code gates (`sigMagic`, `version`, `funcCode_loop`, 138-step
   `revocation_check_exact`, `aadLenMax`, `jumpTable_safe`, `bootOrder_select`,
   `skipDisable_and_jumpTo`) chained through `0x6002_0000: jal x0, +0x300` → 47-instr Stage-1 →
   all 4 BIO cores → `VEX_DONE_PC` (`a0 = SRAM[0x6101_0004] = 435#32`, universal safety)!
2. **All `18` `boot0` Peripherals Strictly Disjoint From `IsBioM0Addr`**
   (`boot0Peripherals_disjoint_bioM0`),
3. **Official `v0.10.0` `Boot0V0100Sha512Certified` + All-4-BIO-Cores Necessity**, AND
4. **`23,397`-FF Dual-Silicon Reflexive Witness (`fiveCore_dual_silicon_self_nonvacuous`)**! -/
theorem fiveCore_from_boot0_entry_nonvacuous :
    -- 1. Live `0x6000_0000 -> 0x6000_2c18` + RRAM survival + ALL 8 gates + 5-core on `stCu.dmem`!
    (let stEntry := fiveCoreConcreteEntryState 10#32
     stEntry.mach.pc = pc64 BOOT0_START ∧
     ∃ nCu stCu,
       Boot0Steps fiveCoreConcreteEnv nCu stEntry stCu ∧
       Boot0NoBioMmio stEntry stCu ∧
       FiveCoreSteps fiveCoreConcreteEnv
         (stEntry, fiveCoreAdvBusInit, fiveCoreAdvBioInit)
         (stCu, fiveCoreAdvBusInit, fiveCoreAdvBioInit) ∧
       stCu.mach.pc = pc64 0x6000_2c18#32 ∧
       NonSramEq stEntry.mach.data.dmem stCu.mach.data.dmem ∧
       RrcSecModeInit stCu.mmioLog ∧
       CoreUserBoot0Init stCu.mmioLog ∧
       FiveCoreMemLayout stCu.mach.data.dmem 10#32 ∧
       memLoadU32 stCu.mach.data.dmem FIVE_CORE_SEED_ADDR 10#32 ∧
       MemHasSigHeader stCu.mach.data.dmem BOOT1_START vexStage1SigHeader ∧
       (∀ k : Fin 4, ImageAcceptedUnderKey acceptAllSigOracle stCu.mach.data.dmem
          BOOT1_START vexStage1SigHeader k) ∧
       let dCu := stCu.mach.data.dmem
       let mkSt := fun (pc : BitVec 32) (regs : RegFile 32) (dm : Mem 32) =>
         ({ mach := ⟨{ regs := regs, dmem := dm, csrs := ({} : CsrFile 32) }, pc64 pc⟩
          , mmioLog := [], tick := 0 } : MmioState 32)
       (∃ s, Boot0Steps fiveCoreConcreteEnv 10
          (mkSt 0x6000_a692#32 (({} : RegFile 32).set .sp (BOOT1_START - 48#32)) dCu) s ∧
          pc32 s = 0x6000_a6ae#32) ∧
       (∃ s, Boot0Steps fiveCoreConcreteEnv 3
          (mkSt 0x6000_a6d0#32 (({} : RegFile 32).set .sp (BOOT1_START - 48#32)) dCu) s ∧
          pc32 s = 0x6000_a6da#32) ∧
       (∃ n s, Boot0Steps fiveCoreConcreteEnv n
          (mkSt 0x6000_a838#32 (((({} : RegFile 32).set .t0 secCfgBoot0ToBoot1.fcPtr).set
            .a1 vexStage1SigHeader.functionCode).set .a4 8#32) dCu) s ∧
          pc32 s = 0x6000_a846#32) ∧
       (let spRev : BitVec 32 := 0x6110_0000#32
        ∃ s, Boot0Steps fiveCoreConcreteEnv 138
          (mkSt 0x6000_aa94#32 (((({} : RegFile 32).set .sp spRev).set
            .s6 (BitVec.ofNat 32 OWC_BOOT0_REV_BASE)).set .s10 ONEWAY_START)
            (Mem.storeInt dCu (spRev + 400#32) 4 0)) s ∧
          s.mach.pc = pc64 0x6000_ab96#32 ∧
          s.mach.data.regs.get .a0 = 0#32 ∧ s.mach.data.regs.get .s0 = 0#32) ∧
       (∃ s, Boot0Steps fiveCoreConcreteEnv 2
          (mkSt 0x6000_b4ce#32 (({} : RegFile 32).set .a2 vexStage1SigHeader.aadLen) dCu) s ∧
          pc32 s = 0x6000_b4d6#32) ∧
       (∃ sJt kArb sArb,
          Boot0Steps fiveCoreConcreteEnv 14
            (mkSt 0x6000_b82c#32 (({} : RegFile 32).set .sp (BOOT1_START - 48#32)) dCu) sJt ∧
          Boot0Steps fiveCoreConcreteEnv kArb sJt sArb ∧
          pc32 sArb = 0x6000_b8c2#32 ∧ sArb.mach.data.regs.get .s0 = owcAddr OWC_BOOT1_ARB) ∧
       (∃ s, Boot0Steps fiveCoreConcreteEnv 9
          (mkSt 0x6000_592a#32 (({} : RegFile 32).set .s7 ONEWAY2_START) dCu) s ∧
          pc32 s = 0x6000_5aa6#32) ∧
       (let spSkip : BitVec 32 := 0x6110_0000#32
        let tag0 := (bao1xBoot0Pubkeys ⟨0, by decide⟩).tag
        let stSkip := mkSt 0x6000_6a44#32
          (((({} : RegFile 32).set .sp spSkip).set .s3 (BOOT1_START ^^^ tag0)).set .s4 tag0)
          (Mem.storeInt dCu (spSkip + 24#32) 4 0)
        ∃ stBoot1,
          Boot0Steps fiveCoreConcreteEnv 10 stSkip stBoot1 ∧
          stBoot1.mach.pc = pc64 BOOT1_START ∧ JumpedToBoot1 stBoot1 BOOT1_START ∧
          (∃ fcDone : FiveCoreState,
            FiveCoreSteps fiveCoreConcreteEnv
              (stSkip, fiveCoreAdvBusInit, fiveCoreAdvBioInit) fcDone ∧
            fcDone.1.mach.pc = pc64 VEX_DONE_PC ∧
            fcDone.1.mach.data.regs.get .a0 = 435#32 ∧
            memLoadU32 fcDone.1.mach.data.dmem FIVE_CORE_RESULT_ADDR 435#32) ∧
          (∀ fc : FiveCoreState,
            FiveCoreSteps fiveCoreConcreteEnv
              (stBoot1, fiveCoreAdvBusInit, fiveCoreAdvBioInit) fc →
            fc.1.mach.pc = pc64 VEX_DONE_PC →
            fc.1.mach.data.regs.get .a0 = 435#32 ∧
            memLoadU32 fc.1.mach.data.dmem FIVE_CORE_RESULT_ADDR 435#32))) ∧
    -- 2. All 18 `boot0` M0/M1 peripherals disjoint from `IsBioM0Addr`
    (boot0PeripheralBases.length = 18 ∧
     ∀ base ∈ boot0PeripheralBases,
       ∀ off : BitVec 32, off.toNat < 0x1000 → ¬ IsBioM0Addr (base + off)) ∧
    -- 3. `v0.10.0` SHA-512 + 4-core necessity
    (Boot0V0100Sha512Certified ∧
     ∀ (j : CoreId) (evts : List BioEvent),
       (∀ ev ∈ evts, IsEnvBioEvent fiveCoreAdvBusInit ev) →
       let sysDis : BioSystem :=
         { BioSystem.init with
           coreEnabled := (Vec4.replicate true).set j false
           shared := { BioSystem.init.shared with
             imems := loadAllBioProgsImems fiveCoreAdvInitRams
             fifos := (Vec4.replicate {}).set 0 { entries := [10#32], lastRead := 0#32 } } }
       (runTrace sysDis evts).shared.eventBits.getLsbD 0 = false ∧
       (runTrace sysDis evts).shared.gpio.out.getLsbD 0 = false) ∧
    -- 4. `23,397`-FF dual-silicon witness (Vex POR `0x6000_0000` + BIO load + 4× `qPicoRv32`)
    (let aDefVex := Baochip1xState.pack Baochip1xState.default
     let stVex1 := Baochip1xState.unpack (fiveCoreVexSelfStep aDefVex fiveCoreVexPorResetWrapIn).1
     let aDefBio := BioBdmaState.qtype.pack (QType.default BioBdmaState.qtype)
     let siRun := runBioSiliconClosedLoop fiveCoreBioSelfStep fiveCoreBioImemDec
       (aDefBio, fiveCoreDeadBeefInitRams) fiveCoreImemLoadTrace
     let siOut := outBioSiliconClosedLoop fiveCoreBioSelfStep fiveCoreBioImemDec
       (aDefBio, fiveCoreDeadBeefInitRams) fiveCoreImemLoadTrace
     (Baochip1xState.size = 11548 ∧ BioBdmaState.qtype.size = 11849 ∧
      Baochip1xState.size + BioBdmaState.qtype.size = 23397) ∧
     CoreBridge.absPc stVex1.1.1 = Boot0.BOOT0_START ∧
     (∀ (c : CoreId) (i : Nat) (hi : i < (bioProgWords c).length),
       ((siRun 100).2 c).mem (BitVec.ofNat 10 i) = (bioProgWords c)[i]) ∧
     bioOutApbxImem (BioBdmaOut.qtype.unpack (siOut 105)) 3 =
       { prdata := bioProg3Words[7]'(by decide), pready := 1#1, pslverr := 0#1 } ∧
     (let sh0 : BioSharedState :=
        { ({} : BioSharedState) with imems := imemsOfBioRams4 (siRun 100).2 }
      let shReady : BioSharedState := { sh0 with eventBits := sh0.eventBits ||| 2#24 }
      let shSeed : BioSharedState :=
        { shReady with fifos := shReady.fifos.set 0 ((shReady.fifos.get 0).push 10#32) }
      let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn witnessQ0.toQ witnessRstInp.toQ).1
      ∃ (K0a K0b K1 K2 K3 : Nat)
        (q0Ready q0Done q1Done q2Done q3Done : PicoRv32State)
        (sh1 sh2 sh3 shFinal : BioSharedState),
        runPicoCoreStream 0 qRst sh0 witnessSiliconEnvs witnessSiliconReadys 0 (1 + K0a) =
          (q0Ready, shReady) ∧
        runPicoCoreStream 0 q0Ready shSeed witnessSiliconEnvs witnessSiliconReadys (1 + K0a) K0b =
          (q0Done, sh1) ∧
        runPicoCoreStream 1 qRst sh1 witnessSiliconEnvs witnessSiliconReadys 0 (1 + K1) =
          (q1Done, sh2) ∧
        runPicoCoreStream 2 qRst sh2 witnessSiliconEnvs witnessSiliconReadys 0 (1 + K2) =
          (q2Done, sh3) ∧
        runPicoCoreStream 3 qRst sh3 witnessSiliconEnvs witnessSiliconReadys 0 (1 + K3) =
          (q3Done, shFinal) ∧
        shFinal.eventBits.getLsbD 1 = true ∧ shFinal.eventBits.getLsbD 0 = true ∧
        shFinal.gpio.out.getLsbD 0 = true ∧ (shFinal.fifos.get 0).pop.1 = 435#32)) := by
  have hLay := fiveCoreConcreteDmem_layout 10#32
  obtain ⟨nCu, stCu, hCuB0, hCuNb, hCuFc, hCuPc, _, hCuLay, hCuSram, hCuNs, hCuRrc, hCuInit⟩ :=
    fiveCore_boot0_entry_to_coreUser_nonBio fiveCoreConcreteEnv
      (fiveCoreConcreteEntryState 10#32) fiveCoreAdvBusInit fiveCoreAdvBioInit
      fiveCoreConcreteEnv_duartLive rfl hLay.1 hLay.2.1
  obtain ⟨hFcCu, hSeedCu, hHdrCu, hOwcPres⟩ :=
    nonSramEq_preserves_fiveCore_and_owc hCuNs hCuLay hCuSram hLay.2.2.1
  have hOwcCu : ∀ idx < 128, memLoadU32 stCu.mach.data.dmem (owcAddr idx) 0#32 :=
    fun idx hidx => hOwcPres idx hidx 0#32 (fiveCoreConcreteDmem_owc_zero 10#32 idx hidx)
  have hGates := fiveCore_boot0_header_and_gates_sound fiveCoreConcreteEnv 10#32
    stCu.mach.data.dmem fiveCoreAdvInitRams 0xCAFE_BABE#32 fiveCoreAdvPclkSnap
    hCuLay hCuSram hFcCu hOwcCu
  rw [fiveCoreSpec_10] at hGates
  have hDisj := boot0Peripherals_disjoint_bioM0
  have hW10 := fiveCore_boot0_handoff_witness_10_core
  have hDual := fiveCore_dual_silicon_self_nonvacuous
  rcases hGates with
    ⟨⟨_, _, hAccCu⟩, hMag, hVer, hFcG, hRev, hAad, ⟨sJt, kArb, sArb, h1, h2, h3, h4, _, _⟩,
      hOrd, ⟨stB1, hSk10, _, hPcB1, hJmpB1, hDoneEx, hSafeB1⟩⟩
  exact ⟨⟨rfl, nCu, stCu, hCuB0, hCuNb, hCuFc, hCuPc, hCuNs, hCuRrc, hCuInit,
      hFcCu, hSeedCu, hHdrCu, hAccCu, hMag, hVer, hFcG, hRev, hAad,
      ⟨sJt, kArb, sArb, h1, h2, h3, h4⟩, hOrd, ⟨stB1, hSk10, hPcB1, hJmpB1, hDoneEx, hSafeB1⟩⟩,
    ⟨hDisj.1, fun base hMem => (hDisj.2.1 base hMem).2⟩,
    ⟨boot0V0100Sha512_cert, hW10.2.2.2⟩,
    ⟨hDual.1, hDual.2.2.2.2.2.2.1.1, hDual.2.2.2.2.1, hDual.2.2.2.2.2.1, hDual.2.2.2.2.2.2.2⟩⟩

end -- public section

/-! ## 5. Tier-0 Axiom Hygiene Guards (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.nonSramEq_preserves_fiveCore_and_owc'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonSramEq_preserves_fiveCore_and_owc

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCoreSteps_of_boot0Steps_nonBio'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCoreSteps_of_boot0Steps_nonBio

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.boot0Peripherals_disjoint_bioM0'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boot0Peripherals_disjoint_bioM0

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.boot0FromEntry_boot0Steps'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boot0FromEntry_boot0Steps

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

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_boot0_entry_to_coreUser_nonBio'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_boot0_entry_to_coreUser_nonBio

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_from_boot0_entry_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_from_boot0_entry_nonvacuous

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
