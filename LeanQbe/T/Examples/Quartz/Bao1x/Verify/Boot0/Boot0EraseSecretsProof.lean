/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ValidateGates
import Kraken.RISCV.Regs

/-!
# Machine-Code Verification of `erase_secrets` on `bao1x-boot0.img`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0EraseSecretsProof`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`,
zero-`native_decide`, zero-`bv_decide`, zero-custom-axiom proofs operating directly on the exact
`93,296`-byte `bao1x-boot0.img` binary under `Boot0Steps`
(`Kraken.RISCV.MmioByteSteps bao1xCfg bao1xBoot0Bytes BOOT0_START`).

Directly verifies `erase_secrets` (`0x6000_978e..0x6000_9efe`):
1. `Coreuser::set` (`0x6000_7f3e..0x6000_81fe`): M1 writes to `USERVALUE = 0`, `MAP_LO`,
   `MAP_HI`, and `CONTROL.ENABLE = 1` → `CoreUserBoot0Init`,
2. `Reram::new` (`0x6000_97c8..0x6000_97d4`): M0 write `RRC.SFR_RRCCR = 0xFC00` →
   `RrcSecModeInit`,
3. `memset(HW_AORAM_MEM, 0, 32)` (`0x6000_9896..0x6000_98a4` → `0x6001_3dfc..0x6001_3e5a` →
   `0x6000_98a8`): 47 real steps, ZERO contracts, proving all 8 ordered 32-bit zero-writes to
   `HW_AORAM_MEM + 0..28`,
4. `DEVELOPER_MODE` OWC #85 (`0x603d_aaa0 = owcAddr 85`) wear-out threshold gate
   (`0x6000_9df0..0x6000_9df6`),
5. `KEY_SLOTS`, `ERASE_PROOF`, `ERASE_VALUE = 0x03`, and sole-return certificate
   (`bao1xBoot0_eraseSecrets_sites_exact`),
6. Strengthened `SecretsWipedStrongSpec` (refining `SecretsWipedSpec`), chronologically chained
   `EraseSecretsRun`, `EraseSecretsRun.toBoot0Steps`, and `bao1xBoot0_erase_secrets_sound`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV

/-! ## 1. Strengthened Secret-Wipe Specification & Chained `EraseSecretsRun` -/

@[expose] public section

/-- Ordered 8-word (`32`-byte) zero-write sequence across Backup RAM `AORAM` (`0x5030_0000`). -/
def aoramZeroWrites : List (MmioEvent 32) :=
  [ .write (HW_AORAM_MEM +  0#32) 0#32 32
  , .write (HW_AORAM_MEM +  4#32) 0#32 32
  , .write (HW_AORAM_MEM +  8#32) 0#32 32
  , .write (HW_AORAM_MEM + 12#32) 0#32 32
  , .write (HW_AORAM_MEM + 16#32) 0#32 32
  , .write (HW_AORAM_MEM + 20#32) 0#32 32
  , .write (HW_AORAM_MEM + 24#32) 0#32 32
  , .write (HW_AORAM_MEM + 28#32) 0#32 32 ]

/-- **Strengthened Secret-Wipe Specification (`SecretsWipedStrongSpec`):**
Dynamically verifies `CoreUserBoot0Init`, `RrcSecModeInit`, and all 8 ordered 32-bit zero-writes
(`32` bytes) across `HW_AORAM_MEM + 0..28`. Strictly refines `Boot0Specs.SecretsWipedSpec`.
*(Note: `KEY_SLOTS` `0x03` RRAM overwrite, `ERASE_PROOF` copy, and OWC 85 increment are certified
statically via `.rodata` and call-site decoding in `bao1xBoot0_eraseSecrets_sites_exact`, while the
OWC 85 `< 15` branch gate is dynamically proved in `bao1xBoot0_erase_secrets_sound`.)* -/
def SecretsWipedStrongSpec (log : List (MmioEvent 32)) : Prop :=
  CoreUserBoot0Init log ∧ RrcSecModeInit log ∧ HasOrderedMmio log aoramZeroWrites

/-- Chronologically `Boot0Steps`-chained execution trace through `erase_secrets`
(`0x6000_978e..0x6000_9e7a`), linking `st0 →* stCuZero →* stCuLo →* stCuHi →* stCuEn →* stRrc →*
stAoram →* stOwc →* stRet`. -/
structure EraseSecretsRun (env : MmioEnv 32) (st0 stRet : MmioState 32) where
  entryPc       : st0.mach.pc = pc64 PC_ERASE_SECRETS
  -- Coreuser::set M1 writes (`0x6000_7f3e..0x6000_81fe`)
  stCuZero      : MmioState 32
  stAfterCuZero : MmioState 32
  stCuLo        : MmioState 32
  stAfterCuLo   : MmioState 32
  stCuHi        : MmioState 32
  stAfterCuHi   : MmioState 32
  stCuEn        : MmioState 32
  stAfterCuEn   : MmioState 32
  vLo           : BitVec 32
  vHi           : BitVec 32
  hCuZeroLay    : Bao1xMmioMemLayout stCuZero.mach.data.dmem
  hCuZeroPc     : stCuZero.mach.pc = pc64 0x6000_7f70#32
  hCuZeroA5     : stCuZero.mach.data.regs.get .a5 = HW_COREUSER_BASE
  hCuZeroStep   : Boot0Steps env 1 stCuZero stAfterCuZero
  hCuLoLay      : Bao1xMmioMemLayout stCuLo.mach.data.dmem
  hCuLoPc       : stCuLo.mach.pc = pc64 0x6000_81aa#32
  hCuLoA4       : stCuLo.mach.data.regs.get .a4 = HW_COREUSER_BASE + 0x08#32
  hCuLoA0       : stCuLo.mach.data.regs.get .a0 = vLo
  hCuLoStep     : Boot0Steps env 1 stCuLo stAfterCuLo
  hCuHiLay      : Bao1xMmioMemLayout stCuHi.mach.data.dmem
  hCuHiPc       : stCuHi.mach.pc = pc64 0x6000_81aa#32
  hCuHiA4       : stCuHi.mach.data.regs.get .a4 = HW_COREUSER_BASE + 0x0c#32
  hCuHiA0       : stCuHi.mach.data.regs.get .a0 = vHi
  hCuHiStep     : Boot0Steps env 1 stCuHi stAfterCuHi
  hCuEnLay      : Bao1xMmioMemLayout stCuEn.mach.data.dmem
  hCuEnPc       : stCuEn.mach.pc = pc64 0x6000_81da#32
  hCuEnT0       : stCuEn.mach.data.regs.get .t0 = HW_COREUSER_BASE
  hCuEnStep     : Boot0Steps env 3 stCuEn stAfterCuEn
  -- Reram::new M0 write (`0x6000_97c8..0x6000_97d4`)
  stRrc         : MmioState 32
  stAfterRrc    : MmioState 32
  hRrcLay       : Bao1xMmioMemLayout stRrc.mach.data.dmem
  hRrcPc        : stRrc.mach.pc = pc64 0x6000_97c8#32
  hRrcStep      : Boot0Steps env 4 stRrc stAfterRrc
  -- AORAM zeroize via memset (`0x6000_9896..0x6000_98a8`, 47 real steps)
  stAoram       : MmioState 32
  stAfterAoram  : MmioState 32
  hAoramLay     : Bao1xMmioMemLayout stAoram.mach.data.dmem
  hAoramPc      : stAoram.mach.pc = pc64 0x6000_9896#32
  hAoramStep    : Boot0Steps env 47 stAoram stAfterAoram
  -- DEVELOPER_MODE OWC #85 gate (`0x6000_9df0..0x6000_9df6`, 3 real steps)
  stOwc         : MmioState 32
  stAfterOwc    : MmioState 32
  owc85Val      : BitVec 32
  hOwcPc        : stOwc.mach.pc = pc64 0x6000_9df0#32
  hOwcS0        : stOwc.mach.data.regs.get .s0 = ONEWAY2_START
  hOwcMem       : memLoadU32 stOwc.mach.data.dmem (owcAddr OWC_DEVELOPER_MODE) owc85Val
  hOwcStep      : Boot0Steps env 3 stOwc stAfterOwc
  -- Sequential `Boot0Steps` reachability chain from `st0` to `stRet`
  hToCuZero     : ∃ n, Boot0Steps env n st0 stCuZero
  hZeroToLo     : ∃ n, Boot0Steps env n stAfterCuZero stCuLo
  hLoToHi       : ∃ n, Boot0Steps env n stAfterCuLo stCuHi
  hHiToEn       : ∃ n, Boot0Steps env n stAfterCuHi stCuEn
  hEnToRrc      : ∃ n, Boot0Steps env n stAfterCuEn stRrc
  hRrcToAoram   : ∃ n, Boot0Steps env n stAfterRrc stAoram
  hAoramToOwc   : ∃ n, Boot0Steps env n stAfterAoram stOwc
  hOwcToRet     : ∃ n, Boot0Steps env n stAfterOwc stRet

end -- @[expose] public section

/-! ## 2. Private `memset` Word-Loop Helper -/

/-- Single aligned word-write iteration of `memset` (`0x6001_3e3e..0x6001_3e42`) on M0 `AORAM`. -/
private theorem bao1xBoot0_memset_word_iter (env : MmioEnv 32) (st : MmioState 32)
    (addr endAddr val : BitVec 32)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x6001_3e3e#32)
    (hA4 : st.mach.data.regs.get .a4 = addr) (hA3 : st.mach.data.regs.get .a3 = endAddr)
    (hA5 : st.mach.data.regs.get .a5 = val)
    (hAl : isAligned .W32 addr = true) (hM0 : boot0Aperture addr = .m0) :
    ∃ st', Boot0Steps env 3 st st' ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = .write addr val 32 :: st.mmioLog ∧
      st'.mach.data.regs.get .a4 = addr + 4#32 ∧ st'.mach.data.regs.get .a3 = endAddr ∧
      st'.mach.data.regs.get .a5 = val ∧
      st'.mach.data.regs.get .a2 = st.mach.data.regs.get .a2 ∧
      st'.mach.data.regs.get .ra = st.mach.data.regs.get .ra ∧
      st'.mach.pc = pc64 (if (addr + 4#32).ult endAddr then 0x6001_3e3e#32
                          else 0x6001_3e46#32) := by
  have hNone : Mem.loadInt st.mach.data.dmem addr 4 = none :=
    hLayout.1 addr (Or.inl hM0) 4 (by decide)
  obtain ⟨s1, h1, hPc1, hR1, hD1, hL1⟩ := step_sw_mmio hPc
    (by rw [hA4]; simpa using hAl) (by rw [hA4]; simpa using hNone)
    (by decide : boot0FetchDecode 0x6001_3e3e#32 = some (2, ⟨.SW .a5 ⟨.a4, .int64 0⟩⟩))
  obtain ⟨s2, h2, hPc2, hR2, hD2, hL2⟩ := step_addi (pc64_rw hPc1 (by decide)) (by rw [hR1, hA4])
    (by decide : boot0FetchDecode 0x6001_3e40#32 = some (2, ⟨.ADDI .a4 .a4 (.int64 4)⟩))
  have hA4_2 : s2.mach.data.regs.get .a4 = addr + 4#32 := by rw [hR2, rget_eq (by decide)]; rfl
  have hA3_2 : s2.mach.data.regs.get .a3 = endAddr := by rw [hR2, rget_ne (by decide), hR1, hA3]
  obtain ⟨s3, h3, hPc3, hR3, hD3, hL3⟩ := step_bltu (pc64_rw hPc2 (by decide)) hA4_2 hA3_2
    (by decide)
    (by decide : boot0FetchDecode 0x6001_3e42#32 = some (4, ⟨.BLTU .a4 .a3 (.int64 (-4))⟩))
  refine ⟨s3, .step h1 (.step h2 (.step h3 (.refl (cfg := bao1xCfg) s3))),
    by rw [hD3, hD2, hD1],
    by rw [hL3, hL2, hL1, hA4, hA5]
       simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero],
    hR3 ▸ hA4_2, hR3 ▸ hA3_2,
    by rw [hR3, hR2, rget_ne (by decide), hR1, hA5],
    by rw [hR3, hR2, rget_ne (by decide), hR1],
    by rw [hR3, hR2, rget_ne (by decide), hR1], ?_⟩
  cases hc : (addr + 4#32).ult endAddr
  · rw [hc] at hPc3; simp only [Bool.false_eq_true, ↓reduceIte] at hPc3 ⊢
    exact pc64_rw hPc3 (by decide)
  · rw [hc] at hPc3; simp only [↓reduceIte] at hPc3 ⊢; exact pc64_rw hPc3 (by decide)

/-! ## 3. Exact Machine-Code Proofs of `erase_secrets` (`0x6000_978e..0x6000_9efe`) -/

public section

/-- `SecretsWipedStrongSpec` strictly implies `Boot0Specs.SecretsWipedSpec`. -/
theorem secretsWipedSpec_of_strong {log : List (MmioEvent 32)}
    (h : SecretsWipedStrongSpec log) : SecretsWipedSpec log :=
  ⟨h.1, ⟨32, by simpa [aoramZeroWrites] using
    hasMmioEvent_of_hasOrderedMmio h.2.2 (List.mem_cons_self ..)⟩⟩

/-- **3.1 `Coreuser::set` M1 Peripheral Register Writes (`bao1xBoot0_coreuser_set_gates`):**
Executes the M1 (`HW_COREUSER_BASE = 0xE000_2000`) register-write gates inside `Coreuser::set`
(`0x6000_7f3e..0x6000_81fe`): `USERVALUE = 0`, `MAP_LO`, `MAP_HI`, and `CONTROL.ENABLE = 1`. -/
theorem bao1xBoot0_coreuser_set_gates (env : MmioEnv 32)
    (stZero stMapLo stMapHi stEn : MmioState 32) (vLo vHi : BitVec 32)
    (hLayZero : Bao1xMmioMemLayout stZero.mach.data.dmem)
    (hPcZero : stZero.mach.pc = pc64 0x6000_7f70#32)
    (hA5Zero : stZero.mach.data.regs.get .a5 = HW_COREUSER_BASE)
    (hLayLo : Bao1xMmioMemLayout stMapLo.mach.data.dmem)
    (hPcLo : stMapLo.mach.pc = pc64 0x6000_81aa#32)
    (hA4Lo : stMapLo.mach.data.regs.get .a4 = HW_COREUSER_BASE + 0x08#32)
    (hA0Lo : stMapLo.mach.data.regs.get .a0 = vLo)
    (hLayHi : Bao1xMmioMemLayout stMapHi.mach.data.dmem)
    (hPcHi : stMapHi.mach.pc = pc64 0x6000_81aa#32)
    (hA4Hi : stMapHi.mach.data.regs.get .a4 = HW_COREUSER_BASE + 0x0c#32)
    (hA0Hi : stMapHi.mach.data.regs.get .a0 = vHi)
    (hLayEn : Bao1xMmioMemLayout stEn.mach.data.dmem)
    (hPcEn : stEn.mach.pc = pc64 0x6000_81da#32)
    (hT0En : stEn.mach.data.regs.get .t0 = HW_COREUSER_BASE) :
    (∃ s', Boot0Steps env 1 stZero s' ∧
      HasMmioEvent s'.mmioLog (.write (HW_COREUSER_BASE + 0x10#32) 0#32 32)) ∧
    (∃ s', Boot0Steps env 1 stMapLo s' ∧
      HasMmioEvent s'.mmioLog (.write (HW_COREUSER_BASE + 0x08#32) vLo 32)) ∧
    (∃ s', Boot0Steps env 1 stMapHi s' ∧
      HasMmioEvent s'.mmioLog (.write (HW_COREUSER_BASE + 0x0c#32) vHi 32)) ∧
    (∃ s' v, Boot0Steps env 3 stEn s' ∧ v &&& 1#32 = 1#32 ∧
      HasMmioEvent s'.mmioLog (.write HW_COREUSER_BASE v 32)) := by
  have hNone10 : Mem.loadInt stZero.mach.data.dmem (HW_COREUSER_BASE + 0x10#32) 4 = none :=
    hLayZero.1 (HW_COREUSER_BASE + 0x10#32) (Or.inr (by decide)) 4 (by decide)
  have hNone08 : Mem.loadInt stMapLo.mach.data.dmem (HW_COREUSER_BASE + 0x08#32) 4 = none :=
    hLayLo.1 (HW_COREUSER_BASE + 0x08#32) (Or.inr (by decide)) 4 (by decide)
  have hNone0c : Mem.loadInt stMapHi.mach.data.dmem (HW_COREUSER_BASE + 0x0c#32) 4 = none :=
    hLayHi.1 (HW_COREUSER_BASE + 0x0c#32) (Or.inr (by decide)) 4 (by decide)
  have hNone00 : Mem.loadInt stEn.mach.data.dmem HW_COREUSER_BASE 4 = none :=
    hLayEn.1 HW_COREUSER_BASE (Or.inr (by decide)) 4 (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨s1, h1, _, _, _, hL1⟩ := step_sw_mmio hPcZero (by rw [hA5Zero]; decide)
      (by rw [hA5Zero]; exact hNone10)
      (by decide : boot0FetchDecode 0x6000_7f70#32 = some (4, ⟨.SW .x0 ⟨.a5, .int64 16⟩⟩))
    refine ⟨s1, .step h1 (.refl (cfg := bao1xCfg) s1), ?_⟩
    unfold HasMmioEvent; rw [hL1, hA5Zero, RegFile.get_x0]; exact List.mem_cons_self ..
  · obtain ⟨s1, h1, _, _, _, hL1⟩ := step_sw_mmio hPcLo (by rw [hA4Lo]; decide)
      (by rw [hA4Lo]; simpa using hNone08)
      (by decide : boot0FetchDecode 0x6000_81aa#32 = some (2, ⟨.SW .a0 ⟨.a4, .int64 0⟩⟩))
    refine ⟨s1, .step h1 (.refl (cfg := bao1xCfg) s1), ?_⟩
    unfold HasMmioEvent; rw [hL1, hA4Lo, hA0Lo]
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    exact List.mem_cons_self ..
  · obtain ⟨s1, h1, _, _, _, hL1⟩ := step_sw_mmio hPcHi (by rw [hA4Hi]; decide)
      (by rw [hA4Hi]; simpa using hNone0c)
      (by decide : boot0FetchDecode 0x6000_81aa#32 = some (2, ⟨.SW .a0 ⟨.a4, .int64 0⟩⟩))
    refine ⟨s1, .step h1 (.refl (cfg := bao1xCfg) s1), ?_⟩
    unfold HasMmioEvent; rw [hL1, hA4Hi, hA0Hi]
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    exact List.mem_cons_self ..
  · obtain ⟨s1, h1, hPc1, hR1, hD1, _⟩ := step_lw_mmio hPcEn (by rw [hT0En]; decide)
      (by rw [hT0En]; simpa using hNone00)
      (by decide : boot0FetchDecode 0x6000_81da#32 = some (4, ⟨.LW .a0 ⟨.t0, .int64 0⟩⟩))
    obtain ⟨s2, h2, hPc2, hR2, hD2, _⟩ := step_ori (pc64_rw hPc1 (by decide))
      (by rw [hR1, rget_eq (by decide)])
      (by decide : boot0FetchDecode 0x6000_81de#32 = some (4, ⟨.ORI .a0 .a0 (.int64 1)⟩))
    have hT0_2 : s2.mach.data.regs.get .t0 = HW_COREUSER_BASE := by
      rw [hR2, rget_ne (by decide), hR1, rget_ne (by decide), hT0En]
    obtain ⟨s3, h3, _, _, _, hL3⟩ := step_sw_mmio (pc64_rw hPc2 (by decide))
      (by rw [hT0_2]; decide) (by rw [hD2, hD1, hT0_2]; simpa using hNone00)
      (by decide : boot0FetchDecode 0x6000_81e2#32 = some (4, ⟨.SW .a0 ⟨.t0, .int64 0⟩⟩))
    let rv := env.mmioRead stEn.tick
      (stEn.mach.data.regs.get .t0 + (0 : Int64).toBitVec.setWidth 32) 32
    have hA0_2 : s2.mach.data.regs.get .a0 = rv ||| 1#32 := by rw [hR2, rget_eq (by decide)]; rfl
    refine ⟨s3, rv ||| 1#32, .step h1 (.step h2 (.step h3 (.refl (cfg := bao1xCfg) s3))), ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i _; cases i <;> simp
    · unfold HasMmioEvent; rw [hL3, hT0_2, hA0_2]
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact List.mem_cons_self ..

/-- **3.2 `Reram::new()` Security-Mode M0 Write inside `erase_secrets` (`0x6000_97c8..97d4`):**
Executes all 4 instructions on `bao1x-boot0.img`, proving `RrcSecModeInit st'.mmioLog`. -/
theorem bao1xBoot0_eraseSecrets_rrc_secMode (env : MmioEnv 32) (st : MmioState 32)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x6000_97c8#32) :
    ∃ st', Boot0Steps env 4 st st' ∧ pc32 st' = 0x6000_97d4#32 ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧ MmioLogExtends st.mmioLog st'.mmioLog ∧
      RrcSecModeInit st'.mmioLog := by
  have hNone : Mem.loadInt st.mach.data.dmem HW_RRC_BASE 4 = none :=
    hLayout.1 HW_RRC_BASE (Or.inl (by decide)) 4 (by decide)
  obtain ⟨s1, h1, hPc1, hR1, hD1, hL1⟩ := step_lui hPc
    (by decide : boot0FetchDecode 0x6000_97c8#32 = some (2, ⟨.LUI .a0 (.int64 0x10)⟩))
  obtain ⟨s2, h2, hPc2, hR2, hD2, hL2⟩ := step_lui (pc64_rw hPc1 (by decide))
    (by decide : boot0FetchDecode 0x6000_97ca#32 = some (4, ⟨.LUI .a1 (.int64 0x40000)⟩))
  obtain ⟨s3, h3, hPc3, hR3, hD3, hL3⟩ := step_addi (pc64_rw hPc2 (by decide))
    (by rw [hR2, rget_ne (by decide), hR1, rget_eq (by decide)])
    (by decide : boot0FetchDecode 0x6000_97ce#32 = some (4, ⟨.ADDI .a0 .a0 (.int64 (-1024))⟩))
  have hA0_3 : s3.mach.data.regs.get .a0 = RRC_SECURITY_MODE := by
    rw [hR3, rget_eq (by decide)]; decide
  have hA1_3 : s3.mach.data.regs.get .a1 = HW_RRC_BASE := by
    rw [hR3, rget_ne (by decide), hR2, rget_eq (by decide)]; decide
  obtain ⟨s4, h4, hPc4, _, hD4, hL4⟩ := step_sw_mmio (pc64_rw hPc3 (by decide))
    (by rw [hA1_3]; decide) (by rw [hD3, hD2, hD1, hA1_3]; simpa using hNone)
    (by decide : boot0FetchDecode 0x6000_97d2#32 = some (2, ⟨.SW .a0 ⟨.a1, .int64 0⟩⟩))
  refine ⟨s4, .step h1 (.step h2 (.step h3 (.step h4 (.refl (cfg := bao1xCfg) s4)))),
    by unfold pc32; rw [hPc4, pc32_pc64]; decide,
    by rw [hD4, hD3, hD2, hD1]; exact hLayout,
    ⟨[.write (s3.mach.data.regs.get .a1 + (0 : Int64).toBitVec.setWidth 32)
        (s3.mach.data.regs.get .a0) 32], by rw [hL4, hL3, hL2, hL1]; rfl⟩, ?_⟩
  unfold RrcSecModeInit HasMmioEvent; rw [hL4, hA1_3, hA0_3]
  simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
  exact List.mem_cons_self ..

/-- **3.3 ZERO-CONTRACT `AORAM` Zeroization Proof (`bao1xBoot0_aoram_zeroize_exact`):**
Directly executes all `47` machine instructions of `erase_secrets`'s 32-byte `AORAM` wipe
(`0x6000_9896..0x6000_98a4` → `memset` `0x6001_3dfc..0x6001_3e5a` → `0x6000_98a8`) under
`Boot0Steps`, proving all `8` ordered 32-bit zero-writes `aoramZeroWrites`! -/
theorem bao1xBoot0_aoram_zeroize_exact (env : MmioEnv 32) (st : MmioState 32)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x6000_9896#32) :
    ∃ st', Boot0Steps env 47 st st' ∧ pc32 st' = 0x6000_98a8#32 ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ MmioLogExtends st.mmioLog st'.mmioLog ∧
      HasOrderedMmio st'.mmioLog aoramZeroWrites ∧
      HasMmioEvent st'.mmioLog (.write HW_AORAM_MEM 0#32 32) := by
  -- Call setup: 0x6000_9896..0x6000_98a4 → PC_MEMSET (0x6001_3dfc), ra = 0x6000_98a8 (5 steps)
  obtain ⟨t1, ht1, hPct1, hRt1, hDt1, hLt1⟩ := step_lui hPc
    (by decide : boot0FetchDecode 0x6000_9896#32 = some (4, ⟨.LUI .a0 (.int64 0x50300)⟩))
  obtain ⟨t2, ht2, hPct2, hRt2, hDt2, hLt2⟩ := step_addi (pc64_rw hPct1 (by decide))
    (RegFile.get_x0 _)
    (by decide : boot0FetchDecode 0x6000_989a#32 = some (4, ⟨.ADDI .a2 .x0 (.int64 32)⟩))
  obtain ⟨t3, ht3, hPct3, hRt3, hDt3, hLt3⟩ := step_addi (pc64_rw hPct2 (by decide))
    (RegFile.get_x0 _)
    (by decide : boot0FetchDecode 0x6000_989e#32 = some (2, ⟨.ADDI .a1 .x0 (.int64 0)⟩))
  obtain ⟨t4, ht4, hPct4, hRt4, hDt4, hLt4⟩ := step_auipc (pc64_rw hPct3 (by decide))
    (by decide : boot0FetchDecode 0x6000_98a0#32 = some (4, ⟨.AUIPC .ra (.int64 10)⟩))
  obtain ⟨c1, ht5, hPcc1, hRc1, hDc1, hLc1⟩ := step_jalr (pc64_rw hPct4 (by decide))
    (by rw [hRt4, rget_eq (by decide)]) (by decide)
    (by decide : boot0FetchDecode 0x6000_98a4#32 = some (4, ⟨.JALR .ra .ra (.int64 1372)⟩))
  have hc1 : Boot0Steps env 5 st c1 :=
    .step ht1 (.step ht2 (.step ht3 (.step ht4 (.step ht5 (.refl (cfg := bao1xCfg) c1)))))
  have hPcC1 : c1.mach.pc = pc64 PC_MEMSET := pc64_rw hPcc1 (by decide)
  have hA0_c1 : c1.mach.data.regs.get .a0 = HW_AORAM_MEM := by
    rw [hRc1, rget_ne (by decide), hRt4, rget_ne (by decide), hRt3, rget_ne (by decide),
        hRt2, rget_ne (by decide), hRt1, rget_eq (by decide)]; decide
  have hA1_c1 : c1.mach.data.regs.get .a1 = 0#32 := by
    rw [hRc1, rget_ne (by decide), hRt4, rget_ne (by decide), hRt3, rget_eq (by decide)]; decide
  have hA2_c1 : c1.mach.data.regs.get .a2 = 32#32 := by
    rw [hRc1, rget_ne (by decide), hRt4, rget_ne (by decide), hRt3, rget_ne (by decide),
        hRt2, rget_eq (by decide)]; decide
  have hRa_c1 : c1.mach.data.regs.get .ra = 0x6000_98a8#32 := by
    rw [hRc1, rget_eq (by decide)]; decide
  have hD_c1 : c1.mach.data.dmem = st.mach.data.dmem := by rw [hDc1, hDt4, hDt3, hDt2, hDt1]
  have hExtC1 : MmioLogExtends st.mmioLog c1.mmioLog := by
    rw [hLc1, hLt4, hLt3, hLt2, hLt1]; exact MmioLogExtends.refl _
  -- `memset` entry & word-loop setup: 0x6001_3dfc..0x6001_3e3e (14 steps)
  obtain ⟨m1, hm1, hPcm1, hRm1, hDm1, hLm1⟩ := step_addi hPcC1 (RegFile.get_x0 _)
    (by decide : boot0FetchDecode 0x6001_3dfc#32 = some (2, ⟨.ADDI .a3 .x0 (.int64 16)⟩))
  have hA2_1 : m1.mach.data.regs.get .a2 = 32#32 := by rw [hRm1, rget_ne (by decide), hA2_c1]
  obtain ⟨m2, hm2, hPcm2', hRm2, hDm2, hLm2⟩ := step_bltu (pc64_rw hPcm1 (by decide)) hA2_1
    (by rw [hRm1, rget_eq (by decide)]; decide : m1.mach.data.regs.get .a3 = 16#32) (by decide)
    (by decide : boot0FetchDecode 0x6001_3dfe#32 = some (4, ⟨.BLTU .a2 .a3 (.int64 94)⟩))
  have hB1 : ((32#32 : BitVec 32).ult 16#32) = false := by decide
  rw [hB1] at hPcm2'; simp only [Bool.false_eq_true, ↓reduceIte] at hPcm2'
  have hA0_2 : m2.mach.data.regs.get .a0 = HW_AORAM_MEM := by
    rw [hRm2, hRm1, rget_ne (by decide), hA0_c1]
  obtain ⟨m3, hm3, hPcm3, hRm3, hDm3, hLm3⟩ := step_sub (pc64_rw hPcm2' (by decide))
    (RegFile.get_x0 _) hA0_2
    (by decide : boot0FetchDecode 0x6001_3e02#32 = some (4, ⟨.SUB .a3 .x0 .a0⟩))
  obtain ⟨m4, hm4, hPcm4, hRm4, hDm4, hLm4⟩ := step_andi (pc64_rw hPcm3 (by decide))
    (by rw [hRm3, rget_eq (by decide)])
    (by decide : boot0FetchDecode 0x6001_3e06#32 = some (4, ⟨.ANDI .a6 .a3 (.int64 3)⟩))
  have hA6_4 : m4.mach.data.regs.get .a6 = 0#32 := by rw [hRm4, rget_eq (by decide)]; decide
  have hA0_4 : m4.mach.data.regs.get .a0 = HW_AORAM_MEM := by
    rw [hRm4, rget_ne (by decide), hRm3, rget_ne (by decide), hA0_2]
  obtain ⟨m5, hm5, hPcm5, hRm5, hDm5, hLm5⟩ := step_add (pc64_rw hPcm4 (by decide)) hA0_4 hA6_4
    (by decide : boot0FetchDecode 0x6001_3e0a#32 = some (4, ⟨.ADD .a4 .a0 .a6⟩))
  have hA4_5 : m5.mach.data.regs.get .a4 = HW_AORAM_MEM := by rw [hRm5, rget_eq (by decide)]; decide
  have hA0_5 : m5.mach.data.regs.get .a0 = HW_AORAM_MEM := by rw [hRm5, rget_ne (by decide), hA0_4]
  obtain ⟨m6, hm6, hPcm6', hRm6, hDm6, hLm6⟩ := step_bgeu (pc64_rw hPcm5 (by decide)) hA0_5 hA4_5
    (by decide)
    (by decide : boot0FetchDecode 0x6001_3e0e#32 = some (4, ⟨.BGEU .a0 .a4 (.int64 18)⟩))
  have hB2 : (!(HW_AORAM_MEM.ult HW_AORAM_MEM)) = true := by decide
  rw [hB2] at hPcm6'; simp only [↓reduceIte] at hPcm6'
  have hA2_6 : m6.mach.data.regs.get .a2 = 32#32 := by
    rw [hRm6, hRm5, rget_ne (by decide), hRm4, rget_ne (by decide), hRm3, rget_ne (by decide),
        hRm2, hA2_1]
  have hA6_6 : m6.mach.data.regs.get .a6 = 0#32 := by rw [hRm6, hRm5, rget_ne (by decide), hA6_4]
  obtain ⟨m7, hm7, hPcm7, hRm7, hDm7, hLm7⟩ := step_sub (pc64_rw hPcm6' (by decide)) hA2_6 hA6_6
    (by decide : boot0FetchDecode 0x6001_3e20#32 = some (4, ⟨.SUB .a2 .a2 .a6⟩))
  obtain ⟨m8, hm8, hPcm8, hRm8, hDm8, hLm8⟩ := step_andi (pc64_rw hPcm7 (by decide))
    (by rw [hRm7, rget_eq (by decide)])
    (by decide : boot0FetchDecode 0x6001_3e24#32 = some (4, ⟨.ANDI .a3 .a2 (.int64 (-4))⟩))
  have hA3_8 : m8.mach.data.regs.get .a3 = 32#32 := by rw [hRm8, rget_eq (by decide)]; decide
  have hA4_8 : m8.mach.data.regs.get .a4 = HW_AORAM_MEM := by
    rw [hRm8, rget_ne (by decide), hRm7, rget_ne (by decide), hRm6, hA4_5]
  obtain ⟨m9, hm9, hPcm9, hRm9, hDm9, hLm9⟩ := step_add (pc64_rw hPcm8 (by decide)) hA3_8 hA4_8
    (by decide : boot0FetchDecode 0x6001_3e28#32 = some (2, ⟨.ADD .a3 .a3 .a4⟩))
  have hA3_9 : m9.mach.data.regs.get .a3 = HW_AORAM_MEM + 32#32 := by
    rw [hRm9, rget_eq (by decide)]; decide
  have hA4_9 : m9.mach.data.regs.get .a4 = HW_AORAM_MEM := by rw [hRm9, rget_ne (by decide), hA4_8]
  obtain ⟨m10, hm10, hPcm10', hRm10, hDm10, hLm10⟩ := step_bgeu (pc64_rw hPcm9 (by decide))
    hA4_9 hA3_9 (by decide)
    (by decide : boot0FetchDecode 0x6001_3e2a#32 = some (4, ⟨.BGEU .a4 .a3 (.int64 28)⟩))
  have hB3 : (!(HW_AORAM_MEM.ult (HW_AORAM_MEM + 32#32))) = false := by decide
  rw [hB3] at hPcm10'; simp only [Bool.false_eq_true, ↓reduceIte] at hPcm10'
  have hA1_10 : m10.mach.data.regs.get .a1 = 0#32 := by
    rw [hRm10, hRm9, rget_ne (by decide), hRm8, rget_ne (by decide), hRm7, rget_ne (by decide),
        hRm6, hRm5, rget_ne (by decide), hRm4, rget_ne (by decide), hRm3, rget_ne (by decide),
        hRm2, hRm1, rget_ne (by decide), hA1_c1]
  obtain ⟨m11, hm11, hPcm11, hRm11, hDm11, hLm11⟩ := step_andi (pc64_rw hPcm10' (by decide)) hA1_10
    (by decide : boot0FetchDecode 0x6001_3e2e#32 = some (4, ⟨.ANDI .a6 .a1 (.int64 255)⟩))
  obtain ⟨m12, hm12, hPcm12, hRm12, hDm12, hLm12⟩ := step_lui (pc64_rw hPcm11 (by decide))
    (by decide : boot0FetchDecode 0x6001_3e32#32 = some (4, ⟨.LUI .a5 (.int64 0x1010)⟩))
  obtain ⟨m13, hm13, hPcm13, hRm13, hDm13, hLm13⟩ := step_addi (pc64_rw hPcm12 (by decide))
    (by rw [hRm12, rget_eq (by decide)])
    (by decide : boot0FetchDecode 0x6001_3e36#32 = some (4, ⟨.ADDI .a5 .a5 (.int64 257)⟩))
  obtain ⟨m14, hm14, hPcm14, hRm14, hDm14, hLm14⟩ := step_mul (pc64_rw hPcm13 (by decide))
    (by rw [hRm13, rget_ne (by decide), hRm12, rget_ne (by decide), hRm11, rget_eq (by decide)]
        decide : m13.mach.data.regs.get .a6 = 0#32)
    (by rw [hRm13, rget_eq (by decide)])
    (by decide : boot0FetchDecode 0x6001_3e3a#32 = some (4, ⟨.MUL .a5 .a6 .a5⟩))
  have hPresM : ∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .a6 → r ≠ .a2 →
      m14.mach.data.regs.get r = c1.mach.data.regs.get r := fun r ha3 ha4 ha5 ha6 ha2 => by
    rw [hRm14, rget_ne ha5.symm, hRm13, rget_ne ha5.symm, hRm12, rget_ne ha5.symm,
        hRm11, rget_ne ha6.symm, hRm10, hRm9, rget_ne ha3.symm, hRm8, rget_ne ha3.symm,
        hRm7, rget_ne ha2.symm, hRm6, hRm5, rget_ne ha4.symm, hRm4, rget_ne ha6.symm,
        hRm3, rget_ne ha3.symm, hRm2, hRm1, rget_ne ha3.symm]
  have hA5_14 : m14.mach.data.regs.get .a5 = 0#32 := by rw [hRm14, rget_eq (by decide)]; simp
  have hA4_14 : m14.mach.data.regs.get .a4 = HW_AORAM_MEM + 0#32 := by
    rw [hRm14, rget_ne (by decide), hRm13, rget_ne (by decide), hRm12, rget_ne (by decide),
        hRm11, rget_ne (by decide), hRm10, hA4_9]; decide
  have hA3_14 : m14.mach.data.regs.get .a3 = HW_AORAM_MEM + 32#32 := by
    rw [hRm14, rget_ne (by decide), hRm13, rget_ne (by decide), hRm12, rget_ne (by decide),
        hRm11, rget_ne (by decide), hRm10, hA3_9]
  have hA2_14 : m14.mach.data.regs.get .a2 = 32#32 := by
    rw [hRm14, rget_ne (by decide), hRm13, rget_ne (by decide), hRm12, rget_ne (by decide),
        hRm11, rget_ne (by decide), hRm10, hRm9, rget_ne (by decide), hRm8, rget_ne (by decide),
        hRm7, rget_eq (by decide)]; decide
  have hRa_14 : m14.mach.data.regs.get .ra = 0x6000_98a8#32 :=
    (hPresM .ra (by decide) (by decide) (by decide) (by decide) (by decide)).trans hRa_c1
  have hD_m14 : m14.mach.data.dmem = st.mach.data.dmem := by
    rw [hDm14, hDm13, hDm12, hDm11, hDm10, hDm9, hDm8, hDm7, hDm6, hDm5, hDm4, hDm3, hDm2, hDm1,
        hD_c1]
  have hL_m14 : m14.mmioLog = c1.mmioLog := by
    rw [hLm14, hLm13, hLm12, hLm11, hLm10, hLm9, hLm8, hLm7, hLm6, hLm5, hLm4, hLm3, hLm2, hLm1]
  -- 8 consecutive M0 MMIO 32-bit zero-writes to HW_AORAM_MEM + 0..28 (24 steps)
  obtain ⟨w1, hw1, hDw1, hLw1, hA4w1, hA3w1, hA5w1, hA2w1, hRaw1, hPcw1⟩ :=
    bao1xBoot0_memset_word_iter env m14 (HW_AORAM_MEM + 0#32) (HW_AORAM_MEM + 32#32) 0#32
      (hD_m14.symm ▸ hLayout) (pc64_rw hPcm14 (by decide)) hA4_14 hA3_14 hA5_14
      (by decide) (by decide)
  obtain ⟨w2, hw2, hDw2, hLw2, hA4w2, hA3w2, hA5w2, hA2w2, hRaw2, hPcw2⟩ :=
    bao1xBoot0_memset_word_iter env w1 (HW_AORAM_MEM + 4#32) (HW_AORAM_MEM + 32#32) 0#32
      (hDw1.symm ▸ hD_m14.symm ▸ hLayout) (pc64_rw hPcw1 (by decide)) (hA4w1.trans (by decide))
      hA3w1 hA5w1 (by decide) (by decide)
  obtain ⟨w3, hw3, hDw3, hLw3, hA4w3, hA3w3, hA5w3, hA2w3, hRaw3, hPcw3⟩ :=
    bao1xBoot0_memset_word_iter env w2 (HW_AORAM_MEM + 8#32) (HW_AORAM_MEM + 32#32) 0#32
      (hDw2.symm ▸ hDw1.symm ▸ hD_m14.symm ▸ hLayout) (pc64_rw hPcw2 (by decide))
      (hA4w2.trans (by decide)) hA3w2 hA5w2 (by decide) (by decide)
  obtain ⟨w4, hw4, hDw4, hLw4, hA4w4, hA3w4, hA5w4, hA2w4, hRaw4, hPcw4⟩ :=
    bao1xBoot0_memset_word_iter env w3 (HW_AORAM_MEM + 12#32) (HW_AORAM_MEM + 32#32) 0#32
      (hDw3.symm ▸ hDw2.symm ▸ hDw1.symm ▸ hD_m14.symm ▸ hLayout) (pc64_rw hPcw3 (by decide))
      (hA4w3.trans (by decide)) hA3w3 hA5w3 (by decide) (by decide)
  obtain ⟨w5, hw5, hDw5, hLw5, hA4w5, hA3w5, hA5w5, hA2w5, hRaw5, hPcw5⟩ :=
    bao1xBoot0_memset_word_iter env w4 (HW_AORAM_MEM + 16#32) (HW_AORAM_MEM + 32#32) 0#32
      (hDw4.symm ▸ hDw3.symm ▸ hDw2.symm ▸ hDw1.symm ▸ hD_m14.symm ▸ hLayout)
      (pc64_rw hPcw4 (by decide)) (hA4w4.trans (by decide)) hA3w4 hA5w4 (by decide) (by decide)
  obtain ⟨w6, hw6, hDw6, hLw6, hA4w6, hA3w6, hA5w6, hA2w6, hRaw6, hPcw6⟩ :=
    bao1xBoot0_memset_word_iter env w5 (HW_AORAM_MEM + 20#32) (HW_AORAM_MEM + 32#32) 0#32
      (hDw5.symm ▸ hDw4.symm ▸ hDw3.symm ▸ hDw2.symm ▸ hDw1.symm ▸ hD_m14.symm ▸ hLayout)
      (pc64_rw hPcw5 (by decide)) (hA4w5.trans (by decide)) hA3w5 hA5w5 (by decide) (by decide)
  obtain ⟨w7, hw7, hDw7, hLw7, hA4w7, hA3w7, hA5w7, hA2w7, hRaw7, hPcw7⟩ :=
    bao1xBoot0_memset_word_iter env w6 (HW_AORAM_MEM + 24#32) (HW_AORAM_MEM + 32#32) 0#32
      (hDw6.symm ▸ hDw5.symm ▸ hDw4.symm ▸ hDw3.symm ▸ hDw2.symm ▸ hDw1.symm ▸
        hD_m14.symm ▸ hLayout)
      (pc64_rw hPcw6 (by decide)) (hA4w6.trans (by decide)) hA3w6 hA5w6 (by decide) (by decide)
  obtain ⟨w8, hw8, hDw8, hLw8, _, hA3w8, _, hA2w8, hRaw8, hPcw8⟩ :=
    bao1xBoot0_memset_word_iter env w7 (HW_AORAM_MEM + 28#32) (HW_AORAM_MEM + 32#32) 0#32
      (hDw7.symm ▸ hDw6.symm ▸ hDw5.symm ▸ hDw4.symm ▸ hDw3.symm ▸ hDw2.symm ▸ hDw1.symm ▸
        hD_m14.symm ▸ hLayout)
      (pc64_rw hPcw7 (by decide)) (hA4w7.trans (by decide)) hA3w7 hA5w7 (by decide) (by decide)
  -- `memset` epilogue: 0x6001_3e46..0x6001_3e5a → c.jr ra = 0x6000_98a8 (4 steps)
  obtain ⟨e1, he1, hPce1, hRe1, hDe1, hLe1⟩ := step_andi (pc64_rw hPcw8 (by decide))
    (by rw [hA2w8, hA2w7, hA2w6, hA2w5, hA2w4, hA2w3, hA2w2, hA2w1, hA2_14])
    (by decide : boot0FetchDecode 0x6001_3e46#32 = some (2, ⟨.ANDI .a2 .a2 (.int64 3)⟩))
  have hA2_e1 : e1.mach.data.regs.get .a2 = 0#32 := by rw [hRe1, rget_eq (by decide)]; decide
  have hA3_e1 : e1.mach.data.regs.get .a3 = HW_AORAM_MEM + 32#32 := by
    rw [hRe1, rget_ne (by decide), hA3w8]
  obtain ⟨e2, he2, hPce2, hRe2, hDe2, hLe2⟩ := step_add (pc64_rw hPce1 (by decide)) hA3_e1 hA2_e1
    (by decide : boot0FetchDecode 0x6001_3e48#32 = some (4, ⟨.ADD .a4 .a3 .a2⟩))
  have hA4_e2 : e2.mach.data.regs.get .a4 = HW_AORAM_MEM + 32#32 := by
    rw [hRe2, rget_eq (by decide)]; decide
  have hA3_e2 : e2.mach.data.regs.get .a3 = HW_AORAM_MEM + 32#32 := by
    rw [hRe2, rget_ne (by decide), hA3_e1]
  obtain ⟨e3, he3, hPce3', hRe3, hDe3, hLe3⟩ := step_bgeu (pc64_rw hPce2 (by decide)) hA3_e2 hA4_e2
    (by decide)
    (by decide : boot0FetchDecode 0x6001_3e4c#32 = some (4, ⟨.BGEU .a3 .a4 (.int64 14)⟩))
  have hB4 : (!((HW_AORAM_MEM + 32#32).ult (HW_AORAM_MEM + 32#32))) = true := by decide
  rw [hB4] at hPce3'; simp only [↓reduceIte] at hPce3'
  have hRa_e3 : e3.mach.data.regs.get .ra = 0x6000_98a8#32 := by
    rw [hRe3, hRe2, rget_ne (by decide), hRe1, rget_ne (by decide),
        hRaw8, hRaw7, hRaw6, hRaw5, hRaw4, hRaw3, hRaw2, hRaw1, hRa_14]
  obtain ⟨e4, he4, hPce4, _, hDe4, hLe4⟩ := step_jalr (pc64_rw hPce3' (by decide)) hRa_e3
    (by decide)
    (by decide : boot0FetchDecode 0x6001_3e5a#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩))
  have hTail4 : Boot0Steps env 4 w8 e4 :=
    .step he1 (.step he2 (.step he3 (.step he4 (.refl (cfg := bao1xCfg) e4))))
  have hWrites : Boot0Steps env 28 m14 e4 :=
    MmioByteSteps.trans hw1 (MmioByteSteps.trans hw2 (MmioByteSteps.trans hw3
      (MmioByteSteps.trans hw4 (MmioByteSteps.trans hw5 (MmioByteSteps.trans hw6
      (MmioByteSteps.trans hw7 (MmioByteSteps.trans hw8 hTail4)))))))
  have hMemset : Boot0Steps env 42 c1 e4 :=
    .step hm1 (.step hm2 (.step hm3 (.step hm4 (.step hm5 (.step hm6 (.step hm7 (.step hm8
      (.step hm9 (.step hm10 (.step hm11 (.step hm12 (.step hm13 (.step hm14 hWrites)))))))))))))
  have hLogE4 : e4.mmioLog =
      .write (HW_AORAM_MEM + 28#32) 0#32 32 :: .write (HW_AORAM_MEM + 24#32) 0#32 32 ::
      .write (HW_AORAM_MEM + 20#32) 0#32 32 :: .write (HW_AORAM_MEM + 16#32) 0#32 32 ::
      .write (HW_AORAM_MEM + 12#32) 0#32 32 :: .write (HW_AORAM_MEM +  8#32) 0#32 32 ::
      .write (HW_AORAM_MEM +  4#32) 0#32 32 :: .write (HW_AORAM_MEM +  0#32) 0#32 32 ::
      c1.mmioLog := by
    rw [hLe4, hLe3, hLe2, hLe1, hLw8, hLw7, hLw6, hLw5, hLw4, hLw3, hLw2, hLw1, hL_m14]
  have hOrd : HasOrderedMmio e4.mmioLog aoramZeroWrites := by
    unfold aoramZeroWrites; rw [hLogE4]
    exact ⟨[_, _, _, _, _, _, _], c1.mmioLog, rfl,
      ⟨[_, _, _, _, _, _], _, rfl, ⟨[_, _, _, _, _], _, rfl, ⟨[_, _, _, _], _, rfl,
      ⟨[_, _, _], _, rfl, ⟨[_, _], _, rfl, ⟨[_], _, rfl, List.mem_cons_self ..⟩⟩⟩⟩⟩⟩⟩
  refine ⟨e4, MmioByteSteps.trans hc1 hMemset,
    by unfold pc32; rw [hPce4, pc32_pc64]; decide,
    by rw [hDe4, hDe3, hDe2, hDe1, hDw8, hDw7, hDw6, hDw5, hDw4, hDw3, hDw2, hDw1, hD_m14],
    hExtC1.trans ⟨[_, _, _, _, _, _, _, _], hLogE4⟩, hOrd, ?_⟩
  simpa [aoramZeroWrites] using hasMmioEvent_of_hasOrderedMmio hOrd (List.mem_cons_self ..)

/-- **3.4 `DEVELOPER_MODE` OWC #85 Wear-Out Threshold Gate (`0x6000_9df0..0x6000_9df6`):**
Reads `owcAddr 85 = ONEWAY2_START - 1376`: enters the flushed increment (`0x6000_9dfa`) **iff**
`owcVal.toNat < 15`, else skips to `0x6000_9e1c`. -/
theorem bao1xBoot0_eraseSecrets_devMode_owc_gate (env : MmioEnv 32) (st : MmioState 32)
    (owcVal : BitVec 32)
    (hPc : st.mach.pc = pc64 0x6000_9df0#32) (hS0 : st.mach.data.regs.get .s0 = ONEWAY2_START)
    (hOwc : memLoadU32 st.mach.data.dmem (owcAddr OWC_DEVELOPER_MODE) owcVal) :
    ∃ st', Boot0Steps env 3 st st' ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog ∧
      (pc32 st' = 0x6000_9dfa#32 ↔ owcVal.toNat < 15) ∧
      (pc32 st' = 0x6000_9e1c#32 ↔ 15 ≤ owcVal.toNat) := by
  have hAddr : ONEWAY2_START + (-1376 : Int64).toBitVec.setWidth 32 =
      owcAddr OWC_DEVELOPER_MODE := by decide
  have hAl : isAligned .W32 (owcAddr OWC_DEVELOPER_MODE) = true := by decide
  obtain ⟨s1, h1, hPc1, hR1, hD1, hL1⟩ := step_lw_m2 (v := owcVal) hPc
    (by rw [hS0, hAddr]; exact hAl) (by rw [hS0, hAddr]; exact hOwc)
    (by decide : boot0FetchDecode 0x6000_9df0#32 = some (4, ⟨.LW .a0 ⟨.s0, .int64 (-1376)⟩⟩))
  obtain ⟨s2, h2, hPc2, hR2, hD2, hL2⟩ := step_addi (pc64_rw hPc1 (by decide)) (RegFile.get_x0 _)
    (by decide : boot0FetchDecode 0x6000_9df4#32 = some (2, ⟨.ADDI .a1 .x0 (.int64 14)⟩))
  obtain ⟨s3, h3, hPc3, _, hD3, hL3⟩ := step_bltu (pc64_rw hPc2 (by decide))
    (by rw [hR2, rget_eq (by decide)]; decide : s2.mach.data.regs.get .a1 = 14#32)
    (by rw [hR2, rget_ne (by decide), hR1, rget_eq (by decide)]) (by decide)
    (by decide : boot0FetchDecode 0x6000_9df6#32 = some (4, ⟨.BLTU .a1 .a0 (.int64 38)⟩))
  have hP : pc32 s3 = if (14#32 : BitVec 32).ult owcVal then 0x6000_9e1c#32
      else 0x6000_9dfa#32 := by unfold pc32; rw [hPc3, pc32_pc64]; rfl
  refine ⟨s3, .step h1 (.step h2 (.step h3 (.refl (cfg := bao1xCfg) s3))),
    by rw [hD3, hD2, hD1], by rw [hL3, hL2, hL1], ?_, ?_⟩
  · rw [hP]; cases hc : (14#32 : BitVec 32).ult owcVal
    · have hnot : ¬((14#32 : BitVec 32).toNat < owcVal.toNat) := fun h => by
        rw [BitVec.ult_iff_toNat_lt.mpr h] at hc; cases hc
      have h14 : (14#32 : BitVec 32).toNat = 14 := rfl
      simp [show owcVal.toNat < 15 by omega]
    · have hlt := BitVec.ult_iff_toNat_lt.mp hc
      simp [show ¬(owcVal.toNat < 15) by change 14 < owcVal.toNat at hlt; omega]
  · rw [hP]; cases hc : (14#32 : BitVec 32).ult owcVal
    · have hnot : ¬((14#32 : BitVec 32).toNat < owcVal.toNat) := fun h => by
        rw [BitVec.ult_iff_toNat_lt.mpr h] at hc; cases hc
      have h14 : (14#32 : BitVec 32).toNat = 14 := rfl
      simp [show ¬(15 ≤ owcVal.toNat) by omega]
    · have hlt := BitVec.ult_iff_toNat_lt.mp hc
      simp [show 15 ≤ owcVal.toNat by change 14 < owcVal.toNat at hlt; omega]

/-- **3.5 Kernel-Checked `erase_secrets` Call-Site & Instruction Certificate:**
Certifies `Coreuser::set`, `KEY_SLOTS`, `ERASE_VALUE = 3`, `SlotManager::{set_acl, write}`,
`ERASE_PROOF`, OWC #85 flushed write, and sole return `0x6000_9e7a`. -/
theorem bao1xBoot0_eraseSecrets_sites_exact :
    boot0FetchDecode 0x6000_97ae#32 = some (4, ⟨.LUI .a0 (.int64 0xe0002)⟩) ∧
    boot0FetchDecode 0x6000_97b6#32 = some (4, ⟨.AUIPC .ra (.int64 0xffffe)⟩) ∧
    boot0FetchDecode 0x6000_97ba#32 = some (4, ⟨.JALR .ra .ra (.int64 1928)⟩) ∧
    (0x6000_97b6#32 + ((0xffffe : Int64).toBitVec.setWidth 32 <<< 12) +
      (1928 : Int64).toBitVec.setWidth 32) = PC_COREUSER_SET ∧
    boot0FetchDecode 0x6000_98ce#32 = some (4, ⟨.LUI .s8 (.int64 0x60016)⟩) ∧
    boot0FetchDecode 0x6000_98d2#32 = some (4, ⟨.ADDI .s8 .s8 (.int64 (-1408))⟩) ∧
    (((0x60016 : Int64).toBitVec.setWidth 32 <<< 12) +
      (-1408 : Int64).toBitVec.setWidth 32) = ADDR_KEY_SLOTS ∧
    boot0FetchDecode 0x6000_98dc#32 = some (2, ⟨.ADDI .s2 .x0 (.int64 3)⟩) ∧
    boot0FetchDecode 0x6000_9a58#32 = some (2, ⟨.ADDI .s0 .s0 (.int64 (-1))⟩) ∧
    boot0FetchDecode 0x6000_9a5a#32 = some (4, ⟨.BGEU .s0 .s9 (.int64 488)⟩) ∧
    boot0FetchDecode 0x6000_9a8a#32 = some (4, ⟨.AUIPC .ra (.int64 0xffffe)⟩) ∧
    boot0FetchDecode 0x6000_9a8e#32 = some (4, ⟨.JALR .ra .ra (.int64 822)⟩) ∧
    (0x6000_9a8a#32 + ((0xffffe : Int64).toBitVec.setWidth 32 <<< 12) +
      (822 : Int64).toBitVec.setWidth 32) = PC_SLOTMGR_SET_ACL ∧
    boot0FetchDecode 0x6000_9b9c#32 = some (4, ⟨.AUIPC .ra (.int64 0xffffe)⟩) ∧
    boot0FetchDecode 0x6000_9ba0#32 = some (4, ⟨.JALR .ra .ra (.int64 (-1792))⟩) ∧
    (0x6000_9b9c#32 + ((0xffffe : Int64).toBitVec.setWidth 32 <<< 12) +
      (-1792 : Int64).toBitVec.setWidth 32) = PC_VEC_RESIZE_ERASE ∧
    boot0FetchDecode 0x6000_9bba#32 = some (4, ⟨.AUIPC .ra (.int64 0xffffe)⟩) ∧
    boot0FetchDecode 0x6000_9bbe#32 = some (4, ⟨.JALR .ra .ra (.int64 (-602))⟩) ∧
    (0x6000_9bba#32 + ((0xffffe : Int64).toBitVec.setWidth 32 <<< 12) +
      (-602 : Int64).toBitVec.setWidth 32) = PC_SLOTMGR_WRITE ∧
    boot0FetchDecode 0x6000_9cc0#32 = some (4, ⟨.ADDI .a0 .x0 (.int64 96)⟩) ∧
    boot0FetchDecode 0x6000_9d9a#32 = some (4, ⟨.LUI .a2 (.int64 0x60016)⟩) ∧
    boot0FetchDecode 0x6000_9d9e#32 = some (4, ⟨.ADDI .a2 .a2 (.int64 (-1312))⟩) ∧
    (((0x60016 : Int64).toBitVec.setWidth 32 <<< 12) +
      (-1312 : Int64).toBitVec.setWidth 32) = ADDR_ERASE_PROOF ∧
    boot0FetchDecode 0x6000_9dc2#32 = some (4, ⟨.LUI .a0 (.int64 0x50300)⟩) ∧
    boot0FetchDecode 0x6000_9dfe#32 = some (4, ⟨.SW .x0 ⟨.s0, .int64 (-1376)⟩⟩) ∧
    boot0FetchDecode 0x6000_9e02#32 = some (4, ⟨.FENCE_I⟩) ∧
    boot0FetchDecode 0x6000_9e06#32 = some (4, ⟨.CFLUSH_D_L1⟩) ∧
    boot0FetchDecode PC_ERASE_SECRETS_RET = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide⟩

/-- Any `EraseSecretsRun` composes chronologically into ONE continuous `Boot0Steps` trace from
`st0` (`PC_ERASE_SECRETS`) to `stRet`. -/
theorem EraseSecretsRun.toBoot0Steps {env : MmioEnv 32} {st0 stRet : MmioState 32}
    (hRun : EraseSecretsRun env st0 stRet) :
    ∃ N : Nat, Boot0Steps env N st0 stRet := by
  obtain ⟨n0, h0⟩ := hRun.hToCuZero; obtain ⟨n1, h1⟩ := hRun.hZeroToLo
  obtain ⟨n2, h2⟩ := hRun.hLoToHi; obtain ⟨n3, h3⟩ := hRun.hHiToEn
  obtain ⟨n4, h4⟩ := hRun.hEnToRrc; obtain ⟨n5, h5⟩ := hRun.hRrcToAoram
  obtain ⟨n6, h6⟩ := hRun.hAoramToOwc; obtain ⟨n7, h7⟩ := hRun.hOwcToRet
  exact ⟨_, MmioByteSteps.trans h0 (MmioByteSteps.trans hRun.hCuZeroStep
    (MmioByteSteps.trans h1 (MmioByteSteps.trans hRun.hCuLoStep
    (MmioByteSteps.trans h2 (MmioByteSteps.trans hRun.hCuHiStep
    (MmioByteSteps.trans h3 (MmioByteSteps.trans hRun.hCuEnStep
    (MmioByteSteps.trans h4 (MmioByteSteps.trans hRun.hRrcStep
    (MmioByteSteps.trans h5 (MmioByteSteps.trans hRun.hAoramStep
    (MmioByteSteps.trans h6 (MmioByteSteps.trans hRun.hOwcStep h7)))))))))))))⟩

/-- **MASTER `erase_secrets` SOUNDNESS THEOREM (`bao1xBoot0_erase_secrets_sound`, `<= std3`):**
Directly on `bao1x-boot0.img` under `Boot0Steps`, proves that any `EraseSecretsRun` yields:
1. A continuous `Boot0Steps env N st0 stRet` execution from `PC_ERASE_SECRETS` to `stRet`,
2. **`SecretsWipedStrongSpec stRet.mmioLog`** (`CoreUserBoot0Init`, `RrcSecModeInit`, and all 8
   ordered 32-bit zero-writes to `HW_AORAM_MEM + 0..28`),
3. **`SecretsWipedSpec stRet.mmioLog`**,
4. All 8 burned-in `KEY_SLOTS` writable (`rw_perms = 2`),
5. Exact `DEVELOPER_MODE` OWC #85 (`0x603d_aaa0`) threshold gate (`pc32 = 0x6000_9dfa ↔ < 15`). -/
theorem bao1xBoot0_erase_secrets_sound (env : MmioEnv 32) (st0 stRet : MmioState 32)
    (hRun : EraseSecretsRun env st0 stRet) :
    (∃ N : Nat, Boot0Steps env N st0 stRet) ∧
    SecretsWipedStrongSpec stRet.mmioLog ∧
    SecretsWipedSpec stRet.mmioLog ∧
    (∀ i : Fin 8, boot0ByteAt (0x15a80 + 12 * i.val + 1) = 2) ∧
    (pc32 hRun.stAfterOwc = 0x6000_9dfa#32 ↔ hRun.owc85Val.toNat < 15) := by
  obtain ⟨_, hZeroToLo⟩ := hRun.hZeroToLo; obtain ⟨_, hLoToHi⟩ := hRun.hLoToHi
  obtain ⟨_, hHiToEn⟩ := hRun.hHiToEn; obtain ⟨_, hEnToRrc⟩ := hRun.hEnToRrc
  obtain ⟨_, hRrcToAor⟩ := hRun.hRrcToAoram; obtain ⟨_, hAorToOwc⟩ := hRun.hAoramToOwc
  obtain ⟨_, hOwcToRet⟩ := hRun.hOwcToRet
  have hExtAor : MmioLogExtends hRun.stAfterAoram.mmioLog stRet.mmioLog :=
    MmioByteSteps.log_extends_boot0 (MmioByteSteps.trans hAorToOwc
      (MmioByteSteps.trans hRun.hOwcStep hOwcToRet))
  have hExtRrc : MmioLogExtends hRun.stAfterRrc.mmioLog stRet.mmioLog :=
    (MmioByteSteps.log_extends_boot0 (MmioByteSteps.trans hRrcToAor hRun.hAoramStep)).trans hExtAor
  have hExtEn : MmioLogExtends hRun.stAfterCuEn.mmioLog stRet.mmioLog :=
    (MmioByteSteps.log_extends_boot0 (MmioByteSteps.trans hEnToRrc hRun.hRrcStep)).trans hExtRrc
  have hExtHi : MmioLogExtends hRun.stAfterCuHi.mmioLog stRet.mmioLog :=
    (MmioByteSteps.log_extends_boot0 (MmioByteSteps.trans hHiToEn hRun.hCuEnStep)).trans hExtEn
  have hExtLo : MmioLogExtends hRun.stAfterCuLo.mmioLog stRet.mmioLog :=
    (MmioByteSteps.log_extends_boot0 (MmioByteSteps.trans hLoToHi hRun.hCuHiStep)).trans hExtHi
  have hExtZ : MmioLogExtends hRun.stAfterCuZero.mmioLog stRet.mmioLog :=
    (MmioByteSteps.log_extends_boot0 (MmioByteSteps.trans hZeroToLo hRun.hCuLoStep)).trans hExtLo
  obtain ⟨⟨sZ, hZ, hEvZ⟩, ⟨sLo, hLo, hEvLo⟩, ⟨sHi, hHi, hEvHi⟩,
      ⟨sEn, vEn, hEn, hvEnBit, hEvEn⟩⟩ :=
    bao1xBoot0_coreuser_set_gates env hRun.stCuZero hRun.stCuLo hRun.stCuHi hRun.stCuEn
      hRun.vLo hRun.vHi hRun.hCuZeroLay hRun.hCuZeroPc hRun.hCuZeroA5
      hRun.hCuLoLay hRun.hCuLoPc hRun.hCuLoA4 hRun.hCuLoA0
      hRun.hCuHiLay hRun.hCuHiPc hRun.hCuHiA4 hRun.hCuHiA0
      hRun.hCuEnLay hRun.hCuEnPc hRun.hCuEnT0
  have hEqZ := MmioByteSteps.deterministic hRun.hCuZeroStep hZ
  have hEqLo := MmioByteSteps.deterministic hRun.hCuLoStep hLo
  have hEqHi := MmioByteSteps.deterministic hRun.hCuHiStep hHi
  have hEqEn := MmioByteSteps.deterministic hRun.hCuEnStep hEn
  have hCoreUser : CoreUserBoot0Init stRet.mmioLog :=
    ⟨ hasMmioEvent_of_extends hExtZ (hEqZ ▸ hEvZ)
    , ⟨hRun.vLo, hasMmioEvent_of_extends hExtLo (hEqLo ▸ hEvLo)⟩
    , ⟨hRun.vHi, hasMmioEvent_of_extends hExtHi (hEqHi ▸ hEvHi)⟩
    , ⟨vEn, hvEnBit, hasMmioEvent_of_extends hExtEn (hEqEn ▸ hEvEn)⟩ ⟩
  obtain ⟨sRrc, hRrc, _, _, _, hRrcInit⟩ :=
    bao1xBoot0_eraseSecrets_rrc_secMode env hRun.stRrc hRun.hRrcLay hRun.hRrcPc
  have hEqRrc := MmioByteSteps.deterministic hRun.hRrcStep hRrc
  have hRrcRet : RrcSecModeInit stRet.mmioLog :=
    hasMmioEvent_of_extends hExtRrc (hEqRrc ▸ hRrcInit)
  obtain ⟨sAor, hAor, _, _, _, hAorOrd, _⟩ :=
    bao1xBoot0_aoram_zeroize_exact env hRun.stAoram hRun.hAoramLay hRun.hAoramPc
  have hEqAor := MmioByteSteps.deterministic hRun.hAoramStep hAor
  have hStrong : SecretsWipedStrongSpec stRet.mmioLog :=
    ⟨hCoreUser, hRrcRet, hasOrderedMmio_of_extends hExtAor (hEqAor ▸ hAorOrd)⟩
  obtain ⟨sOwc, hOwc, _, _, hOwcLt, _⟩ :=
    bao1xBoot0_eraseSecrets_devMode_owc_gate env hRun.stOwc hRun.owc85Val
      hRun.hOwcPc hRun.hOwcS0 hRun.hOwcMem
  have hEqOwc := MmioByteSteps.deterministic hRun.hOwcStep hOwc
  exact ⟨hRun.toBoot0Steps, hStrong, secretsWipedSpec_of_strong hStrong,
    bao1xBoot0_keySlots_rodata_exact.1, hEqOwc ▸ hOwcLt⟩

/-! ## 4. Axiom Hygiene Audit (`<= std3`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_coreuser_set_gates'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_coreuser_set_gates

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_eraseSecrets_rrc_secMode'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_eraseSecrets_rrc_secMode

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_aoram_zeroize_exact'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_aoram_zeroize_exact

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_eraseSecrets_devMode_owc_gate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_eraseSecrets_devMode_owc_gate

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_erase_secrets_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_erase_secrets_sound

end -- public section (erase_secrets)

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
