/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.CoreCmdComp

/-!
# Core 2 Production Driver (`k4_mlkem3_768_prod_c2`, `MlKem3Prod.Core2Driver`)

Top-level formal verification driver for BaoWeb ML-KEM-768 3-Bio Production **Core 2**
(`k4_mlkem3_768_prod_c2`, `cid = 2`, `FIFO2` self, `FIFO1` ring-in), stated purely over
`BioIsa.stepCore` / `CoreIoExec` / `CoreStreamExec` and fabricated `1,202`-FF `qPicoRv32` with
**ZERO Kraken semantics** in top-level theorem statements:

- **Static Certificates:** `core2_static_ok` (BLEP-001 `= 0`, KyberSlash `0 DIV/REM`, 4 KiB fit,
  `0 x19`).
- **Boot & Fabricated `qPicoRv32` Lift:** `core2_boot_ok`, `core2_boot_qPicoRv32`,
  `core2_coreIoExec_to_qPicoRv32`.
- **Hardened 16-Slot Dispatch:** `core2_dispatch_ok`, `core2_dispatch_blocked_empty` (arbitrary
  32-bit `rawCmd` masked via `ANDI 15`, `MLKEM-17-H01`).
- **Complete 16-Slot Command Coverage (`0..15`, `0x20 → 0x20` or fail-closed `.L_cmd_halt`):**
  - Slots `{0, 6, 15}`: `core2_slot_halt_ok`
  - Slot `1` (`barrier`, 2-phase): `core2_slot1_barrier_ok`
  - Slots `{2, 3, 12}` (`timer_start`/`timer_stop`/`v_finalize`): `core2_slot2_ok`,
    `core2_slot3_ok`, `core2_slot12_ok`
  - Slot `4` (`cbd_ntt`): `core2_slot4_cbd_ntt_ok`
  - Slot `5` (`rotate_vec`): `core2_slot5_rotate_vec_ok`
  - Slot `7` (`samplentt_mac`): `core2_slot7_sn_drain_ok`
  - Slot `8` (`basemul_mac`): `core2_slot8_basemul_raw_ok`
  - Slot `9` (`unscale_to_vec`): `core2_slot9_unscale_to_vec_ok`
  - Slot `10` (`intt_cbd_comp`): `core2_slot10_intt_cbd_comp_ok`
  - Slot `11` (`ring_sum_intt3`, forward & adder modes): `core2_slot11_ring_sum_fwd_iter_ok`,
    `core2_slot11_ring_sum_add_iter_ok`
  - Slot `13` (`dec12_check`, exact FIPS 203 canonical `< 3329`): `core2_slot13_dec12_check_ok`
  - Slot `14` (`decomp_du_ntt_pin`): `core2_slot14_decomp_du_ntt_pin_ok`
- **Core Math Subroutines:** `core2_ntt_poly_a_ok`, `core2_intt_1c_ok`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

private theorem c2_fin16_eq {rawCmd : BitVec 32} {k : Nat} (hk : k < 16)
    (h : rawCmd.toNat % 16 = k) :
    (⟨rawCmd.toNat % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = ⟨k, hk⟩ :=
  Fin.ext h

/-! ## 1. Static Security & Memory-Fit Certificate -/

/-- **Core 2 Static Firmware Certificate:** zero BLEP-001 hazards, zero RV32M `DIV/REM`
(KyberSlash), zero `x19` (`FIFO3`) accesses, and strict `≤ 4 KiB` IMEM+SRAM fit. -/
theorem core2_static_ok :
    PqcImageStaticOk k4_mlkem3_768_prod_c2 ∧
    checkNoX19RawHalfwords k4_mlkem3_768_prod_c2.execHalfwords = true :=
  c2_static_ok

/-! ## 2. Boot Prologue & Fabricated `1,202`-FF `qPicoRv32` Hardware Refinement Lift -/

/-- **Core 2 Boot Prologue (`0x00 → 0x20`, 10 steps, zero IO):** establishes `MlKemCoreInv`. -/
theorem core2_boot_ok {c₀ : BioCoreState} {sh₀ : BioSharedState}
    (hrst : CoreResetReady c₀)
    (him : ImemMatchesImage (sh₀.imems.get ⟨2, by decide⟩) k4_mlkem3_768_prod_c2) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = 10 →
        CoreIoExec ⟨2, by decide⟩ c₀ sh₀ clks c₁ sh₁ [] bootPcs) ∧
      MlKemCoreInv ⟨2, by decide⟩ k4_mlkem3_768_prod_c2 c2RodataBase c₁ sh₁ 0
        (readBioWords ⟨2, by decide⟩ sh₀ polyABase 128)
        (readBioWords ⟨2, by decide⟩ sh₀ vecBufBase 128) :=
  c2_boot_exec hrst him

/-- **Core 2 Generic `CoreIoExec` → Fabricated `1,202`-FF `qPicoRv32` Lift:**
lifts any clock-polymorphic `n`-step `CoreIoExec` proof on Core 2 directly onto `runPicoCoreStream`
on the fabricated Quartz `qPicoRv32` RTL model under arbitrary `BusLive readys` wait states. -/
theorem core2_coreIoExec_to_qPicoRv32 (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys) (hrel : CoreBoundaryRel ⟨2, by decide⟩ q core shared)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (Inv Post : BioCoreState → BioSharedState → Prop) (hInv0 : Inv core shared)
    (hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream ⟨2, by decide⟩ c sh (envs t))
    (hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore ⟨2, by decide⟩ c sh e
      Inv c' sh')
    (hExec : ∀ clks : List (BitVec 30), clks.length = n →
      ∃ c' sh' ops pcs, CoreIoExec ⟨2, by decide⟩ core shared clks c' sh' ops pcs ∧ Post c' sh') :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs t0 K stepEnvs ∧
      let (core', shared') := bioCoreSteps ⟨2, by decide⟩ core shared stepEnvs
      runPicoCoreStream ⟨2, by decide⟩ q shared envs readys t0 K = (q', shared') ∧
      CoreBoundaryRel ⟨2, by decide⟩ q' core' shared' ∧ Post core' shared' :=
  coreIoExec_to_qPicoRv32 ⟨2, by decide⟩ q core shared envs readys t0 n hlive hrel hNoQEnv
    Inv Post hInv0 hInvPre hInvNext hExec

/-- **Core 2 From-Reset `qPicoRv32` Boot Lift:**
starts directly from active-low reset (`rstInp.resetn = 0#1`) on fabricated `qPicoRv32.stepFn`
and proves that `1 + K` hardware cycles reach `.L_cmd_loop` (`0x20#32`) satisfying
`CoreBoundaryRel` and `MlKemCoreInv`! -/
theorem core2_boot_qPicoRv32 (q0 : PicoRv32State)
    (core0 : BioCoreState) (shared : BioSharedState) (rstInp : PicoRv32In)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0 : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (hnqrPc0 : NoQuantaRdAt ⟨2, by decide⟩ shared 0#32)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (him : ImemMatchesImage (shared.imems.get ⟨2, by decide⟩) k4_mlkem3_768_prod_c2)
    (Inv : BioCoreState → BioSharedState → Prop)
    (hInv0 : Inv (BioCoreState.reset core0) shared)
    (hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream ⟨2, by decide⟩ c sh (envs t))
    (hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore ⟨2, by decide⟩ c sh e
      Inv c' sh') :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ 10 ∧ stepEnvs.length = 10 ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      let (core', shared') := bioCoreSteps ⟨2, by decide⟩ (BioCoreState.reset core0) shared stepEnvs
      runPicoCoreStream ⟨2, by decide⟩ qRst shared envs readys t0 (1 + K) = (q', shared') ∧
      CoreBoundaryRel ⟨2, by decide⟩ q' core' shared' ∧
      MlKemCoreInv ⟨2, by decide⟩ k4_mlkem3_768_prod_c2 c2RodataBase core' shared' 0
        (readBioWords ⟨2, by decide⟩ shared polyABase 128)
        (readBioWords ⟨2, by decide⟩ shared vecBufBase 128) := by
  have hrstReady : CoreResetReady (BioCoreState.reset core0) := ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨c₁, sh₁, hBoot, hInv₁⟩ := c2_boot_exec hrstReady him
  exact coreIoExec_from_reset_to_qPicoRv32 ⟨2, by decide⟩ q0 core0 shared rstInp envs readys t0 10
    hlive hregs0 hnqr0 hrst hnqrPc0 hNoQEnv Inv
    (fun c' sh' => MlKemCoreInv ⟨2, by decide⟩ k4_mlkem3_768_prod_c2 c2RodataBase c' sh' 0
      (readBioWords ⟨2, by decide⟩ shared polyABase 128)
      (readBioWords ⟨2, by decide⟩ shared vecBufBase 128))
    hInv0 hInvPre hInvNext (fun clks hcl => ⟨c₁, sh₁, [], bootPcs, hBoot clks hcl, hInv₁⟩)

/-! ## 3. Hardened 16-Slot Dispatch & Dispatch Stream Helper -/

/-- **Core 2 Hardened 16-Slot Dispatch (`0x20 → c2CmdTarget (rawCmd % 16)`):**
pops arbitrary `rawCmd : BitVec 32` from `FIFO2`, masks via `ANDI 15` (`MLKEM-17-H01`), and
jumps to `c2CmdTarget slot` preserving `sp/gp/tp/s0/s1/phase/polyA/vecBuf`. -/
theorem core2_dispatch_ok {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {polyA vecBuf : List (BitVec 32)} {rawCmd : BitVec 32} {rest : List (BitVec 32)}
    (hinv : MlKemCoreInv ⟨2, by decide⟩ k4_mlkem3_768_prod_c2 c2RodataBase c₀ sh₀ phase
      polyA vecBuf)
    (hent : (sh₀.fifos.get ⟨2, by decide⟩).entries = rawCmd :: rest) :
    let slot : Fin 16 := ⟨rawCmd.toNat % 16, Nat.mod_lt _ (by decide)⟩
    let shPop : BioSharedState :=
      { sh₀ with fifos := sh₀.fifos.set ⟨2, by decide⟩ (sh₀.fifos.get ⟨2, by decide⟩).pop.2 }
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = 11 →
        CoreIoExec ⟨2, by decide⟩ c₀ sh₀ clks c₁ sh₁ [.fifoPop ⟨2, by decide⟩ rawCmd] dispPcs) ∧
      c₁.pc = c2CmdTarget slot ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = c2RodataBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get ⟨2, by decide⟩) k4_mlkem3_768_prod_c2 ∧
      bioReadWord32 ⟨2, by decide⟩ sh₁ spInit = BitVec.ofNat 32 phase ∧
      readBioWords ⟨2, by decide⟩ sh₁ polyABase 128 = polyA ∧
      readBioWords ⟨2, by decide⟩ sh₁ vecBufBase 128 = vecBuf ∧
      SharedCommStateEq sh₁ shPop :=
  c2_dispatch_exec hinv hent

/-- Core 2 blocks cleanly at `.L_cmd_loop` (`0x20`) when `FIFO2` is empty. -/
theorem core2_dispatch_blocked_empty {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {polyA vecBuf : List (BitVec 32)} (env : BioCoreEnv)
    (hinv : MlKemCoreInv ⟨2, by decide⟩ k4_mlkem3_768_prod_c2 c2RodataBase c₀ sh₀ phase
      polyA vecBuf)
    (hempty : (sh₀.fifos.get ⟨2, by decide⟩).entries = []) :
    stepCore ⟨2, by decide⟩ c₀ sh₀ env = (c₀, sh₀, .blocked (.fifoEmpty ⟨2, by decide⟩)) :=
  c2_dispatch_blocked_empty env hinv hempty

private theorem c2_dispatch_stream {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {polyA vecBuf : List (BitVec 32)} (rawCmd : BitVec 32)
    (hinv : MlKemCoreInv ⟨2, by decide⟩ k4_mlkem3_768_prod_c2 c2RodataBase c₀ sh₀ phase
      polyA vecBuf) :
    let slot : Fin 16 := ⟨rawCmd.toNat % 16, Nat.mod_lt _ (by decide)⟩
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c2Cfg.cid c₀ sh₀ [.fifoPop c2Cfg.fifoId rawCmd] c₁ sh₁ ∧
      c₁.pc = c2CmdTarget slot ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = c2RodataBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get c2Cfg.cid) c2Cfg.img ∧
      bioReadWord32 c2Cfg.cid sh₁ spInit = BitVec.ofNat 32 phase ∧
      readBioWords c2Cfg.cid sh₁ polyABase 128 = polyA ∧
      readBioWords c2Cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  rcases hinv with ⟨hpc, hnt, hnp, hx2, hx3, hx4, hx8, hx9, him, hph, hsp, hpaL, hvbL, hpa, hvb⟩
  let shIn := withFifoAndEvents sh₀ (fifoWithWord c2Cfg.fifoId rawCmd) sh₀.eventBits
  have hinvIn :
      MlKemCoreInv ⟨2, by decide⟩ k4_mlkem3_768_prod_c2 c2RodataBase c₀ shIn phase polyA vecBuf :=
    ⟨hpc, hnt, hnp, hx2, hx3, hx4, hx8, hx9, him, hph,
      (bioReadWord32_withFifoAndEvents c2Cfg.cid sh₀ _ _ spInit (by decide)).trans hsp,
      hpaL, hvbL,
      (readBioWords_withFifoAndEvents c2Cfg.cid sh₀ _ _ polyABase 128 (by decide)).trans hpa,
      (readBioWords_withFifoAndEvents c2Cfg.cid sh₀ _ _ vecBufBase 128 (by decide)).trans hvb⟩
  obtain ⟨c₁, sh₁, hD, hpc₁, hnt₁, hnp₁, hx2₁, hx3₁, hx4₁, hx8₁, hx9₁, him₁, hsp₁, hpa₁, hvb₁, _⟩ :=
    c2_dispatch_exec hinvIn (fifoWithWord_entries c2Cfg.fifoId rawCmd)
  exact ⟨c₁, sh₁,
    CoreStreamExec.env (sh₀ := sh₀) (sh₀' := shIn) rfl rfl (CoreStreamExec.of_coreIoExec hD),
    hpc₁, hnt₁, hnp₁, hx2₁, hx3₁, hx4₁, hx8₁, hx9₁, him₁, hsp₁, hpa₁, hvb₁⟩

/-! ## 4. Complete 16-Slot Dispatched Command Theorems (`0..15`, `0x20 → 0x20` or Halt) -/

/-- **Core 2 Slots `{0, 6, 15}` (Fail-Closed Halt):** any command word with
`rawCmd % 16 ∈ {0, 6, 15}` dispatches to `.L_cmd_halt` (`0x44`), clears `a3 := 0`, and
deterministically traps (`trapped = true`). -/
theorem core2_slot_halt_ok {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {polyA vecBuf : List (BitVec 32)} {rawCmd : BitVec 32} {rest : List (BitVec 32)}
    (hinv : MlKemCoreInv ⟨2, by decide⟩ k4_mlkem3_768_prod_c2 c2RodataBase c₀ sh₀ phase
      polyA vecBuf)
    (hent : (sh₀.fifos.get ⟨2, by decide⟩).entries = rawCmd :: rest)
    (hhalt : rawCmd.toNat % 16 = 0 ∨ rawCmd.toNat % 16 = 6 ∨ rawCmd.toNat % 16 = 15) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = 13 →
        CoreIoExec ⟨2, by decide⟩ c₀ sh₀ clks c₁ sh₁
          [.fifoPop ⟨2, by decide⟩ rawCmd, .halt] (dispPcs ++ [0x44#32, 0x48#32])) ∧
      c₁.trapped = true ∧ c₁.regs.X13 = 0#32 :=
  c2_dispatch_halt_exec hinv hent hhalt

/-- **Core 2 Slot 1 (`.L_cmd_barrier`, `0x20 → 0x20`, 2-phase):** waits on `ev[0/3]`, asserts
`ev[1/4]`, waits on `ev[2/5]`, and flips `phase := phase ^^^ 3`, preserving `MlKemCoreInv`. -/
theorem core2_slot1_barrier_ok {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {polyA vecBuf : List (BitVec 32)} {rawCmd : BitVec 32}
    (hinv : MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₀ sh₀ phase polyA vecBuf)
    (hslot : rawCmd.toNat % 16 = 1) :
    let m1 : BitVec 32 := 1#32 <<< phase
    let m2 : BitVec 24 := 2#24 <<< phase
    let m4 : BitVec 32 := 4#32 <<< phase
    let evIn : BitVec 24 := 5#24 <<< phase
    let evSet : BitVec 24 := evIn ||| m2
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c2Cfg.cid c₀ sh₀
        [.fifoPop c2Cfg.fifoId rawCmd, .evWait m1 (0#8 ++ evIn),
         .evSet m2, .evWait m4 (0#8 ++ evSet)] c₁ sh₁ ∧
      MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₁ sh₁ (phase ^^^ 3) polyA vecBuf := by
  have ⟨_, _, _, _, _, _, _, _, _, hph, _, hpaL, hvbL, _, _⟩ := hinv
  obtain ⟨cD, shD, sD, hpcD, hntD, hnpD, hx2D, hx3D, hx4D, hx8D, hx9D, himD, hspD, hpaD, hvbD⟩ :=
    c2_dispatch_stream rawCmd hinv
  have hpc1 : cD.pc = c2CmdTarget ⟨1, by decide⟩ := by
    rw [hpcD, c2_fin16_eq (by decide) hslot]
  let shB : BioSharedState :=
    { shD with fifos := emptyFifos, eventBits := 5#24 <<< phase, fifoEvents := {} }
  have hAgg0 : shB.aggregatedEvents = 0#8 ++ (5#24 <<< phase) := by
    change evalFifoEventBits emptyFifos {} ++ (5#24 <<< phase) = _
    rw [show evalFifoEventBits emptyFifos {} = 0#8 by decide]
  have hAgg1 : ({ shB with eventBits := shB.eventBits ||| (2#24 <<< phase) }).aggregatedEvents =
      0#8 ++ ((5#24 <<< phase) ||| (2#24 <<< phase)) := by
    change evalFifoEventBits emptyFifos {} ++ ((5#24 <<< phase) ||| (2#24 <<< phase)) = _
    rw [show evalFifoEventBits emptyFifos {} = 0#8 by decide]
  have hWait1 : ((1#32 <<< phase) &&& shB.aggregatedEvents) ≠ 0#32 := by
    rw [hAgg0]
    rcases hph with rfl | rfl <;> decide
  have hWait4 : ((4#32 <<< phase) &&&
      ({ shB with eventBits := shB.eventBits ||| (2#24 <<< phase) }).aggregatedEvents) ≠ 0#32 := by
    rw [hAgg1]
    rcases hph with rfl | rfl <;> decide
  obtain ⟨c₁, hBar, hInv₁⟩ :=
    c2_cmd_barrier_exec (c₀ := cD) (sh₀ := shB) hpc1 hntD hnpD hx2D hx3D hx4D hx8D hx9D himD hph
      ((bioReadWord32_of_imem_eq c2Cfg.cid rfl spInit (by decide)).trans hspD)
      hpaL hvbL
      ((readBioWords_of_imem_eq c2Cfg.cid rfl polyABase 128 (by decide)).trans hpaD)
      ((readBioWords_of_imem_eq c2Cfg.cid rfl vecBufBase 128 (by decide)).trans hvbD) hWait1 hWait4
  rw [hAgg0, hAgg1] at hBar
  exact ⟨c₁, _, sD.trans (CoreStreamExec.env (sh₀ := shD) (sh₀' := shB) rfl rfl
    (CoreStreamExec.of_coreIoExec hBar)), hInv₁⟩

/-- **Core 2 Slot 2 (`timer_start`, `0x20 → 0x20`):** no-op preserving `MlKemCoreInv`. -/
theorem core2_slot2_ok {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {polyA vecBuf : List (BitVec 32)} {rawCmd : BitVec 32}
    (hinv : MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₀ sh₀ phase polyA vecBuf)
    (hslot : rawCmd.toNat % 16 = 2) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c2Cfg.cid c₀ sh₀ [.fifoPop c2Cfg.fifoId rawCmd] c₁ sh₁ ∧
      MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₁ sh₁ phase polyA vecBuf := by
  have ⟨_, _, _, _, _, _, _, _, _, hph, _, hpaL, hvbL, _, _⟩ := hinv
  obtain ⟨cD, shD, sD, hpcD, hntD, hnpD, hx2D, hx3D, hx4D, hx8D, hx9D, himD, hspD, hpaD, hvbD⟩ :=
    c2_dispatch_stream rawCmd hinv
  have hpc2 : cD.pc = 0x6bc#32 := by
    rw [hpcD, c2_fin16_eq (by decide) hslot]
    rfl
  obtain ⟨hJ, hInv₁⟩ := cmd_noop_jmp_exec c2Cfg_ok 0x6bc (-1692) hpc2 hntD hnpD hx2D hx3D hx4D
    hx8D hx9D himD hph hspD hpaL hvbL hpaD hvbD (by decide) (by decide)
  have sAll := sD.trans (CoreStreamExec.of_coreIoExec hJ)
  rw [List.append_nil] at sAll
  exact ⟨_, shD, sAll, hInv₁⟩

/-- **Core 2 Slot 3 (`timer_stop`, `0x20 → 0x20`):** no-op preserving `MlKemCoreInv`. -/
theorem core2_slot3_ok {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {polyA vecBuf : List (BitVec 32)} {rawCmd : BitVec 32}
    (hinv : MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₀ sh₀ phase polyA vecBuf)
    (hslot : rawCmd.toNat % 16 = 3) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c2Cfg.cid c₀ sh₀ [.fifoPop c2Cfg.fifoId rawCmd] c₁ sh₁ ∧
      MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₁ sh₁ phase polyA vecBuf := by
  have ⟨_, _, _, _, _, _, _, _, _, hph, _, hpaL, hvbL, _, _⟩ := hinv
  obtain ⟨cD, shD, sD, hpcD, hntD, hnpD, hx2D, hx3D, hx4D, hx8D, hx9D, himD, hspD, hpaD, hvbD⟩ :=
    c2_dispatch_stream rawCmd hinv
  have hpc3 : cD.pc = 0x6c0#32 := by
    rw [hpcD, c2_fin16_eq (by decide) hslot]
    rfl
  obtain ⟨hJ, hInv₁⟩ := cmd_noop_jmp_exec c2Cfg_ok 0x6c0 (-1696) hpc3 hntD hnpD hx2D hx3D hx4D
    hx8D hx9D himD hph hspD hpaL hvbL hpaD hvbD (by decide) (by decide)
  have sAll := sD.trans (CoreStreamExec.of_coreIoExec hJ)
  rw [List.append_nil] at sAll
  exact ⟨_, shD, sAll, hInv₁⟩

/-- **Core 2 Slot 4 (`.L_cmd_cbd_ntt`, `0x20 → 0x20`):** pops `flag` + 32 CBD words, runs
`.L_cbd2_poly_a (mode=0)` + `.L_ntt_poly_a` + optional pin/add/enc12 for ANY `flag : BitVec 32`. -/
theorem core2_slot4_cbd_ntt_ok {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {flag rawCmd : BitVec 32} {cbdWords polyA vecBuf : List (BitVec 32)}
    (hinv : MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₀ sh₀ phase polyA vecBuf)
    (hslot : rawCmd.toNat % 16 = 4) (hwL : cbdWords.length = 32) :
    let pCbd := c12Cbd2ApplyWords 0#32 0 cbdWords polyA
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c2Cfg.cid c₀ sh₀
        (.fifoPop c2Cfg.fifoId rawCmd :: .fifoPop c2Cfg.fifoId flag ::
          cbdWords.map (BioIoOp.fifoPop c2Cfg.fifoId) ++ cbdDoneIo c2Cfg flag pCbd vecBuf)
        c₁ sh₁ ∧
      MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₁ sh₁ phase
        (cbdDonePolyA flag pCbd vecBuf) (cbdDoneVecBuf flag pCbd vecBuf) := by
  have ⟨_, _, _, _, _, _, _, _, _, hph, _, hpaL, hvbL, _, _⟩ := hinv
  obtain ⟨cD, shD, sD, hpcD, hntD, hnpD, hx2D, hx3D, hx4D, hx8D, hx9D, himD, hspD, hpaD, hvbD⟩ :=
    c2_dispatch_stream rawCmd hinv
  have hpc4 : cD.pc = c2CmdTarget ⟨4, by decide⟩ := by
    rw [hpcD, c2_fin16_eq (by decide) hslot]
  obtain ⟨c₁, sh₁, s4, hInv₁⟩ :=
    c2_cmd_cbd_ntt_exec hwL hpc4 hntD hnpD hx2D hx3D hx4D hx8D hx9D himD hph hspD hpaL hvbL
      hpaD hvbD
  have sAll := sD.trans s4
  rw [List.singleton_append] at sAll
  exact ⟨c₁, sh₁, sAll, hInv₁⟩

private theorem c2_rot_chk_call1 :
    checkBioOpAt (imgHwChunks c2Cfg.img) c2Cfg.maxBytes
      0x71c (.JAL .x1 (.int64 (-1720))) 4 = true := by decide
private theorem c2_rot_chk_prep :
    checkBioBlock (imgHwChunks c2Cfg.img) c2Cfg.maxBytes
      [(0x720, .ADDI .x11 .x2 (.int64 576), 4),
       (0x724, .ADDI .x12 .x11 (.int64 512), 4)] = true := by decide
private theorem c2_rot_chk_lw :
    checkBioOpAt (imgHwChunks c2Cfg.img) c2Cfg.maxBytes
      (0x710 + c2Cfg.subrOff) (.LW .x10 ⟨.x11, .int64 0⟩) 4 = true := by decide
private theorem c2_rot_chk_push :
    checkBioIoAt (imgHwChunks c2Cfg.img) c2Cfg.maxBytes
      (0x714 + c2Cfg.subrOff) (.ADD (fifoReg c2Cfg.fifoId) .x0 .x10) 2 = true := by decide
private theorem c2_rot_chk_pop :
    checkBioIoAt (imgHwChunks c2Cfg.img) c2Cfg.maxBytes
      (0x716 + c2Cfg.subrOff) (.ADD .x10 .x0 (fifoReg c2Cfg.ringInId)) 2 = true := by decide
private theorem c2_rot_chk_loop :
    checkBioBlock (imgHwChunks c2Cfg.img) c2Cfg.maxBytes
      [(0x718 + c2Cfg.subrOff, .SW .x10 ⟨.x11, .int64 0⟩, 2),
       (0x71a + c2Cfg.subrOff, .ADDI .x11 .x11 (.int64 4), 2),
       (0x71c + c2Cfg.subrOff, .BNE .x11 .x12 (.int64 (-12)), 4)] = true := by decide
private theorem c2_rot_chk_call2 :
    checkBioOpAt (imgHwChunks c2Cfg.img) c2Cfg.maxBytes
      0x738 (.JAL .x1 (.int64 (-1748))) 4 = true := by decide
private theorem c2_rot_chk_jmp :
    checkBioOpAt (imgHwChunks c2Cfg.img) c2Cfg.maxBytes
      0x73c (.JAL .x0 (.int64 (-1820))) 4 = true := by decide

/-- **Core 2 Slot 5 (`.L_cmd_rotate_vec`, `0x20 → 0x20`):** executes 2-phase entry barrier,
128-word systolic depth-1 ring rotation (`VEC_BUF ↦ inWords`, pushing prior `vecBuf` to `FIFO2`
and popping `inWords` from `FIFO1`), 2-phase exit barrier (restoring `phase`), and returns to
`0x20`. -/
theorem core2_slot5_rotate_vec_ok {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {rawCmd : BitVec 32} {polyA vecBuf inWords : List (BitVec 32)}
    (hinv : MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₀ sh₀ phase polyA vecBuf)
    (hslot : rawCmd.toNat % 16 = 5) (hinL : inWords.length = 128) :
    let m1a : BitVec 32 := 1#32 <<< phase
    let m2a : BitVec 24 := 2#24 <<< phase
    let m4a : BitVec 32 := 4#32 <<< phase
    let m1b : BitVec 32 := 1#32 <<< (phase ^^^ 3)
    let m2b : BitVec 24 := 2#24 <<< (phase ^^^ 3)
    let m4b : BitVec 32 := 4#32 <<< (phase ^^^ 3)
    let ringOps := ((List.range 128).map fun j =>
      [BioIoOp.fifoPush c2Cfg.fifoId (vecBuf.getD j 0#32),
       BioIoOp.fifoPop c2Cfg.ringInId (inWords.getD j 0#32)]).flatten
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (agg1a agg4a agg1b agg4b : BitVec 32),
      CoreStreamExec c2Cfg.cid c₀ sh₀
        ([.fifoPop c2Cfg.fifoId rawCmd, .evWait m1a agg1a, .evSet m2a, .evWait m4a agg4a] ++
          ringOps ++ [.evWait m1b agg1b, .evSet m2b, .evWait m4b agg4b]) c₁ sh₁ ∧
      MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₁ sh₁ phase polyA inWords := by
  have ⟨_, _, _, _, _, _, _, _, _, hph, _, hpaL, hvbL, _, _⟩ := hinv
  have hph' : phase ^^^ 3 = 0 ∨ phase ^^^ 3 = 3 := by rcases hph with rfl | rfl <;> decide
  have hphBack : (phase ^^^ 3) ^^^ 3 = phase := by rcases hph with rfl | rfl <;> decide
  obtain ⟨cD, shD, sD, hpcD, hntD, hnpD, hx2D, hx3D, hx4D, hx8D, hx9D, himD, hspD, hpaD, hvbD⟩ :=
    c2_dispatch_stream rawCmd hinv
  have hpc5 : cD.pc = 0x71c#32 := by
    rw [hpcD, c2_fin16_eq (by decide) hslot]
    rfl
  let shB1 : BioSharedState :=
    { shD with fifos := emptyFifos, eventBits := 5#24 <<< phase, fifoEvents := {} }
  let cCall1 : BioCoreState := { cD with pc := 0x64#32, regs := cD.regs.set .x1 0x720#32 }
  have hCall1 :
      ∀ clks, clks.length = 1 → CoreIoExec c2Cfg.cid cD shB1 clks cCall1 shB1 [] [0x71c#32] :=
    coreIoExec_pureStep_at c2Cfg_ok 0x71c (.JAL .x1 (.int64 (-1720))) 4 hpc5 hntD hnpD himD
      c2_rot_chk_call1 (by
        dsimp only [evalBioOp]
        rw [hpc5, bioSetReg_x1]
        rfl)
  have hWait1a : ((1#32 <<< phase) &&& shB1.aggregatedEvents) ≠ 0#32 := by
    change ((1#32 <<< phase) &&& (evalFifoEventBits emptyFifos {} ++ (5#24 <<< phase))) ≠ 0#32
    rcases hph with rfl | rfl <;> decide
  have hWait4a : ((4#32 <<< phase) &&&
      ({ shB1 with eventBits := shB1.eventBits ||| (2#24 <<< phase) }).aggregatedEvents) ≠
      0#32 := by
    change ((4#32 <<< phase) &&&
      (evalFifoEventBits emptyFifos {} ++ ((5#24 <<< phase) ||| (2#24 <<< phase)))) ≠ 0#32
    rcases hph with rfl | rfl <;> decide
  obtain ⟨cB1, hBar1, hpcB1, hntB1, hnpB1, _, hx2B1, hx3B1, hx4B1, hx8B1, hx9B1, himB1,
    hspB1, hpaB1, hvbB1⟩ :=
    c2_do_barrier_exec (c₀ := cCall1) (sh₀ := shB1) rfl hntD hnpD hx2D himD hph
      ((bioReadWord32_of_imem_eq c2Cfg.cid rfl spInit (by decide)).trans hspD) hWait1a hWait4a
  have hpc720 : cB1.pc = 0x720#32 := by
    rw [hpcB1]
    dsimp only [cCall1, BioRegs.set]
    decide
  let shAfterB1 :=
    bioWriteWord32 c2Cfg.cid { shB1 with eventBits := shB1.eventBits ||| (2#24 <<< phase) }
      spInit (BitVec.ofNat 32 (phase ^^^ 3))
  let cP1 : BioCoreState :=
    { cB1 with pc := 0x724#32, regs := { cB1.regs with X11 := vecBufBase } }
  let cP2 : BioCoreState :=
    { cP1 with pc := 0x728#32, regs := { cP1.regs with X12 := 0x1000#32 } }
  have h512 : vecBufBase + (512 : Int64).toBitVec.setWidth 32 = 0x1000#32 := by decide
  have hpcP1 : (0x724#32 + 4#32) &&& ~~~1#32 = 0x728#32 := by decide
  have hPrepEv : evalBioBlockSafe c2Cfg.cid spInit.toNat
      [(0x720, .ADDI .x11 .x2 (.int64 576), 4), (0x724, .ADDI .x12 .x11 (.int64 512), 4)]
      cB1 shAfterB1 = some (cP2, shAfterB1) :=
    evalBioBlockSafe_cons (c₁ := cP1) (sh₁ := shAfterB1) hpc720 (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpc720, bioGetReg_x2, hx2B1, bioSetReg_x11]
      rfl) <|
    evalBioBlockSafe_cons (c₁ := cP2) (sh₁ := shAfterB1) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x11, show cP1.regs.X11 = vecBufBase from rfl,
        show cP1.pc = 0x724#32 from rfl, bioSetReg_x12, h512, hpcP1]
      rfl)
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hPrep, _, _, _⟩ :=
    coreIoExec_bioBlock c2Cfg_ok _ hntB1 hnpB1 himB1 c2_rot_chk_prep hPrepEv
  have hpaB1' : readBioWords c2Cfg.cid shAfterB1 polyABase 128 = polyA :=
    hpaB1.trans ((readBioWords_of_imem_eq c2Cfg.cid rfl polyABase 128 (by decide)).trans hpaD)
  have hvbB1' : readBioWords c2Cfg.cid shAfterB1 vecBufBase 128 = vecBuf :=
    hvbB1.trans ((readBioWords_of_imem_eq c2Cfg.cid rfl vecBufBase 128 (by decide)).trans hvbD)
  obtain ⟨cR, shR, sRing, _, hpcR, hntR, hnpR, hx2R, hx3R, hx4R, hx8R, hx9R, himR,
    hspR, hpaR, hvbR⟩ :=
    rotate_vec_loop_stream c2Cfg_ok 0 (by omega) (c₀ := cP2) (sh₀ := shAfterB1) rfl hntB1 hnpB1
      hx2B1 (by change vecBufBase = _; decide) rfl himB1 hvbL hinL hpaB1' hvbB1'
      c2_rot_chk_lw c2_rot_chk_push c2_rot_chk_pop c2_rot_chk_loop
  have hpc738 : cR.pc = 0x738#32 := hpcR (by omega)
  let shB2 : BioSharedState :=
    { shR with fifos := emptyFifos, eventBits := 5#24 <<< (phase ^^^ 3), fifoEvents := {} }
  let cCall2 : BioCoreState := { cR with pc := 0x64#32, regs := cR.regs.set .x1 0x73c#32 }
  have hCall2 :
      ∀ clks, clks.length = 1 → CoreIoExec c2Cfg.cid cR shB2 clks cCall2 shB2 [] [0x738#32] :=
    coreIoExec_pureStep_at c2Cfg_ok 0x738 (.JAL .x1 (.int64 (-1748))) 4 hpc738 hntR hnpR himR
      c2_rot_chk_call2 (by
        dsimp only [evalBioOp]
        rw [hpc738, bioSetReg_x1]
        rfl)
  have hWait1b : ((1#32 <<< (phase ^^^ 3)) &&& shB2.aggregatedEvents) ≠ 0#32 := by
    change ((1#32 <<< (phase ^^^ 3)) &&&
      (evalFifoEventBits emptyFifos {} ++ (5#24 <<< (phase ^^^ 3)))) ≠ 0#32
    rcases hph with rfl | rfl <;> decide
  have hWait4b : ((4#32 <<< (phase ^^^ 3)) &&&
      ({ shB2 with eventBits := shB2.eventBits ||| (2#24 <<< (phase ^^^ 3)) }).aggregatedEvents) ≠
      0#32 := by
    change ((4#32 <<< (phase ^^^ 3)) &&&
      (evalFifoEventBits emptyFifos {} ++
        ((5#24 <<< (phase ^^^ 3)) ||| (2#24 <<< (phase ^^^ 3))))) ≠ 0#32
    rcases hph with rfl | rfl <;> decide
  obtain ⟨cB2, hBar2, hpcB2, hntB2, hnpB2, _, hx2B2, hx3B2, hx4B2, hx8B2, hx9B2, himB2,
    hspB2, hpaB2, hvbB2⟩ :=
    c2_do_barrier_exec (c₀ := cCall2) (sh₀ := shB2) rfl hntR hnpR hx2R himR hph'
      ((bioReadWord32_of_imem_eq c2Cfg.cid rfl spInit (by decide)).trans (hspR.trans hspB1))
      hWait1b hWait4b
  have hpc73c : cB2.pc = 0x73c#32 := by
    rw [hpcB2]
    dsimp only [cCall2, BioRegs.set]
    decide
  let shFin :=
    bioWriteWord32 c2Cfg.cid
      { shB2 with eventBits := shB2.eventBits ||| (2#24 <<< (phase ^^^ 3)) }
      spInit (BitVec.ofNat 32 ((phase ^^^ 3) ^^^ 3))
  let cFin : BioCoreState := { cB2 with pc := 0x20#32 }
  have hJmp :
      ∀ clks, clks.length = 1 → CoreIoExec c2Cfg.cid cB2 shFin clks cFin shFin [] [0x73c#32] :=
    coreIoExec_pureStep_at c2Cfg_ok 0x73c (.JAL .x0 (.int64 (-1820))) 4 hpc73c hntB2 hnpB2 himB2
      c2_rot_chk_jmp (by
        dsimp only [evalBioOp]
        rw [hpc73c, bioSetReg_x0]
        rfl)
  have sAll := sD.trans
    (CoreStreamExec.env (sh₀ := shD) (sh₀' := shB1) rfl rfl
      ((CoreStreamExec.of_coreIoExec hCall1).trans
        ((CoreStreamExec.of_coreIoExec hBar1).trans
          ((CoreStreamExec.of_coreIoExec hPrep).trans
            (sRing.trans
              (CoreStreamExec.env (sh₀ := shR) (sh₀' := shB2) rfl rfl
                ((CoreStreamExec.of_coreIoExec hCall2).trans
                  ((CoreStreamExec.of_coreIoExec hBar2).trans
                    (CoreStreamExec.of_coreIoExec hJmp)))))))))
  simp only [List.nil_append, List.append_nil, List.cons_append, Nat.sub_zero, Nat.zero_add] at sAll
  rw [List.take_zero, List.drop_zero, List.nil_append] at hvbR
  have hspFin : bioReadWord32 c2Cfg.cid shFin spInit = BitVec.ofNat 32 phase :=
    hspB2.trans (congrArg (BitVec.ofNat 32) hphBack)
  dsimp only
  simp only [List.cons_append, List.nil_append]
  refine ⟨cFin, shFin, shB1.aggregatedEvents,
    ({ shB1 with eventBits := shB1.eventBits ||| (2#24 <<< phase) }).aggregatedEvents,
    shB2.aggregatedEvents,
    ({ shB2 with eventBits := shB2.eventBits ||| (2#24 <<< (phase ^^^ 3)) }).aggregatedEvents,
    sAll, rfl, hntB2, hnpB2, hx2B2,
    hx3B2.trans (hx3R.trans (hx3B1.trans hx3D)),
    hx4B2.trans (hx4R.trans (hx4B1.trans hx4D)),
    hx8B2.trans (hx8R.trans (hx8B1.trans hx8D)),
    hx9B2.trans (hx9R.trans (hx9B1.trans hx9D)),
    himB2, hph, hspFin, hpaL, hinL,
    hpaB2.trans ((readBioWords_of_imem_eq c2Cfg.cid rfl polyABase 128 (by decide)).trans hpaR),
    hvbB2.trans ((readBioWords_of_imem_eq c2Cfg.cid rfl vecBufBase 128 (by decide)).trans hvbR)⟩

/-- **Core 2 Slot 7 (`.L_cmd_samplentt_mac`):** `.L_sn_drain` stream theorem returning cleanly to
`.L_cmd_loop` (`0x20`) with `MlKemCoreInv`. -/
theorem core2_slot7_sn_drain_ok (rem : Nat) (hremLt : rem < 65536)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {words polyA vecBuf : List (BitVec 32)}
    (hpc : c₀.pc = BitVec.ofNat 32 (0x798 + 0x18))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c2RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get c2Cfg.cid) c2Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp0 : bioReadWord32 c2Cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hsp8 : bioReadWord32 c2Cfg.cid sh₀ (spInit + 8#32) = BitVec.ofNat 32 rem)
    (hwL : words.length = rem) (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords c2Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c2Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c2Cfg.cid c₀ sh₀ (words.map (.fifoPop c2Cfg.fifoId)) c₁ sh₁ ∧
      MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₁ sh₁ phase polyA vecBuf :=
  c2_sn_drain_stream rem hremLt hpc hnt hnp hx2 hx3 hx4 hx8 hx9 him hph hsp0 hsp8 hwL hpaL hvbL
    hpa hvb

/-- **Core 2 Slot 8 (`.L_cmd_basemul_mac`, `0x20 → 0x20`, raw SWAR mode):** pops `flag` + 128
SWAR words and updates `POLY_A` via `bmRawOutWord` (`bvBmPairProd_spec`), preserving
`MlKemCoreInv`. -/
theorem core2_slot8_basemul_raw_ok {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {rawCmd flag : BitVec 32} {words polyA vecBuf : List (BitVec 32)}
    (hinv : MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₀ sh₀ phase polyA vecBuf)
    (hslot : rawCmd.toNat % 16 = 8) (hRaw : flag &&& 2#32 = 0#32) (hwL : words.length = 128) :
    let polyOut := List.ofFn fun i : Fin 128 =>
      bmRawOutWord flag i.val (words[i.val]'(by omega))
        (vecBuf[i.val]'(by have := hinv.2.2.2.2.2.2.2.2.2.2.2.2.1; omega))
        (polyA[i.val]'(by have := hinv.2.2.2.2.2.2.2.2.2.2.2.1; omega))
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c2Cfg.cid c₀ sh₀
        ([.fifoPop c2Cfg.fifoId rawCmd, .fifoPop c2Cfg.fifoId flag] ++
          words.map (.fifoPop c2Cfg.fifoId)) c₁ sh₁ ∧
      MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₁ sh₁ phase polyOut vecBuf := by
  have ⟨_, _, _, _, _, _, _, _, _, hph, _, hpaL, hvbL, _, _⟩ := hinv
  obtain ⟨cD, shD, sD, hpcD, hntD, hnpD, hx2D, hx3D, hx4D, hx8D, hx9D, himD, hspD, hpaD, hvbD⟩ :=
    c2_dispatch_stream rawCmd hinv
  have hpc8 : cD.pc = c2CmdTarget ⟨8, by decide⟩ := by
    rw [hpcD, c2_fin16_eq (by decide) hslot]
  obtain ⟨c₁, sh₁, s8, hInv₁⟩ :=
    c2_cmd_basemul_raw_exec hRaw hpc8 hntD hnpD hx2D hx3D hx4D hx8D hx9D himD hph hspD
      hwL hpaL hvbL hpaD hvbD
  have sAll := sD.trans s8
  simp only [List.cons_append, List.nil_append] at sAll ⊢
  exact ⟨c₁, sh₁, sAll, hInv₁⟩

/-- **Core 2 Slot 9 (`.L_cmd_unscale_to_vec`, `0x20 → 0x20`):** unscales all 128 SWAR pairs of
`POLY_A` by `Z_UNSCALE_44096 = 0x97f44fac` into `VEC_BUF`, preserving `MlKemCoreInv`. -/
theorem core2_slot9_unscale_to_vec_ok {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {rawCmd : BitVec 32} {polyA vecBuf : List (BitVec 32)}
    (hinv : MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₀ sh₀ phase polyA vecBuf)
    (hslot : rawCmd.toNat % 16 = 9) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c2Cfg.cid c₀ sh₀ [.fifoPop c2Cfg.fifoId rawCmd] c₁ sh₁ ∧
      MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₁ sh₁ phase polyA
        (polyA.map (fun w => bvSwarPl w 0x97f44fac#32)) := by
  have ⟨_, _, _, _, _, _, _, _, _, hph, _, hpaL, hvbL, _, _⟩ := hinv
  obtain ⟨cD, shD, sD, hpcD, hntD, hnpD, hx2D, hx3D, hx4D, hx8D, hx9D, himD, hspD, hpaD, hvbD⟩ :=
    c2_dispatch_stream rawCmd hinv
  have hpc9 : cD.pc = c2CmdTarget ⟨9, by decide⟩ := by
    rw [hpcD, c2_fin16_eq (by decide) hslot]
  obtain ⟨c₁, sh₁, _, h9, hInv₁⟩ :=
    c2_cmd_unscale_to_vec_exec hpc9 hntD hnpD hx2D hx3D hx4D hx8D hx9D himD hph hspD hpaL hvbL
      hpaD hvbD
  have sAll := sD.trans (CoreStreamExec.of_coreIoExec h9)
  rw [List.append_nil] at sAll
  exact ⟨c₁, sh₁, sAll, hInv₁⟩

/-- **Core 2 Slot 10 (`.L_cmd_intt_cbd_comp`, `0x20 → 0x20`, `d ∈ {4, 10}`, push mode):**
runs `.L_intt_1c` → `.L_cbd2_poly_a (mode=1)` → `.L_comp_pack`, preserving `MlKemCoreInv`. -/
theorem core2_slot10_intt_cbd_comp_ok {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase d : Nat}
    {rawCmd : BitVec 32} {cbdWords polyA vecBuf : List (BitVec 32)}
    (hinv : MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₀ sh₀ phase polyA vecBuf)
    (hslot : rawCmd.toNat % 16 = 10) (hd : d = 4 ∨ d = 10) (hwL : cbdWords.length = 32) :
    let pOut := cmd10PolyA cbdWords polyA
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c2Cfg.cid c₀ sh₀
        (.fifoPop c2Cfg.fifoId rawCmd :: .fifoPop c2Cfg.fifoId (BitVec.ofNat 32 d) ::
          cbdWords.map (BioIoOp.fifoPop c2Cfg.fifoId) ++
          (compPackWords d pOut).map (BioIoOp.fifoPush c2Cfg.fifoId) ++
          [.evWait c2Cfg.waitMask 0xff000000#32]) c₁ sh₁ ∧
      MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₁ sh₁ phase pOut vecBuf := by
  have ⟨_, _, _, _, _, _, _, _, _, hph, _, hpaL, hvbL, _, _⟩ := hinv
  obtain ⟨cD, shD, sD, hpcD, hntD, hnpD, hx2D, hx3D, hx4D, hx8D, hx9D, himD, hspD, hpaD, hvbD⟩ :=
    c2_dispatch_stream rawCmd hinv
  have hpc10 : cD.pc = c2CmdTarget ⟨10, by decide⟩ := by
    rw [hpcD, c2_fin16_eq (by decide) hslot]
  obtain ⟨c₁, sh₁, s10, hInv₁⟩ :=
    c2_cmd_intt_cbd_comp_exec hd hwL hpc10 hntD hnpD hx2D hx3D hx4D hx8D hx9D himD hph hspD
      hpaL hvbL hpaD hvbD
  have sAll := sD.trans s10
  simp only [List.cons_append, List.nil_append, List.append_assoc] at sAll ⊢
  exact ⟨c₁, sh₁, sAll, hInv₁⟩

/-- **Core 2 Slot 11 (`.L_cmd_ring_sum_intt3`, forward mode per-word step):**
pops `wIn` from `FIFO1` and forwards it to `FIFO2`. -/
theorem core2_slot11_ring_sum_fwd_iter_ok {c₀ : BioCoreState} {sh₀ : BioSharedState} {k : Nat}
    {polyA vecBuf : List (BitVec 32)} {wIn : BitVec 32} {restIn : List (BitVec 32)}
    (hk : k < 128) (hpc : c₀.pc = 0x8c8#32)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx11 : c₀.regs.X11 = polyABase + BitVec.ofNat 32 (4 * k))
    (hx12 : c₀.regs.X12 = vecBufBase)
    (him : ImemMatchesImage (sh₀.imems.get c2Cfg.cid) c2Cfg.img)
    (hpa : readBioWords c2Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c2Cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hentIn : (sh₀.fifos.get c2Cfg.ringInId).entries = wIn :: restIn)
    (hwOut : (sh₀.fifos.get c2Cfg.fifoId).writable = true) :
    let shPop :=
      { sh₀ with fifos := sh₀.fifos.set c2Cfg.ringInId (sh₀.fifos.get c2Cfg.ringInId).pop.2 }
    let sh₁ :=
      { shPop with fifos := shPop.fifos.set c2Cfg.fifoId ((shPop.fifos.get c2Cfg.fifoId).push wIn) }
    let nextPc : BitVec 32 := if k + 1 < 128 then 0x8c8#32 else 0x8d4#32
    ∃ c₁ : BioCoreState,
      (∀ clks : List (BitVec 30), clks.length = 4 →
        CoreIoExec c2Cfg.cid c₀ sh₀ clks c₁ sh₁
          [.fifoPop c2Cfg.ringInId wIn, .fifoPush c2Cfg.fifoId wIn]
          [0x8c8#32, 0x8cc#32, 0x8ce#32, 0x8d0#32]) ∧
      c₁.pc = nextPc ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X11 = polyABase + BitVec.ofNat 32 (4 * (k + 1)) ∧
      c₁.regs.X12 = vecBufBase ∧ ImemMatchesImage (sh₁.imems.get c2Cfg.cid) c2Cfg.img ∧
      bioReadWord32 c2Cfg.cid sh₁ spInit = bioReadWord32 c2Cfg.cid sh₀ spInit ∧
      readBioWords c2Cfg.cid sh₁ polyABase 128 = polyA ∧
      readBioWords c2Cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  obtain ⟨c₁, hIter, hpc₁, hnt₁, hnp₁, hx2₁, _, _, _, _, hx11₁, hx12₁, him₁, hsp₁, hpa₁, hvb₁⟩ :=
    c2_ring_sum_fwd_iter_exec hk hpc hnt hnp hx2 hx11 hx12 him hpa hvb hentIn hwOut
  exact ⟨c₁, hIter, hpc₁, hnt₁, hnp₁, hx2₁, hx11₁, hx12₁, him₁, hsp₁, hpa₁, hvb₁⟩

/-- **Core 2 Slot 11 (`.L_cmd_ring_sum_intt3`, adder mode per-word step):**
pops `wIn` from `FIFO1`, adds `POLY_A[k]`, and pushes `wIn + POLY_A[k]` to `FIFO2`. -/
theorem core2_slot11_ring_sum_add_iter_ok {c₀ : BioCoreState} {sh₀ : BioSharedState} {k : Nat}
    {polyA vecBuf : List (BitVec 32)} {wIn : BitVec 32} {restIn : List (BitVec 32)}
    (hk : k < 128) (hpc : c₀.pc = 0x8dc#32)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx11 : c₀.regs.X11 = polyABase + BitVec.ofNat 32 (4 * k))
    (hx12 : c₀.regs.X12 = vecBufBase)
    (him : ImemMatchesImage (sh₀.imems.get c2Cfg.cid) c2Cfg.img)
    (hpaL : polyA.length = 128)
    (hpa : readBioWords c2Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c2Cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hentIn : (sh₀.fifos.get c2Cfg.ringInId).entries = wIn :: restIn)
    (hwOut : (sh₀.fifos.get c2Cfg.fifoId).writable = true) :
    let wSum := wIn + polyA[k]'(by omega)
    let shPop :=
      { sh₀ with fifos := sh₀.fifos.set c2Cfg.ringInId (sh₀.fifos.get c2Cfg.ringInId).pop.2 }
    let sh₁ :=
      { shPop with fifos :=
          shPop.fifos.set c2Cfg.fifoId ((shPop.fifos.get c2Cfg.fifoId).push wSum) }
    let nextPc : BitVec 32 := if k + 1 < 128 then 0x8dc#32 else 0x8ec#32
    ∃ c₁ : BioCoreState,
      (∀ clks : List (BitVec 30), clks.length = 6 →
        CoreIoExec c2Cfg.cid c₀ sh₀ clks c₁ sh₁
          [.fifoPop c2Cfg.ringInId wIn, .fifoPush c2Cfg.fifoId wSum]
          [0x8dc#32, 0x8e0#32, 0x8e2#32, 0x8e4#32, 0x8e6#32, 0x8e8#32]) ∧
      c₁.pc = nextPc ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X11 = polyABase + BitVec.ofNat 32 (4 * (k + 1)) ∧
      c₁.regs.X12 = vecBufBase ∧ ImemMatchesImage (sh₁.imems.get c2Cfg.cid) c2Cfg.img ∧
      bioReadWord32 c2Cfg.cid sh₁ spInit = bioReadWord32 c2Cfg.cid sh₀ spInit ∧
      readBioWords c2Cfg.cid sh₁ polyABase 128 = polyA ∧
      readBioWords c2Cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  obtain ⟨c₁, hIter, hpc₁, hnt₁, hnp₁, hx2₁, _, _, _, _, hx11₁, hx12₁, him₁, hsp₁, hpa₁, hvb₁⟩ :=
    c2_ring_sum_add_iter_exec hk hpc hnt hnp hx2 hx11 hx12 him hpaL hpa hvb hentIn hwOut
  exact ⟨c₁, hIter, hpc₁, hnt₁, hnp₁, hx2₁, hx11₁, hx12₁, him₁, hsp₁, hpa₁, hvb₁⟩

/-- **Core 2 Slot 12 (`v_finalize`, `0x20 → 0x20`):** no-op preserving `MlKemCoreInv`. -/
theorem core2_slot12_ok {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {polyA vecBuf : List (BitVec 32)} {rawCmd : BitVec 32}
    (hinv : MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₀ sh₀ phase polyA vecBuf)
    (hslot : rawCmd.toNat % 16 = 12) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c2Cfg.cid c₀ sh₀ [.fifoPop c2Cfg.fifoId rawCmd] c₁ sh₁ ∧
      MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₁ sh₁ phase polyA vecBuf := by
  have ⟨_, _, _, _, _, _, _, _, _, hph, _, hpaL, hvbL, _, _⟩ := hinv
  obtain ⟨cD, shD, sD, hpcD, hntD, hnpD, hx2D, hx3D, hx4D, hx8D, hx9D, himD, hspD, hpaD, hvbD⟩ :=
    c2_dispatch_stream rawCmd hinv
  have hpc12 : cD.pc = 0x8f4#32 := by
    rw [hpcD, c2_fin16_eq (by decide) hslot]
    rfl
  obtain ⟨hJ, hInv₁⟩ := cmd_noop_jmp_exec c2Cfg_ok 0x8f4 (-2260) hpc12 hntD hnpD hx2D hx3D hx4D
    hx8D hx9D himD hph hspD hpaL hvbL hpaD hvbD (by decide) (by decide)
  have sAll := sD.trans (CoreStreamExec.of_coreIoExec hJ)
  rw [List.append_nil] at sAll
  exact ⟨_, shD, sAll, hInv₁⟩

/-- **Core 2 Slot 13 (`.L_cmd_dec12_check`, `0x20 → 0x20`):** exact FIPS 203 canonical range
check (`errFlag = 0#32 ↔ ∀ c ∈ dec12All256 words, c.toNat < 3329`), preserving `MlKemCoreInv`. -/
theorem core2_slot13_dec12_check_ok {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {rawCmd : BitVec 32} {words polyA vecBuf : List (BitVec 32)}
    (hinv : MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₀ sh₀ phase polyA vecBuf)
    (hslot : rawCmd.toNat % 16 = 13) (hwL : words.length = 96) :
    let valid := (dec12All256 words).all (fun c => decide (c.toNat < mlkemQ))
    let errFlag : BitVec 32 := if valid then 0#32 else 1#32
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c2Cfg.cid c₀ sh₀
        (.fifoPop c2Cfg.fifoId rawCmd :: words.map (.fifoPop c2Cfg.fifoId) ++
          [.fifoPush c2Cfg.fifoId errFlag, .evWait c2Cfg.waitMask 0xff000000#32]) c₁ sh₁ ∧
      (errFlag = 0#32 ↔ ∀ c ∈ dec12All256 words, c.toNat < mlkemQ) ∧
      MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₁ sh₁ phase (dec12AllSwar words) vecBuf := by
  have ⟨_, _, _, _, _, _, _, _, _, hph, _, hpaL, hvbL, _, _⟩ := hinv
  obtain ⟨cD, shD, sD, hpcD, hntD, hnpD, hx2D, hx3D, hx4D, hx8D, hx9D, himD, hspD, hpaD, hvbD⟩ :=
    c2_dispatch_stream rawCmd hinv
  have hpc13 : cD.pc = c2CmdTarget ⟨13, by decide⟩ := by
    rw [hpcD, c2_fin16_eq (by decide) hslot]
  obtain ⟨c₁, sh₁, s13, hIff, hInv₁⟩ :=
    c2_cmd_dec12_check_exec hpc13 hntD hnpD hx2D hx3D hx4D hx8D hx9D himD hph hspD hwL hpaL hvbL
      hpaD hvbD
  have sAll := sD.trans s13
  rw [List.singleton_append] at sAll
  exact ⟨c₁, sh₁, sAll, hIff, hInv₁⟩

/-- **Core 2 Slot 14 (`.L_cmd_decomp_du_ntt_pin`, `0x20 → 0x20`):** streams `d = 10`
decompressed words, runs forward NTT, and pins the result into `VEC_BUF`, preserving
`MlKemCoreInv`. -/
theorem core2_slot14_decomp_du_ntt_pin_ok {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {rawCmd : BitVec 32} {words polyA vecBuf : List (BitVec 32)}
    (hinv : MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₀ sh₀ phase polyA vecBuf)
    (hslot : rawCmd.toNat % 16 = 14) (hwsLen : 32 * words.length ≥ 2560) :
    let res := decompRun 10 0 256 0#32 0 words polyA
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c2Cfg.cid c₀ sh₀
        (.fifoPop c2Cfg.fifoId rawCmd :: res.2.map (BioIoOp.fifoPop c2Cfg.fifoId)) c₁ sh₁ ∧
      MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₁ sh₁ phase
        (fwNttPolyA res.1) (fwNttPolyA res.1) := by
  have ⟨_, _, _, _, _, _, _, _, _, hph, _, hpaL, hvbL, _, _⟩ := hinv
  obtain ⟨cD, shD, sD, hpcD, hntD, hnpD, hx2D, hx3D, hx4D, hx8D, hx9D, himD, hspD, hpaD, hvbD⟩ :=
    c2_dispatch_stream rawCmd hinv
  have hpc14 : cD.pc = c2CmdTarget ⟨14, by decide⟩ := by
    rw [hpcD, c2_fin16_eq (by decide) hslot]
  obtain ⟨c₁, sh₁, s14, hInv₁⟩ :=
    c2_cmd_decomp_du_ntt_pin_exec hwsLen hpc14 hntD hnpD hx2D hx3D hx4D hx8D hx9D himD hph hspD
      hpaL hvbL hpaD hvbD
  have sAll := sD.trans s14
  rw [List.singleton_append] at sAll
  exact ⟨c₁, sh₁, sAll, hInv₁⟩

/-! ## 5. Core 2 Verified Cryptographic Subroutines (Zero Kraken TCB) -/

/-- Core 2 pure `CoreIoExec` forward radix-8 `3+3+1` NTT (`.L_ntt_poly_a`, `0x300 → ra`). -/
theorem core2_ntt_poly_a_ok {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {polyA vecBuf : List (BitVec 32)}
    (hpc : c₀.pc = 0x300#32) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c2RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get c2Cfg.cid) c2Cfg.img)
    (hpaL : polyA.length = 128)
    (hpa : readBioWords c2Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c2Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (pcs : List (BitVec 32)) (nSteps : Nat),
      (∀ clks : List (BitVec 30), clks.length = nSteps →
        CoreIoExec c2Cfg.cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      c₁.pc = c₀.regs.X1 &&& ~~~1#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = c2RodataBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get c2Cfg.cid) c2Cfg.img ∧
      readBioWords c2Cfg.cid sh₁ polyABase 128 = fwNttPolyA polyA ∧
      readBioWords c2Cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  obtain ⟨c₁, sh₁, pcs, n, hE, hpc₁, hnt₁, hnp₁, hx2₁, hx3₁, hx4₁, hx8₁, hx9₁, him₁, _, _,
    hpa₁, hvb₁⟩ :=
    c2_ntt_poly_a_exec hpc hnt hnp hx2 hx3 hx4 hx8 hx9 him hpaL hpa hvb
  exact ⟨c₁, sh₁, pcs, n, hE, hpc₁, hnt₁, hnp₁, hx2₁, hx3₁, hx4₁, hx8₁, hx9₁, him₁, hpa₁, hvb₁⟩

/-- Core 2 pure `CoreIoExec` inverse NTT (`.L_intt_1c`, `0x450 → ra`). -/
theorem core2_intt_1c_ok {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {polyA vecBuf : List (BitVec 32)}
    (hpc : c₀.pc = 0x450#32) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c2RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get c2Cfg.cid) c2Cfg.img)
    (hpaL : polyA.length = 128)
    (hpa : readBioWords c2Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c2Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (pcs : List (BitVec 32)) (nSteps : Nat),
      (∀ clks : List (BitVec 30), clks.length = nSteps →
        CoreIoExec c2Cfg.cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      c₁.pc = c₀.regs.X1 &&& ~~~1#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = c2RodataBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get c2Cfg.cid) c2Cfg.img ∧
      readBioWords c2Cfg.cid sh₁ polyABase 128 = fwInttPolyA polyA ∧
      readBioWords c2Cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  obtain ⟨c₁, sh₁, pcs, n, hE, hpc₁, hnt₁, hnp₁, hx2₁, hx3₁, hx4₁, hx8₁, hx9₁, him₁, _, _,
    hpa₁, hvb₁⟩ :=
    c2_intt_1c_exec hpc hnt hnp hx2 hx3 hx4 hx8 hx9 him hpaL hpa hvb
  exact ⟨c₁, sh₁, pcs, n, hE, hpc₁, hnt₁, hnp₁, hx2₁, hx3₁, hx4₁, hx8₁, hx9₁, him₁, hpa₁, hvb₁⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
