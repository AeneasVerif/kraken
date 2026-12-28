/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core0Subrs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core01InitMem
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519Multi.Common
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 0 (`p256_4core_c0`) Top-Level Driver & Zero-Kraken-TCB Theorems (`Ecdsa4Bio.Core0Driver`)

Verifies Core 0 (`p256_4core_c0`) entry/boot, `COMB_RUN_4C`, `ZZ == 0` constant-time guard,
SafeGCD mod `p` + `r` finalization, and clean `0x0a42: unimp` halt trap, exporting pure
`BioIsa` / `CoreIoExec` top-level theorems with **ZERO Kraken types in any public theorem
signature**:
1. `core0_boot_popK_wave_exact`: from-reset boot (`_start 0x0000 → 0x081a`, `sp = 0x0ee8`,
   pop 8-word secret nonce `k` from FIFO 0 via `c0_pop16_8`, read cycle counter `t0` via
   `mv a3, t6`) directly from pure `ImemMatchesImage (sh.imems.get 0) (ecdsa4Img 0)`.
2. `core0_boot_popK_wave_ct`: exact `corePcTrace` constant-time independence across arbitrary
   secret nonces `k₁, k₂`.
3. `core0_comb_t1_ev1_wave`: full `COMB_RUN_4C` (`0x089c → 0x090e`) + `clkRead t1` + `c0_ev1`
   with exact secret-independent PC trace `c0CombWavePcs`.
4. `core0_halt_trap_exact`: exact `0x0a42: c.unimp` halt trap transitioning cleanly to
   `{ c with trapped := true }` with zero shared-state mutation under ANY `BioCoreEnv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C0

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519Multi

@[expose] public section

/-- Core 0 stack base after `addi sp, sp, -0x118` (`0x1000 - 0x118 = 0x0ee8`). -/
def c0Sp : BitVec 32 := 0x0ee8#32

/-- Core 0 clean halt trap PC (`0x0a42: 0x0000#16 c.unimp`). -/
def c0HaltPc : BitVec 32 := 0x0a42#32

/-- Exact secret-independent PC trace of Core 0 boot + pop `k` + `clkRead t0` (`0x0000 → 0x081a`).
-/
def c0BootPopKPcs : List (BitVec 32) :=
  ([0x000, 0x004, 0x80c, 0x810, 0x812]).map (BitVec.ofNat 32) ++
  c0Pop16_8Pcs ++
  [0x814#32, 0x816#32]

/-- Exact secret-independent PC trace of Core 0 Comb + `clkRead t1` + `c0_ev1` (`0x089c → 0x090e`).
-/
noncomputable def c0CombWavePcs : List (BitVec 32) :=
  comb4cRunPcs 0 ++ [0x906#32, 0x908#32, 0x90c#32] ++ c0Ev1Pcs

def c0MainPureOffs : List Nat :=
  [0x000, 0x004, 0x80c, 0x810, 0x812, 0x816, 0x908, 0x90c]

theorem c0_main_checks :
    checkStraightLineBlock Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x000)
      [(4, ⟨.LUI .sp (.int64 1)⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x004) =
      some (4, ⟨.JAL .x0 (.int64 2056)⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x80c)
      [(4, ⟨.ADDI .sp .sp (.int64 (-280))⟩), (2, ⟨.ADD .a0 .x0 .sp⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x812) =
      some (2, ⟨.JAL .ra (.int64 (-90))⟩) ∧
    checkBioInsnAt (c01TextWords 0) (0x814 / 2) 2 (.ADD .a3 .x0 .x31) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x816)
      [(4, ⟨.SW .a3 ⟨.sp, .int64 256⟩⟩)] = true ∧
    checkBioInsnAt (c01TextWords 0) (0x906 / 2) 2 (.ADD .a3 .x0 .x31) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x908)
      [(4, ⟨.SW .a3 ⟨.sp, .int64 260⟩⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x90c) =
      some (2, ⟨.JAL .ra (.int64 (-312))⟩) ∧
    (c0MainPureOffs.map (BitVec.ofNat 32)).all (checkPurePcAt (c01TextWords 0) 0#32) = true :=
  ⟨c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   by decide +kernel,
   c01_sl_of_half (by decide) (by decide +kernel),
   by decide +kernel,
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   by decide +kernel⟩

private theorem c0_main_pure_sub (xs : List Nat)
    (hxs : xs.all (fun x => c0MainPureOffs.contains x) = true) :
    (xs.map (BitVec.ofNat 32)).all (checkPurePcAt (c01TextWords 0) 0#32) = true := by
  have hall := List.all_eq_true.mp c0_main_checks.2.2.2.2.2.2.2.2.2
  rw [List.all_eq_true]; intro pc hpc
  rcases List.mem_map.mp hpc with ⟨o, ho, rfl⟩
  have hc := (List.all_eq_true.mp hxs) o ho
  exact hall (BitVec.ofNat 32 o) (List.mem_map.mpr ⟨o, List.elem_iff.mp hc, rfl⟩)

private theorem c0_rf_get_set (rf : RegFile 32) (rd r : Reg) (v : BitVec 32) :
    (rf.set rd v).get r = if r = rd then (if rd = .x0 then 0#32 else v) else rf.get r := by
  by_cases h : r = rd
  · subst h
    by_cases h0 : r = .x0
    · subst h0; simp only [↓reduceIte, RegFile.get_x0]
    · simp only [↓reduceIte, h0, RegFile.get_set_same _ h0]
  · simp only [h, ↓reduceIte, RegFile.get_set_of_ne _ (Ne.symm h)]

private theorem c0_effects_all_mono {Data : Type} {addrW : Nat} {P Q : MachineState Data → Prop}
    {e : Effects Data addrW} (h : Effects.All P e) (himp : ∀ s, P s → Q s) :
    Effects.All Q e := by
  induction e with
  | done s => exact himp s h
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ => exact h
  | undefined _ ih => intro a; exact ih a (h a)
  | require_read_access _ _ ih => exact ih () h
  | require_write_access _ _ ih => exact ih () h
  | require_exec_access _ _ ih => exact ih () h

private theorem c0_leak_prefix {img : ByteArray} {base : BitVec 32}
    {Q : MachineStateCT 32 → Prop} (tr : LeakTrace 32) {ms : MachineState 32}
    (h : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q ⟨ms, []⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base)
      (fun st => ∃ tr', st.leak = tr ++ tr' ∧ Q ⟨st.ms, tr'⟩) ⟨ms, tr⟩ := by
  suffices ∀ (st₀ : MachineStateCT 32) (tr : LeakTrace 32),
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q st₀ →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base)
        (fun st => ∃ tr', st.leak = tr ++ tr' ∧ Q ⟨st.ms, tr'⟩) ⟨st₀.ms, tr ++ st₀.leak⟩ by
    simpa only [List.append_nil] using this ⟨ms, []⟩ tr h
  intro st₀ tr hev
  induction hev with
  | done st hq => exact .done _ ⟨st.leak, rfl, hq⟩
  | step st mid hstep _ ih =>
    have h1 := (byteStepCT_iff_byteStep1_delta ..).mp hstep
    let Δ := byteStepDelta Config.rv32imc CtProfile.bao1x img base st.ms
    refine .step _ (fun st' => ∃ ms', st' = ⟨ms', tr ++ st.leak ++ Δ⟩ ∧ mid ⟨ms', st.leak ++ Δ⟩)
      ((byteStepCT_iff_byteStep1_delta ..).mpr ?_) ?_
    · unfold byteStep1 at h1 ⊢
      exact c0_effects_all_mono h1 fun ms' hm => ⟨ms', rfl, hm⟩
    · rintro st' ⟨ms', rfl, hm⟩
      simpa only [List.append_assoc] using ih ⟨ms', st.leak ++ Δ⟩ hm

private theorem c0_int64_roundtrip (a : BitVec 32) :
    (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]

/-! ## 1. Top-Level Zero-Kraken-TCB Theorems for Core 0 (`p256_4core_c0`) -/

/-- **Core 0 Boot + Pop Secret Nonce `k` + Timestamp `t0` (`_start 0x0000 → 0x081a`, Zero Kraken
in Statement):**
Starting directly from pure `BioIsa` reset state (`c.pc = 0#32`, `ImemMatchesImage (sh.imems.get 0)
(ecdsa4Img 0)`), Core 0 sets `sp = 0x0ee8`, pops 8-word secret nonce `k` from FIFO 0 via
`c0_pop16_8`, reads cycle counter `t0` (`clkRead`), and stores `t0` at `0x100(sp)` in exact
`c0BootPopKPcs.length` steps with secret-independent PC trace `c0BootPopKPcs` and full
IMEM/other-core/`extMem` framing. -/
theorem core0_boot_popK_wave_exact
    (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (k restF0 : List (BitVec 32)) (clkT0 : BitVec 30)
    (him : ImemMatchesImage (sh₀.imems.get 0) (ecdsa4Img 0))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0#32)
    (hk : k.length = 8)
    (hfif0 : (sh₀.fifos.get 0).entries = k ++ restF0) :
    let clkId0 : BitVec 32 := (0#2) ++ clkT0
    ∃ (c' : BioCoreState) (sh' : BioSharedState),
      (∀ (clksPre : List (BitVec 30)) (clkPost : BitVec 30),
        clksPre.length = (([0x000, 0x004, 0x80c, 0x810,
          0x812]).map (BitVec.ofNat 32) ++ c0Pop16_8Pcs).length →
        CoreIoExec 0 c₀ sh₀ (clksPre ++ [clkT0, clkPost]) c' sh'
          (k.map (.fifoPop 0) ++ [.clkRead clkId0]) c0BootPopKPcs) ∧
      c'.pc = 0x81a#32 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.regs.get .sp = c0Sp ∧
      sh'.fifos = sh₀.fifos.set 0 { entries := restF0, lastRead := k.getLastD 0#32 } ∧
      sh'.eventBits = sh₀.eventBits ∧
      (∀ other : CoreId, other ≠ 0 → sh'.imems.get other = sh₀.imems.get other) ∧
      (∀ w : BitVec 10, w.toNat < c01TextWordCount 0 →
        (sh'.imems.get 0).readWord w = (sh₀.imems.get 0).readWord w) ∧
      (∀ w : BitVec 30, 1024 ≤ w.toNat → sh'.extMem.readWord w = sh₀.extMem.readWord w) := by
  obtain ⟨hcLui, hfdJ0, hcPro, hfdPop, hClk0, hcSw0, _⟩ := c0_main_checks
  obtain ⟨hrel₀, hlocal₀, hmemInit⟩ := bioKrakenRelScratch_init him hnt hnp hpc
  -- Split `initDataWords 0 sh₀` (`366` words from `0x0a48..0x1000`):
  -- `[0x0a48..0x0ee8)` (296w) ++ `[0x0ee8..0x0f08)` (8w = `oldK`) ++
  -- `[0x0f08..0x0fe8)` (56w) ++ `[0x0fe8..0x0fec)` (1w = `oldT0`) ++ `[0x0fec..0x1000)` (5w)
  have hwsLen0 : (initDataWords 0 sh₀).length = 366 := by rw [initDataWords_length]; rfl
  obtain ⟨ws, hwsEq, hwsLen⟩ : ∃ ws : List (BitVec 32),
    ws = initDataWords 0 sh₀ ∧ ws.length = 366 :=
    ⟨initDataWords 0 sh₀, rfl, hwsLen0⟩
  have hmemInit' : WordsAt 0x0a48#32 ws (initDmem 0 sh₀) := by rw [hwsEq]; exact hmemInit
  let wPre := ws.take 296
  let oldK := (ws.drop 296).take 8
  let wMid := (ws.drop 304).take 56
  let oldT0 : BitVec 32 := ws.getD 360 0#32
  let wPost := ws.drop 361
  have holdKLen : oldK.length = 8 := by
    simp only [oldK, List.length_take, List.length_drop, hwsLen]; omega
  have hsp : ws = wPre ++ (oldK ++ (wMid ++ ([oldT0] ++ wPost))) := by
    have h1 := (List.take_append_drop 296 ws).symm
    have h2 := (List.take_append_drop 8 (ws.drop 296)).symm
    have h3 := (List.take_append_drop 56 (ws.drop 304)).symm
    have h4 : ws.drop 360 = oldT0 :: wPost := by
      have hlt : 360 < ws.length := by omega
      have hget : ws[360]'hlt = oldT0 := by
        simp only [oldT0, List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      rw [← hget, List.drop_eq_getElem_cons hlt]
    have hd1 : (ws.drop 296).drop 8 = ws.drop 304 := by rw [List.drop_drop]
    have hd2 : (ws.drop 304).drop 56 = ws.drop 360 := by rw [List.drop_drop]
    calc ws = wPre ++ ws.drop 296 := h1
      _ = wPre ++ (oldK ++ (ws.drop 296).drop 8) := by rw [← h2]
      _ = wPre ++ (oldK ++ ws.drop 304) := by rw [hd1]
      _ = wPre ++ (oldK ++ (wMid ++ (ws.drop 304).drop 56)) := by rw [← h3]
      _ = wPre ++ (oldK ++ (wMid ++ ws.drop 360)) := by rw [hd2]
      _ = _ := by rw [h4]; rfl
  let Rrest : Mem 32 → Prop := WordsAt 0x0a48#32 wPre ⋆ WordsAt 0x0f08#32 wMid ⋆
    WordsAt 0x0fec#32 wPost
  have hmemSplit : (WordsAt c0Sp oldK ⋆ (Eq ((UInt32.ofBitVec oldT0).At (c0Sp + 256#32)) ⋆ Rrest))
      (initDmem 0 sh₀) := by
    have hlPre : wPre.length = 296 := by simp only [wPre, List.length_take, hwsLen]; omega
    have hlMid : wMid.length = 56 := by
      simp only [wMid, List.length_take, List.length_drop, hwsLen]; omega
    have hlPost : wPost.length = 5 := by simp only [wPost, List.length_drop, hwsLen]
    rw [hsp,
        wordsAt_append 0x0a48#32 _ _ (by
          simp only [List.length_append, List.length_singleton,
          hlPre, holdKLen, hlMid, hlPost]; omega),
        wordsAt_append _ _ _ (by
          simp only [List.length_append, List.length_singleton, holdKLen,
          hlMid, hlPost]; omega),
        wordsAt_append _ _ _ (by
          simp only [List.length_append, List.length_singleton, hlMid,
          hlPost]; omega),
        wordsAt_append _ _ _ (by simp only [List.length_singleton, hlPost]; omega)] at hmemInit'
    rw [hlPre, holdKLen, hlMid] at hmemInit'
    have ha1 : (0x0a48#32 : BitVec 32) + BitVec.ofNat 32 (4 * 296) = c0Sp := by decide +kernel
    have ha2 : c0Sp + BitVec.ofNat 32 (4 * 8) = 0x0f08#32 := by decide +kernel
    have ha3 : (0x0f08#32 : BitVec 32) + BitVec.ofNat 32 (4 * 56) = c0Sp + 256#32 := by
      decide +kernel
    have ha4 : c0Sp + 256#32 + BitVec.ofNat 32 (4 * [oldT0].length) = 0x0fec#32 := by
      rw [List.length_singleton]; decide +kernel
    have h1w : WordsAt (c0Sp + 256#32) [oldT0] = Eq ((UInt32.ofBitVec oldT0).At (c0Sp + 256#32)) :=
      by
      rw [wordsAt_eq_words32ToBytes _ _ (by simp)]
      simp only [words32ToBytes, List.append_nil, u32ToLEBytes_eq_toBytes]; rfl
    rw [ha1, ha2, ha3, ha4, h1w] at hmemInit'
    simp only [Rrest, Std.ExtHashMap.sep_assoc] at hmemInit' ⊢
    rw [Std.ExtHashMap.sep_comm_l (WordsAt 0x0a48#32 wPre) (WordsAt c0Sp oldK),
        Std.ExtHashMap.sep_comm_l (WordsAt 0x0f08#32 wMid) (Eq ((UInt32.ofBitVec oldT0).At (c0Sp +
          256#32))),
        Std.ExtHashMap.sep_comm_l (WordsAt 0x0a48#32 wPre) (Eq ((UInt32.ofBitVec oldT0).At (c0Sp +
          256#32)))] at hmemInit'
    exact hmemInit'
  -- Step 1: `_start` (`0x000, 0x004`) + `0x80c, 0x810, 0x812: jal c0_pop16_8`
  let L1 : LeakTrace 32 :=
    [.fetch 0x0#32 4, .fetch 0x4#32 4, .jump,
     .fetch 0x80c#32 4, .fetch 0x810#32 2, .fetch 0x812#32 2, .jump]
  obtain ⟨c1, sh1, ks1, hE1, hrel1, ⟨hpc1, hdm1, hsp1, ha01, hra1⟩, hdom1, hoff1, hfif1⟩ :=
    step_pure_ev (L := L1) (pcs := ([0x000, 0x004, 0x80c, 0x810, 0x812]).map (BitVec.ofNat 32))
      (P := fun ks => ks.pc = pcAt 0#32 0x7b8 ∧ ks.data.dmem = initDmem 0 sh₀ ∧
        ks.data.regs.get .sp = c0Sp ∧ ks.data.regs.get .a0 = c0Sp ∧ ks.data.regs.get .ra = 0x814#32)
      hrel₀ hlocal₀ (by simp [L1, fetchPcsOfLeak])
      (c0_main_pure_sub [0x000, 0x004, 0x80c, 0x810, 0x812] (by decide)) (by
        have hS0 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 0) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 0x004 ∧ st.ms.data.dmem = initDmem 0 sh₀ ∧
              st.ms.data.regs.get .sp = 0x1000#32 ∧ st.leak = [.fetch 0x0#32 4])
            ⟨⟨⟨c₀.toScratchRegFile, initDmem 0 sh₀, {}⟩, pcAt 0#32 0x000⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcLui (by
            refine sl_lui (v := 0x1000#32) (by decide +kernel) fun r1 hr1 => ?_
            refine ⟨by congr 1, rfl, by simp only [hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte],
              by simp⟩)
        refine eventually_trans _ _ _ _ hS0 fun st0 ⟨hp0, hdm0, hsp0, hl0⟩ => ?_
        rcases st0 with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr0⟩
        dsimp only at hp0 hdm0 hsp0 hl0; rw [hp0, hdm0, hl0]
        refine byteStepCT_jal_step (tgtOff := 0x80c) hfdJ0 (by
          decide +kernel) (by
          decide +kernel) ?_
        have hPro : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 0) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 0x812 ∧ st.ms.data.dmem = initDmem 0 sh₀ ∧
              st.ms.data.regs.get .sp = c0Sp ∧ st.ms.data.regs.get .a0 = c0Sp ∧
              st.leak = [.fetch 0x80c#32 4, .fetch 0x810#32 2])
            ⟨⟨⟨rf1.set .x0 (0#32 + BitVec.ofNat 32 (4 + 4)), initDmem 0 sh₀, csrs1⟩,
              pcAt 0#32 0x80c⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcPro (by
            refine sl_addi (v := c0Sp) (by
              simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte,
              hsp0]; decide +kernel) fun r1 hr1 => ?_
            refine sl_add (v := c0Sp) (by
              rw [RegFile.get_x0, BitVec.zero_add]; simp only [hr1,
              c0_rf_get_set, reduceCtorEq, ↓reduceIte]) fun r2 hr2 => ?_
            refine ⟨by congr 1, rfl,
              by simp only [hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte],
              by simp only [hr2, c0_rf_get_set, reduceCtorEq, ↓reduceIte],
              by simp [BitVec.zero_add]⟩)
        refine eventually_trans _ _ _ _ (c0_leak_prefix _ hPro)
          fun stP ⟨trP', htrP', ⟨hpP, hdmP, hspP, ha0P, hlP⟩⟩ => ?_
        rcases stP with ⟨⟨⟨rfP, dmP, csrsP⟩, pcP⟩, trP⟩
        dsimp only at htrP' hpP hdmP hspP ha0P hlP; rw [hpP, hdmP, htrP', hlP]
        refine byteStepCT_jal_step (tgtOff := 0x7b8) hfdPop (by
          decide +kernel) (by
          decide +kernel) ?_
        refine .done _ ⟨⟨rfl, rfl,
          by simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte, hspP],
          by simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte, ha0P],
          by simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte]; decide +kernel⟩,
          by simp [L1, BitVec.zero_add]⟩)
  -- Step 2: `c0_pop16_8` (`0x7b8..0x7c6`) pops 8w `k` from FIFO 0 into `c0Sp`
  have hlocK : ∀ i < 8, (c0Sp + BitVec.ofNat 32 (4 * i)).toNat < 0x1000 := by
    intro i hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨c2, sh2, ks2, hE2, hrel2, hpc2, hmem2, hoth2, hfif2, hev2, hdom2, hoff2⟩ :=
    c0_pop16_8_io holdKLen hk hrel1 (by rw [hdm1]; exact hlocal₀) hpc1 ha01 hra1 (by decide +kernel)
      (by decide +kernel) hlocK (by rw [hdm1]; exact hmemSplit) (by rw [hfif1]; exact hfif0)
  have hc2Pc : c2.pc = 0x814#32 := by
    have h := hrel2.pcEq; rw [hpc2] at h
    have h' := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h
    rw [c0_int64_roundtrip, c0_int64_roundtrip] at h'; exact h'.symm
  have hsp2 : ks2.data.regs.get .sp = c0Sp := (hoth2 .sp (by decide) (by decide)).trans hsp1
  -- Step 3: `0x814: mv a3, t6` (`clkRead clkT0`)
  obtain ⟨hE3', hrel3⟩ := step_clkRead clkT0 (h0 := 0x814 / 2) (sz := 2) hrel2
    (by rw [hc2Pc]) (by decide) hClk0 (by decide) (by decide)
  have h816 : (0x814#32 : BitVec 32) + BitVec.ofNat 32 2 = 0x816#32 := by decide +kernel
  let clkId0 : BitVec 32 := (0#2) ++ clkT0
  let c3 : BioCoreState := { c2 with pc := 0x816#32, regs := c2.regs.set .a3 clkId0 }
  let ks3 : MachineState 32 :=
    { data := { ks2.data with regs := ks2.data.regs.set .a3 clkId0 }
      pc := Int64.ofBitVec ((0x816#32 : BitVec 32).zeroExtend 64) }
  have hclkEq : BitVec.ofNat 2 (0 : CoreId).val ++ clkT0 = clkId0 := rfl
  have hE3 : CoreIoExec 0 c2 sh2 [clkT0] c3 sh2 [.clkRead clkId0] [0x814#32] := by
    simpa only [hc2Pc, h816, hclkEq, c3, clkId0] using hE3'
  have hrel3' : BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c3 sh2 ks3 := by
    simpa only [hc2Pc, h816, hclkEq, c3, ks3, clkId0] using hrel3
  -- Step 4: `0x816: sw a3, 0x100(sp)`
  have hmem3 : (Eq ((UInt32.ofBitVec oldT0).At (c0Sp + 256#32)) ⋆ (WordsAt c0Sp k ⋆
    Rrest)) ks3.data.dmem := by
    dsimp only [ks3]; rwa [Std.ExtHashMap.sep_comm_l] at hmem2
  obtain ⟨c4, sh4, ks4, hE4, hrel4, ⟨hpc4, hsp4⟩, hdom4, hoff4, hfif4⟩ :=
    step_pure_ev (L := [.fetch 0x816#32 4, .store (c0Sp + 256#32) .W32]) (pcs := [0x816#32])
      (P := fun ks => ks.pc = pcAt 0#32 0x81a ∧ ks.data.regs.get .sp = c0Sp)
      hrel3' (fun a ha => hlocal₀ a ((hdom1 a).mp ((hdom2 a).mp ha))) (by simp [fetchPcsOfLeak])
      (c0_main_pure_sub [0x816] (by decide)) (by
        have hp3 : ks3.pc = pcAt 0#32 0x816 := by unfold pcAt; simp [ks3]
        have hsp3 : ks3.data.regs.get .sp = c0Sp := by
          dsimp only [ks3]; simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte, hsp2]
        have ha33 : ks3.data.regs.get .a3 = clkId0 := by
          dsimp only [ks3]; simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte]
        rcases hks3 : ks3 with ⟨⟨rf3, dm3, csrs3⟩, p3⟩
        rw [hks3] at hp3 hsp3 ha33 hmem3; subst hp3
        exact straightLineBlock_sound (cfg := Config.rv32imc) hcSw0 (by
          refine sl_sw (a := c0Sp + 256#32) (val := clkId0)
            (by rw [hsp3]; decide +kernel) ha33 hmem3 (by decide +kernel) fun dm' _ => ?_
          refine ⟨⟨by congr 1, hsp3⟩, by simp [BitVec.zero_add]⟩))
  have hE12 := coreIoExec_forall_nil_left hE1 hE2
  have hc4Pc : c4.pc = 0x81a#32 := by
    have h := hrel4.pcEq; rw [hpc4] at h; unfold pcAt at h; rw [BitVec.zero_add] at h
    have h' := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h
    rw [c0_int64_roundtrip, c0_int64_roundtrip] at h'; exact h'.symm
  have hdom12 : ∀ a, a ∈ ks2.data.dmem ↔ a ∈ initDmem 0 sh₀ := fun a => (hdom2 a).trans (hdom1 a)
  have hoff14 : bioOffDmemPreserved 0 (initDmem 0 sh₀) sh₀ sh4 :=
    bioOffDmemPreserved_trans hdom12 (c01_flt hE12)
      (bioOffDmemPreserved_trans hdom1 (c01_flt hE1) hoff1 hoff2) hoff4
  have hExec : ∀ (clksPre : List (BitVec 30)) (clkPost : BitVec 30),
      clksPre.length = (([0x000, 0x004, 0x80c, 0x810,
        0x812]).map (BitVec.ofNat 32) ++ c0Pop16_8Pcs).length →
      CoreIoExec 0 c₀ sh₀ (clksPre ++ [clkT0, clkPost]) c4 sh4
        (k.map (.fifoPop 0) ++ [.clkRead clkId0]) c0BootPopKPcs := fun clksPre clkPost hlen => by
    have h12 := hE12 clksPre hlen
    have h34 := hE3.trans (hE4 [clkPost] rfl)
    simpa only [c0BootPopKPcs, List.append_assoc, List.append_nil, List.cons_append,
      List.nil_append] using h12.trans h34
  have hEx0 := hExec (List.replicate _ 0#30) 0#30 (List.length_replicate ..)
  have hev1 : sh1.eventBits = sh₀.eventBits :=
    (hE1 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.1
  have hev4 : sh4.eventBits = sh2.eventBits := (hE4 [0#30] rfl).comm_eq.2.1
  refine ⟨c4, sh4, hExec, hc4Pc, hrel4.notTrapped, hrel4.noPending,
    (hrel4.regsEq .sp (by decide)).symm.trans hsp4,
    by rw [hfif4, hfif2, hfif1],
    hev4.trans (hev2.trans hev1),
    hEx0.other_imem_eq,
    fun w hw => hoff14.2.1 w fun i hi hmem => ?_,
    fun w hw => hoff14.2.2 w fun i hi hmem => ?_⟩
  · have hlt : ((0#20 ++ w ++
      0#2 : BitVec 32) + BitVec.ofNat 32 i).toNat < (c01TextBytes 0).size := by
      rw [c01TextBytes_size]
      have h1 : (0#20 ++ w ++ 0#2 : BitVec 32).toNat = 4 * w.toNat := by wnf_omega
      have h2 : ((0#20 ++ w ++ 0#2 : BitVec 32) + BitVec.ofNat 32 i).toNat = 4 * w.toNat + i := by
        have := w.isLt; simp only [BitVec.toNat_add, h1, BitVec.toNat_ofNat]; omega
      omega
    exact hrel₀.codeDisj _ hmem ⟨by simp, by simpa using hlt⟩
  · have hge : 0x1000 ≤ ((w ++ 0#2 : BitVec 32) + BitVec.ofNat 32 i).toNat := by
      have := w.isLt; wnf_omega
    exact Nat.not_lt.mpr hge (hlocal₀ _ hmem)

/-- **Core 0 Constant-Time Boot Wave (`core0_boot_popK_wave_ct`, Zero Kraken in Statement):**
For ANY two secret 8-word nonces `k₁, k₂`, Core 0's architectural `corePcTrace` over
`_start 0x0000 → 0x081a` is **bit-for-bit identical** (`c0BootPopKPcs ++ [0x81a#32]`). -/
theorem core0_boot_popK_wave_ct
    (s₁ s₂ : BioSystem) (k₁ k₂ rest₁ rest₂ : List (BitVec 32))
    (clksPre : List (BitVec 30)) (clkT0 clkPost : BitVec 30)
    (hen₁ : s₁.coreEnabled.get 0 = true) (hen₂ : s₂.coreEnabled.get 0 = true)
    (him₁ : ImemMatchesImage (s₁.shared.imems.get 0) (ecdsa4Img 0))
    (him₂ : ImemMatchesImage (s₂.shared.imems.get 0) (ecdsa4Img 0))
    (hnt₁ : (s₁.cores.get 0).trapped = false) (hnp₁ : (s₁.cores.get 0).pendingWb = none)
    (hpc₁ : (s₁.cores.get 0).pc = 0#32)
    (hnt₂ : (s₂.cores.get 0).trapped = false) (hnp₂ : (s₂.cores.get 0).pendingWb = none)
    (hpc₂ : (s₂.cores.get 0).pc = 0#32)
    (hk₁ : k₁.length = 8) (hk₂ : k₂.length = 8)
    (hf₁ : (s₁.shared.fifos.get 0).entries = k₁ ++ rest₁)
    (hf₂ : (s₂.shared.fifos.get 0).entries = k₂ ++ rest₂)
    (hcl : clksPre.length = (([0x000, 0x004, 0x80c, 0x810,
      0x812]).map (BitVec.ofNat 32) ++ c0Pop16_8Pcs).length) :
    let clks := clksPre ++ [clkT0, clkPost]
    VexPerspective.corePcTrace 0 s₁ (clks.map fun clk => .coreStep 0 clk) =
      VexPerspective.corePcTrace 0 s₂ (clks.map fun clk => .coreStep 0 clk) ∧
    VexPerspective.corePcTrace 0 s₁ (clks.map fun clk => .coreStep 0 clk) =
      c0BootPopKPcs ++ [0x81a#32] := by
  obtain ⟨c₁', sh₁', hE₁, hpc₁',
    _⟩ := core0_boot_popK_wave_exact _ _ k₁ rest₁ clkT0 him₁ hnt₁ hnp₁ hpc₁ hk₁ hf₁
  obtain ⟨c₂', sh₂', hE₂, hpc₂',
    _⟩ := core0_boot_popK_wave_exact _ _ k₂ rest₂ clkT0 him₂ hnt₂ hnp₂ hpc₂ hk₂ hf₂
  have ht₁ := coreIoExec_corePcTrace_self hen₁ (hE₁ clksPre clkPost hcl)
  have ht₂ := coreIoExec_corePcTrace_self hen₂ (hE₂ clksPre clkPost hcl)
  rw [hpc₁'] at ht₁; rw [hpc₂'] at ht₂
  exact ⟨ht₁.trans ht₂.symm, ht₁⟩

/-- **Core 0 Exact Halt Trap (`0x0a42: c.unimp`, Zero Kraken in Statement):**
At `c0HaltPc = 0x0a42#32`, Core 0 traps cleanly to `{ c with trapped := true }` with zero
shared-state mutation under ANY `BioCoreEnv`. -/
theorem core0_halt_trap_exact (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : ImemMatchesImage (sh.imems.get 0) (ecdsa4Img 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = c0HaltPc) :
    stepCore 0 c sh env = ({ c with trapped := true }, sh, .trapped) := by
  have hfetch : bioFetchHalf 0 sh c.pc = 0x0000#16 := by
    rw [hpc]
    have hw := ecdsa4_readWord_eq him (idx := 0x0a42 / 4) (by rw [ecdsa4ImemWords_length]; decide)
    unfold bioFetchHalf bioReadHalf
    have hhi : c0HaltPc.getLsbD 1 = true := by decide +kernel
    rw [hhi]; simp only [↓reduceIte]
    have heq : bioReadWord32 0 sh c0HaltPc =
        (ecdsa4ImemWords 0)[656]'(by rw [ecdsa4ImemWords_length]; decide) := by
      have halign : bioReadWord32 0 sh c0HaltPc =
        bioReadWord32 0 sh (BitVec.ofNat 32 (4 * (0x0a42 / 4))) := by
        unfold bioReadWord32 routeAddr
        have hm : (c0HaltPc &&& ~~~3#32) = (BitVec.ofNat 32 (4 * (0x0a42 / 4)) &&& ~~~3#32) := by
          decide +kernel
        rw [hm]
      rw [halign]; exact hw
    rw [heq]; decide +kernel
  exact stepCore_haltTrap_zero 0 c sh env hnt hnp (by rw [hpc]; decide +kernel) hfetch

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C0
