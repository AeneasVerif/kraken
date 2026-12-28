/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core1Phases
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519Multi.Common
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 1 (`p256_4core_c1`) Top-Level Driver & Zero-Kraken-TCB Theorems (`Ecdsa4Bio.Core1Driver`)

Completes Core 1 (`p256_4core_c1`) verification and exports pure `BioIsa` / `CoreIoExec` /
fabricated `1,202`-FF `qPicoRv32` top-level theorems with **ZERO Kraken types in any public
theorem signature**:
1. `core1_boot_wave_exact`: from-reset Wave 1 (`_start 0x0000 → 0x08cc`, pop `z`, `evSet 1`,
   `c1_wait_ev 2`) directly from pure `ImemMatchesImage (sh.imems.get 1) (ecdsa4Img 1)`.
2. `core1_boot_wave_ct`: exact `corePcTrace` constant-time independence across arbitrary secret `z`.
3. `core1_boot_and_comb_exact`: end-to-end Wave 1 + Wave 2 (`0x0000 → 0x094e`) running full
   `COMB_RUN_4C` (`c01_comb_run_4c_io`) with exact Kahn FIFO/event I/O trace, exact `comb4cRunSlots`
   output in Core 1 local SRAM, exact secret-independent PC trace, and `BLEP-001`/IMEM framing.
4. `core1_park_exact` & `core1_park_qPicoRv32_lift`: exact `0x0a04: c.j +0` park loop lifted
   directly onto fabricated `1,202`-FF `qPicoRv32` under arbitrary `BusLive` wait states.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C1

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519Multi

@[expose] public section

/-! ## 1. Internal Wave 2 (`0x08cc → 0x094e`) Composition over `BioKrakenRelScratch` -/

private theorem c1_wave2_comb_io
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {st0 st1 st2 st3 st4 ow0 ow1 jVal w0 w1 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : c₀.pc = 0x8cc#32) (hsp₀ : ks₀.data.regs.get .sp = c1Sp)
    (hsWf : Slots8Wf s)
    (hmem : CombRunMem 1 c1Sp st0 st1 st2 st3 st4 ow0 ow1 jVal s c1TblLo c1TblHi R ks₀.data.dmem)
    (hfif1 : (sh₀.fifos.get 1).entries = [w0, w1])
    (hreadyEv1 :
      let shPre := { sh₀ with
        fifos := sh₀.fifos.set 1 { entries := [], lastRead := w1 }
        eventBits := sh₀.eventBits ||| (0x20#32).extractLsb' 0 24 }
      (2#32 &&& shPre.aggregatedEvents) ≠ 0#32) :
    let sOut := comb4cRunSlots c1TblLo c1TblHi w0 w1 s
    let shPre := { sh₀ with
      fifos := sh₀.fifos.set 1 { entries := [], lastRead := w1 }
      eventBits := sh₀.eventBits ||| (0x20#32).extractLsb' 0 24 }
    let ops := [.fifoPop 1 w0, .fifoPop 1 w1, .evSet ((0x20#32).extractLsb' 0 24)] ++
      comb4cRunIoOps (c01PrivFifo 1) c1TblLo c1TblHi w0 w1 s ++
      [.evWait 2#32 shPre.aggregatedEvents, .evClr ((2#32).extractLsb' 0 24),
       .evSet ((0x20#32).extractLsb' 0 24)]
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32)
      (st0' st1' st2' st3' st4' : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = c1Wave2Pcs.length →
        CoreIoExec 1 c₀ sh₀ clks c' sh' ops c1Wave2Pcs) ∧
      BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c' sh' ks' ∧
      c'.pc = 0x94e#32 ∧ ks'.data.regs.get .sp = c1Sp ∧
      CombRunMem 1 c1Sp st0' st1' st2' st3' st4' w0 w1
        (-1#32) sOut c1TblLo c1TblHi R ks'.data.dmem ∧
      (sh'.fifos.get 1).entries = [] ∧
      (∀ f : FifoId, f ≠ 1 → sh'.fifos.get f = sh₀.fifos.get f) ∧
      sh'.eventBits =
        (((sh₀.eventBits ||| (0x20#32).extractLsb' 0 24) &&& ~~~((2#32).extractLsb' 0 24)) |||
          (0x20#32).extractLsb' 0 24) ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 1 ks₀.data.dmem sh₀ sh' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hSw0, hSw1, hcLi32a, hEv20a, hcLi2, hfdW1, hcLi32b, hEv20b,
    _⟩ :=
    c1_main_checks_a
  -- Focus `w0` and `w1` inside `CombRunMem`
  let Rcomb : Mem 32 → Prop :=
    (Eq ((UInt32.ofBitVec st0).At (c1Sp + (-20#32))) ⋆
     Eq ((UInt32.ofBitVec st1).At (c1Sp + (-16#32))) ⋆
     Eq ((UInt32.ofBitVec st2).At (c1Sp + (-12#32))) ⋆
     Eq ((UInt32.ofBitVec st3).At (c1Sp + (-8#32))) ⋆
     Eq ((UInt32.ofBitVec st4).At (c1Sp + (-4#32)))) ⋆
    (Eq ((UInt32.ofBitVec jVal).At (c1Sp + BitVec.ofNat 32 (combJOff 1))) ⋆
     Slots8At c1Sp s ⋆ HalfsAt (bcDblAddr 1) (bcDblOps ++ [0xFFFF#16]) ⋆
     HalfsAt (bcMmaddAddr 1) (bcMmaddOps ++ [0xFFFF#16]) ⋆
     CombTblAt (tblLoAddr 1) c1TblLo ⋆ CombTblAt (tblHiAddr 1) c1TblHi ⋆ R)
  have hre : ∀ (A B C D E : Mem 32 → Prop),
      ((A ⋆ (B ⋆ C ⋆ D)) ⋆ E) = (B ⋆ (C ⋆ (A ⋆ (D ⋆ E)))) := fun A B C D E => by
    simp only [Std.ExtHashMap.sep_assoc]
    rw [Std.ExtHashMap.sep_comm_l A B, Std.ExtHashMap.sep_comm_l A C]
  have hmem0 : (Eq ((UInt32.ofBitVec ow0).At (c1Sp + BitVec.ofNat 32 (combW0Off 1))) ⋆
      (Eq ((UInt32.ofBitVec ow1).At (c1Sp + BitVec.ofNat 32 (combW0Off 1 + 4))) ⋆
        Rcomb)) ks₀.data.dmem := by
    unfold CombRunMem at hmem
    dsimp only [Rcomb]
    rw [hre] at hmem
    simpa only [Std.ExtHashMap.sep_assoc] using hmem
  have ha0 : ks₀.data.regs.get .sp + (256 : Int64).toBitVec.setWidth 32 =
      c1Sp + BitVec.ofNat 32 (combW0Off 1) := by rw [hsp₀]; decide +kernel
  have ha1 : ks₀.data.regs.get .sp + (260 : Int64).toBitVec.setWidth 32 =
      c1Sp + BitVec.ofNat 32 (combW0Off 1 + 4) := by rw [hsp₀]; decide +kernel
  -- Step 1: `0x8cc: sw a7, 0x100(sp)` (pop `w0`)
  obtain ⟨hE1', hrel1, hmem1, hdom1⟩ :=
    step_sw_popFifo (fid := 1) (base := .sp) (imm := 256) (h0 := 0x8cc / 2) (sz := 4)
      (v := w0) (old := ow0) (rest := [w1])
      hrel₀ (by rw [hpc₀]) (by decide) hSw0 (by decide) hfif1
      (ha0 ▸ by decide +kernel) (ha0 ▸ by decide +kernel) (ha0 ▸ hmem0)
  have h8d0 : (0x8cc#32 : BitVec 32) + BitVec.ofNat 32 4 = 0x8d0#32 := by decide +kernel
  let shPop0 : BioSharedState := { sh₀ with fifos := sh₀.fifos.set 1 (sh₀.fifos.get 1).pop.2 }
  let c1 : BioCoreState := { c₀ with pc := 0x8d0#32 }
  let sh1 : BioSharedState := bioWriteWord32 1 shPop0 (c1Sp + BitVec.ofNat 32 (combW0Off 1)) w0
  let ks1 : MachineState 32 :=
    { data :=
        { ks₀.data with
          dmem := Mem.storeInt ks₀.data.dmem (c1Sp + BitVec.ofNat 32 (combW0Off 1)) 4 w0.toInt }
      pc := Int64.ofBitVec ((0x8d0#32 : BitVec 32).zeroExtend 64) }
  have hE1 : ∀ clks : List (BitVec 30), clks.length = [0x8cc#32].length →
      CoreIoExec 1 c₀ sh₀ clks c1 sh1 [.fifoPop 1 w0] [0x8cc#32] := fun clks hl => by
    match clks, hl with | [clk], _ => simpa only [hpc₀, h8d0, ha0, c1, sh1, shPop0] using hE1' clk
  have hrel1' : BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c1 sh1 ks1 := by
    simpa only [hpc₀, h8d0, ha0, c1, sh1, shPop0, ks1] using hrel1
  have hdom1' : ∀ a, a ∈ ks1.data.dmem ↔ a ∈ ks₀.data.dmem := by simpa only [ks1, ha0] using hdom1
  have hoff1 : bioOffDmemPreserved 1 ks₀.data.dmem sh₀ sh1 :=
    c1_sw_popFifo_offDmem (by decide +kernel) (by decide +kernel) hmem0
  have hsh1Fif : sh1.fifos = sh₀.fifos.set 1 { entries := [w1], lastRead := w0 } := by
    have hpop : (sh₀.fifos.get 1).pop.2 = { entries := [w1], lastRead := w0 } := by
      unfold BioFifo.pop; rw [hfif1]
    have h1 : sh1.fifos = shPop0.fifos := by
      change (bioWriteMasked 1 shPop0 _ w0 0b1111#4).fifos = shPop0.fifos
      unfold bioWriteMasked; split <;> rfl
    rw [h1]; simp only [shPop0, hpop]
  have hmem1' : (Eq ((UInt32.ofBitVec ow1).At (c1Sp + BitVec.ofNat 32 (combW0Off 1 + 4))) ⋆
      (Eq ((UInt32.ofBitVec w0).At (c1Sp + BitVec.ofNat 32 (combW0Off 1))) ⋆
        Rcomb)) ks1.data.dmem := by
    dsimp only [ks1]; rw [ha0] at hmem1; rwa [Std.ExtHashMap.sep_comm_l] at hmem1
  -- Step 2: `0x8d0: sw a7, 0x104(sp)` (pop `w1`)
  obtain ⟨hE2', hrel2, hmem2, hdom2⟩ :=
    step_sw_popFifo (fid := 1) (base := .sp) (imm := 260) (h0 := 0x8d0 / 2) (sz := 4)
      (v := w1) (old := ow1) (rest := [])
      hrel1' rfl (by decide) hSw1 (by decide) (by rw [hsh1Fif, Vec4.get_set_same])
      (ha1 ▸ by decide +kernel) (ha1 ▸ by decide +kernel) (ha1 ▸ hmem1')
  have h8d4 : (0x8d0#32 : BitVec 32) + BitVec.ofNat 32 4 = 0x8d4#32 := by decide +kernel
  let shPop1 : BioSharedState := { sh1 with fifos := sh1.fifos.set 1 (sh1.fifos.get 1).pop.2 }
  let c2 : BioCoreState := { c1 with pc := 0x8d4#32 }
  let sh2 : BioSharedState := bioWriteWord32 1 shPop1 (c1Sp + BitVec.ofNat 32 (combW0Off 1 + 4)) w1
  let ks2 : MachineState 32 :=
    { data :=
        { ks1.data with
          dmem :=
            Mem.storeInt ks1.data.dmem (c1Sp + BitVec.ofNat 32 (combW0Off 1 + 4)) 4 w1.toInt }
      pc := Int64.ofBitVec ((0x8d4#32 : BitVec 32).zeroExtend 64) }
  have hE2 : ∀ clks : List (BitVec 30), clks.length = [0x8d0#32].length →
      CoreIoExec 1 c1 sh1 clks c2 sh2 [.fifoPop 1 w1] [0x8d0#32] := fun clks hl => by
    match clks, hl with
    | [clk], _ => simpa only [c1, h8d4, ks1, ha1, c2, sh2, shPop1] using hE2' clk
  have hrel2' : BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c2 sh2 ks2 := by
    simpa only [c1, h8d4, ks1, ha1, c2, sh2, shPop1, ks2] using hrel2
  have hdom2' : ∀ a, a ∈ ks2.data.dmem ↔ a ∈ ks1.data.dmem := by simpa only [ks2, ks1,
    ha1] using hdom2
  have hoff2 : bioOffDmemPreserved 1 ks1.data.dmem sh1 sh2 :=
    c1_sw_popFifo_offDmem (by decide +kernel) (by decide +kernel) hmem1'
  have hsh2Fif : sh2.fifos = sh₀.fifos.set 1 { entries := [], lastRead := w1 } := by
    have hpop : (sh1.fifos.get 1).pop.2 = { entries := [], lastRead := w1 } := by
      unfold BioFifo.pop; rw [hsh1Fif, Vec4.get_set_same]
    have h1 : sh2.fifos = shPop1.fifos := by
      change (bioWriteMasked 1 shPop1 _ w1 0b1111#4).fifos = shPop1.fifos
      unfold bioWriteMasked; split <;> rfl
    rw [h1]; dsimp only [shPop1]; rw [hpop, hsh1Fif, c1_vec4_set_set_same]
  have hmem2Comb : CombRunMem 1 c1Sp st0 st1 st2 st3 st4 w0 w1 jVal s c1TblLo c1TblHi R
    ks2.data.dmem := by
    unfold CombRunMem
    rw [hre]; dsimp only [ks2]; rw [ha1] at hmem2
    have h1 : (Eq ((UInt32.ofBitVec w0).At (c1Sp + BitVec.ofNat 32 (combW0Off 1))) ⋆
        (Eq ((UInt32.ofBitVec w1).At (c1Sp + BitVec.ofNat 32 (combW0Off 1 + 4))) ⋆
          Rcomb)) ks2.data.dmem := by
      rwa [Std.ExtHashMap.sep_comm_l] at hmem2
    simpa only [Rcomb, Std.ExtHashMap.sep_assoc] using h1
  -- Step 3: `0x8d4: li a0, 0x20; 0x8d8: mv t3, a0` (`evSet 0x20`)
  obtain ⟨c3, sh3, ks3, hE3, hrel3, ⟨hpc3, hdm3, hsp3, ha03⟩, hdom3, hoff3, hfif3'⟩ :=
    step_pure_ev (L := [.fetch 0x8d4#32 4]) (pcs := [0x8d4#32])
      (P := fun ks => ks.pc = pcAt 0#32 0x8d8 ∧ ks.data.dmem = ks2.data.dmem ∧
        ks.data.regs.get .sp = c1Sp ∧ ks.data.regs.get .a0 = 0x20#32)
      hrel2' (fun a ha => hlocal₀ a ((hdom1' a).mp ((hdom2' a).mp ha))) (by simp [fetchPcsOfLeak])
      (c1_main_pure_sub [0x8d4] (by decide)) (by
        have hp2 : ks2.pc = pcAt 0#32 0x8d4 := by unfold pcAt; simp [ks2]
        rcases hks2 : ks2 with ⟨⟨rf2, dm2, csrs2⟩, p2⟩
        rw [hks2] at hp2; subst hp2
        have hrf2 : rf2 = ks₀.data.regs := (congrArg (fun s => s.data.regs) hks2).symm
        exact straightLineBlock_sound (cfg := Config.rv32imc) hcLi32a (by
          refine sl_addi (v := 0x20#32) (by rw [RegFile.get_x0]; rfl) fun r1 hr1 => ?_
          refine ⟨⟨by congr 1, rfl,
            by simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hrf2, hsp₀],
            by simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte]⟩, by simp [BitVec.zero_add]⟩))
  have hc3Pc : c3.pc = 0x8d8#32 := by
    have h := hrel3.pcEq; rw [hpc3] at h; unfold pcAt at h; rw [BitVec.zero_add] at h
    have h' := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h
    rw [c1_int64_roundtrip, c1_int64_roundtrip] at h'; exact h'.symm
  obtain ⟨hE4', hrel4⟩ := step_evSet (h0 := 0x8d8 / 2) (sz := 2) hrel3 (by
    rw [hc3Pc]) (by
    decide) hEv20a (by decide)
  rw [ha03] at hE4' hrel4
  have h8da : (0x8d8#32 : BitVec 32) + BitVec.ofNat 32 2 = 0x8da#32 := by decide +kernel
  let c4 : BioCoreState := { c3 with pc := 0x8da#32 }
  let sh4 : BioSharedState := { sh3 with eventBits := sh3.eventBits ||| (0x20#32).extractLsb' 0 24 }
  let ks4 : MachineState 32 :=
    { data := ks3.data, pc := Int64.ofBitVec ((0x8da#32 : BitVec 32).zeroExtend 64) }
  have hE4 : ∀ clks : List (BitVec 30), clks.length = [0x8d8#32].length →
      CoreIoExec 1 c3 sh3 clks c4 sh4 [.evSet ((0x20#32).extractLsb' 0 24)] [0x8d8#32] :=
        fun clks hl => by
    match clks, hl with | [clk], _ => simpa only [hc3Pc, h8da, c4] using hE4' clk
  have hrel4' : BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c4 sh4 ks4 := by
    simpa only [hc3Pc, h8da, c4, sh4, ks4] using hrel4
  -- Step 4: Full `COMB_RUN_4C` (`0x8da → 0x944`) via `c01_comb_run_4c_io`!
  have hsh4Fif1 : (sh4.fifos.get (c01PrivFifo 1)).entries = [] := by
    change (sh4.fifos.get 1).entries = []
    dsimp only [sh4]; rw [hfif3', hsh2Fif, Vec4.get_set_same]
  have hslotNe0 : ∀ i : Fin 8, slotAddr c1Sp i ≠ 0#32 := by
    intro ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      unfold slotAddr; dsimp only; decide +kernel
  obtain ⟨c5, sh5, ks5, st0', st1', st2', st3', st4', hE5, hrel5, hpc5, hmem5, hsp5, hfif5p, hfif5o,
      hdom5, hoff5⟩ :=
    c01_comb_run_4c_io (cid := 1) (Or.inr rfl) hrel4'
      (fun a ha => hlocal₀ a ((hdom1' a).mp ((hdom2' a).mp ((hdom3 a).mp ha))))
      (by unfold pcAt combRunBase; simp [ks4]) hsWf combTblWf_c01.2.2.1 combTblWf_c01.2.2.2
      hsp3 hslotNe0 (by decide +kernel) (by dsimp only [ks4]; rw [hdm3]; exact hmem2Comb) hsh4Fif1
  -- Step 5: `0x944: li a0, 2; 0x946: jal c1_wait_ev; 0x948: li a0, 0x20; 0x94c: mv t3, a0`
  obtain ⟨c6, sh6, ks6, hE6, hrel6, ⟨hpc6, hdm6, hsp6, ha06, hra6⟩, hdom6, hoff6, hfif6⟩ :=
    step_pure_ev (L := [.fetch 0x944#32 2, .fetch 0x946#32 2, .jump]) (pcs := [0x944#32, 0x946#32])
      (P := fun ks => ks.pc = pcAt 0#32 0x898 ∧ ks.data.dmem = ks5.data.dmem ∧
        ks.data.regs.get .sp = c1Sp ∧ ks.data.regs.get .a0 = 2#32 ∧ ks.data.regs.get .ra = 0x948#32)
      hrel5 (fun a ha => hlocal₀ a ((hdom1' a).mp ((hdom2' a).mp ((hdom3 a).mp ((hdom5 a).mp ha)))))
      (by
        simp [fetchPcsOfLeak]) (c1_main_pure_sub [0x944, 0x946] (by decide)) (by
        rcases hks5 : ks5 with ⟨⟨rf5, dm5, csrs5⟩, p5⟩
        rw [hks5] at hpc5 hsp5; dsimp only at hpc5 hsp5; rw [show p5 = pcAt 0#32 0x944 by
          exact hpc5]
        have hLi : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 0x946 ∧ st.ms.data.dmem = dm5 ∧
              st.ms.data.regs.get .sp = c1Sp ∧ st.ms.data.regs.get .a0 = 2#32 ∧
              st.leak = [.fetch 0x944#32 2])
            ⟨⟨⟨rf5, dm5, csrs5⟩, pcAt 0#32 0x944⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcLi2 (by
            refine sl_addi (v := 2#32) (by rw [RegFile.get_x0]; rfl) fun r1 hr1 => ?_
            refine ⟨by congr 1, rfl, by simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hsp5],
              by simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte], by simp [BitVec.zero_add]⟩)
        refine eventually_trans _ _ _ _ hLi fun st ⟨hp, hdm, hsp', ha0', hl⟩ => ?_
        rcases st with ⟨⟨⟨rf6, dm6, csrs6⟩, pc6⟩, tr6⟩
        dsimp only at hp hdm hsp' ha0' hl; rw [hp, hdm, hl]
        refine byteStepCT_jal_step (tgtOff := 0x898) hfdW1 (by
          decide +kernel) (by
          decide +kernel) ?_
        refine .done _ ⟨⟨rfl, rfl,
          by simp only [rf_get_set, reduceCtorEq, ↓reduceIte, hsp'],
          by simp only [rf_get_set, reduceCtorEq, ↓reduceIte, ha0'],
          by simp only [rf_get_set, reduceCtorEq, ↓reduceIte]; decide +kernel⟩,
          by simp [BitVec.zero_add]⟩)
  have hc6Pc : c6.pc = 0x898#32 := by
    have h := hrel6.pcEq; rw [hpc6] at h; unfold pcAt at h; rw [BitVec.zero_add] at h
    have h' := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h
    rw [c1_int64_roundtrip, c1_int64_roundtrip] at h'; exact h'.symm
  have hsh5Ev : sh5.eventBits = sh4.eventBits := by
    have h := (hE5 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.1
    have hNoEv : ∀ (s : BioSharedState) (ops : List BioIoOp),
        (∀ op ∈ ops, ∀ m, op ≠ .evSet m ∧ op ≠ .evClr m) →
        (applyBioIoOps s ops).eventBits = s.eventBits := by
      intro s ops hno; induction ops generalizing s with
      | nil => rfl
      | cons op tl ih =>
        have h1 := ih (applyBioIoOp s op) (fun x hx => hno x (List.mem_cons_of_mem _ hx))
        rw [applyBioIoOps, List.foldl_cons, ← applyBioIoOps, h1]
        cases op with
        | evSet m => exact absurd rfl (hno _ (List.mem_cons_self ..) m).1
        | evClr m => exact absurd rfl (hno _ (List.mem_cons_self ..) m).2
        | fifoPush _ _ | fifoPop _ _ | evWait _ _ | clkRead _ | halt => rfl
    rw [h]
    -- Every op in `comb4cRunIoOps` is fifoPush/fifoPop!
    exact hNoEv sh4 _ (by
      intro op hop m
      have hOnlyFifo : ∀ (ops : List BioIoOp),
          (∀ x ∈ ops, (∃ f v, x = .fifoPush f v) ∨ (∃ f v, x = .fifoPop f v)) →
          ∀ x ∈ ops, x ≠ .evSet m ∧ x ≠ .evClr m := fun ops h x hx => by
        rcases h x hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
      have hcombOnly : ∀ x ∈ comb4cRunIoOps (c01PrivFifo 1) c1TblLo c1TblHi w0 w1 s,
          (∃ f v, x = .fifoPush f v) ∨ (∃ f v, x = .fifoPop f v) := by
        have hpass : ∀ fid ws ss, ∀ x ∈ feMulPassIoOps fid ws ss,
            (∃ f v, x = .fifoPush f v) ∨ (∃ f v, x = .fifoPop f v) := by
          intro fid ws ss x hx
          rcases List.mem_flatMap.mp hx with ⟨⟨w, s'⟩, _, hx'⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
          rcases hx' with rfl | rfl
          · exact Or.inr ⟨_, _, rfl⟩
          · exact Or.inl ⟨_, _, rfl⟩
        have hred : ∀ fid s0 s1 s2 s3 s4 s5 s6 s7 ws,
            ∀ x ∈ feMulMontRed4IoOps fid s0 s1 s2 s3 s4 s5 s6 s7 ws,
            (∃ f v, x = .fifoPush f v) ∨ (∃ f v, x = .fifoPop f v) := by
          intro fid s0 s1 s2 s3 s4 s5 s6 s7 ws x hx
          simp only [feMulMontRed4IoOps, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl <;>
            first | exact Or.inl ⟨_, _, rfl⟩ | exact Or.inr ⟨_, _, rfl⟩
        have hmul : ∀ fid xs ys, ∀ x ∈ feMulIoOps fid xs ys,
            (∃ f v, x = .fifoPush f v) ∨ (∃ f v, x = .fifoPop f v) := by
          intro fid xs ys x hx
          dsimp only [feMulIoOps] at hx
          rcases List.mem_append.mp hx with h1 | h2
          · rcases List.mem_append.mp h1 with h1a | h1b
            · rcases List.mem_append.mp h1a with h1a1 | h1a2
              · rcases List.mem_append.mp h1a1 with h1a1a | h1a1b
                · rcases List.mem_append.mp h1a1a with hrep | hp1
                  · rw [(List.mem_replicate.mp hrep).2]; exact Or.inl ⟨_, _, rfl⟩
                  · exact hpass _ _ _ x hp1
                · exact hred _ _ _ _ _ _ _ _ _ _ x h1a1b
              · exact hpass _ _ _ x h1a2
            · exact hred _ _ _ _ _ _ _ _ _ _ x h1b
          · rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩
            exact Or.inr ⟨_, _, rfl⟩
        have hbcOp : ∀ fid opc a b, ∀ x ∈ bcOpIoOps fid opc a b,
            (∃ f v, x = .fifoPush f v) ∨ (∃ f v, x = .fifoPop f v) := by
          intro fid opc a b x hx; dsimp only [bcOpIoOps] at hx
          split at hx
          · exact hmul _ _ _ x hx
          · cases hx
        have hbc : ∀ fid bops s0, ∀ x ∈ runBcIoOps fid bops s0,
            (∃ f v, x = .fifoPush f v) ∨ (∃ f v, x = .fifoPop f v) := by
          intro fid bops; induction bops with
          | nil => intro _ _ hx; cases hx
          | cons b tl ih =>
            intro s0 x hx; dsimp only [runBcIoOps] at hx
            rcases List.mem_append.mp hx with h1 | h2
            · exact hbcOp _ _ _ _ x h1
            · exact ih _ x h2
        have hmo : ∀ fid mops s0, ∀ x ∈ maddOpsIoOps fid mops s0,
            (∃ f v, x = .fifoPush f v) ∨ (∃ f v, x = .fifoPop f v) := by
          intro fid mops; induction mops with
          | nil => intro _ _ hx; cases hx
          | cons b tl ih =>
            intro s0 x hx; dsimp only [maddOpsIoOps] at hx
            rcases List.mem_append.mp hx with h1 | h2
            · exact hbcOp _ _ _ _ x h1
            · exact ih _ x h2
        have hlp : ∀ n s0, ∀ x ∈ comb4cLoopIoOps (c01PrivFifo 1) c1TblLo c1TblHi w0 w1 n s0,
            (∃ f v, x = .fifoPush f v) ∨ (∃ f v, x = .fifoPop f v) := by
          intro n; induction n with
          | zero => intro _ _ hx; cases hx
          | succ n ih =>
            intro s0 x hx; dsimp only [comb4cLoopIoOps] at hx
            rcases List.mem_append.mp hx with h1 | h2
            · dsimp only [comb4cLoopIterIoOps] at h1
              rcases List.mem_append.mp h1 with h1a | h1b
              · exact hbc _ _ _ x h1a
              · rcases List.mem_append.mp h1b with h1b1 | h1b2
                · exact hmo _ _ _ x h1b1
                · exact hmo _ _ _ x h1b2
            · exact ih _ x h2
        intro x hx; dsimp only [comb4cRunIoOps] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hbc _ _ _ x h1
        · exact hlp _ _ x h2
      exact hOnlyFifo _ hcombOnly op hop)
  have hsh6Ev : sh6.eventBits = sh₀.eventBits ||| (0x20#32).extractLsb' 0 24 := by
    have hev6 := (hE6 [0#30, 0#30] rfl).comm_eq.2.1
    have hev3 := (hE3 [0#30] rfl).comm_eq.2.1
    have hev2 := (hE2 [0#30] rfl).comm_eq.2.1
    have hev1 := (hE1 [0#30] rfl).comm_eq.2.1
    dsimp only [applyBioIoOps, List.foldl, applyBioIoOp] at hev6 hev3 hev2 hev1
    rw [hev6, hsh5Ev]; simp only [sh4, hev3, hev2, hev1]
  have hsh6Fev : sh6.fifoEvents = sh₀.fifoEvents := by
    have hNoFev : ∀ (s : BioSharedState) (ops : List BioIoOp),
        (applyBioIoOps s ops).fifoEvents = s.fifoEvents := by
      intro s ops; induction ops generalizing s with
      | nil => rfl
      | cons op tl ih =>
        rw [applyBioIoOps, List.foldl_cons, ← applyBioIoOps, ih]
        cases op <;> rfl
    have hf6 := (hE6 [0#30, 0#30] rfl).comm_eq.2.2.1
    have hf5 := (hE5 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.1
    have hf4 := (hE4 [0#30] rfl).comm_eq.2.2.1
    have hf3 := (hE3 [0#30] rfl).comm_eq.2.2.1
    have hf2 := (hE2 [0#30] rfl).comm_eq.2.2.1
    have hf1 := (hE1 [0#30] rfl).comm_eq.2.2.1
    rw [hf6, hNoFev, hf5, hNoFev, hf4, hNoFev, hf3, hNoFev, hf2, hNoFev, hf1, hNoFev]
  have hsh6Agg : sh6.aggregatedEvents =
      ({ sh₀ with
         fifos := sh₀.fifos.set 1 { entries := [], lastRead := w1 }
         eventBits := sh₀.eventBits |||
           (0x20#32).extractLsb' 0 24 } : BioSharedState).aggregatedEvents := by
    have hlv : ∀ f : FifoId, (sh6.fifos.get f).level =
        ((sh₀.fifos.set 1 { entries := [], lastRead := w1 }).get f).level := fun f => by
      rw [hfif6]
      by_cases hf1 : f = 1
      · subst hf1; unfold BioFifo.level; rw [Vec4.get_set_same]; exact congrArg
          (BitVec.ofNat 4 ∘ List.length) hfif5p
      · have hne : f ≠ c01PrivFifo 1 := hf1
        rw [hfif5o f hne]; dsimp only [sh4]; rw [hfif3', hsh2Fif]
    have hevF : evalFifoEventBits sh6.fifos sh₀.fifoEvents =
        evalFifoEventBits (sh₀.fifos.set 1 { entries := [], lastRead := w1 }) sh₀.fifoEvents := by
      simp only [evalFifoEventBits, hlv]
    unfold BioSharedState.aggregatedEvents
    rw [hsh6Ev, hsh6Fev, hevF]
  obtain ⟨c7, sh7, ks7, hE7, hrel7, hpc7, hdm7, hoth7, hfif7, hev7, hoff7⟩ :=
    c1_wait_ev_io hrel6
      (fun a ha => hlocal₀ a ((hdom1' a).mp ((hdom2' a).mp ((hdom3 a).mp ((hdom5 a).mp
        ((hdom6 a).mp ha))))))
      hc6Pc ha06 hra6 (by decide +kernel) (Or.inr (by rw [hsh6Agg]; exact hreadyEv1))
  rw [hsh6Agg] at hE7
  -- Step 6: `0x948: li a0, 0x20; 0x94c: mv t3, a0` (`evSet 0x20`)
  obtain ⟨c8, sh8, ks8, hE8, hrel8, ⟨hpc8, hdm8, hsp8, ha08⟩, hdom8, hoff8, hfif8⟩ :=
    step_pure_ev (L := [.fetch 0x948#32 4]) (pcs := [0x948#32])
      (P := fun ks => ks.pc = pcAt 0#32 0x94c ∧ ks.data.dmem = ks7.data.dmem ∧
        ks.data.regs.get .sp = c1Sp ∧ ks.data.regs.get .a0 = 0x20#32)
      hrel7 (fun a ha => by rw [hdm7] at ha; exact hlocal₀ a ((hdom1' a).mp ((hdom2' a).mp
        ((hdom3 a).mp ((hdom5 a).mp ((hdom6 a).mp ha))))))
      (by
        simp [fetchPcsOfLeak]) (c1_main_pure_sub [0x948] (by decide)) (by
        have hsp7 : ks7.data.regs.get .sp = c1Sp := (hoth7 .sp (by decide) (by decide)).trans hsp6
        rcases hks7 : ks7 with ⟨⟨rf7, dm7, csrs7⟩, p7⟩
        rw [hks7] at hpc7 hsp7; dsimp only at hpc7 hsp7
        rw [show p7 = pcAt 0#32 0x948 by rw [hpc7]; decide +kernel]
        exact straightLineBlock_sound (cfg := Config.rv32imc) hcLi32b (by
          refine sl_addi (v := 0x20#32) (by rw [RegFile.get_x0]; rfl) fun r1 hr1 => ?_
          refine ⟨⟨by congr 1, rfl, by simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hsp7],
            by simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte]⟩, by simp [BitVec.zero_add]⟩))
  have hc8Pc : c8.pc = 0x94c#32 := by
    have h := hrel8.pcEq; rw [hpc8] at h; unfold pcAt at h; rw [BitVec.zero_add] at h
    have h' := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h
    rw [c1_int64_roundtrip, c1_int64_roundtrip] at h'; exact h'.symm
  obtain ⟨hE9', hrel9⟩ := step_evSet (h0 := 0x94c / 2) (sz := 2) hrel8 (by
    rw [hc8Pc]) (by
    decide) hEv20b (by decide)
  rw [ha08] at hE9' hrel9
  have h94e : (0x94c#32 : BitVec 32) + BitVec.ofNat 32 2 = 0x94e#32 := by decide +kernel
  let c9 : BioCoreState := { c8 with pc := 0x94e#32 }
  let sh9 : BioSharedState := { sh8 with eventBits := sh8.eventBits ||| (0x20#32).extractLsb' 0 24 }
  let ks9 : MachineState 32 :=
    { data := ks8.data, pc := Int64.ofBitVec ((0x94e#32 : BitVec 32).zeroExtend 64) }
  have hE9 : ∀ clks : List (BitVec 30), clks.length = [0x94c#32].length →
      CoreIoExec 1 c8 sh8 clks c9 sh9 [.evSet ((0x20#32).extractLsb' 0 24)] [0x94c#32] :=
        fun clks hl => by
    match clks, hl with | [clk], _ => simpa only [hc8Pc, h94e, c9] using hE9' clk
  have hrel9' : BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c9 sh9 ks9 := by
    simpa only [hc8Pc, h94e, c9, sh9, ks9] using hrel9
  have hE12 := coreIoExec_forall_trans hE1 hE2
  have hE13 := coreIoExec_forall_nil_right hE12 hE3
  have hE14 := coreIoExec_forall_trans hE13 hE4
  have hE15 := coreIoExec_forall_trans hE14 hE5
  have hE16 := coreIoExec_forall_nil_right hE15 hE6
  have hE17 := coreIoExec_forall_trans hE16 hE7
  have hE18 := coreIoExec_forall_nil_right hE17 hE8
  have hE19 := coreIoExec_forall_trans hE18 hE9
  have hdom12 : ∀ a, a ∈ ks2.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => (hdom2' a).trans (hdom1' a)
  have hdom13 : ∀ a, a ∈ ks3.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => (hdom3 a).trans (hdom12 a)
  have hdom15 : ∀ a, a ∈ ks5.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => (hdom5 a).trans (hdom13 a)
  have hdom16 : ∀ a, a ∈ ks6.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => (hdom6 a).trans (hdom15 a)
  have hdom17 : ∀ a, a ∈ ks7.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdm7]; exact hdom16 a
  have hdom18 : ∀ a, a ∈ ks8.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => (hdom8 a).trans (hdom17 a)
  have hoff12 := bioOffDmemPreserved_trans hdom1' (c01_flt hE1) hoff1 hoff2
  have hoff13 := bioOffDmemPreserved_trans hdom12 (c01_flt hE12) hoff12 hoff3
  have hoff14 := bioOffDmemPreserved_trans hdom13 (c01_flt hE13) hoff13 ⟨fun _ _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩
  have hoff15 := bioOffDmemPreserved_trans hdom13 (c01_flt hE14) hoff14 hoff5
  have hoff16 := bioOffDmemPreserved_trans hdom15 (c01_flt hE15) hoff15 hoff6
  have hoff17 := bioOffDmemPreserved_trans hdom16 (c01_flt hE16) hoff16 hoff7
  have hoff18 := bioOffDmemPreserved_trans hdom17 (c01_flt hE17) hoff17 hoff8
  have hoff19 := bioOffDmemPreserved_trans hdom18 (c01_flt hE18) hoff18 ⟨fun _ _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩
  have hev8 : sh8.eventBits = sh7.eventBits := (hE8 [0#30] rfl).comm_eq.2.1
  refine ⟨c9, sh9, ks9, st0', st1', st2', st3', st4', ?_, hrel9', rfl, hsp8,
    by dsimp only [ks9]; rw [hdm8, hdm7, hdm6]; exact hmem5,
    by dsimp only [sh9]; rw [hfif8, hfif7, hfif6]; exact hfif5p,
    fun f hne => by
      dsimp only [sh9]; rw [hfif8, hfif7, hfif6, hfif5o f hne]
      dsimp only [sh4]; rw [hfif3', hsh2Fif, Vec4.get_set_of_ne _ hne.symm],
    by dsimp only [sh9]; rw [hev8, hev7, hsh6Ev],
    hdom18, hoff19⟩
  simpa only [c1Wave2Pcs, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
    List.nil_append] using hE19

/-! ## 2. Top-Level Zero-Kraken-TCB Theorems for Core 1 (`p256_4core_c1`) -/

/-- **Core 1 Wave 1 (`_start 0x0000 → 0x08cc`, Zero Kraken in Statement):**
Starting directly from pure `BioIsa` reset state (`c.pc = 0#32`, `ImemMatchesImage (sh.imems.get 1)
(ecdsa4Img 1)`), Core 1 boots `sp = 0x0ed0`, pops 8-word hash `z` from FIFO 1, signals `ev0`
(`1#24`), and waits & clears `ev1` (`2#24`) in exact `c1Wave1Pcs.length` steps with exact
secret-independent PC trace `c1Wave1Pcs` and full IMEM/other-core/`extMem` framing. -/
theorem core1_boot_wave_exact
    (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (z restF1 : List (BitVec 32))
    (him : ImemMatchesImage (sh₀.imems.get 1) (ecdsa4Img 1))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0#32)
    (hz : z.length = 8)
    (hfif1 : (sh₀.fifos.get 1).entries = z ++ restF1)
    (hreadyEv1 :
      let shPre := { sh₀ with
        fifos := sh₀.fifos.set 1 { entries := restF1, lastRead := z.getLastD 0#32 }
        eventBits := sh₀.eventBits ||| (1#32).extractLsb' 0 24 }
      (2#32 &&& shPre.aggregatedEvents) ≠ 0#32) :
    let shPre := { sh₀ with
      fifos := sh₀.fifos.set 1 { entries := restF1, lastRead := z.getLastD 0#32 }
      eventBits := sh₀.eventBits ||| (1#32).extractLsb' 0 24 }
    ∃ (c' : BioCoreState) (sh' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = c1Wave1Pcs.length →
        CoreIoExec 1 c₀ sh₀ clks c' sh'
          (z.map (.fifoPop 1) ++ [.evSet ((1#32).extractLsb' 0 24),
            .evWait 2#32 shPre.aggregatedEvents,
            .evClr ((2#32).extractLsb' 0 24)]) c1Wave1Pcs) ∧
      c'.pc = 0x8cc#32 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.regs.get .sp = c1Sp ∧
      sh'.fifos = sh₀.fifos.set 1 { entries := restF1, lastRead := z.getLastD 0#32 } ∧
      sh'.eventBits = ((sh₀.eventBits ||| (1#32).extractLsb' 0 24) &&&
        ~~~((2#32).extractLsb' 0 24)) ∧
      (∀ other : CoreId, other ≠ 1 → sh'.imems.get other = sh₀.imems.get other) ∧
      (∀ w : BitVec 10, w.toNat < c01TextWordCount 1 →
        (sh'.imems.get 1).readWord w = (sh₀.imems.get 1).readWord w) ∧
      (∀ w : BitVec 30, 1024 ≤ w.toNat → sh'.extMem.readWord w = sh₀.extMem.readWord w) := by
  obtain ⟨hrel₀, hlocal₀, hmemInit⟩ := bioKrakenRelScratch_init him hnt hnp hpc
  -- Split `initDataWords 1 sh₀` into `[0x0a08..0x0fe0)` (374w) ++ `[0x0fe0..0x1000)` (8w = `oldZ`)
  have hwsLen0 : (initDataWords 1 sh₀).length = 382 := by rw [initDataWords_length]; rfl
  obtain ⟨ws, hwsEq, hwsLen⟩ : ∃ ws : List (BitVec 32),
    ws = initDataWords 1 sh₀ ∧ ws.length = 382 :=
    ⟨initDataWords 1 sh₀, rfl, hwsLen0⟩
  have hmemInit' : WordsAt 0x0a08#32 ws (initDmem 1 sh₀) := by rw [hwsEq]; exact hmemInit
  have hsp : ws = ws.take 374 ++ ws.drop 374 := (List.take_append_drop 374 ws).symm
  have hmemSplit : (WordsAt (c1Sp + 0x110#32) (ws.drop 374) ⋆ WordsAt 0x0a08#32 (ws.take 374))
      (initDmem 1 sh₀) := by
    rw [hsp, wordsAt_append 0x0a08#32 _ _ (by
      simp only [List.length_take, List.length_drop,
      hwsLen]; omega)] at hmemInit'
    have hl : (ws.take 374).length = 374 := by simp only [List.length_take, hwsLen]; omega
    have ha : (0x0a08#32 : BitVec 32) + BitVec.ofNat 32 (4 * 374) = c1Sp + 0x110#32 := by
      decide +kernel
    rw [hl, ha, Std.ExtHashMap.sep_comm] at hmemInit'
    exact hmemInit'
  obtain ⟨c', sh', ks', hE, hrel', hpc', _, _, hsp', hfif', hev', _, hoff'⟩ :=
    c1_wave1_boot_io hrel₀ hlocal₀ (by unfold pcAt; rfl) (by simp only [List.length_drop, hwsLen])
      hz hmemSplit hfif1 hreadyEv1
  have hE0 := hE (List.replicate c1Wave1Pcs.length 0#30) (List.length_replicate ..)
  refine ⟨c', sh', hE, hpc', hrel'.notTrapped, hrel'.noPending,
    (hrel'.regsEq .sp (by decide)).symm.trans hsp', hfif', hev',
    hE0.other_imem_eq,
    fun w hw => hoff'.2.1 w fun k hk hmem => ?_,
    fun w hw => hoff'.2.2 w fun k hk hmem => ?_⟩
  · have hlt : ((0#20 ++ w ++
      0#2 : BitVec 32) + BitVec.ofNat 32 k).toNat < (c01TextBytes 1).size := by
      rw [c01TextBytes_size]
      have h1 : (0#20 ++ w ++ 0#2 : BitVec 32).toNat = 4 * w.toNat := by wnf_omega
      have h2 : ((0#20 ++ w ++ 0#2 : BitVec 32) + BitVec.ofNat 32 k).toNat = 4 * w.toNat + k := by
        have := w.isLt; simp only [BitVec.toNat_add, h1, BitVec.toNat_ofNat]; omega
      omega
    exact hrel₀.codeDisj _ hmem ⟨by simp, by simpa using hlt⟩
  · have hge : 0x1000 ≤ ((w ++ 0#2 : BitVec 32) + BitVec.ofNat 32 k).toNat := by
      have := w.isLt; wnf_omega
    exact Nat.not_lt.mpr hge (hlocal₀ _ hmem)

/-- **Core 1 Constant-Time Boot Wave (`core1_boot_wave_ct`, Zero Kraken in Statement):**
For ANY two secret 8-word hashes `z₁, z₂`, Core 1's architectural `corePcTrace` over Wave 1
is **bit-for-bit identical** (`c1Wave1Pcs ++ [0x8cc#32]`). -/
theorem core1_boot_wave_ct
    (s₁ s₂ : BioSystem) (z₁ z₂ rest₁ rest₂ : List (BitVec 32)) (clks : List (BitVec 30))
    (hen₁ : s₁.coreEnabled.get 1 = true) (hen₂ : s₂.coreEnabled.get 1 = true)
    (him₁ : ImemMatchesImage (s₁.shared.imems.get 1) (ecdsa4Img 1))
    (him₂ : ImemMatchesImage (s₂.shared.imems.get 1) (ecdsa4Img 1))
    (hnt₁ : (s₁.cores.get 1).trapped = false) (hnp₁ : (s₁.cores.get 1).pendingWb = none)
    (hpc₁ : (s₁.cores.get 1).pc = 0#32)
    (hnt₂ : (s₂.cores.get 1).trapped = false) (hnp₂ : (s₂.cores.get 1).pendingWb = none)
    (hpc₂ : (s₂.cores.get 1).pc = 0#32)
    (hz₁ : z₁.length = 8) (hz₂ : z₂.length = 8)
    (hf₁ : (s₁.shared.fifos.get 1).entries = z₁ ++ rest₁)
    (hf₂ : (s₂.shared.fifos.get 1).entries = z₂ ++ rest₂)
    (hr₁ : (2#32 &&& ({ s₁.shared with
      fifos := s₁.shared.fifos.set 1 { entries := rest₁, lastRead := z₁.getLastD 0#32 }
      eventBits := s₁.shared.eventBits |||
        (1#32).extractLsb' 0 24 } : BioSharedState).aggregatedEvents) ≠ 0#32)
    (hr₂ : (2#32 &&& ({ s₂.shared with
      fifos := s₂.shared.fifos.set 1 { entries := rest₂, lastRead := z₂.getLastD 0#32 }
      eventBits := s₂.shared.eventBits |||
        (1#32).extractLsb' 0 24 } : BioSharedState).aggregatedEvents) ≠ 0#32)
    (hcl : clks.length = c1Wave1Pcs.length) :
    VexPerspective.corePcTrace 1 s₁ (clks.map fun clk => .coreStep 1 clk) =
      VexPerspective.corePcTrace 1 s₂ (clks.map fun clk => .coreStep 1 clk) ∧
    VexPerspective.corePcTrace 1 s₁ (clks.map fun clk => .coreStep 1 clk) =
      c1Wave1Pcs ++ [0x8cc#32] := by
  obtain ⟨c₁', sh₁', hE₁, hpc₁',
    _⟩ := core1_boot_wave_exact _ _ z₁ rest₁ him₁ hnt₁ hnp₁ hpc₁ hz₁ hf₁ hr₁
  obtain ⟨c₂', sh₂', hE₂, hpc₂',
    _⟩ := core1_boot_wave_exact _ _ z₂ rest₂ him₂ hnt₂ hnp₂ hpc₂ hz₂ hf₂ hr₂
  have ht₁ := coreIoExec_corePcTrace_self hen₁ (hE₁ clks hcl)
  have ht₂ := coreIoExec_corePcTrace_self hen₂ (hE₂ clks hcl)
  rw [hpc₁'] at ht₁; rw [hpc₂'] at ht₂
  exact ⟨ht₁.trans ht₂.symm, ht₁⟩

/-- **Core 1 Exact Park Step (`0x0a04: c.j +0`, Zero Kraken in Statement):**
At `c1ParkPc = 0x0a04#32`, Core 1 parks indefinitely under ANY `BioCoreEnv` with zero state
mutation. -/
theorem core1_park_exact (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : ImemMatchesImage (sh.imems.get 1) (ecdsa4Img 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = c1ParkPc) :
    stepCore 1 c sh env = (c, sh, .stepped) := by
  have hfetch : bioFetchHalf 1 sh c.pc = 0xa001#16 := by
    rw [hpc]
    have hw := ecdsa4_readWord_eq him (idx := 0x0a04 / 4) (by rw [ecdsa4ImemWords_length]; decide)
    have hval : (ecdsa4ImemWords 1)[0x0a04 / 4]'(by rw [ecdsa4ImemWords_length]; decide) =
        (ecdsa4ImemWords 1)[641]'(by rw [ecdsa4ImemWords_length]; decide) := rfl
    unfold bioFetchHalf bioReadHalf
    have hlo : c1ParkPc.getLsbD 1 = false := by decide +kernel
    rw [hlo]; simp only [Bool.false_eq_true, ↓reduceIte]
    have heq : bioReadWord32 1 sh c1ParkPc = (ecdsa4ImemWords 1)[641]'(by
      rw [ecdsa4ImemWords_length]; decide) := by
      simpa only [c1ParkPc] using hw
    rw [heq]; decide +kernel
  exact stepCore_park_cJ_zero 1 c sh env hnt hnp (by rw [hpc]; decide +kernel) hfetch

/-- **Core 1 Fabricated `1,202`-FF `qPicoRv32` Park Loop Lift (Zero Kraken in Statement):**
Lifts arbitrary `n`-step parked execution of Core 1 at `0x0a04#32` directly onto fabricated
`runPicoCoreStream` under arbitrary `BusLive readys` wait states. -/
theorem core1_park_qPicoRv32_lift (q : PicoRv32State) (c : BioCoreState) (sh : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys) (hrel : CoreBoundaryRel 1 q c sh)
    (him : ImemMatchesImage (sh.imems.get 1) (ecdsa4Img 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = c1ParkPc)
    (hnoq : NoQuantaRdAt 1 sh (c.pc + 2#32)) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs t0 K stepEnvs ∧
      runPicoCoreStream 1 q sh envs readys t0 K = (q', sh) ∧
      CoreBoundaryRel 1 q' c sh := by
  have hfetch : bioFetchHalf 1 sh c.pc = 0xa001#16 := by
    rw [hpc]
    have hw := ecdsa4_readWord_eq him (idx := 0x0a04 / 4) (by rw [ecdsa4ImemWords_length]; decide)
    unfold bioFetchHalf bioReadHalf
    have hlo : c1ParkPc.getLsbD 1 = false := by decide +kernel
    rw [hlo]; simp only [Bool.false_eq_true, ↓reduceIte]
    have heq : bioReadWord32 1 sh c1ParkPc = (ecdsa4ImemWords 1)[641]'(by
      rw [ecdsa4ImemWords_length]; decide) := by
      simpa only [c1ParkPc] using hw
    rw [heq]; decide +kernel
  exact qPicoRv32_park_cJ_zero_lift 1 q c sh envs readys t0 n hlive hrel hnt hnp
    (by rw [hpc]; decide +kernel) hfetch hnoq

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C1
