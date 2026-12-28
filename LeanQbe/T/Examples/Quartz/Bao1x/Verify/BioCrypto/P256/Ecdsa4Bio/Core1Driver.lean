/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core1Phases
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519Multi.Common
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 1 (`p256_4core_c1`) Top-Level Driver & Zero-Kraken-TCB Theorems (`Ecdsa4Bio.Core1Driver`)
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

private theorem c1_park_fetchHalf {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get 1) (ecdsa4Img 1)) :
    bioFetchHalf 1 sh c1ParkPc = 0xa001#16 := by
  have hw := ecdsa4_readWord_eq him (idx := 0x0a04 / 4) (by rw [ecdsa4ImemWords_length]; decide)
  unfold bioFetchHalf bioReadHalf
  rw [show c1ParkPc.getLsbD 1 = false by decide +kernel]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show bioReadWord32 1 sh c1ParkPc =
    (ecdsa4ImemWords 1)[641]'(by rw [ecdsa4ImemWords_length]; decide) from by
      simpa only [c1ParkPc] using hw]
  decide +kernel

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
  have hwsLen0 : (initDataWords 1 sh₀).length = 382 := by
    rw [initDataWords_length]
    rfl
  obtain ⟨ws, hwsEq, hwsLen⟩ : ∃ ws : List (BitVec 32),
      ws = initDataWords 1 sh₀ ∧ ws.length = 382 := ⟨initDataWords 1 sh₀, rfl, hwsLen0⟩
  have hmemInit' : WordsAt 0x0a08#32 ws (initDmem 1 sh₀) := hwsEq ▸ hmemInit
  have hmemSplit : (WordsAt (c1Sp + 0x110#32) (ws.drop 374) ⋆ WordsAt 0x0a08#32 (ws.take 374))
      (initDmem 1 sh₀) := by
    rw [(List.take_append_drop 374 ws).symm,
      wordsAt_append 0x0a08#32 _ _
        (by simp only [List.length_take, List.length_drop, hwsLen]; omega),
      show (ws.take 374).length = 374 by
        simp only [List.length_take, hwsLen]
        omega,
      show (0x0a08#32 : BitVec 32) + BitVec.ofNat 32 (4 * 374) = c1Sp + 0x110#32 by decide +kernel,
      Std.ExtHashMap.sep_comm] at hmemInit'
    exact hmemInit'
  obtain ⟨c', sh', ks', hE, hrel', hpc', _, _, hsp', hfif', hev', _, hoff'⟩ :=
    c1_wave1_boot_io hrel₀ hlocal₀ (by unfold pcAt; rfl) (by simp only [List.length_drop, hwsLen])
      hz hmemSplit hfif1 hreadyEv1
  have hE0 := hE (List.replicate c1Wave1Pcs.length 0#30) (List.length_replicate ..)
  refine ⟨c', sh', hE, hpc', hrel'.notTrapped, hrel'.noPending,
    (hrel'.regsEq .sp (by decide)).symm.trans hsp', hfif', hev', hE0.other_imem_eq,
    fun w hw => hoff'.2.1 w fun k hk hmem => hrel₀.codeDisj _ hmem ⟨by simp, by
      rw [c01TextBytes_size]
      have h1 : (0#20 ++ w ++ 0#2 : BitVec 32).toNat = 4 * w.toNat := by wnf_omega
      have := w.isLt
      simp only [BitVec.toNat_add, h1, BitVec.toNat_ofNat]
      omega⟩,
    fun w hw => hoff'.2.2 w fun k hk hmem =>
      Nat.not_lt.mpr (by have := w.isLt; wnf_omega :
        0x1000 ≤ ((w ++ 0#2 : BitVec 32) + BitVec.ofNat 32 k).toNat) (hlocal₀ _ hmem)⟩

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
  obtain ⟨_, _, hE₁, hpc₁', _⟩ :=
    core1_boot_wave_exact _ _ z₁ rest₁ him₁ hnt₁ hnp₁ hpc₁ hz₁ hf₁ hr₁
  obtain ⟨_, _, hE₂, hpc₂', _⟩ :=
    core1_boot_wave_exact _ _ z₂ rest₂ him₂ hnt₂ hnp₂ hpc₂ hz₂ hf₂ hr₂
  have ht₁ := hpc₁' ▸ coreIoExec_corePcTrace_self hen₁ (hE₁ clks hcl)
  have ht₂ := hpc₂' ▸ coreIoExec_corePcTrace_self hen₂ (hE₂ clks hcl)
  exact ⟨ht₁.trans ht₂.symm, ht₁⟩

theorem core1_park_exact (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : ImemMatchesImage (sh.imems.get 1) (ecdsa4Img 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = c1ParkPc) :
    stepCore 1 c sh env = (c, sh, .stepped) :=
  stepCore_park_cJ_zero 1 c sh env hnt hnp (by rw [hpc]; decide +kernel)
    (hpc ▸ c1_park_fetchHalf him)

theorem core1_park_qPicoRv32_lift (q : PicoRv32State) (c : BioCoreState) (sh : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys) (hrel : CoreBoundaryRel 1 q c sh)
    (him : ImemMatchesImage (sh.imems.get 1) (ecdsa4Img 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = c1ParkPc)
    (hnoq : NoQuantaRdAt 1 sh (c.pc + 2#32)) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs t0 K stepEnvs ∧
      runPicoCoreStream 1 q sh envs readys t0 K = (q', sh) ∧
      CoreBoundaryRel 1 q' c sh :=
  qPicoRv32_park_cJ_zero_lift 1 q c sh envs readys t0 n hlive hrel hnt hnp
    (by rw [hpc]; decide +kernel) (hpc ▸ c1_park_fetchHalf him) hnoq

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C1
