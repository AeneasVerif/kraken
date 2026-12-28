/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.Stage2Compose
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.EndToEnd
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.StaticThreePlusOne
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# BaoWeb `3+1` Core 3 GHASH Framing, Host Reload & Step Commutation
(`P256.Ecdsa3Bio.ThreePlusOneGhashBase`)

Foundation for live `P256/Ecdsa3Bio ⊗ Ghash` `3+1` co-existence:
1. `checkGhashPcAllowed3` + `ecdsa3Ghash_stepSystem_core3_frame_congr`: via
   `BioIsa.Clean.stepCore_eq_clean_of_wellFormed`, proves exact `StateEq3` congruence, `StateEq012`
   framing, `NoQuantumAccess 3`, and auxiliary-state preservation across EVERY instruction of
   `ghash_shoup22_dma_c3` (`updatePcs`, `oneShotPcs`, and `0x10#32`).
2. `ecdsa3_hostReload012_preserves_ghash_core3`: host reloading Cores `0..2` with
   `p256_3core_c{0,1,2}` via `hostReload012Evs` preserves Core `3`'s Shoup-22 GHASH image,
   key table (`GhashCore3KeyInstalled`), `GhashCore3PollReady`, mailbox, and filter (`StateEq3`).
3. `ecdsa3_ghash_step_commute` & `ecdsa3_ghash_step_commute_poll`: exact single-step commutation
   between ANY Cluster `012` ECDSA step and ANY Core `3` GHASH step (including direct
   `threePlusOne_step_commute` at `pc = 0x10#32`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

open Kraken
open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash

@[expose] public section

/-! ## 1. Core `3` `ghash_shoup22_dma_c3` Clean Frame, Congruence & `NoQuantumAccess 3` -/

/-- Decidable per-PC check certifying `isGhashAllowedBioInstr` on `ghashImg`. -/
noncomputable def checkGhashPcAllowed3 (off : Nat) : Bool :=
  let lo16 := readU16LE ghashImg off
  let full32 := readU32LE ghashImg off
  decide (off % 2 = 0) && decide (off < 706) &&
  match bioDecode lo16 full32 with
  | some d => decide (off + d.size ≤ 708) && isGhashAllowedBioInstr d
  | none => false

private theorem bioReadHalf_eq_bytes3 (sh : BioSharedState) (a : BitVec 32)
    (hae : a.toNat % 2 = 0) (hlt : a.toNat + 2 ≤ 708) :
    bioReadHalf 3 sh a = bioReadByte 3 sh (a + 1#32) ++ bioReadByte 3 sh a := by
  have hm4 : a.toNat % 4 = 0 ∨ a.toNat % 4 = 2 := by omega
  have haAl : (a + 1#32) &&& ~~~3#32 = a &&& ~~~3#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hm : (~~~3#32 : BitVec 32).toNat = 2 ^ 32 - 4 := by decide
    rw [hm]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_and]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ j =>
      cases j with
      | zero =>
        have : Nat.testBit (2 ^ 32 - 4) 1 = false := by decide
        simp [this]
      | succ m =>
        have hlt32 : a.toNat + 1 < 2 ^ 32 := by omega
        rw [Nat.mod_eq_of_lt hlt32]
        have hq : (a.toNat + 1) / 4 = a.toNat / 4 := by omega
        simp only [Nat.testBit_succ, Nat.div_div_eq_div_mul]
        rw [show (2 : Nat) * 2 = 4 from rfl, hq]
  have hLane0 : (a.extractLsb' 0 2).toNat = a.toNat % 4 := by simp [BitVec.extractLsb']
  have hLane1 : ((a + 1#32).extractLsb' 0 2).toNat = a.toNat % 4 + 1 := by
    simp only [BitVec.extractLsb', BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_zero]
    omega
  have hBit1 : a.getLsbD 1 = decide (a.toNat % 4 = 2) := by
    simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have : a.toNat / 2 % 2 = 1 ↔ a.toNat % 4 = 2 := by omega
    simp [this]
  have hSplitLo : ∀ w : BitVec 32,
      w.extractLsb' 0 16 = w.extractLsb' 8 8 ++ w.extractLsb' 0 8 := fun _ => by wnf_omega
  have hSplitHi : ∀ w : BitVec 32,
      w.extractLsb' 16 16 = w.extractLsb' 24 8 ++ w.extractLsb' 16 8 := fun _ => by wnf_omega
  have hRdEq : bioReadWord32 3 sh (a + 1#32) = bioReadWord32 3 sh a := by
    unfold bioReadWord32 routeAddr; rw [haAl]
  unfold bioReadHalf bioReadByte
  rw [hRdEq, hBit1]
  rcases hm4 with h0m | h2m
  · have hl0 : (a.extractLsb' 0 2) = 0#2 := BitVec.eq_of_toNat_eq (by rw [hLane0, h0m]; rfl)
    have hl1 : ((a + 1#32).extractLsb' 0 2) = 1#2 :=
      BitVec.eq_of_toNat_eq (by rw [hLane1, h0m]; rfl)
    rw [h0m]
    simp only [hl0, hl1]
    exact hSplitLo _
  · have hl0 : (a.extractLsb' 0 2) = 2#2 := BitVec.eq_of_toNat_eq (by rw [hLane0, h2m]; rfl)
    have hl1 : ((a + 1#32).extractLsb' 0 2) = 3#2 :=
      BitVec.eq_of_toNat_eq (by rw [hLane1, h2m]; rfl)
    simp only [h2m, decide_true, ↓reduceIte, hl0, hl1]
    exact hSplitHi _

private theorem bioFetch_eq_readU_ghash3 {sh : BioSharedState} (him : GhashImemOk sh.imems)
    {pc : BitVec 32} (heven : pc.toNat % 2 = 0) (hlt : pc.toNat < 706) :
    bioFetchHalf 3 sh pc = readU16LE ghashImg pc.toNat ∧
    (pc.toNat + 4 ≤ 708 → bioFetchWord32 3 sh pc = readU32LE ghashImg pc.toNat) := by
  have hcode := ghashCodeMatchesImage him
  have hhalf : ∀ a : BitVec 32, a.toNat % 2 = 0 → a.toNat + 2 ≤ 708 →
      bioReadHalf 3 sh a = readU16LE ghashImg a.toNat := by
    intro a hae halt
    have h0 := hcode.2.2 a.toNat (by rw [ghashImg_size]; omega)
    have h1 := hcode.2.2 (a.toNat + 1) (by rw [ghashImg_size]; omega)
    have ha0 : 0#32 + BitVec.ofNat 32 a.toNat = a := by
      apply BitVec.eq_of_toNat_eq; simp
    have ha1 : 0#32 + BitVec.ofNat 32 (a.toNat + 1) = a + 1#32 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat]
      omega
    rw [ha0] at h0
    rw [ha1] at h1
    rw [bioReadHalf_eq_bytes3 sh a hae halt, h0, h1]
    rfl
  refine ⟨hhalf pc heven (by omega), fun h4 => ?_⟩
  unfold bioFetchWord32 readU32LE
  have he2 : (pc + 2#32).toNat = pc.toNat + 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hhalf pc heven (by omega), hhalf (pc + 2#32) (by omega) (by omega), he2]
  unfold readU16LE
  wnf_omega

private theorem pc_align_of_even {pc : BitVec 32} (heven : pc.toNat % 2 = 0) :
    (pc &&& ~~~1#32) = pc := by
  wnf_omega

private theorem readBioReg_rv32eOrClk (c : BioCoreState) (sh₁ sh₂ : BioSharedState)
    (env : BioCoreEnv) (r : Reg) (hr : isRv32eOrClkReg r = true) :
    readBioReg 3 c sh₁ env r = readBioReg 3 c sh₂ env r := by
  cases r <;> first | exact absurd hr (by decide) | rfl

private theorem bioReadWord32_congr3 {sh₁ sh₂ : BioSharedState}
    (him : sh₁.imems.get 3 = sh₂.imems.get 3) (hext : sh₁.extMem = sh₂.extMem)
    (hflt : sh₁.filter = sh₂.filter) (a : BitVec 32) :
    bioReadWord32 3 sh₁ a = bioReadWord32 3 sh₂ a := by
  unfold bioReadWord32
  rw [hflt]
  cases routeAddr sh₂.filter a <;> simp [him, hext]

private theorem bioWriteMasked_congr3 {sh₁ sh₂ : BioSharedState}
    (him : sh₁.imems.get 3 = sh₂.imems.get 3) (hext : sh₁.extMem = sh₂.extMem)
    (hflt : sh₁.filter = sh₂.filter) (addr w : BitVec 32) (strb : BitVec 4) :
    let sh₁' := bioWriteMasked 3 sh₁ addr w strb
    let sh₂' := bioWriteMasked 3 sh₂ addr w strb
    sh₁'.imems.get 3 = sh₂'.imems.get 3 ∧ sh₁'.extMem = sh₂'.extMem ∧
    sh₁'.filter = sh₂'.filter ∧
    (∀ c : CoreId, c ≠ 3 → sh₁'.imems.get c = sh₁.imems.get c) ∧
    sh₁'.fifos = sh₁.fifos ∧ sh₂'.fifos = sh₂.fifos ∧ sh₁'.gpio = sh₁.gpio ∧
    sh₁'.eventBits = sh₁.eventBits ∧ sh₁'.fifoEvents = sh₁.fifoEvents ∧
    sh₁'.filter = sh₁.filter ∧ sh₁'.irqCfg = sh₁.irqCfg := by
  have hr : routeAddr sh₁.filter addr = routeAddr sh₂.filter addr := by rw [hflt]
  unfold bioWriteMasked
  rw [hr]
  cases routeAddr sh₂.filter addr with
  | localRam widx =>
    exact ⟨by simp [Vec4.get_set_same, him], hext, hflt,
      fun c hc => Vec4.get_set_of_ne _ hc.symm _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | bdmaPeri _ _ | bdmaMem _ _ =>
    exact ⟨him, by simp [hext], hflt, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | bdmaUnmapped =>
    exact ⟨him, hext, hflt, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalBioEffects_congr3 {sh₁ sh₂ : BioSharedState}
    (him : sh₁.imems.get 3 = sh₂.imems.get 3) (hext : sh₁.extMem = sh₂.extMem)
    (hflt : sh₁.filter = sh₂.filter) (eff : Kraken.RISCV.Effects 32) :
    match evalBioEffects 3 sh₁ eff, evalBioEffects 3 sh₂ eff with
    | none, none => True
    | some (st₁, sh₁'), some (st₂, sh₂') =>
      st₁ = st₂ ∧ sh₁'.imems.get 3 = sh₂'.imems.get 3 ∧
      sh₁'.extMem = sh₂'.extMem ∧ sh₁'.filter = sh₂'.filter ∧
      (∀ c : CoreId, c ≠ 3 → sh₁'.imems.get c = sh₁.imems.get c) ∧
      sh₁'.fifos = sh₁.fifos ∧ sh₂'.fifos = sh₂.fifos ∧ sh₁'.gpio = sh₁.gpio ∧
      sh₁'.eventBits = sh₁.eventBits ∧ sh₁'.fifoEvents = sh₁.fifoEvents ∧
      sh₁'.filter = sh₁.filter ∧ sh₁'.irqCfg = sh₁.irqCfg
    | _, _ => False := by
  induction eff generalizing sh₁ sh₂ with
  | done st =>
    exact ⟨rfl, him, hext, hflt, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () him hext hflt
  | nonmem_load _ addr bits _ ih =>
    simp only [evalBioEffects, bioReadByte, bioReadHalf,
      bioReadWord32_congr3 him hext hflt addr]
    exact ih _ _ him hext hflt
  | @nonmem_store dmem addr bits v ret ih =>
    simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32]
    have hStep : ∀ (w : BitVec 32) (strb : BitVec 4),
        let sh₁' := bioWriteMasked 3 sh₁ addr w strb
        let sh₂' := bioWriteMasked 3 sh₂ addr w strb
        match evalBioEffects 3 sh₁' (ret dmem), evalBioEffects 3 sh₂' (ret dmem) with
        | none, none => True
        | some (st₁, sh₁''), some (st₂, sh₂'') =>
          st₁ = st₂ ∧ sh₁''.imems.get 3 = sh₂''.imems.get 3 ∧
          sh₁''.extMem = sh₂''.extMem ∧ sh₁''.filter = sh₂''.filter ∧
          (∀ c : CoreId, c ≠ 3 → sh₁''.imems.get c = sh₁.imems.get c) ∧
          sh₁''.fifos = sh₁.fifos ∧ sh₂''.fifos = sh₂.fifos ∧ sh₁''.gpio = sh₁.gpio ∧
          sh₁''.eventBits = sh₁.eventBits ∧ sh₁''.fifoEvents = sh₁.fifoEvents ∧
          sh₁''.filter = sh₁.filter ∧ sh₁''.irqCfg = sh₁.irqCfg
        | _, _ => False := fun w strb => by
      obtain ⟨h1, h2, h3, h4, h5, h5b, h6, h7, h8, h9, h10⟩ :=
        bioWriteMasked_congr3 him hext hflt addr w strb
      have hRec := ih dmem h1 h2 h3
      cases he1 : evalBioEffects 3 (bioWriteMasked 3 sh₁ addr w strb) (ret dmem) with
      | none =>
        cases he2 : evalBioEffects 3 (bioWriteMasked 3 sh₂ addr w strb) (ret dmem) with
        | none => simp only [he1, he2]
        | some _ => simp only [he1, he2] at hRec
      | some p1 =>
        cases he2 : evalBioEffects 3 (bioWriteMasked 3 sh₂ addr w strb) (ret dmem) with
        | none => simp only [he1, he2] at hRec
        | some p2 =>
          simp only [he1, he2] at hRec ⊢
          rcases hRec with ⟨r1, r2, r3, r4, r5, r6, r6b, r7, r8, r9, r10, r11⟩
          exact ⟨r1, r2, r3, r4, fun c hc => (r5 c hc).trans (h4 c hc), r6.trans h5, r6b.trans h5b,
            r7.trans h6, r8.trans h7, r9.trans h8, r10.trans h9, r11.trans h10⟩
    by_cases h8 : (bits == 8) = true
    · simp only [h8, ↓reduceIte]; exact hStep _ _
    · by_cases h16 : (bits == 16) = true
      · simp only [h8, h16, ↓reduceIte]; exact hStep _ _
      · simp only [h8, h16]; exact hStep _ _
  | gp_unaligned _ _ | unimplemented _ | divide_error | unaligned_sp _ | undefined _ =>
    trivial

private theorem execBioDatapathOp_congr3 {sh₁ sh₂ : BioSharedState}
    (him : sh₁.imems.get 3 = sh₂.imems.get 3) (hext : sh₁.extMem = sh₂.extMem)
    (hflt : sh₁.filter = sh₂.filter) (er : RegFile 32) (pc32 : BitVec 32)
    (op : Operation) (sz : Nat) (rd? : Option Reg) :
    match execBioDatapathOp 3 sh₁ er pc32 op sz rd?, execBioDatapathOp 3 sh₂ er pc32 op sz rd? with
    | none, none => True
    | some (npc₁, wb₁, sh₁'), some (npc₂, wb₂, sh₂') =>
      npc₁ = npc₂ ∧ wb₁ = wb₂ ∧ sh₁'.imems.get 3 = sh₂'.imems.get 3 ∧
      sh₁'.extMem = sh₂'.extMem ∧ sh₁'.filter = sh₂'.filter ∧
      (∀ c : CoreId, c ≠ 3 → sh₁'.imems.get c = sh₁.imems.get c) ∧
      sh₁'.fifos = sh₁.fifos ∧ sh₂'.fifos = sh₂.fifos ∧ sh₁'.gpio = sh₁.gpio ∧
      sh₁'.eventBits = sh₁.eventBits ∧ sh₁'.fifoEvents = sh₁.fifoEvents ∧
      sh₁'.filter = sh₁.filter ∧ sh₁'.irqCfg = sh₁.irqCfg
    | _, _ => False := by
  unfold execBioDatapathOp
  dsimp only
  letI : Kraken.Labels := ⟨fun _ => none⟩
  generalize heff : Operation.interp Config.rv32imc op _ _ _ _ = eff
  have hE' := evalBioEffects_congr3 him hext hflt eff
  cases he1 : evalBioEffects 3 sh₁ eff with
  | none =>
    cases he2 : evalBioEffects 3 sh₂ eff with
    | some _ => simp only [he1, he2] at hE'
    | none =>
      unfold execMisalignedFallback
      dsimp only
      cases op with
      | LH _ src | LHU _ src | LW _ src =>
        simp [bioReadHalf, bioReadWord32_congr3 him hext hflt, him, hext, hflt]
      | SH rs2 dst => exact ⟨rfl, rfl, bioWriteMasked_congr3 him hext hflt _ _ _⟩
      | SW rs2 dst => exact ⟨rfl, rfl, bioWriteMasked_congr3 him hext hflt _ _ _⟩
      | _ => trivial
  | some p1 =>
    cases he2 : evalBioEffects 3 sh₂ eff with
    | none => simp only [he1, he2] at hE'
    | some p2 =>
      simp only [he1, he2] at hE'
      rcases hE' with ⟨h1, r2, r3, r4, r5, r6, r6b, r7, r8, r9, r10, r11⟩
      exact ⟨by rw [h1], by rw [h1], r2, r3, r4, r5, r6, r6b, r7, r8, r9, r10, r11⟩

/-- **Clean Architectural Core `3` Frame, Congruence & `NoQuantumAccess 3`:**
For ANY instruction of `ghash_shoup22_dma_c3` (`checkGhashPcAllowed3 (s₁.cores.get 3).pc.toNat`),
stepping Core `3` via `BioIsa.stepSystem`:
1. Satisfies exact `StateEq3` congruence (`StateEq3 s₁ s₂ → StateEq3 r₁ r₂`),
2. Leaves Cluster `012` bit-for-bit untouched (`StateEq012 s₁ r₁`),
3. Preserves `coreEnabled.get 3`, `quantumEpoch`, `gpio`, and `irqCfg`,
4. Satisfies `NoQuantumAccess 3 (s₁.cores.get 3) s₁.shared`! -/
theorem ecdsa3Ghash_stepSystem_core3_frame_congr {s₁ s₂ : BioSystem} (clk : BitVec 30)
    (h3 : StateEq3 s₁ s₂)
    (him : GhashImemOk s₁.shared.imems) (hnp : (s₁.cores.get 3).pendingWb = none)
    (hchk : checkGhashPcAllowed3 (s₁.cores.get 3).pc.toNat = true) :
    let r₁ := (stepSystem s₁ (.coreStep 3 clk)).1
    let r₂ := (stepSystem s₂ (.coreStep 3 clk)).1
    StateEq3 r₁ r₂ ∧ StateEq012 s₁ r₁ ∧
    r₁.coreEnabled.get 3 = s₁.coreEnabled.get 3 ∧
    r₁.quantumEpoch = s₁.quantumEpoch ∧
    r₁.shared.gpio = s₁.shared.gpio ∧
    r₁.shared.irqCfg = s₁.shared.irqCfg ∧
    NoQuantumAccess 3 (s₁.cores.get 3) s₁.shared := by
  let c := s₁.cores.get 3
  have hc2 : s₂.cores.get 3 = c := h3.1.symm
  have him2 : GhashImemOk s₂.shared.imems := by unfold GhashImemOk; rw [← h3.2.2.1]; exact him
  unfold checkGhashPcAllowed3 at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨heven, hlt706⟩, hbody⟩
  cases hbd : bioDecode (readU16LE ghashImg c.pc.toNat) (readU32LE ghashImg c.pc.toNat) with
  | none => rw [hbd] at hbody; cases hbody
  | some d =>
    rw [hbd] at hbody
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
    rcases hbody with ⟨hEnd, hall⟩
    have hpcAl : (c.pc &&& ~~~1#32) = c.pc := pc_align_of_even heven
    have mkDec : ∀ sh, GhashImemOk sh.imems →
        bioDecode (bioFetchHalf 3 sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 3 sh (c.pc &&& ~~~1#32)) = some d := by
      intro sh hsh
      have ⟨hlo, hfull⟩ := bioFetch_eq_readU_ghash3 hsh heven hlt706
      rw [hpcAl, hlo]
      by_cases h32 : ((readU16LE ghashImg c.pc.toNat).extractLsb' 0 2 == 3#2) = true
      · have hsz4 : d.size = 4 := by
          simp only [bioDecode, h32, ↓reduceIte] at hbd
          cases hd32 : decode32 .RV32 (readU32LE ghashImg c.pc.toNat) with
          | none => simp [hd32] at hbd
          | some i0 =>
            simp only [hd32] at hbd
            split at hbd
            · cases hbd
            · cases hbd; rfl
        rw [hfull (by omega), hbd]
      · unfold bioDecode at hbd ⊢
        rw [ite_eq_right h32] at hbd ⊢
        exact hbd
    unfold isGhashAllowedBioInstr at hall
    dsimp only at hall
    simp only [Bool.and_eq_true] at hall
    rcases hall with ⟨⟨⟨⟨hwf, _⟩, hrdLt⟩, hs1Ok⟩, hs2Ok⟩
    have hArchFifo : archFifoRdMask d.instr.op = 0#4 := by
      rcases hop : opSrcRegs d.instr.op with ⟨s1, s2⟩
      rw [hop] at hs1Ok hs2Ok
      simp only [archFifoRdMask, hop]
      dsimp only at hs1Ok hs2Ok ⊢
      cases s1 with
      | none =>
        cases s2 with
        | none => rfl
        | some r2 => cases r2 <;> first | exact absurd hs2Ok (by decide) | rfl
      | some r1 =>
        cases s2 with
        | none => cases r1 <;> first | exact absurd hs1Ok (by decide) | rfl
        | some r2 =>
          have h1 : fifoMaskOfReg r1 = 0#4 := by
            cases r1 <;> first | exact absurd hs1Ok (by decide) | rfl
          have h2 : fifoMaskOfReg r2 = 0#4 := by
            cases r2 <;> first | exact absurd hs2Ok (by decide) | rfl
          change (fifoMaskOfReg r1 ||| fifoMaskOfReg r2) = 0#4
          rw [h1, h2]; rfl
    have hArchEv : archEventRd d.instr.op = false := by
      rcases hop : opSrcRegs d.instr.op with ⟨s1, s2⟩
      rw [hop] at hs1Ok hs2Ok
      simp only [archEventRd, hop]
      dsimp only at hs1Ok hs2Ok ⊢
      have hne : ∀ o : Option Reg,
          (match o with | none => true | some r => isRv32eOrClkReg r) = true →
          (o == some .x30) = false := by
        intro o ho
        cases o with
        | none => rfl
        | some r => cases r <;> first | exact absurd ho (by decide) | rfl
      rw [hne s1 hs1Ok, hne s2 hs2Ok]; rfl
    have hReadBlk : ∀ sh, checkArchReadBlock c sh d.instr.op = none := fun sh => by
      unfold checkArchReadBlock
      rw [hArchFifo, show firstEmptyFifo sh 0#4 = none from rfl, hArchEv]
      rfl
    have hEvalEq : ∀ env, archEvalRegs 3 c s₁.shared env d.instr.op =
        archEvalRegs 3 c s₂.shared env d.instr.op := fun env => by
      rcases hop : opSrcRegs d.instr.op with ⟨s1, s2⟩
      rw [hop] at hs1Ok hs2Ok
      simp only [archEvalRegs, hop]
      dsimp only at hs1Ok hs2Ok ⊢
      cases s1 with
      | none =>
        cases s2 with
        | none => rfl
        | some r2 => simp only [readBioReg_rv32eOrClk c s₁.shared s₂.shared env r2 hs2Ok]
      | some r1 =>
        cases s2 with
        | none => simp only [readBioReg_rv32eOrClk c s₁.shared s₂.shared env r1 hs1Ok]
        | some r2 =>
          simp only [readBioReg_rv32eOrClk c s₁.shared s₂.shared env r1 hs1Ok,
            readBioReg_rv32eOrClk c s₁.shared s₂.shared env r2 hs2Ok]
    have hRdWrite : ∀ (sh : BioSharedState) (env : BioCoreEnv) (rd : Reg) (v : BitVec 32),
        opArchRd d.instr.op = some rd →
        checkWriteBlock sh env rd = none ∧
        applyDeviceWrite c sh rd v = ({ c with regs := c.regs.set rd v }, sh) := by
      intro sh env rd v hrd
      rw [hrd] at hrdLt
      cases rd <;> first | exact ⟨rfl, rfl⟩ | (simp [Reg.toNat] at hrdLt)
    cases ht : c.trapped with
    | true =>
      have hst1 : ∀ e, stepCore 3 c s₁.shared e = (c, s₁.shared, .blocked .trapped) :=
        fun e => by simp [stepCore, ht]
      have hst2 : ∀ e, stepCore 3 c s₂.shared e = (c, s₂.shared, .blocked .trapped) :=
        fun e => by simp [stepCore, ht]
      have hnoq : NoQuantumAccess 3 c s₁.shared := by
        simp [NoQuantumAccess, isWaitingQuantum, hst1]
      cases hen1 : s₁.coreEnabled.get 3 with
      | false =>
        have hen2 : s₂.coreEnabled.get 3 = false := h3.2.1.symm.trans hen1
        dsimp only
        simp only [stepSystem, hen1, hen2, Bool.not_false, ↓reduceIte]
        exact ⟨h3, .refl s₁, trivial, trivial, trivial, trivial, hnoq⟩
      | true =>
        have hen2 : s₂.coreEnabled.get 3 = true := h3.2.1.symm.trans hen1
        dsimp only
        simp only [stepSystem, hen1, hen2, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hc2, hst2]
        have h1' : stepCore 3 (s₁.cores.get 3) s₁.shared { clkCount := clk } =
            (c, s₁.shared, .blocked .trapped) := hst1 _
        rw [h1']
        exact ⟨⟨by simp [Vec4.get_set_same], h3.2.1, h3.2.2.1, h3.2.2.2.1,
            h3.2.2.2.2.1, h3.2.2.2.2.2⟩,
          ⟨fun c' hc' => (Vec4.get_set_of_ne _ hc'.symm _).symm, fun _ _ => rfl, fun _ _ => rfl,
            fun _ _ => rfl, rfl, rfl⟩, trivial, trivial, rfl, rfl, hnoq⟩
    | false =>
      have hClean1 : ∀ e, stepCore 3 c s₁.shared e =
          stepCoreCleanOp 3 c s₁.shared e d.instr.op d.size := fun e =>
        stepCore_eq_clean_of_wellFormed 3 c s₁.shared e ht hnp (mkDec s₁.shared him) hwf
      have hClean2 : ∀ e, stepCore 3 c s₂.shared e =
          stepCoreCleanOp 3 c s₂.shared e d.instr.op d.size := fun e =>
        stepCore_eq_clean_of_wellFormed 3 c s₂.shared e ht hnp (mkDec s₂.shared him2) hwf
      have hStepCon : ∀ e,
          let r1 := stepCore 3 c s₁.shared e
          let r2 := stepCore 3 c s₂.shared e
          r1.1 = r2.1 ∧ r1.2.2 ≠ .blocked .quantum ∧ r1.2.2 ≠ .blockedWriteback .quantum ∧
          r1.2.1.imems.get 3 = r2.2.1.imems.get 3 ∧ r1.2.1.extMem = r2.2.1.extMem ∧
          r1.2.1.filter = r2.2.1.filter ∧
          (∀ o : CoreId, o ≠ 3 → r1.2.1.imems.get o = s₁.shared.imems.get o) ∧
          r1.2.1.fifos = s₁.shared.fifos ∧ r2.2.1.fifos = s₂.shared.fifos ∧
          r1.2.1.gpio = s₁.shared.gpio ∧
          r1.2.1.eventBits = s₁.shared.eventBits ∧ r1.2.1.fifoEvents = s₁.shared.fifoEvents ∧
          r1.2.1.filter = s₁.shared.filter ∧ r1.2.1.irqCfg = s₁.shared.irqCfg := by
        intro e
        dsimp only
        rw [hClean1 e, hClean2 e]
        unfold stepCoreCleanOp
        simp only [hReadBlk, hArchFifo, show popMaskedFifos s₁.shared 0#4 = s₁.shared from rfl,
          show popMaskedFifos s₂.shared 0#4 = s₂.shared from rfl, ← hEvalEq e]
        have hDp := execBioDatapathOp_congr3 h3.2.2.1 h3.2.2.2.2.1 h3.2.2.2.2.2
          (archEvalRegs 3 c s₁.shared e d.instr.op) (c.pc &&& ~~~1#32) d.instr.op d.size
          (opArchRd d.instr.op)
        cases h1 : execBioDatapathOp 3 s₁.shared (archEvalRegs 3 c s₁.shared e d.instr.op)
            (c.pc &&& ~~~1#32) d.instr.op d.size (opArchRd d.instr.op) with
        | none =>
          cases h2 : execBioDatapathOp 3 s₂.shared (archEvalRegs 3 c s₁.shared e d.instr.op)
              (c.pc &&& ~~~1#32) d.instr.op d.size (opArchRd d.instr.op) with
          | none =>
            exact ⟨rfl, (fun h => nomatch h), (fun h => nomatch h), h3.2.2.1, h3.2.2.2.2.1,
              h3.2.2.2.2.2, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          | some _ => simp only [h1, h2] at hDp
        | some p1 =>
          cases h2 : execBioDatapathOp 3 s₂.shared (archEvalRegs 3 c s₁.shared e d.instr.op)
              (c.pc &&& ~~~1#32) d.instr.op d.size (opArchRd d.instr.op) with
          | none => simp only [h1, h2] at hDp
          | some p2 =>
            rcases p1 with ⟨np1, wb1, sh1'⟩
            rcases p2 with ⟨np2, wb2, sh2'⟩
            simp only [h1, h2] at hDp
            rcases hDp with ⟨rfl, rfl, hf1, hf2, hf3, hf4, hf5, hf5b, hf6, hf7, hf8, hf9, hf10⟩
            cases hRd : opArchRd d.instr.op with
            | none =>
              exact ⟨rfl, (fun h => nomatch h), (fun h => nomatch h), hf1, hf2, hf3, hf4, hf5, hf5b,
                hf6, hf7, hf8, hf9, hf10⟩
            | some rd =>
              cases wb1 with
              | none =>
                exact ⟨rfl, (fun h => nomatch h), (fun h => nomatch h), hf1, hf2, hf3, hf4, hf5,
                  hf5b, hf6, hf7, hf8, hf9, hf10⟩
              | some wdata =>
                obtain ⟨hw1, ha1⟩ := hRdWrite sh1' e rd wdata hRd
                obtain ⟨hw2, ha2⟩ := hRdWrite sh2' e rd wdata hRd
                dsimp only
                rw [hw1, hw2, ha1, ha2]
                exact ⟨rfl, (fun h => nomatch h), (fun h => nomatch h), hf1, hf2, hf3, hf4, hf5,
                  hf5b, hf6, hf7, hf8, hf9, hf10⟩
      have hnoq : NoQuantumAccess 3 c s₁.shared := by
        have h0 := hStepCon { quantum := false, clkCount := 0#30 }
        unfold NoQuantumAccess isWaitingQuantum
        cases hst : (stepCore 3 c s₁.shared { quantum := false, clkCount := 0#30 }).2.2 with
        | blocked r =>
          cases r with
          | quantum => exact absurd hst h0.2.1
          | _ => rfl
        | blockedWriteback r =>
          cases r with
          | quantum => exact absurd hst h0.2.2.1
          | _ => rfl
        | _ => rfl
      cases hen1 : s₁.coreEnabled.get 3 with
      | false =>
        have hen2 : s₂.coreEnabled.get 3 = false := h3.2.1.symm.trans hen1
        dsimp only
        simp only [stepSystem, hen1, hen2, Bool.not_false, ↓reduceIte]
        exact ⟨h3, .refl s₁, trivial, trivial, trivial, trivial, hnoq⟩
      | true =>
        have hen2 : s₂.coreEnabled.get 3 = true := h3.2.1.symm.trans hen1
        have hS := hStepCon { quantum := false, clkCount := clk }
        dsimp only
        simp only [stepSystem, hen1, hen2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hc2]
        refine ⟨⟨by simp only [Vec4.get_set_same]; exact hS.1, h3.2.1, hS.2.2.2.1,
            by rw [hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1, h3.2.2.2.1],
            hS.2.2.2.2.1, hS.2.2.2.2.2.1⟩,
          ⟨fun o ho => (Vec4.get_set_of_ne _ ho.symm _).symm, fun _ _ => rfl,
            fun o ho => (hS.2.2.2.2.2.2.1 o ho).symm, fun _ _ => by rw [hS.2.2.2.2.2.2.2.1],
            hS.2.2.2.2.2.2.2.2.2.2.1.symm, hS.2.2.2.2.2.2.2.2.2.2.2.1.symm⟩,
          trivial, trivial, hS.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2, hnoq⟩

def allAllowedGhashPcs (pcs : List (BitVec 32)) : Prop :=
  ∀ pc ∈ pcs, checkGhashPcAllowed3 pc.toNat = true

private theorem allAllowedGhashPcs_append {xs ys : List (BitVec 32)}
    (hx : allAllowedGhashPcs xs) (hy : allAllowedGhashPcs ys) :
    allAllowedGhashPcs (xs ++ ys) := fun pc hm =>
  (List.mem_append.mp hm).elim (hx pc) (hy pc)

private theorem allAllowedGhashPcs_of_all {pcs : List (BitVec 32)}
    (h : pcs.all (fun pc => checkGhashPcAllowed3 pc.toNat) = true) :
    allAllowedGhashPcs pcs := fun pc hm =>
  List.all_eq_true.mp h pc hm

private theorem btPow2Leak_allowed (base k : Nat) :
    allAllowedGhashPcs (fetchPcsOfLeak (btPow2Leak base k)) := by
  induction k with
  | zero => intro _ h; cases h
  | succ k' ih =>
    cases k' with
    | zero =>
      exact allAllowedGhashPcs_of_all
        (by simp only [btPow2Leak, btPow2IterLeak, fetchPcsOfLeak]; decide +kernel)
    | succ k'' =>
      simp only [btPow2Leak, fetchPcsOfLeak_append]
      exact allAllowedGhashPcs_append
        (allAllowedGhashPcs_of_all (by simp only [btPow2IterLeak, fetchPcsOfLeak]; decide +kernel))
        ih

private theorem btInnerLeak_allowed (base p j n : Nat) :
    allAllowedGhashPcs (fetchPcsOfLeak (btInnerLeak base p j n)) := by
  induction n generalizing j with
  | zero => intro _ h; cases h
  | succ n' ih =>
    cases n' with
    | zero =>
      exact allAllowedGhashPcs_of_all
        (by simp only [btInnerLeak, btInnerIterLeak, fetchPcsOfLeak]; decide +kernel)
    | succ n'' =>
      simp only [btInnerLeak, fetchPcsOfLeak_append]
      exact allAllowedGhashPcs_append
        (allAllowedGhashPcs_of_all (by simp only [btInnerIterLeak, fetchPcsOfLeak]; decide +kernel))
        (ih (j + 1))

private theorem btOuterLoopLeak_allowed (base p n : Nat) :
    allAllowedGhashPcs (fetchPcsOfLeak (btOuterLoopLeak base p n)) := by
  have hIter : ∀ p' cont, allAllowedGhashPcs (fetchPcsOfLeak (btOuterIterLeak base p' cont)) := by
    intro p' cont
    simp only [btOuterIterLeak, fetchPcsOfLeak_append]
    exact allAllowedGhashPcs_append
      (allAllowedGhashPcs_append
        (allAllowedGhashPcs_of_all (by simp only [fetchPcsOfLeak]; decide +kernel))
        (btInnerLeak_allowed base p' 1 (p' - 1)))
      (allAllowedGhashPcs_of_all (by cases cont <;> (simp only [fetchPcsOfLeak]; decide +kernel)))
  induction n generalizing p with
  | zero => intro _ h; cases h
  | succ n' ih =>
    cases n' with
    | zero => exact hIter p false
    | succ n'' =>
      simp only [btOuterLoopLeak, fetchPcsOfLeak_append]
      exact allAllowedGhashPcs_append (hIter p true) (ih (2 * p))

private theorem buildTableLeak_allowed (base w : Nat) (ra : BitVec 32) :
    allAllowedGhashPcs (fetchPcsOfLeak (buildTableLeak base w ra)) := by
  simp only [buildTableLeak, fetchPcsOfLeak_append]
  exact allAllowedGhashPcs_append
    (allAllowedGhashPcs_append
      (allAllowedGhashPcs_append
        (allAllowedGhashPcs_append
          (allAllowedGhashPcs_of_all (by simp only [fetchPcsOfLeak]; decide +kernel))
          (btPow2Leak_allowed base w))
        (allAllowedGhashPcs_of_all (by simp only [fetchPcsOfLeak]; decide +kernel)))
      (btOuterLoopLeak_allowed base 2 (w - 1)))
    (allAllowedGhashPcs_of_all (by simp only [fetchPcsOfLeak]; decide +kernel))

private theorem rebuildTablesCoreLeak_allowed :
    allAllowedGhashPcs (fetchPcsOfLeak rebuildTablesCoreLeak) := by
  simp only [rebuildTablesCoreLeak, fetchPcsOfLeak_append]
  refine allAllowedGhashPcs_append (allAllowedGhashPcs_append (allAllowedGhashPcs_append
    (allAllowedGhashPcs_append (allAllowedGhashPcs_append (allAllowedGhashPcs_append
      (allAllowedGhashPcs_append
        (allAllowedGhashPcs_of_all (by simp only [fetchPcsOfLeak]; decide +kernel))
        (buildTableLeak_allowed 76 6 0x9c#32))
      (allAllowedGhashPcs_of_all (by simp only [fetchPcsOfLeak]; decide +kernel)))
      (buildTableLeak_allowed 332 6 0x9c#32))
      (allAllowedGhashPcs_of_all (by simp only [fetchPcsOfLeak]; decide +kernel)))
      (buildTableLeak_allowed 588 6 0x9c#32))
      (allAllowedGhashPcs_of_all (by simp only [fetchPcsOfLeak]; decide +kernel)))
      (buildTableLeak_allowed 12 4 0xac#32)

private theorem blockLoopPcs_allowed (n : Nat) : allAllowedGhashPcs (blockLoopPcs n) := by
  induction n with
  | zero => intro _ h; cases h
  | succ k ih =>
    simp only [blockLoopPcs]
    exact allAllowedGhashPcs_append (allAllowedGhashPcs_of_all (by decide +kernel)) ih

private theorem ghashBodyPcs_allowed (n : Nat) (resetY : Bool) :
    allAllowedGhashPcs (ghashBodyPcs n resetY) := by
  simp only [ghashBodyPcs]
  exact allAllowedGhashPcs_append
    (allAllowedGhashPcs_append
      (allAllowedGhashPcs_append
        (allAllowedGhashPcs_of_all (by decide +kernel))
        (by cases resetY <;> exact allAllowedGhashPcs_of_all (by decide +kernel)))
      (blockLoopPcs_allowed n))
    (allAllowedGhashPcs_of_all (by decide +kernel))

theorem ghashJobPcs_allowed3 (n : Nat) (isOneShot reloadH resetY : Bool) :
    allAllowedGhashPcs (if isOneShot then oneShotPcs n reloadH resetY else updatePcs n resetY) := by
  have hEndComm : ∀ (pcsA : List (BitVec 32)), allAllowedGhashPcs pcsA →
      allAllowedGhashPcs (pcsA ++ [0x58#32] ++
        fetchPcsOfLeak finishOkPreAckLeak ++ fetchPcsOfLeak commitAckLoopLeak) := fun pcsA hA =>
    allAllowedGhashPcs_append (allAllowedGhashPcs_append (allAllowedGhashPcs_append hA
      (allAllowedGhashPcs_of_all (by decide +kernel)))
      (allAllowedGhashPcs_of_all (by
        simp only [finishOkPreAckLeak, fetchPcsOfLeak]
        decide +kernel)))
      (allAllowedGhashPcs_of_all (by
        simp only [commitAckLoopLeak, fetchPcsOfLeak]
        decide +kernel))
  have hPollCmd : allAllowedGhashPcs (fetchPcsOfLeak pollGotCmdLeak ++ [0x26#32]) :=
    allAllowedGhashPcs_append
      (allAllowedGhashPcs_of_all (by
        simp only [pollGotCmdLeak, fetchPcsOfLeak]
        decide +kernel))
      (allAllowedGhashPcs_of_all (by decide +kernel))
  cases isOneShot with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, updatePcs]
    exact hEndComm _ (allAllowedGhashPcs_append
      (allAllowedGhashPcs_append hPollCmd
        (allAllowedGhashPcs_of_all (by
          simp only [dispatchGhashValLeak]
          decide +kernel)))
      (ghashBodyPcs_allowed n resetY))
  | true =>
    simp only [↓reduceIte, oneShotPcs]
    refine hEndComm _ (allAllowedGhashPcs_append (allAllowedGhashPcs_append
      (allAllowedGhashPcs_append hPollCmd
        (allAllowedGhashPcs_of_all (by
          cases reloadH <;> (simp only [dispatchGhashValLeak]; decide +kernel))))
      (by
        cases reloadH with
        | false =>
          intro _ h
          cases h
        | true =>
          exact allAllowedGhashPcs_append (allAllowedGhashPcs_append (allAllowedGhashPcs_append
            (allAllowedGhashPcs_of_all (by decide +kernel)) rebuildTablesCoreLeak_allowed)
            (allAllowedGhashPcs_of_all (by decide +kernel)))
            (allAllowedGhashPcs_of_all (by
              simp only [rebuildEpilogueLeak]
              decide +kernel))))
      (ghashBodyPcs_allowed n resetY))

theorem pollPc_allowed3 : checkGhashPcAllowed3 (0x10#32 : BitVec 32).toNat = true := by
  decide +kernel

/-! ## 2. Host Reloading Cores `0..2` with `p256_3core_c{0,1,2}` Preserves Core `3` GHASH -/

/-- Exact 5-event host reload sequence loading `p256_3core_c{0,1,2}` onto Cores `0..2` while
leaving Core `3` enable bit `en3` untouched. -/
def ecdsa3HostReload012Evs (en3 : Bool) : List BioEvent :=
  hostReload012Evs en3
    (imemWordsOfImage p256_3core_c0)
    (imemWordsOfImage p256_3core_c1)
    (imemWordsOfImage p256_3core_c2)

private theorem imem_loadWords_go_read (m : Imem) (base : Nat) (ws : List (BitVec 32))
    (hfit : base + ws.length ≤ 1024) (i : Nat) (hi : i < ws.length) :
    (WordMem.loadWords.go 0#10 base m ws).readWord (BitVec.ofNat 10 (base + i)) = ws[i] := by
  induction ws generalizing m base i with
  | nil => simp at hi
  | cons w rest ih =>
    simp only [WordMem.loadWords.go]
    cases i with
    | zero =>
      have hRest : ∀ (m' : Imem) (b : Nat) (rs : List (BitVec 32)),
          b + rs.length ≤ 1024 → base < b →
          (WordMem.loadWords.go 0#10 b m' rs).readWord (BitVec.ofNat 10 base) =
            m'.readWord (BitVec.ofNat 10 base) := by
        intro m' b rs
        induction rs generalizing m' b with
        | nil => intro _ _; rfl
        | cons x xs ihR =>
          intro hle hlt
          simp only [WordMem.loadWords.go]
          rw [ihR _ (b + 1) (by simp at hle; omega) (by omega)]
          have hne : BitVec.ofNat 10 base ≠ 0#10 + BitVec.ofNat 10 b := by
            intro heq
            have h := congrArg BitVec.toNat heq
            simp only [BitVec.zero_add, BitVec.toNat_ofNat] at h
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by simp at hle; omega)] at h
            omega
          exact WordMem.readWord_writeWord_ne m' hne.symm x
      simp only [Nat.add_zero]
      rw [hRest _ (base + 1) rest (by simp at hfit; omega) (by omega),
        BitVec.zero_add, WordMem.readWord_writeWord_same]
      rfl
    | succ j =>
      have hEq : base + (j + 1) = (base + 1) + j := by omega
      rw [hEq]
      exact ih _ (base + 1) (by simp at hfit; omega) j (by simp at hi; omega)

theorem ecdsa3_imemMatchesImage_loadWords (m : Imem) (img : BioCryptoImage)
    (hfit : (imemWordsOfImage img).length ≤ 1024) :
    ImemMatchesImage (m.loadWords 0#10 (imemWordsOfImage img)) img := fun idx hidx => by
  have h := imem_loadWords_go_read m 0 (imemWordsOfImage img) (by omega) idx hidx
  simpa [WordMem.loadWords] using h

theorem ecdsa3_ghashPollReady_of_stateEq3 {s₁ s₂ : BioSystem} {jobs lastAck : BitVec 32}
    (h3 : StateEq3 s₁ s₂) (hP : GhashCore3PollReady (s₁.cores.get 3) s₁.shared jobs lastAck) :
    GhashCore3PollReady (s₂.cores.get 3) s₂.shared jobs lastAck := by
  rcases hP with ⟨h1, h2, h3p, h4, h5, h6, h7, h8⟩
  refine ⟨h3.1 ▸ h1, h3.1 ▸ h2, h3.1 ▸ h3p, h3.1 ▸ h4, ?_, h3.2.2.2.2.2 ▸ h6, ?_, ?_⟩
  · unfold GhashImemOk; rw [← h3.2.2.1]; exact h5
  · unfold ghashSramWord; rw [← h3.2.2.1]; exact h7
  · unfold ghashSramWord; rw [← h3.2.2.1]; exact h8

theorem ecdsa3_ghashKeyInstalled_of_stateEq3 {s₁ s₂ : BioSystem} {h : GhashBlock}
    (h3 : StateEq3 s₁ s₂) (hK : GhashCore3KeyInstalled s₁.shared h) :
    GhashCore3KeyInstalled s₂.shared h := by
  unfold GhashCore3KeyInstalled ghashSramWord at hK ⊢
  rw [← h3.2.2.1]
  exact hK

/-- **Host Overlay Reload Preservation (`P256/Ecdsa3Bio ⊗ Ghash`):**
Executing `ecdsa3HostReload012Evs true` on ANY `BioSystem` with Core `3` enabled preserves Core `3`
bit-for-bit (`StateEq3`), including `GhashImemOk`, `GhashCore3PollReady`, `GhashCore3KeyInstalled`,
`ghashMbTagY`, and `ghashMbAck`, while loading `p256_3core_c{0,1,2}` and resetting Cores `0..2`. -/
theorem ecdsa3_hostReload012_preserves_ghash_core3 (sys : BioSystem)
    (hen3 : sys.coreEnabled.get 3 = true) :
    let sf := runTrace sys (ecdsa3HostReload012Evs true)
    StateEq3 sys sf ∧
    P256Ecdsa3ImemsLoaded sf.shared.imems ∧
    (∀ c : CoreId, c ≠ 3 → sf.coreEnabled.get c = true ∧
      sf.cores.get c = (sys.cores.get c).reset ∧
      sf.shared.fifos.get c = (sys.shared.fifos.get c).clear) ∧
    (GhashImemOk sys.shared.imems → GhashImemOk sf.shared.imems) ∧
    (∀ jobs lastAck, GhashCore3PollReady (sys.cores.get 3) sys.shared jobs lastAck →
      GhashCore3PollReady (sf.cores.get 3) sf.shared jobs lastAck) ∧
    (∀ h, GhashCore3KeyInstalled sys.shared h → GhashCore3KeyInstalled sf.shared h) ∧
    ghashMbTagY sf.shared = ghashMbTagY sys.shared ∧
    ghashMbAck sf.shared = ghashMbAck sys.shared := by
  unfold ecdsa3HostReload012Evs
  obtain ⟨hEq3, hReset012, hIm0, hIm1, hIm2, _, _⟩ :=
    hostReload012Evs_preserves_core3_and_loads_012 sys
      (imemWordsOfImage p256_3core_c0) (imemWordsOfImage p256_3core_c1)
      (imemWordsOfImage p256_3core_c2) hen3
  have ⟨hf0, hf1, hf2⟩ := ecdsa3_all3_imem_fit
  refine ⟨hEq3,
    ⟨hIm0 ▸ ecdsa3_imemMatchesImage_loadWords _ p256_3core_c0 hf0,
     hIm1 ▸ ecdsa3_imemMatchesImage_loadWords _ p256_3core_c1 hf1,
     hIm2 ▸ ecdsa3_imemMatchesImage_loadWords _ p256_3core_c2 hf2⟩,
    hReset012,
    fun h => by unfold GhashImemOk; rw [← hEq3.2.2.1]; exact h,
    fun jobs lastAck hP => ecdsa3_ghashPollReady_of_stateEq3 hEq3 hP,
    fun h hK => ecdsa3_ghashKeyInstalled_of_stateEq3 hEq3 hK,
    by unfold ghashMbTagY ghashMbBody; rw [← hEq3.2.2.2.2.1],
    by unfold ghashMbAck; rw [← hEq3.2.2.2.2.1]⟩

/-- **Exact Single-Step `3+1` Commutation (`P256/Ecdsa3Bio ⊗ Ghash`):**
Any Cluster `012` ECDSA step (`cid ≠ 3`) and ANY Core `3` GHASH step (`checkGhashPcAllowed3`,
covering all 297 instructions of `ghash_shoup22_dma_c3`!) commute to propositionally identical
`BioSystem`s via `stepSystem_event012_frame_congr` + `ecdsa3Ghash_stepSystem_core3_frame_congr`! -/
theorem ecdsa3_ghash_step_commute (s : BioSystem) {cid : CoreId} (hc3 : cid ≠ 3)
    (clk0 clk3 : BitVec 30)
    (hI012 : Ecdsa3FinalizeInv012 s)
    (hen3 : s.coreEnabled.get 3 = true)
    (hdisj : FifoEventsDisjointFrom3 s.shared.fifoEvents)
    (hIm3 : GhashImemOk s.shared.imems)
    (hnp3 : (s.cores.get 3).pendingWb = none)
    (hpc3 : checkGhashPcAllowed3 (s.cores.get 3).pc.toNat = true) :
    (stepSystem (stepSystem s (.coreStep cid clk0)).1 (.coreStep 3 clk3)).1 =
      (stepSystem (stepSystem s (.coreStep 3 clk3)).1 (.coreStep cid clk0)).1 := by
  let sA := (stepSystem s (.coreStep cid clk0)).1
  let sB := (stepSystem s (.coreStep 3 clk3)).1
  have h012ev : isEvent012 true (.coreStep cid clk0) = true := by simp [isEvent012, hc3]
  have hConf0 := (ecdsa3Finalize_step_core012 hc3 clk0 hI012).1
  obtain ⟨_, hA_eq3, hA_en3, hA_disj, hA_qe, hA_gp, hA_iq⟩ :=
    stepSystem_event012_frame_congr h012ev (.refl s) hen3 hdisj fun c k h => by
      cases h
      exact hConf0
  obtain ⟨_, hB_eq012, hB_en3, hB_qe, hB_gp, hB_iq, _⟩ :=
    ecdsa3Ghash_stepSystem_core3_frame_congr clk3 (.refl s) hIm3 hnp3 hpc3
  have hIm3A : GhashImemOk sA.shared.imems := by
    unfold GhashImemOk
    rw [← hA_eq3.2.2.1]
    exact hIm3
  obtain ⟨hAB_eq3, hAB_eq012, _, hAB_qe, hAB_gp, hAB_iq, _⟩ :=
    ecdsa3Ghash_stepSystem_core3_frame_congr clk3 hA_eq3.symm hIm3A
      (hA_eq3.1 ▸ hnp3) (hA_eq3.1 ▸ hpc3)
  obtain ⟨hBA_eq012, hBA_eq3, _, _, hBA_qe, hBA_gp, hBA_iq⟩ :=
    stepSystem_event012_frame_congr h012ev hB_eq012.symm (hB_en3.trans hen3)
      (hB_eq012.2.2.2.2.2 ▸ hdisj) fun c k h => by
        cases h
        exact core012ConfinedAt_of_eq012 hc3 hB_eq012 hdisj hConf0
  exact bioSystem_eq_of_eq012_eq3
    (hAB_eq012.symm.trans hBA_eq012.symm)
    (hAB_eq3.trans hBA_eq3)
    (hAB_qe.trans (hA_qe.trans (hBA_qe.trans hB_qe).symm))
    (hAB_gp.trans (hA_gp.trans (hBA_gp.trans hB_gp).symm))
    (hAB_iq.trans (hA_iq.trans (hBA_iq.trans hB_iq).symm))

private theorem ghash_rebuildTablesCoreLeak_pcs_len :
    (fetchPcsOfLeak rebuildTablesCoreLeak).length = 3521 := by
  have hPow2 : ∀ base k, (fetchPcsOfLeak (btPow2Leak base k)).length = 23 * k := by
    intro base k
    induction k with
    | zero => rfl
    | succ k' ih =>
      cases k' with
      | zero => simp [btPow2Leak, btPow2IterLeak, fetchPcsOfLeak]
      | succ k'' =>
        simp only [btPow2Leak, fetchPcsOfLeak_append, List.length_append, ih]
        have h1 : (fetchPcsOfLeak (btPow2IterLeak base (2 ^ (k'' + 1)) true)).length = 23 := by
          simp [btPow2IterLeak, fetchPcsOfLeak]
        omega
  have hIn : ∀ base p j n, (fetchPcsOfLeak (btInnerLeak base p j n)).length = 15 * n := by
    intro base p j n
    induction n generalizing j with
    | zero => rfl
    | succ n' ih =>
      cases n' with
      | zero => simp [btInnerLeak, btInnerIterLeak, fetchPcsOfLeak]
      | succ n'' =>
        simp only [btInnerLeak, fetchPcsOfLeak_append, List.length_append, ih]
        have h1 : (fetchPcsOfLeak (btInnerIterLeak base p j true)).length = 15 := by
          simp [btInnerIterLeak, fetchPcsOfLeak]
        omega
  have hOut : ∀ base p cont,
      (fetchPcsOfLeak (btOuterIterLeak base p cont)).length = 11 + 15 * (p - 1) := by
    intro base p cont
    cases cont <;>
      simp only [btOuterIterLeak, fetchPcsOfLeak_append, List.length_append, hIn,
        fetchPcsOfLeak, List.length_cons, List.length_nil] <;>
      omega
  have hBt6 : ∀ base ra, (fetchPcsOfLeak (buildTableLeak base 6 ra)).length = 1064 := by
    intro base ra
    simp only [buildTableLeak, fetchPcsOfLeak_append, List.length_append, hPow2,
      show 6 - 1 = 5 from rfl, btOuterLoopLeak, hOut, fetchPcsOfLeak, List.length_cons,
      List.length_nil]
  have hBt4 : ∀ base ra, (fetchPcsOfLeak (buildTableLeak base 4 ra)).length = 306 := by
    intro base ra
    simp only [buildTableLeak, fetchPcsOfLeak_append, List.length_append, hPow2,
      show 4 - 1 = 3 from rfl, btOuterLoopLeak, hOut, fetchPcsOfLeak, List.length_cons,
      List.length_nil]
  simp only [rebuildTablesCoreLeak, fetchPcsOfLeak_append, List.length_append, hBt6, hBt4,
    fetchPcsOfLeak, List.length_cons, List.length_nil]

/-- Bridge from `Ghash.EndToEnd` preconditions to `BioCoreExec3` + step count equality. -/
theorem ecdsa3_ghash_exec3_of_spec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {jobs lastAck dmaBase : BitVec 32} {h : GhashBlock} {blocks : List GhashBlock}
    {isOneShot reloadH resetY : Bool}
    (hRelImp : reloadH = true → isOneShot = true)
    (hPoll : GhashCore3PollReady c₀ sh₀ jobs lastAck)
    (hNew : ghashMbCmd sh₀ ≠ lastAck)
    (hOp : ghashMbBody sh₀ ⟨0, by decide⟩ = if isOneShot then 3#32 else 2#32)
    (hPtr : ghashMbBody sh₀ ⟨2, by decide⟩ = dmaBase)
    (hNum : ghashMbBody sh₀ ⟨3, by decide⟩ = BitVec.ofNat 32 blocks.length)
    (hFlg0 : (ghashMbBody sh₀ ⟨4, by decide⟩).getLsbD 0 = resetY)
    (hFlg1 : (ghashMbBody sh₀ ⟨4, by decide⟩).getLsbD 1 = reloadH)
    (hBuf : GhashDmaBufOk sh₀.filter dmaBase blocks.length)
    (hDma : GhashExtHasBlocks sh₀ dmaBase blocks)
    (hKey : if reloadH then ghashMbHKey sh₀ = h else GhashCore3KeyInstalled sh₀ h) :
    let pcs := if isOneShot then oneShotPcs blocks.length reloadH resetY
               else updatePcs blocks.length resetY
    let steps := if isOneShot then ghashOneShotSteps blocks.length reloadH resetY
                 else ghashUpdateSteps blocks.length resetY
    pcs.length = steps ∧
    ∀ clks : List (BitVec 30), clks.length = pcs.length →
      ∃ c' sh', BioCoreExec3 c₀ sh₀ clks c' sh' pcs ∧
        c'.pendingWb = none ∧ c'.pc = 0x10#32 := by
  intro pcs steps
  have hPcsLen : pcs.length = steps := by
    cases isOneShot with
    | false =>
      cases resetY <;>
        simp only [pcs, steps, updatePcs, pollGotCmdLeak, dispatchGhashValLeak, ghashBodyPcs,
          finishOkPreAckLeak, commitAckLoopLeak, ghashUpdateSteps, fetchPcsOfLeak_append,
          List.length_append, List.length_cons, List.length_nil, fetchPcsOfLeak,
          blockLoopPcs_length, Bool.false_eq_true, Bool.not_false, ↓reduceIte] <;>
        omega
    | true =>
      cases reloadH <;> cases resetY <;>
        simp only [pcs, steps, oneShotPcs, pollGotCmdLeak, dispatchGhashValLeak,
          rebuildEpilogueLeak, ghashBodyPcs, finishOkPreAckLeak, commitAckLoopLeak,
          ghashOneShotSteps, fetchPcsOfLeak_append, List.length_append, List.length_cons,
          List.length_nil, ghash_rebuildTablesCoreLeak_pcs_len, fetchPcsOfLeak,
          blockLoopPcs_length, Bool.false_eq_true, ↓reduceIte] <;>
        omega
  refine ⟨hPcsLen, fun clks hcl => ?_⟩
  let blocksW := blocks.map ghashBlockToWords4
  have hLenB : blocksW.length = blocks.length := List.length_map ..
  have hPcsEq :
      (if isOneShot then oneShotPcs blocksW.length reloadH resetY
       else updatePcs blocksW.length resetY) = pcs := by
    dsimp only [pcs]
    rw [hLenB]
  have hdmaW : GhashDmaValid sh₀.filter dmaBase (blocksToDmaWords blocksW) := by
    refine ⟨hBuf.2.2.1, hBuf.2.2.2.1, ?_⟩
    rw [blocksToDmaWords_length, hLenB]
    have hEnd := hBuf.2.2.2.2
    unfold ghashWindow0End at hEnd
    unfold ifram0Window0End
    omega
  have hWordsEq : ∀ bs : List GhashBlock,
      ghashBlocksToWords bs = blocksToDmaWords (bs.map ghashBlockToWords4) := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b bs' ih =>
      simp only [ghashBlocksToWords, List.map_cons, blocksToDmaWords, ih]
  have hDmaW : ExtHasDmaBlocks sh₀ dmaBase blocksW := by
    unfold ExtHasDmaBlocks
    rw [← hWordsEq blocks]
    exact hDma
  have hKeyW : if reloadH then mbHKeyOfShared sh₀ = ghashBlockToWords4 h
      else GhashCore3KeyLoaded sh₀ (ghashBlockToWords4 h) := by
    cases reloadH with
    | true =>
      simp only [↓reduceIte] at hKey ⊢
      apply words4ToBv128_inj
      rw [← ghashBlockToBv128_words4ToGhashBlock, ← ghashBlockToBv128_words4ToGhashBlock,
        words4ToGhashBlock_ghashBlockToWords4]
      exact congrArg ghashBlockToBv128 hKey
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hKey ⊢
      have hbv : words4ToBv128 (ghashBlockToWords4 h) = ghashBlockToBv128 h := by
        rw [← ghashBlockToBv128_words4ToGhashBlock, words4ToGhashBlock_ghashBlockToWords4]
      unfold GhashCore3KeyInstalled shoupT0 shoupT1 shoupT2 shoupT3 ghashSramWord at hKey
      unfold GhashCore3KeyLoaded SramHasShoupTables SramHasTable sramWords4 sramOfShared
      rw [hbv]
      rcases hKey with ⟨h0, h3, h2, h1⟩
      exact ⟨fun i hi _ => h0 i hi, fun i hi _ => h3 i hi,
        fun i hi _ => h2 i hi, fun i hi _ => h1 i hi⟩
  obtain ⟨c', sh', hE, hP', _, _, _, _, _, _, _⟩ :=
    ghash_core3_ghash_exec hRelImp clks (hcl.trans (congrArg List.length hPcsEq.symm))
      hPoll hNew hOp hPtr (by rwa [hLenB]) hFlg0 hFlg1
      (hLenB.symm ▸ hBuf.1) (hLenB.symm ▸ hBuf.2.1) hdmaW hDmaW hKeyW
  rw [hPcsEq] at hE
  exact ⟨c', sh', hE, hP'.2.1, hP'.2.2.1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
