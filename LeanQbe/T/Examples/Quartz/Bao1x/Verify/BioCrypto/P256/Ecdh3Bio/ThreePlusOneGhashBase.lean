/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio.ThreePlusOneCluster012
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.EndToEnd
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.Driver
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# BaoWeb `3+1` Core `3` GHASH Framing, Host Reload & Step Commutation
(`P256.Ecdh3Bio.ThreePlusOneGhashBase`)

Foundation for live `P256/Ecdh3Bio ⊗ Ghash` `3+1` co-existence:
1. `ecdh3CheckGhashPcAllowed3` + `ecdh3Ghash_stepSystem_core3_frame_congr`: via
   `BioIsa.Clean.stepCore_eq_clean_of_wellFormed`, proves exact `StateEq3` congruence, step-status
   congruence, `StateEq012` framing, `NoQuantumAccess 3`, and auxiliary-state preservation across
   EVERY instruction of `ghash_shoup22_dma_c3` (`updatePcs`, `oneShotPcs`, and `0x10#32`).
2. `ecdh3_hostReload012_preserves_ghash_core3`: host reloading Cores `0..2` with
   `p256_ecdh_3core_c{0,1,2}` via `hostReload012Evs` preserves Core `3`'s Shoup-22 GHASH image,
   key table (`GhashCore3KeyInstalled`), `GhashCore3PollReady`, mailbox, and filter (`StateEq3`).
3. `ecdh3_ghash_step_commute` & `ecdh3_ghash_exec3_of_spec`: exact single-step `3+1` commutation
   between ANY Cluster `012` ECDH step and ANY Core `3` GHASH step, plus the `BioCoreExec3` bridge.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio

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
noncomputable def ecdh3CheckGhashPcAllowed3 (off : Nat) : Bool :=
  let lo16 := readU16LE ghashImg off
  let full32 := readU32LE ghashImg off
  decide (off % 2 = 0) && decide (off < 706) &&
  match bioDecode lo16 full32 with
  | some d => decide (off + d.size ≤ 708) && isGhashAllowedBioInstr d
  | none => false

private theorem bioReadHalf_eq_bytes3 (sh : BioSharedState) (a : BitVec 32)
    (hae : a.toNat % 2 = 0) (hlt : a.toNat + 2 ≤ 708) :
    bioReadHalf 3 sh a = bioReadByte 3 sh (a + 1#32) ++ bioReadByte 3 sh a := by
  have haAl : (a + 1#32) &&& ~~~3#32 = a &&& ~~~3#32 := by wnf_omega
  have hRdEq : bioReadWord32 3 sh (a + 1#32) = bioReadWord32 3 sh a := by
    simp only [bioReadWord32, routeAddr, haAl]
  have hBit1 : a.getLsbD 1 = decide (a.toNat % 4 = 2) := by
    simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have : a.toNat / 2 % 2 = 1 ↔ a.toNat % 4 = 2 := by omega
    simp [this]
  unfold bioReadHalf bioReadByte
  rw [hRdEq, hBit1]
  rcases (by omega : a.toNat % 4 = 0 ∨ a.toNat % 4 = 2) with hm | hm
  · have hl0 : a.extractLsb' 0 2 = 0#2 := by wnf_omega
    have hl1 : (a + 1#32).extractLsb' 0 2 = 1#2 := by wnf_omega
    simp only [hm, show ¬ (0 = 2) by decide, decide_false, Bool.false_eq_true, ↓reduceIte, hl0, hl1]
    generalize bioReadWord32 3 sh a = w
    wnf_omega
  · have hl0 : a.extractLsb' 0 2 = 2#2 := by wnf_omega
    have hl1 : (a + 1#32).extractLsb' 0 2 = 3#2 := by wnf_omega
    simp only [hm, decide_true, ↓reduceIte, hl0, hl1]
    generalize bioReadWord32 3 sh a = w
    wnf_omega

private theorem bioFetch_eq_readU_ghash3 {sh : BioSharedState} (him : GhashImemOk sh.imems)
    {pc : BitVec 32} (heven : pc.toNat % 2 = 0) (hlt : pc.toNat < 706) :
    bioFetchHalf 3 sh pc = readU16LE ghashImg pc.toNat ∧
    (pc.toNat + 4 ≤ 708 → bioFetchWord32 3 sh pc = readU32LE ghashImg pc.toNat) := by
  have hcode := ghashCodeMatchesImage him
  have hhalf : ∀ a : BitVec 32, a.toNat % 2 = 0 → a.toNat + 2 ≤ 708 →
      bioReadHalf 3 sh a = readU16LE ghashImg a.toNat := fun a hae halt => by
    have hsz : ghashImg.size = 708 := ghashImg_size
    have h0 := hcode.2.2 a.toNat (by omega)
    have h1 := hcode.2.2 (a.toNat + 1) (by omega)
    rw [show 0#32 + BitVec.ofNat 32 a.toNat = a by wnf_omega] at h0
    rw [show 0#32 + BitVec.ofNat 32 (a.toNat + 1) = a + 1#32 by wnf_omega] at h1
    rw [bioReadHalf_eq_bytes3 sh a hae halt, h0, h1]
    rfl
  refine ⟨hhalf pc heven (by omega), fun h4 => ?_⟩
  unfold bioFetchWord32 readU32LE
  have he2 : (pc + 2#32).toNat = pc.toNat + 2 := by wnf_omega
  rw [hhalf pc heven (by omega), hhalf (pc + 2#32) (by omega) (by omega), he2]
  unfold readU16LE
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

private def ShEq3Frame (sh₁ sh₂ sh₁' sh₂' : BioSharedState) : Prop :=
  sh₁'.imems.get 3 = sh₂'.imems.get 3 ∧ sh₁'.extMem = sh₂'.extMem ∧
  sh₁'.filter = sh₂'.filter ∧
  (∀ c : CoreId, c ≠ 3 → sh₁'.imems.get c = sh₁.imems.get c) ∧
  sh₁'.fifos = sh₁.fifos ∧ sh₂'.fifos = sh₂.fifos ∧ sh₁'.gpio = sh₁.gpio ∧
  sh₁'.eventBits = sh₁.eventBits ∧ sh₁'.fifoEvents = sh₁.fifoEvents ∧
  sh₁'.filter = sh₁.filter ∧ sh₁'.irqCfg = sh₁.irqCfg

private theorem ShEq3Frame.trans {a₁ a₂ b₁ b₂ c₁ c₂ : BioSharedState}
    (h1 : ShEq3Frame a₁ a₂ b₁ b₂) (h2 : ShEq3Frame b₁ b₂ c₁ c₂) : ShEq3Frame a₁ a₂ c₁ c₂ :=
  ⟨h2.1, h2.2.1, h2.2.2.1, fun o ho => (h2.2.2.2.1 o ho).trans (h1.2.2.2.1 o ho),
   h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2.2.2⟩

private theorem bioWriteMasked_congr3 {sh₁ sh₂ : BioSharedState}
    (him : sh₁.imems.get 3 = sh₂.imems.get 3) (hext : sh₁.extMem = sh₂.extMem)
    (hflt : sh₁.filter = sh₂.filter) (addr w : BitVec 32) (strb : BitVec 4) :
    ShEq3Frame sh₁ sh₂ (bioWriteMasked 3 sh₁ addr w strb) (bioWriteMasked 3 sh₂ addr w strb) := by
  unfold bioWriteMasked
  rw [show routeAddr sh₁.filter addr = routeAddr sh₂.filter addr by rw [hflt]]
  cases routeAddr sh₂.filter addr with
  | localRam _ =>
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
    | some (st₁, sh₁'), some (st₂, sh₂') => st₁ = st₂ ∧ ShEq3Frame sh₁ sh₂ sh₁' sh₂'
    | _, _ => False := by
  induction eff generalizing sh₁ sh₂ with
  | done st => exact ⟨rfl, him, hext, hflt, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () him hext hflt
  | nonmem_load _ addr _ _ ih =>
    simp only [evalBioEffects, bioReadByte, bioReadHalf, bioReadWord32_congr3 him hext hflt addr]
    exact ih _ _ him hext hflt
  | nonmem_store dmem addr bs ret ih =>
    simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32]
    have hStep : ∀ (w : BitVec 32) (strb : BitVec 4),
        match evalBioEffects 3 (bioWriteMasked 3 sh₁ addr w strb) (ret dmem),
              evalBioEffects 3 (bioWriteMasked 3 sh₂ addr w strb) (ret dmem) with
        | none, none => True
        | some (st₁, sh₁''), some (st₂, sh₂'') => st₁ = st₂ ∧ ShEq3Frame sh₁ sh₂ sh₁'' sh₂''
        | _, _ => False := fun w strb => by
      have hW := bioWriteMasked_congr3 him hext hflt addr w strb
      have hRec := ih dmem hW.1 hW.2.1 hW.2.2.1
      cases he1 : evalBioEffects 3 (bioWriteMasked 3 sh₁ addr w strb) (ret dmem) <;>
        cases he2 : evalBioEffects 3 (bioWriteMasked 3 sh₂ addr w strb) (ret dmem) <;>
        simp only [he1, he2] at hRec ⊢
      exact ⟨hRec.1, hW.trans hRec.2⟩
    by_cases h1 : (bs.length == 1) = true
    · simp only [h1, ↓reduceIte]
      exact hStep _ _
    · by_cases h2 : (bs.length == 2) = true <;> simp only [h1, h2, ↓reduceIte] <;> exact hStep _ _
  | gp_unaligned _ _ | unimplemented _ | divide_error | unaligned_sp _
  | nonmem_rmw _ _ _ _ _ _ | undefined _ => trivial

private theorem execBioDatapathOp_congr3 {sh₁ sh₂ : BioSharedState}
    (him : sh₁.imems.get 3 = sh₂.imems.get 3) (hext : sh₁.extMem = sh₂.extMem)
    (hflt : sh₁.filter = sh₂.filter) (er : RegFile 32) (pc32 : BitVec 32)
    (op : Operation) (sz : Nat) (rd? : Option Reg) :
    match execBioDatapathOp 3 sh₁ er pc32 op sz rd?, execBioDatapathOp 3 sh₂ er pc32 op sz rd? with
    | none, none => True
    | some (npc₁, wb₁, sh₁'), some (npc₂, wb₂, sh₂') =>
      npc₁ = npc₂ ∧ wb₁ = wb₂ ∧ ShEq3Frame sh₁ sh₂ sh₁' sh₂'
    | _, _ => False := by
  unfold execBioDatapathOp
  dsimp only
  letI : Kraken.Labels := ⟨fun _ => none⟩
  generalize Operation.interp Config.rv32imc op _ _ _ _ = eff
  have hE' := evalBioEffects_congr3 him hext hflt eff
  cases he1 : evalBioEffects 3 sh₁ eff <;> cases he2 : evalBioEffects 3 sh₂ eff <;>
    simp only [he1, he2] at hE'
  · unfold execMisalignedFallback
    dsimp only
    cases op with
    | LH _ _ | LHU _ _ | LW _ _ =>
      simp [ShEq3Frame, bioReadHalf, bioReadWord32_congr3 him hext hflt, him, hext, hflt]
    | SH _ _ | SW _ _ => exact ⟨rfl, rfl, bioWriteMasked_congr3 him hext hflt _ _ _⟩
    | _ => trivial
  · exact ⟨by rw [hE'.1], by rw [hE'.1], hE'.2⟩

/-- **Clean Architectural Core `3` Frame, Congruence & `NoQuantumAccess 3`:**
For ANY instruction of `ghash_shoup22_dma_c3` (`ecdh3CheckGhashPcAllowed3 (s₁.cores.get 3).pc`),
stepping Core `3` via `BioIsa.stepSystem`:
1. Satisfies exact `StateEq3` congruence (`StateEq3 s₁ s₂ → StateEq3 r₁ r₂`) AND status congruence,
2. Leaves Cluster `012` bit-for-bit untouched (`StateEq012 s₁ r₁`),
3. Preserves `coreEnabled.get 3`, `quantumEpoch`, `gpio`, and `irqCfg`,
4. Satisfies `NoQuantumAccess 3 (s₁.cores.get 3) s₁.shared`. -/
theorem ecdh3Ghash_stepSystem_core3_frame_congr {s₁ s₂ : BioSystem} (clk : BitVec 30)
    (h3 : StateEq3 s₁ s₂)
    (him : GhashImemOk s₁.shared.imems) (hnp : (s₁.cores.get 3).pendingWb = none)
    (hchk : ecdh3CheckGhashPcAllowed3 (s₁.cores.get 3).pc.toNat = true) :
    let p₁ := stepSystem s₁ (.coreStep 3 clk)
    let p₂ := stepSystem s₂ (.coreStep 3 clk)
    StateEq3 p₁.1 p₂.1 ∧ p₁.2 = p₂.2 ∧ StateEq012 s₁ p₁.1 ∧
    p₁.1.coreEnabled.get 3 = s₁.coreEnabled.get 3 ∧
    p₁.1.quantumEpoch = s₁.quantumEpoch ∧
    p₁.1.shared.gpio = s₁.shared.gpio ∧
    p₁.1.shared.irqCfg = s₁.shared.irqCfg ∧
    NoQuantumAccess 3 (s₁.cores.get 3) s₁.shared := by
  let c := s₁.cores.get 3
  have hc2 : s₂.cores.get 3 = c := h3.1.symm
  have him2 : GhashImemOk s₂.shared.imems := by
    unfold GhashImemOk
    rwa [← h3.2.2.1]
  unfold ecdh3CheckGhashPcAllowed3 at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨heven, hlt706⟩, hbody⟩
  cases hbd : bioDecode (readU16LE ghashImg c.pc.toNat) (readU32LE ghashImg c.pc.toNat) with
  | none =>
    rw [hbd] at hbody
    cases hbody
  | some d =>
    rw [hbd] at hbody
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
    rcases hbody with ⟨hEnd, hall⟩
    have hpcAl : (c.pc &&& ~~~1#32) = c.pc := by
      dsimp only [c]
      wnf_omega
    have mkDec : ∀ sh, GhashImemOk sh.imems →
        bioDecode (bioFetchHalf 3 sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 3 sh (c.pc &&& ~~~1#32)) = some d := fun sh hsh => by
      have ⟨hlo, hfull⟩ := bioFetch_eq_readU_ghash3 hsh heven hlt706
      rw [hpcAl, hlo]
      by_cases h32 : ((readU16LE ghashImg c.pc.toNat).extractLsb' 0 2 == 3#2) = true
      · have hsz4 : d.size = 4 := by
          simp only [bioDecode, h32, ↓reduceIte] at hbd
          cases hd32 : decode32 .RV32 (readU32LE ghashImg c.pc.toNat) with
          | none => simp [hd32] at hbd
          | some _ =>
            simp only [hd32] at hbd
            split at hbd <;> cases hbd
            rfl
        rw [hfull (by
          change (s₁.cores.get 3).pc.toNat + 4 ≤ 708
          omega), hbd]
      · unfold bioDecode at hbd ⊢
        rw [ite_eq_right h32] at hbd ⊢
        exact hbd
    simp only [isGhashAllowedBioInstr, Bool.and_eq_true] at hall
    rcases hall with ⟨⟨⟨⟨hwf, _⟩, hrdLt⟩, hs1Ok⟩, hs2Ok⟩
    have hFifoR : ∀ o : Option Reg, (match o with | none => true | some r => isRv32eOrClkReg r) =
        true → (match o with | none => 0#4 | some r => fifoMaskOfReg r) = 0#4 ∧
        (o == some .x30) = false := fun o ho => by
      cases o with
      | none => exact ⟨rfl, rfl⟩
      | some r => cases r <;> first | exact absurd ho (by decide) | exact ⟨rfl, rfl⟩
    have hArchFifo : archFifoRdMask d.instr.op = 0#4 := by
      rcases hop : opSrcRegs d.instr.op with ⟨s1, s2⟩
      rw [hop] at hs1Ok hs2Ok
      simp only [archFifoRdMask, hop]
      have h1 := (hFifoR s1 hs1Ok).1
      have h2 := (hFifoR s2 hs2Ok).1
      cases s1 <;> cases s2 <;> simp_all
    have hArchEv : archEventRd d.instr.op = false := by
      rcases hop : opSrcRegs d.instr.op with ⟨s1, s2⟩
      rw [hop] at hs1Ok hs2Ok
      simp only [archEventRd, hop, (hFifoR s1 hs1Ok).2, (hFifoR s2 hs2Ok).2]
      rfl
    have hReadBlk : ∀ sh, checkArchReadBlock c sh d.instr.op = none := fun sh => by
      simp [checkArchReadBlock, hArchFifo, firstEmptyFifo, hArchEv]
    have hEvalEq : ∀ env, archEvalRegs 3 c s₁.shared env d.instr.op =
        archEvalRegs 3 c s₂.shared env d.instr.op := fun env => by
      rcases hop : opSrcRegs d.instr.op with ⟨s1, s2⟩
      rw [hop] at hs1Ok hs2Ok
      simp only [archEvalRegs, hop]
      have hR := readBioReg_rv32eOrClk c s₁.shared s₂.shared env
      cases s1 <;> cases s2
      · rfl
      · simp only [hR _ hs2Ok]
      · simp only [hR _ hs1Ok]
      · simp only [hR _ hs1Ok, hR _ hs2Ok]
    have hRdWrite : ∀ (sh : BioSharedState) (env : BioCoreEnv) (rd : Reg) (v : BitVec 32),
        opArchRd d.instr.op = some rd →
        checkWriteBlock sh env rd = none ∧
        applyDeviceWrite c sh rd v = ({ c with regs := c.regs.set rd v }, sh) :=
      fun sh env rd v hrd => by
        rw [hrd] at hrdLt
        cases rd <;> first | exact ⟨rfl, rfl⟩ | simp [Reg.toNat] at hrdLt
    have hStepCon : ∀ e,
        let r1 := stepCore 3 c s₁.shared e
        let r2 := stepCore 3 c s₂.shared e
        r1.1 = r2.1 ∧ r1.2.2 = r2.2.2 ∧
        r1.2.2 ≠ .blocked .quantum ∧ r1.2.2 ≠ .blockedWriteback .quantum ∧
        ShEq3Frame s₁.shared s₂.shared r1.2.1 r2.2.1 := by
      intro e
      dsimp only
      cases ht : c.trapped with
      | true =>
        simp only [stepCore, ht, ↓reduceIte]
        exact ⟨trivial, trivial, (fun h => nomatch h), (fun h => nomatch h), h3.2.2.1,
          h3.2.2.2.2.1, h3.2.2.2.2.2, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | false =>
        rw [stepCore_eq_clean_of_wellFormed 3 c s₁.shared e ht hnp (mkDec s₁.shared him) hwf,
          stepCore_eq_clean_of_wellFormed 3 c s₂.shared e ht hnp (mkDec s₂.shared him2) hwf]
        simp only [stepCoreCleanOp, hReadBlk, hArchFifo,
          show popMaskedFifos s₁.shared 0#4 = s₁.shared from rfl,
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
            exact ⟨rfl, rfl, (fun h => nomatch h), (fun h => nomatch h), h3.2.2.1, h3.2.2.2.2.1,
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
            rcases hDp with ⟨rfl, rfl, hFr⟩
            cases hRd : opArchRd d.instr.op with
            | none => exact ⟨rfl, rfl, (fun h => nomatch h), (fun h => nomatch h), hFr⟩
            | some rd =>
              cases wb1 with
              | none => exact ⟨rfl, rfl, (fun h => nomatch h), (fun h => nomatch h), hFr⟩
              | some wdata =>
                obtain ⟨hw1, ha1⟩ := hRdWrite sh1' e rd wdata hRd
                obtain ⟨hw2, ha2⟩ := hRdWrite sh2' e rd wdata hRd
                dsimp only
                rw [hw1, hw2, ha1, ha2]
                exact ⟨rfl, rfl, (fun h => nomatch h), (fun h => nomatch h), hFr⟩
    have hnoq : NoQuantumAccess 3 c s₁.shared := by
      have h0 := hStepCon { quantum := false, clkCount := 0#30 }
      unfold NoQuantumAccess isWaitingQuantum
      cases hst : (stepCore 3 c s₁.shared { quantum := false, clkCount := 0#30 }).2.2 with
      | blocked r => cases r with | quantum => exact absurd hst h0.2.2.1 | _ => rfl
      | blockedWriteback r => cases r with | quantum => exact absurd hst h0.2.2.2.1 | _ => rfl
      | _ => rfl
    cases hen1 : s₁.coreEnabled.get 3 with
    | false =>
      have hen2 : s₂.coreEnabled.get 3 = false := h3.2.1.symm.trans hen1
      simp only [stepSystem, hen1, hen2, Bool.not_false, ↓reduceIte]
      exact ⟨h3, trivial, .refl s₁, trivial, trivial, trivial, trivial, hnoq⟩
    | true =>
      have hen2 : s₂.coreEnabled.get 3 = true := h3.2.1.symm.trans hen1
      obtain ⟨hSc, hSst, _, _, hFr⟩ := hStepCon { quantum := false, clkCount := clk }
      simp only [stepSystem, hen1, hen2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hc2]
      refine ⟨⟨by simpa [Vec4.get_set_same] using hSc, h3.2.1, hFr.1,
          by rw [hFr.2.2.2.2.1, hFr.2.2.2.2.2.1, h3.2.2.2.1], hFr.2.1, hFr.2.2.1⟩,
        congrArg some hSst,
        ⟨fun o ho => (Vec4.get_set_of_ne _ ho.symm _).symm, fun _ _ => rfl,
          fun o ho => (hFr.2.2.2.1 o ho).symm, fun _ _ => by rw [hFr.2.2.2.2.1],
          hFr.2.2.2.2.2.2.2.1.symm, hFr.2.2.2.2.2.2.2.2.1.symm⟩,
        trivial, trivial, hFr.2.2.2.2.2.2.1, hFr.2.2.2.2.2.2.2.2.2.2, hnoq⟩

def ecdh3AllAllowedGhashPcs (pcs : List (BitVec 32)) : Prop :=
  ∀ pc ∈ pcs, ecdh3CheckGhashPcAllowed3 pc.toNat = true

private theorem allAllowed_append {xs ys : List (BitVec 32)}
    (hx : ecdh3AllAllowedGhashPcs xs) (hy : ecdh3AllAllowedGhashPcs ys) :
    ecdh3AllAllowedGhashPcs (xs ++ ys) := fun pc hm => (List.mem_append.mp hm).elim (hx pc) (hy pc)

private theorem allAllowed_of_all {pcs : List (BitVec 32)}
    (h : pcs.all (fun pc => ecdh3CheckGhashPcAllowed3 pc.toNat) = true) :
    ecdh3AllAllowedGhashPcs pcs := List.all_eq_true.mp h

private theorem rebuildTablesCoreLeak_allowed :
    ecdh3AllAllowedGhashPcs (fetchPcsOfLeak rebuildTablesCoreLeak) := by
  have hPow2 : ∀ base k, ecdh3AllAllowedGhashPcs (fetchPcsOfLeak (btPow2Leak base k)) :=
    fun base k => by
      induction k with
      | zero => exact fun _ h => nomatch h
      | succ k' ih =>
        cases k' with
        | zero => exact allAllowed_of_all (by
          simp only [btPow2Leak, btPow2IterLeak, fetchPcsOfLeak]
          decide +kernel)
        | succ _ =>
          simp only [btPow2Leak, fetchPcsOfLeak_append]
          exact allAllowed_append
            (allAllowed_of_all (by
              simp only [btPow2IterLeak, fetchPcsOfLeak]
              decide +kernel)) ih
  have hIn : ∀ base p j n, ecdh3AllAllowedGhashPcs (fetchPcsOfLeak (btInnerLeak base p j n)) :=
    fun base p j n => by
      induction n generalizing j with
      | zero => exact fun _ h => nomatch h
      | succ n' ih =>
        cases n' with
        | zero => exact allAllowed_of_all (by
          simp only [btInnerLeak, btInnerIterLeak, fetchPcsOfLeak]
          decide +kernel)
        | succ _ =>
          simp only [btInnerLeak, fetchPcsOfLeak_append]
          exact allAllowed_append
            (allAllowed_of_all (by
              simp only [btInnerIterLeak, fetchPcsOfLeak]
              decide +kernel))
            (ih (j + 1))
  have hOut : ∀ base p n, ecdh3AllAllowedGhashPcs (fetchPcsOfLeak (btOuterLoopLeak base p n)) := by
    have hIter : ∀ base p' cont,
        ecdh3AllAllowedGhashPcs (fetchPcsOfLeak (btOuterIterLeak base p' cont)) :=
      fun base p' cont => by
        simp only [btOuterIterLeak, fetchPcsOfLeak_append]
        refine allAllowed_append (allAllowed_append (allAllowed_of_all ?_) (hIn base p' 1 (p' - 1)))
          (allAllowed_of_all ?_)
        · simp only [fetchPcsOfLeak]
          decide +kernel
        · cases cont <;> (simp only [fetchPcsOfLeak]
                          decide +kernel)
    intro base p n
    induction n generalizing p with
    | zero => exact fun _ h => nomatch h
    | succ n' ih =>
      cases n' with
      | zero => exact hIter base p false
      | succ _ =>
        simp only [btOuterLoopLeak, fetchPcsOfLeak_append]
        exact allAllowed_append (hIter base p true) (ih (2 * p))
  have hBt : ∀ base w ra, ecdh3AllAllowedGhashPcs (fetchPcsOfLeak (buildTableLeak base w ra)) :=
    fun base w ra => by
      simp only [buildTableLeak, fetchPcsOfLeak_append]
      refine allAllowed_append (allAllowed_append (allAllowed_append (allAllowed_append
        (allAllowed_of_all (by
          simp only [fetchPcsOfLeak]
          decide +kernel)) (hPow2 base w))
        (allAllowed_of_all (by decide +kernel))) (hOut base 2 (w - 1)))
        (allAllowed_of_all (by
          simp only [fetchPcsOfLeak]
          decide +kernel))
  simp only [rebuildTablesCoreLeak, fetchPcsOfLeak_append]
  repeat' apply allAllowed_append
  all_goals first | exact hBt _ _ _ | exact allAllowed_of_all (by decide +kernel)

theorem ecdh3GhashJobPcs_allowed3 (n : Nat) (isOneShot reloadH resetY : Bool) :
    ecdh3AllAllowedGhashPcs
      (if isOneShot then oneShotPcs n reloadH resetY else updatePcs n resetY) := by
  have hBlk : ecdh3AllAllowedGhashPcs (blockLoopPcs n) := by
    induction n with
    | zero => exact fun _ h => nomatch h
    | succ _ ih => exact allAllowed_append (allAllowed_of_all (by decide +kernel)) ih
  cases isOneShot <;> cases reloadH <;> cases resetY <;>
    simp only [Bool.false_eq_true, ↓reduceIte, updatePcs, oneShotPcs, ghashBodyPcs] <;>
    repeat' apply allAllowed_append
  all_goals first | exact hBlk | exact rebuildTablesCoreLeak_allowed |
    exact allAllowed_of_all (by decide +kernel) | exact fun _ h => nomatch h

theorem ecdh3PollPc_allowed3 : ecdh3CheckGhashPcAllowed3 (0x10#32 : BitVec 32).toNat = true := by
  decide +kernel

/-! ## 2. Host Reload Preservation, Exact `3+1` Commutation & `BioCoreExec3` Bridge -/

/-- Exact 5-event host reload sequence loading `p256_ecdh_3core_c{0,1,2}` onto Cores `0..2` while
leaving Core `3` enable bit `en3` untouched. -/
def ecdh3HostReload012Evs (en3 : Bool) : List BioEvent :=
  hostReload012Evs en3
    (imemWordsOfImage p256_ecdh_3core_c0)
    (imemWordsOfImage p256_ecdh_3core_c1)
    (imemWordsOfImage p256_ecdh_3core_c2)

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
        | nil => exact fun _ _ => rfl
        | cons x xs ihR =>
          intro hle hlt
          simp only [WordMem.loadWords.go, List.length_cons] at hle ⊢
          rw [ihR _ (b + 1) (by omega) (by omega)]
          exact WordMem.readWord_writeWord_ne m' (by
            intro h
            have := congrArg BitVec.toNat h
            simp at this
            omega) x
      simp only [Nat.add_zero, List.length_cons] at hfit ⊢
      rw [hRest _ (base + 1) rest (by omega) (by omega), BitVec.zero_add,
        WordMem.readWord_writeWord_same]
      rfl
    | succ j =>
      simp only [List.length_cons] at hfit hi
      rw [show base + (j + 1) = (base + 1) + j by omega]
      exact ih _ (base + 1) (by omega) j (by omega)

theorem ecdh3_imemMatchesImage_loadWords (m : Imem) (img : BioCryptoImage)
    (hfit : (imemWordsOfImage img).length ≤ 1024) :
    ImemMatchesImage (m.loadWords 0#10 (imemWordsOfImage img)) img := fun idx hidx => by
  simpa [WordMem.loadWords] using imem_loadWords_go_read m 0 (imemWordsOfImage img) (by
    omega) idx hidx

theorem ecdh3_ghashPollReady_of_stateEq3 {s₁ s₂ : BioSystem} {jobs lastAck : BitVec 32}
    (h3 : StateEq3 s₁ s₂) (hP : GhashCore3PollReady (s₁.cores.get 3) s₁.shared jobs lastAck) :
    GhashCore3PollReady (s₂.cores.get 3) s₂.shared jobs lastAck := by
  unfold GhashCore3PollReady GhashImemOk ghashSramWord at hP ⊢
  rwa [← h3.1, ← h3.2.2.1, ← h3.2.2.2.2.2]

theorem ecdh3_ghashKeyInstalled_of_stateEq3 {s₁ s₂ : BioSystem} {h : GhashBlock}
    (h3 : StateEq3 s₁ s₂) (hK : GhashCore3KeyInstalled s₁.shared h) :
    GhashCore3KeyInstalled s₂.shared h := by
  unfold GhashCore3KeyInstalled ghashSramWord at hK ⊢
  rwa [← h3.2.2.1]

/-- **Host Overlay Reload Preservation (`P256/Ecdh3Bio ⊗ Ghash`):**
Executing `ecdh3HostReload012Evs true` on ANY `BioSystem` with Core `3` enabled preserves Core `3`
bit-for-bit (`StateEq3`), including `GhashImemOk`, `GhashCore3PollReady`, `GhashCore3KeyInstalled`,
`ghashMbTagY`, and `ghashMbAck`, while loading `p256_ecdh_3core_c{0,1,2}` and resetting Cores
`0..2` and FIFOs `0..2`. -/
theorem ecdh3_hostReload012_preserves_ghash_core3 (sys : BioSystem)
    (hen3 : sys.coreEnabled.get 3 = true) :
    let sf := runTrace sys (ecdh3HostReload012Evs true)
    StateEq3 sys sf ∧
    P256Ecdh3ImemsLoaded sf.shared.imems ∧
    (∀ c : CoreId, c ≠ 3 → sf.coreEnabled.get c = true ∧
      sf.cores.get c = (sys.cores.get c).reset ∧
      sf.shared.fifos.get c = (sys.shared.fifos.get c).clear) ∧
    (GhashImemOk sys.shared.imems → GhashImemOk sf.shared.imems) ∧
    (∀ jobs lastAck, GhashCore3PollReady (sys.cores.get 3) sys.shared jobs lastAck →
      GhashCore3PollReady (sf.cores.get 3) sf.shared jobs lastAck) ∧
    (∀ h, GhashCore3KeyInstalled sys.shared h → GhashCore3KeyInstalled sf.shared h) ∧
    ghashMbTagY sf.shared = ghashMbTagY sys.shared ∧
    ghashMbAck sf.shared = ghashMbAck sys.shared := by
  unfold ecdh3HostReload012Evs
  obtain ⟨hEq3, hReset012, hIm0, hIm1, hIm2, _, _⟩ :=
    hostReload012Evs_preserves_core3_and_loads_012 sys
      (imemWordsOfImage p256_ecdh_3core_c0) (imemWordsOfImage p256_ecdh_3core_c1)
      (imemWordsOfImage p256_ecdh_3core_c2) hen3
  refine ⟨hEq3,
    ⟨hIm0 ▸ ecdh3_imemMatchesImage_loadWords _ p256_ecdh_3core_c0 ecdhC0_imem_fit,
     hIm1 ▸ ecdh3_imemMatchesImage_loadWords _ p256_ecdh_3core_c1 ecdhC1_imem_fit,
     hIm2 ▸ ecdh3_imemMatchesImage_loadWords _ p256_ecdh_3core_c2 ecdhC2_imem_fit⟩,
    hReset012, fun h => by
      unfold GhashImemOk
      rwa [← hEq3.2.2.1],
    fun _ _ => ecdh3_ghashPollReady_of_stateEq3 hEq3,
    fun _ => ecdh3_ghashKeyInstalled_of_stateEq3 hEq3,
    by simp [ghashMbTagY, ghashMbBody, hEq3.2.2.2.2.1],
    by simp [ghashMbAck, hEq3.2.2.2.2.1]⟩

/-- **Exact Single-Step `3+1` Commutation (`P256/Ecdh3Bio ⊗ Ghash`):**
Any Cluster `012` ECDH step (`cid ≠ 3`) and ANY Core `3` GHASH step
(`ecdh3CheckGhashPcAllowed3`) commute to propositionally identical `BioSystem`s! -/
theorem ecdh3_ghash_step_commute (s : BioSystem) {cid : CoreId} (hc3 : cid ≠ 3)
    (clk0 clk3 : BitVec 30)
    (hI012 : Ecdh3FinalizeInv012 s)
    (hen3 : s.coreEnabled.get 3 = true)
    (hdisj : FifoEventsDisjointFrom3 s.shared.fifoEvents)
    (hIm3 : GhashImemOk s.shared.imems)
    (hnp3 : (s.cores.get 3).pendingWb = none)
    (hpc3 : ecdh3CheckGhashPcAllowed3 (s.cores.get 3).pc.toNat = true) :
    (stepSystem (stepSystem s (.coreStep cid clk0)).1 (.coreStep 3 clk3)).1 =
      (stepSystem (stepSystem s (.coreStep 3 clk3)).1 (.coreStep cid clk0)).1 := by
  let sA := (stepSystem s (.coreStep cid clk0)).1
  have h012ev : isEvent012 true (.coreStep cid clk0) = true := by simp [isEvent012, hc3]
  have hConf0 := (ecdh3Finalize_step_core012 hc3 clk0 hI012).1
  obtain ⟨_, hA_eq3, _, _, hA_qe, hA_gp, hA_iq⟩ :=
    stepSystem_event012_frame_congr h012ev (.refl s) hen3 hdisj fun c k h => by
      cases h
      exact hConf0
  obtain ⟨_, _, hB_eq012, hB_en3, hB_qe, hB_gp, hB_iq, _⟩ :=
    ecdh3Ghash_stepSystem_core3_frame_congr clk3 (.refl s) hIm3 hnp3 hpc3
  have hIm3A : GhashImemOk sA.shared.imems := by
    unfold GhashImemOk
    rw [← hA_eq3.2.2.1]
    exact hIm3
  obtain ⟨hAB_eq3, _, hAB_eq012, _, hAB_qe, hAB_gp, hAB_iq, _⟩ :=
    ecdh3Ghash_stepSystem_core3_frame_congr clk3 hA_eq3.symm hIm3A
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
  have hPow2 : ∀ base k, (fetchPcsOfLeak (btPow2Leak base k)).length = 23 * k := fun base k => by
    induction k with
    | zero => rfl
    | succ k' ih =>
      cases k' with
      | zero => simp [btPow2Leak, btPow2IterLeak, fetchPcsOfLeak]
      | succ _ =>
        simp only [btPow2Leak, fetchPcsOfLeak_append, List.length_append, ih,
          btPow2IterLeak, fetchPcsOfLeak, List.length_cons, List.length_nil]
        omega
  have hIn : ∀ base p j n, (fetchPcsOfLeak (btInnerLeak base p j n)).length = 15 * n :=
    fun base p j n => by
      induction n generalizing j with
      | zero => rfl
      | succ n' ih =>
        cases n' with
        | zero => simp [btInnerLeak, btInnerIterLeak, fetchPcsOfLeak]
        | succ _ =>
          simp only [btInnerLeak, fetchPcsOfLeak_append, List.length_append, ih,
            btInnerIterLeak, fetchPcsOfLeak, List.length_cons, List.length_nil]
          omega
  have hOut : ∀ base p cont,
      (fetchPcsOfLeak (btOuterIterLeak base p cont)).length = 11 + 15 * (p - 1) :=
    fun base p cont => by
      cases cont <;>
        simp only [btOuterIterLeak, fetchPcsOfLeak_append, List.length_append, hIn,
          fetchPcsOfLeak, List.length_cons, List.length_nil] <;>
        omega
  have hBt6 : ∀ base ra, (fetchPcsOfLeak (buildTableLeak base 6 ra)).length = 1064 :=
    fun base ra => by
      simp only [buildTableLeak, fetchPcsOfLeak_append, List.length_append, hPow2,
        show 6 - 1 = 5 from rfl, btOuterLoopLeak, hOut, fetchPcsOfLeak, List.length_cons,
        List.length_nil]
  have hBt4 : ∀ base ra, (fetchPcsOfLeak (buildTableLeak base 4 ra)).length = 306 :=
    fun base ra => by
      simp only [buildTableLeak, fetchPcsOfLeak_append, List.length_append, hPow2,
        show 4 - 1 = 3 from rfl, btOuterLoopLeak, hOut, fetchPcsOfLeak, List.length_cons,
        List.length_nil]
  simp only [rebuildTablesCoreLeak, fetchPcsOfLeak_append, List.length_append, hBt6, hBt4,
    fetchPcsOfLeak, List.length_cons, List.length_nil]

/-- Bridge from `Ghash.EndToEnd` preconditions to `BioCoreExec3` + step count equality. -/
theorem ecdh3_ghash_exec3_of_spec {c₀ : BioCoreState} {sh₀ : BioSharedState}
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
      ghashBlocksToWords bs = blocksToDmaWords (bs.map ghashBlockToWords4) := fun bs => by
    induction bs with
    | nil => rfl
    | cons _ _ ih => simp only [ghashBlocksToWords, List.map_cons, blocksToDmaWords, ih]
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

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio
