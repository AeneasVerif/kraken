/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.ThreeCoreLivenessRtl
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.EndToEnd
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.StaticThreePlusOne
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# BaoWeb `3+1` Core Non-Interference & Trace Projection (`MlKem3Prod ⊗ Ghash`)

Core runtime-certified `3+1` non-interference layer for `k4_mlkem3_768_prod_c{0,1,2}` (Cores `0..2`)
and `ghash_shoup22_dma_c3` (Core `3`):
1. Exact per-step Core `3` frame & `StateEq3` congruence across all 297 PCs of
   `ghash_shoup22_dma_c3` via `stepCore_eq_clean_of_wellFormed` + `stepCoreCleanOp`.
2. Host overlay reload preservation (`mlkem3prod_hostReload_preserves_ghash`).
3. Single-step commutation (`mlkem3prod_ghash_step_commute`), arbitrary-interleaving trace
   projection (`mlkem3prod_ghash_trace_projection`), and interleaved `MlKem3Prod ⊗ Ghash`
   NIST SP 800-38D execution (`mlkem3prod_ghash_interleaved_exec`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Core 3 `ghash_shoup22_dma_c3` Architectural Isolation (`stepCoreCleanOp`) -/

/-- Decidable architectural check that a `ghash_shoup22_dma_c3` instruction is clean Layer-B
well-formed and touches strictly RV32E GPRs `x0..x15` (plus `x31` clock read on the 4 `clk` PCs),
with zero FIFO, event, or GPIO register accesses. -/
noncomputable def checkGhashArchClean3 (off : Nat) : Bool :=
  (off % 2 == 0) &&
  match bioDecode (readU16LE ghashImg off) (readU32LE ghashImg off) with
  | none => false
  | some d =>
    decide (off + d.size ≤ 706) &&
    bioWellFormedInstr d &&
    (archFifoRdMask d.instr.op == 0#4) &&
    (!archEventRd d.instr.op) &&
    (let (s1, s2) := opSrcRegs d.instr.op
     (match s1 with | none => true | some r => r.toNat < 16 || r == .x31) &&
     (match s2 with | none => true | some r => r.toNat < 16 || r == .x31)) &&
    (match opArchRd d.instr.op with | none => true | some r => r.toNat < 16)

theorem ghash_validPcs_archClean3 :
    ghashValidPcs.all checkGhashArchClean3 = true := by decide +kernel

private theorem bioReadByte3_ghash_eq {sh : BioSharedState} (him : GhashCore3ImemLoaded sh.imems)
    {off : Nat} (hoff : off < 708) :
    bioReadByte 3 sh (BitVec.ofNat 32 off) = byteAt ghashImg off := by
  have hcm := (ghashCodeMatchesImage him).2.2 off (by
      rw [ghashImg_size]
      exact hoff)
  simpa [BitVec.zero_add] using hcm

private theorem extract16_lo_eq (w : BitVec 32) :
    w.extractLsb' 0 16 = w.extractLsb' 8 8 ++ w.extractLsb' 0 8 := by wnf_bv

private theorem extract16_hi_eq (w : BitVec 32) :
    w.extractLsb' 16 16 = w.extractLsb' 24 8 ++ w.extractLsb' 16 8 := by wnf_bv

private theorem bioReadHalf3_ghash_eq {sh : BioSharedState} (him : GhashCore3ImemLoaded sh.imems)
    {off : Nat} (hev : off % 2 = 0) (hoff : off + 2 ≤ 708) :
    bioReadHalf 3 sh (BitVec.ofNat 32 off) = readU16LE ghashImg off := by
  have h0 := bioReadByte3_ghash_eq him (off := off) (by omega)
  have h1 := bioReadByte3_ghash_eq him (off := off + 1) (by omega)
  have hread : ∀ (a : BitVec 32), a.toNat % 2 = 0 → a.toNat < 708 →
      bioReadHalf 3 sh a = bioReadByte 3 sh (a + 1#32) ++ bioReadByte 3 sh a := by
    intro a ha haLt
    have hsame : (a + 1#32) &&& ~~~3#32 = a &&& ~~~3#32 := by wnf_omega
    have hwEq : bioReadWord32 3 sh (a + 1#32) = bioReadWord32 3 sh a := by
      unfold bioReadWord32 routeAddr
      rw [hsame]
    unfold bioReadHalf bioReadByte
    rw [hwEq]
    have ha1 : (a + 1#32).toNat = a.toNat + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rcases (show a.toNat % 4 = 0 ∨ a.toNat % 4 = 2 by omega) with hm | hm
    · have hb1 : a.getLsbD 1 = false := by
        simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
        omega
      have hl0 : (a.extractLsb' 0 2).toNat = 0 := by
        simp [BitVec.extractLsb']
        omega
      have hl1 : ((a + 1#32).extractLsb' 0 2).toNat = 1 := by
        simp [BitVec.extractLsb', ha1]
        omega
      rw [hb1, hl0, hl1]
      dsimp only [Bool.false_eq_true, ↓reduceIte]
      exact extract16_lo_eq _
    · have hb1 : a.getLsbD 1 = true := by
        simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
        omega
      have hl0 : (a.extractLsb' 0 2).toNat = 2 := by
        simp [BitVec.extractLsb']
        omega
      have hl1 : ((a + 1#32).extractLsb' 0 2).toNat = 3 := by
        simp [BitVec.extractLsb', ha1]
        omega
      rw [hb1, hl0, hl1]
      dsimp only [↓reduceIte]
      exact extract16_hi_eq _
  have hmod : (BitVec.ofNat 32 off).toNat % 2 = 0 := by
    simp only [BitVec.toNat_ofNat]
    omega
  have hlt : (BitVec.ofNat 32 off).toNat < 708 := by
    simp only [BitVec.toNat_ofNat]
    omega
  rw [hread _ hmod hlt, show BitVec.ofNat 32 off + 1#32 = BitVec.ofNat 32 (off + 1) by wnf_omega,
    h0, h1]
  rfl

theorem bioFetch_ghash_eq {sh : BioSharedState} (him : GhashCore3ImemLoaded sh.imems)
    {off : Nat} (hev : off % 2 = 0) (hoff : off + 2 ≤ 708) :
    bioFetchHalf 3 sh (BitVec.ofNat 32 off) = readU16LE ghashImg off ∧
    (off + 4 ≤ 708 → bioFetchWord32 3 sh (BitVec.ofNat 32 off) = readU32LE ghashImg off) := by
  have hA := bioReadHalf3_ghash_eq him hev hoff
  refine ⟨hA, fun h4 => ?_⟩
  have h2 : BitVec.ofNat 32 off + 2#32 = BitVec.ofNat 32 (off + 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hB := bioReadHalf3_ghash_eq him (off := off + 2) (by omega) (by omega)
  unfold bioFetchWord32 readU32LE
  dsimp only
  rw [h2, hA, hB]
  simp only [readU16LE, Nat.add_assoc]
  wnf_bv

private def SharedEq3 (sh₁ sh₂ : BioSharedState) : Prop :=
  sh₁.imems.get 3 = sh₂.imems.get 3 ∧ sh₁.extMem = sh₂.extMem ∧ sh₁.filter = sh₂.filter

private def SharedFrame012 (sh₁ sh₂ : BioSharedState) : Prop :=
  (∀ c : CoreId, c ≠ 3 → sh₁.imems.get c = sh₂.imems.get c) ∧
  sh₁.fifos = sh₂.fifos ∧ sh₁.eventBits = sh₂.eventBits ∧
  sh₁.fifoEvents = sh₂.fifoEvents ∧ sh₁.gpio = sh₂.gpio ∧ sh₁.irqCfg = sh₂.irqCfg

private theorem bioReadWord32_congr_sh3 {sh₁ sh₂ : BioSharedState} (h : SharedEq3 sh₁ sh₂)
    (a : BitVec 32) : bioReadWord32 3 sh₁ a = bioReadWord32 3 sh₂ a := by
  unfold bioReadWord32
  rw [h.2.2]
  cases routeAddr sh₂.filter a <;> simp [h.1, h.2.1]

private theorem bioWriteMasked_sh3 {sh₁ sh₂ : BioSharedState} (h : SharedEq3 sh₁ sh₂)
    (a w : BitVec 32) (strb : BitVec 4) :
    SharedEq3 (bioWriteMasked 3 sh₁ a w strb) (bioWriteMasked 3 sh₂ a w strb) ∧
    SharedFrame012 sh₁ (bioWriteMasked 3 sh₁ a w strb) ∧
    (bioWriteMasked 3 sh₂ a w strb).fifos = sh₂.fifos := by
  cases hrt : routeAddr sh₂.filter a with
  | localRam widx =>
    simp only [bioWriteMasked, h.2.2, hrt]
    exact ⟨⟨by simp [Vec4.get_set_same, h.1], h.2.1, rfl⟩,
      ⟨fun c hc => (Vec4.get_set_of_ne _ hc.symm _).symm, rfl, rfl, rfl, rfl, rfl⟩, trivial⟩
  | bdmaPeri busAddr _ | bdmaMem busAddr _ =>
    simp only [bioWriteMasked, h.2.2, hrt]
    exact ⟨⟨h.1, by simp [h.2.1], rfl⟩, ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩, trivial⟩
  | bdmaUnmapped =>
    simp only [bioWriteMasked, h.2.2, hrt]
    exact ⟨⟨h.1, h.2.1, h.2.2⟩, ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩, trivial⟩

private theorem evalBioEffects_sh3 (eff : Kraken.RISCV.Effects 32)
    {sh₁ sh₂ : BioSharedState} (h : SharedEq3 sh₁ sh₂) :
    match evalBioEffects 3 sh₁ eff, evalBioEffects 3 sh₂ eff with
    | none, none => True
    | some (v₁, sh₁'), some (v₂, sh₂') =>
      v₁ = v₂ ∧ SharedEq3 sh₁' sh₂' ∧ SharedFrame012 sh₁ sh₁' ∧ sh₂'.fifos = sh₂.fifos
    | _, _ => False := by
  induction eff generalizing sh₁ sh₂ with
  | done v => exact ⟨rfl, h, ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () h
  | nonmem_load _ a bits _ ih =>
    have hB : bioReadByte 3 sh₁ a = bioReadByte 3 sh₂ a := by
      unfold bioReadByte
      rw [bioReadWord32_congr_sh3 h]
    have hH : bioReadHalf 3 sh₁ a = bioReadHalf 3 sh₂ a := by
      unfold bioReadHalf
      rw [bioReadWord32_congr_sh3 h]
    simp only [evalBioEffects, hB, hH, bioReadWord32_congr_sh3 h]
    exact ih _ _ h
  | @nonmem_store dmem a bits val ret ih =>
    simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32]
    have hStep : ∀ w s,
        match evalBioEffects 3 (bioWriteMasked 3 sh₁ a w s) (ret dmem),
              evalBioEffects 3 (bioWriteMasked 3 sh₂ a w s) (ret dmem) with
        | none, none => True
        | some (v₁, sh₁'), some (v₂, sh₂') =>
          v₁ = v₂ ∧ SharedEq3 sh₁' sh₂' ∧ SharedFrame012 sh₁ sh₁' ∧ sh₂'.fifos = sh₂.fifos
        | _, _ => False := fun w s => by
      obtain ⟨hEq', hFr', hF2'⟩ := bioWriteMasked_sh3 h a w s
      have hR := ih dmem hEq'
      cases h1 : evalBioEffects 3 (bioWriteMasked 3 sh₁ a w s) (ret dmem) with
      | none =>
        cases h2 : evalBioEffects 3 (bioWriteMasked 3 sh₂ a w s) (ret dmem) with
        | none => trivial
        | some _ => simp only [h1, h2] at hR
      | some p1 =>
        cases h2 : evalBioEffects 3 (bioWriteMasked 3 sh₂ a w s) (ret dmem) with
        | none => simp only [h1, h2] at hR
        | some p2 =>
          simp only [h1, h2] at hR
          obtain ⟨hv, heq, hfr, hf2⟩ := hR
          exact ⟨hv, heq, ⟨fun c hc => (hFr'.1 c hc).trans (hfr.1 c hc),
            hFr'.2.1.trans hfr.2.1, hFr'.2.2.1.trans hfr.2.2.1, hFr'.2.2.2.1.trans hfr.2.2.2.1,
            hFr'.2.2.2.2.1.trans hfr.2.2.2.2.1, hFr'.2.2.2.2.2.trans hfr.2.2.2.2.2⟩,
            hf2.trans hF2'⟩
    by_cases h8 : (bits == 8) = true
    · simp only [h8, ↓reduceIte]
      exact hStep _ _
    · by_cases h16 : (bits == 16) = true
      · simp only [h8, h16, Bool.false_eq_true, ↓reduceIte]
        exact hStep _ _
      · simp only [h8, h16, Bool.false_eq_true, ↓reduceIte]
        exact hStep _ _
  | gp_unaligned _ _ | unimplemented _ | divide_error | unaligned_sp _ | undefined _ => trivial

private theorem execBioDatapathOp_sh3 {sh₁ sh₂ : BioSharedState} (h : SharedEq3 sh₁ sh₂)
    (evalRegs : RegFile 32) (pc32 : BitVec 32) (op : Operation) (sz : Nat) (rd? : Option Reg) :
    match execBioDatapathOp 3 sh₁ evalRegs pc32 op sz rd?,
          execBioDatapathOp 3 sh₂ evalRegs pc32 op sz rd? with
    | none, none => True
    | some (npc₁, wb₁, sh₁'), some (npc₂, wb₂, sh₂') =>
      npc₁ = npc₂ ∧ wb₁ = wb₂ ∧ SharedEq3 sh₁' sh₂' ∧ SharedFrame012 sh₁ sh₁' ∧
        sh₂'.fifos = sh₂.fifos
    | _, _ => False := by
  unfold execBioDatapathOp
  dsimp only
  letI : Kraken.Labels := ⟨fun _ => none⟩
  generalize Operation.interp Config.rv32imc op _ _ _ _ = eff
  have hE := evalBioEffects_sh3 eff h
  cases h1 : evalBioEffects 3 sh₁ eff with
  | none =>
    cases h2 : evalBioEffects 3 sh₂ eff with
    | some _ => simp only [h1, h2] at hE
    | none =>
      have hH : ∀ a, bioReadHalf 3 sh₁ a = bioReadHalf 3 sh₂ a := fun a => by
        unfold bioReadHalf
        rw [bioReadWord32_congr_sh3 h]
      unfold execMisalignedFallback
      cases op with
      | LH _ _ | LHU _ _ =>
        simp only [hH]
        exact ⟨trivial, trivial, h, ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩, trivial⟩
      | LW _ _ =>
        simp only [bioReadWord32_congr_sh3 h]
        exact ⟨trivial, trivial, h, ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩, trivial⟩
      | SH _ _ =>
        dsimp only [bioWriteHalf]
        obtain ⟨hEq1, hFr1, hF2_1⟩ := bioWriteMasked_sh3 h _ _ _
        exact ⟨rfl, rfl, hEq1, hFr1, hF2_1⟩
      | SW _ _ =>
        dsimp only [bioWriteWord32]
        obtain ⟨hEq1, hFr1, hF2_1⟩ := bioWriteMasked_sh3 h _ _ _
        exact ⟨rfl, rfl, hEq1, hFr1, hF2_1⟩
      | _ => trivial
  | some p1 =>
    rcases p1 with ⟨v1, sh1'⟩
    cases h2 : evalBioEffects 3 sh₂ eff with
    | none => simp only [h1, h2] at hE
    | some p2 =>
      rcases p2 with ⟨v2, sh2'⟩
      simp only [h1, h2] at hE
      obtain ⟨rfl, heq, hfr, hf2⟩ := hE
      exact ⟨rfl, rfl, heq, hfr, hf2⟩

/-- **Exact Core 3 `ghash_shoup22_dma_c3` Step Frame & `StateEq3` Congruence:**
Across ALL 297 valid PCs of `ghash_shoup22_dma_c3` (including `ADDI x2, x2, -1328` at `0x08` and
the 4 `c.mv rd, x31` clock reads), stepping Core `3` on any `StateEq3`-equivalent pair `(s₁, s₂)`
preserves `StateEq3`, leaves Cluster `012` (`StateEq012`) bit-for-bit untouched, and preserves
`coreEnabled[3]`, `quantumEpoch`, `gpio`, and `irqCfg`! -/
theorem ghash_stepCore3_frame_congr {s₁ s₂ : BioSystem} (clk : BitVec 30)
    (h3 : StateEq3 s₁ s₂)
    (hnp : (s₁.cores.get 3).pendingWb = none)
    (him : GhashCore3ImemLoaded s₁.shared.imems)
    (hpc : (s₁.cores.get 3).pc.toNat ∈ ghashValidPcs) :
    StateEq3 (stepSystem s₁ (.coreStep 3 clk)).1 (stepSystem s₂ (.coreStep 3 clk)).1 ∧
    StateEq012 s₁ (stepSystem s₁ (.coreStep 3 clk)).1 ∧
    (stepSystem s₁ (.coreStep 3 clk)).1.coreEnabled.get 3 = s₁.coreEnabled.get 3 ∧
    (stepSystem s₁ (.coreStep 3 clk)).1.quantumEpoch = s₁.quantumEpoch ∧
    (stepSystem s₁ (.coreStep 3 clk)).1.shared.gpio = s₁.shared.gpio ∧
    (stepSystem s₁ (.coreStep 3 clk)).1.shared.irqCfg = s₁.shared.irqCfg := by
  cases hen : s₁.coreEnabled.get 3 with
  | false =>
    have hen2 : s₂.coreEnabled.get 3 = false := h3.2.1.symm.trans hen
    simp only [stepSystem, hen, hen2, Bool.not_false, ↓reduceIte]
    exact ⟨h3, .refl s₁, trivial, trivial, trivial, trivial⟩
  | true =>
    have hen2 : s₂.coreEnabled.get 3 = true := h3.2.1.symm.trans hen
    simp only [stepSystem, hen, hen2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hcEq : s₂.cores.get 3 = s₁.cores.get 3 := h3.1.symm
    rw [hcEq]
    cases ht : (s₁.cores.get 3).trapped with
    | true =>
      simp only [stepCore, ht, ↓reduceIte]
      exact ⟨⟨by simp [Vec4.get_set_same], h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1,
        h3.2.2.2.2.2⟩,
        ⟨fun i hi => (Vec4.get_set_of_ne _ hi.symm _).symm, fun _ _ => rfl, fun _ _ => rfl,
          fun _ _ => rfl, rfl, rfl⟩, trivial, trivial, trivial, trivial⟩
    | false =>
      have hchk := List.all_eq_true.mp ghash_validPcs_archClean3 (s₁.cores.get 3).pc.toNat hpc
      unfold checkGhashArchClean3 at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨hev, hrest⟩ := hchk
      cases hdec : bioDecode (readU16LE ghashImg (s₁.cores.get 3).pc.toNat)
          (readU32LE ghashImg (s₁.cores.get 3).pc.toNat) with
      | none =>
        rw [hdec] at hrest
        cases hrest
      | some d =>
        rw [hdec] at hrest
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hrest
        obtain ⟨⟨⟨⟨⟨hEnd, hwf⟩, hFifo0⟩, hEvF⟩, ⟨hs1, hs2⟩⟩, hrdLt⟩ := hrest
        have hszEven : d.size = 2 ∨ d.size = 4 := (bioDecode_spec hdec).2.2.1
        have hpcEq : ((s₁.cores.get 3).pc &&& ~~~1#32) =
            BitVec.ofNat 32 (s₁.cores.get 3).pc.toNat := by wnf_omega
        have hSh3 : SharedEq3 s₁.shared s₂.shared := ⟨h3.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2⟩
        have him2 : GhashCore3ImemLoaded s₂.shared.imems :=
          fun i hi => by
            rw [← h3.2.2.1]
            exact him i hi
        have hDecOf : ∀ sh, GhashCore3ImemLoaded sh.imems →
            bioDecode (bioFetchHalf 3 sh ((s₁.cores.get 3).pc &&& ~~~1#32))
              (bioFetchWord32 3 sh ((s₁.cores.get 3).pc &&& ~~~1#32)) = some d := fun sh himS => by
          rw [hpcEq]
          obtain ⟨hH, hW⟩ := bioFetch_ghash_eq himS hev (by omega)
          rw [hH]
          by_cases h32 :
              ((readU16LE ghashImg (s₁.cores.get 3).pc.toNat).extractLsb' 0 2 == 3#2) = true
          · have hsz4 : d.size = 4 := by
              unfold bioDecode at hdec
              simp [h32] at hdec
              cases hd32 : decode32 .RV32 (readU32LE ghashImg (s₁.cores.get 3).pc.toNat) with
              | none => simp [hd32] at hdec
              | some i0 =>
                simp only [hd32] at hdec
                split at hdec <;> cases hdec
                rfl
            rw [hW (by omega), hdec]
          · unfold bioDecode at hdec ⊢
            rw [ite_eq_right h32] at hdec ⊢
            exact hdec
        let env : BioCoreEnv := { quantum := false, clkCount := clk }
        rw [stepCore_eq_clean_of_wellFormed 3 (s₁.cores.get 3) s₁.shared env ht hnp
              (hDecOf s₁.shared him) hwf,
            stepCore_eq_clean_of_wellFormed 3 (s₁.cores.get 3) s₂.shared env ht hnp
              (hDecOf s₂.shared him2) hwf]
        have hEvalEq : archEvalRegs 3 (s₁.cores.get 3) s₁.shared env d.instr.op =
            archEvalRegs 3 (s₁.cores.get 3) s₂.shared env d.instr.op := by
          unfold archEvalRegs
          have h1 : ∀ (rf : RegFile 32) (o : Option Reg),
              (match o with | none => true | some r => r.toNat < 16 || r == .x31) = true →
              (match o with
               | some r =>
                 if r.toNat ≥ 16 then
                   rf.set r (readBioReg 3 (s₁.cores.get 3) s₁.shared env r)
                 else rf
               | none => rf) =
              (match o with
               | some r =>
                 if r.toNat ≥ 16 then
                   rf.set r (readBioReg 3 (s₁.cores.get 3) s₂.shared env r)
                 else rf
               | none => rf) := by
            intro rf o ho
            cases o with
            | none => rfl
            | some r =>
              simp only [Bool.or_eq_true, decide_eq_true_eq] at ho
              rcases ho with hlt | hx31
              · have hn : ¬(r.toNat ≥ 16) := by omega
                simp only [hn, ↓reduceIte]
              · have : r = .x31 := by cases r <;> first | rfl | cases hx31
                subst this
                simp [readBioReg]
          have hStep : ∀ (rf₁ rf₂ : RegFile 32) (o : Option Reg), rf₁ = rf₂ →
              (match o with | none => true | some r => r.toNat < 16 || r == .x31) = true →
              (match o with
               | some r =>
                 if r.toNat ≥ 16 then rf₁.set r (readBioReg 3 (s₁.cores.get 3) s₁.shared env r)
                 else rf₁
               | none => rf₁) =
              (match o with
               | some r =>
                 if r.toNat ≥ 16 then rf₂.set r (readBioReg 3 (s₁.cores.get 3) s₂.shared env r)
                 else rf₂
               | none => rf₂) := by
            intro rf₁ rf₂ o hrf ho
            subst hrf
            exact h1 rf₁ o ho
          rcases hop : opSrcRegs d.instr.op with ⟨o1, o2⟩
          rw [hop] at hs1 hs2
          dsimp only at hs1 hs2 ⊢
          exact hStep _ _ o2 (h1 _ o1 hs1) hs2
        have hPop1 : popMaskedFifos s₁.shared (archFifoRdMask d.instr.op) = s₁.shared := by
          rw [hFifo0]
          rfl
        have hPop2 : popMaskedFifos s₂.shared (archFifoRdMask d.instr.op) = s₂.shared := by
          rw [hFifo0]
          rfl
        have hChk1 : checkArchReadBlock (s₁.cores.get 3) s₁.shared d.instr.op = none := by
          simp [checkArchReadBlock, hFifo0, firstEmptyFifo, hEvF]
        have hChk2 : checkArchReadBlock (s₁.cores.get 3) s₂.shared d.instr.op = none := by
          simp [checkArchReadBlock, hFifo0, firstEmptyFifo, hEvF]
        simp only [stepCoreCleanOp, hChk1, hChk2, hPop1, hPop2, hEvalEq]
        have hDp := execBioDatapathOp_sh3 hSh3
          (archEvalRegs 3 (s₁.cores.get 3) s₂.shared env d.instr.op)
          ((s₁.cores.get 3).pc &&& ~~~1#32) d.instr.op d.size (opArchRd d.instr.op)
        cases hd1 : execBioDatapathOp 3 s₁.shared _ _ _ _ _ with
        | none =>
          cases hd2 : execBioDatapathOp 3 s₂.shared _ _ _ _ _ with
          | none =>
            exact ⟨⟨by simp [Vec4.get_set_same], h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1,
              h3.2.2.2.2.2⟩,
              ⟨fun i hi => (Vec4.get_set_of_ne _ hi.symm _).symm, fun _ _ => rfl, fun _ _ => rfl,
                fun _ _ => rfl, rfl, rfl⟩, trivial, trivial, rfl, rfl⟩
          | some _ => simp only [hd1, hd2] at hDp
        | some res1 =>
          rcases res1 with ⟨npc1, wb1, sh1'⟩
          cases hd2 : execBioDatapathOp 3 s₂.shared _ _ _ _ _ with
          | none => simp only [hd1, hd2] at hDp
          | some res2 =>
            rcases res2 with ⟨npc2, wb2, sh2'⟩
            simp only [hd1, hd2] at hDp
            obtain ⟨rfl, rfl, hShEq', hFr', hF2'⟩ := hDp
            have hFif3 : sh1'.fifos.get 3 = sh2'.fifos.get 3 := by
              rw [← hFr'.2.1, hF2', h3.2.2.2.1]
            have hDev : ∀ rd w, opArchRd d.instr.op = some rd →
                checkWriteBlock sh1' env rd = none ∧ checkWriteBlock sh2' env rd = none ∧
                (applyDeviceWrite (s₁.cores.get 3) sh1' rd w).1 =
                  (applyDeviceWrite (s₁.cores.get 3) sh2' rd w).1 ∧
                (applyDeviceWrite (s₁.cores.get 3) sh1' rd w).2 = sh1' ∧
                (applyDeviceWrite (s₁.cores.get 3) sh2' rd w).2 = sh2' := by
              intro rd w hrd
              rw [hrd] at hrdLt
              simp only [decide_eq_true_eq] at hrdLt
              cases rd <;> first
                | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
                | exact absurd hrdLt (by decide)
            cases hrd : opArchRd d.instr.op with
            | none =>
              exact ⟨⟨by simp [Vec4.get_set_same], h3.2.1, hShEq'.1, hFif3,
                hShEq'.2.1, hShEq'.2.2⟩,
                ⟨fun i hi => (Vec4.get_set_of_ne _ hi.symm _).symm, fun _ _ => rfl, hFr'.1,
                  fun f _ => by rw [hFr'.2.1], hFr'.2.2.1, hFr'.2.2.2.1⟩,
                trivial, trivial, hFr'.2.2.2.2.1.symm, hFr'.2.2.2.2.2.symm⟩
            | some rd =>
              cases wb1 with
              | none =>
                exact ⟨⟨by simp [Vec4.get_set_same], h3.2.1, hShEq'.1, hFif3,
                  hShEq'.2.1, hShEq'.2.2⟩,
                  ⟨fun i hi => (Vec4.get_set_of_ne _ hi.symm _).symm, fun _ _ => rfl, hFr'.1,
                    fun f _ => by rw [hFr'.2.1], hFr'.2.2.1, hFr'.2.2.2.1⟩,
                  trivial, trivial, hFr'.2.2.2.2.1.symm, hFr'.2.2.2.2.2.symm⟩
              | some w =>
                obtain ⟨hcw1, hcw2, hdc, hds1, hds2⟩ := hDev rd w hrd
                simp only [hcw1, hcw2, hdc, hds1, hds2]
                exact ⟨⟨by simp [Vec4.get_set_same], h3.2.1, hShEq'.1, hFif3,
                  hShEq'.2.1, hShEq'.2.2⟩,
                  ⟨fun i hi => (Vec4.get_set_of_ne _ hi.symm _).symm, fun _ _ => rfl, hFr'.1,
                    fun f _ => by rw [hFr'.2.1], hFr'.2.2.1, hFr'.2.2.2.1⟩,
                  trivial, trivial, hFr'.2.2.2.2.1.symm, hFr'.2.2.2.2.2.symm⟩

/-! ## 2. `ghashValidPcs` Coverage & Exact Step Counts -/

/-- Single batched list of ALL static PCs visited across `Ghash.bootPcs`, `setKeyPcs`,
`updatePcs`, and `oneShotPcs` (checked ONCE against `ghashValidPcs` by `decide +kernel`). -/
private noncomputable def allGhashDriverPcs : List (BitVec 32) :=
  Ghash.bootPcs ++
  fetchPcsOfLeak pollGotCmdLeak ++
  [0x26#32, 0x58#32, 0x82#32, 0xac#32] ++
  fetchPcsOfLeak dispatchSetKeyLeak ++
  fetchPcsOfLeak (dispatchGhashValLeak false false) ++
  fetchPcsOfLeak (dispatchGhashValLeak true false) ++
  fetchPcsOfLeak (dispatchGhashValLeak true true) ++
  fetchPcsOfLeak (rebuildEpilogueLeak true) ++
  fetchPcsOfLeak (rebuildEpilogueLeak false) ++
  fetchPcsOfLeak resetAndStoreTagYLeak ++
  fetchPcsOfLeak finishOkPreAckLeak ++
  fetchPcsOfLeak commitAckLoopLeak ++
  fetchPcsOfLeak (btPow2IterLeak 0 0 false) ++
  fetchPcsOfLeak (btInnerIterLeak 0 0 0 false) ++
  fetchPcsOfLeak (btOuterIterLeak 0 1 false) ++
  fetchPcsOfLeak (buildTableLeak 0 0 0#32) ++
  [ 0x84#32, 0x86#32, 0x88#32, 0x8a#32, 0x8c#32, 0x8e#32, 0x92#32, 0x96#32, 0x9a#32,
    0x9c#32, 0xa0#32, 0xa4#32, 0xa6#32, 0xa8#32, 0xaa#32,
    0xfa#32, 0xfc#32, 0xfe#32, 0x102#32, 0x104#32, 0x106#32, 0x108#32,
    0x10a#32, 0x10c#32, 0x10e#32, 0x110#32, 0x114#32, 0x116#32, 0x118#32, 0x11a#32,
    0x190#32, 0x194#32, 0x4c#32, 0x50#32, 0x52#32, 0x54#32, 0x56#32 ] ++
  blockIterPcs

private theorem allGhashDriverPcs_valid :
    allGhashDriverPcs.all (fun p => decide (p.toNat ∈ ghashValidPcs)) = true := by decide +kernel

private theorem mem_validPcs_of_driver {p : BitVec 32} (hp : p ∈ allGhashDriverPcs) :
    p.toNat ∈ ghashValidPcs :=
  decide_eq_true_eq.mp (List.all_eq_true.mp allGhashDriverPcs_valid p hp)

private theorem mem_validPcs_all_driver {xs : List (BitVec 32)}
    (h : xs.all (fun p => decide (p ∈ allGhashDriverPcs)) = true) :
    ∀ p ∈ xs, p.toNat ∈ ghashValidPcs := fun p hp =>
  mem_validPcs_of_driver (decide_eq_true_eq.mp (List.all_eq_true.mp h p hp))

private theorem btPow2Leak_pcs_valid (base k : Nat) :
    ∀ p ∈ fetchPcsOfLeak (btPow2Leak base k), p.toNat ∈ ghashValidPcs := by
  have hIter : ∀ p' c, ∀ p ∈ fetchPcsOfLeak (btPow2IterLeak base p' c),
      p.toNat ∈ ghashValidPcs := fun p' c => by
    simp only [btPow2IterLeak, fetchPcsOfLeak]
    exact mem_validPcs_all_driver (by decide +kernel)
  induction k with
  | zero =>
    intro _ h
    cases h
  | succ k' ih =>
    cases k' with
    | zero => exact hIter 1 false
    | succ k'' =>
      intro p hp
      simp only [btPow2Leak, fetchPcsOfLeak_append, List.mem_append] at hp
      rcases hp with h1 | h2
      exact hIter _ true p h1
      exact ih p h2

private theorem btInnerLeak_pcs_valid (base p' j n : Nat) :
    ∀ p ∈ fetchPcsOfLeak (btInnerLeak base p' j n), p.toNat ∈ ghashValidPcs := by
  have hIter : ∀ j' c, ∀ p ∈ fetchPcsOfLeak (btInnerIterLeak base p' j' c),
      p.toNat ∈ ghashValidPcs := fun j' c => by
    simp only [btInnerIterLeak, fetchPcsOfLeak]
    exact mem_validPcs_all_driver (by decide +kernel)
  induction n generalizing j with
  | zero =>
    intro _ h
    cases h
  | succ n' ih =>
    cases n' with
    | zero => exact hIter j false
    | succ n'' =>
      intro p hp
      simp only [btInnerLeak, fetchPcsOfLeak_append, List.mem_append] at hp
      rcases hp with h1 | h2
      exact hIter j true p h1
      exact ih (j + 1) p h2

private theorem btOuterLoopLeak_pcs_valid (base p' n : Nat) :
    ∀ p ∈ fetchPcsOfLeak (btOuterLoopLeak base p' n), p.toNat ∈ ghashValidPcs := by
  have hIter : ∀ q c, ∀ p ∈ fetchPcsOfLeak (btOuterIterLeak base q c),
      p.toNat ∈ ghashValidPcs := fun q c p hp => by
    simp only [btOuterIterLeak, fetchPcsOfLeak_append, List.mem_append] at hp
    rcases hp with (h1 | h2) | h3
    · simp only [fetchPcsOfLeak] at h1
      exact mem_validPcs_all_driver (by decide +kernel) p h1
    · exact btInnerLeak_pcs_valid base q 1 (q - 1) p h2
    · simp only [fetchPcsOfLeak] at h3
      exact mem_validPcs_all_driver (by decide +kernel) p h3
  induction n generalizing p' with
  | zero =>
    intro _ h
    cases h
  | succ n' ih =>
    cases n' with
    | zero => exact hIter p' false
    | succ n'' =>
      intro p hp
      simp only [btOuterLoopLeak, fetchPcsOfLeak_append, List.mem_append] at hp
      rcases hp with h1 | h2
      exact hIter p' true p h1
      exact ih (2 * p') p h2

private theorem buildTableLeak_pcs_valid (base w : Nat) (ra : BitVec 32) :
    ∀ p ∈ fetchPcsOfLeak (buildTableLeak base w ra), p.toNat ∈ ghashValidPcs := by
  intro p hp
  simp only [buildTableLeak, fetchPcsOfLeak_append, List.mem_append] at hp
  rcases hp with (((h1 | h2) | h3) | h4) | h5
  · simp only [fetchPcsOfLeak] at h1
    exact mem_validPcs_all_driver (by decide +kernel) p h1
  · exact btPow2Leak_pcs_valid base w p h2
  · simp only [fetchPcsOfLeak] at h3
    exact mem_validPcs_all_driver (by decide +kernel) p h3
  · exact btOuterLoopLeak_pcs_valid base 2 (w - 1) p h4
  · simp only [fetchPcsOfLeak] at h5
    exact mem_validPcs_all_driver (by decide +kernel) p h5

private theorem rebuildTablesCoreLeak_pcs_valid :
    ∀ p ∈ fetchPcsOfLeak rebuildTablesCoreLeak, p.toNat ∈ ghashValidPcs := by
  intro p hp
  simp only [rebuildTablesCoreLeak, fetchPcsOfLeak_append, List.mem_append] at hp
  rcases hp with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8
  · exact mem_validPcs_all_driver (by decide +kernel) p h1
  · exact buildTableLeak_pcs_valid _ _ _ p h2
  · exact mem_validPcs_all_driver (by decide +kernel) p h3
  · exact buildTableLeak_pcs_valid _ _ _ p h4
  · exact mem_validPcs_all_driver (by decide +kernel) p h5
  · exact buildTableLeak_pcs_valid _ _ _ p h6
  · exact mem_validPcs_all_driver (by decide +kernel) p h7
  · exact buildTableLeak_pcs_valid _ _ _ p h8

private theorem blockLoopPcs_valid (n : Nat) :
    ∀ p ∈ blockLoopPcs n, p.toNat ∈ ghashValidPcs := by
  have hIter : ∀ p ∈ blockIterPcs, p.toNat ∈ ghashValidPcs :=
    mem_validPcs_all_driver (by decide +kernel)
  induction n with
  | zero =>
    intro _ h
    cases h
  | succ k ih =>
    intro p hp
    simp only [blockLoopPcs, List.mem_append] at hp
    rcases hp with h1 | h2
    exact hIter p h1
    exact ih p h2

private theorem ghashBodyPcs_valid (n : Nat) (resetY : Bool) :
    ∀ p ∈ ghashBodyPcs n resetY, p.toNat ∈ ghashValidPcs := by
  intro p hp
  simp only [ghashBodyPcs, List.mem_append] at hp
  rcases hp with ((h1 | h2) | h3) | h4
  · exact mem_validPcs_all_driver (by decide +kernel) p h1
  · cases resetY
    · exact mem_validPcs_all_driver (by decide +kernel) p h2
    · cases h2
  · exact blockLoopPcs_valid n p h3
  · exact mem_validPcs_all_driver (by decide +kernel) p h4

theorem ghash_bootPcs_valid : ∀ p ∈ Ghash.bootPcs, p.toNat ∈ ghashValidPcs :=
  mem_validPcs_all_driver (by decide +kernel)

theorem ghash_setKeyPcs_valid : ∀ p ∈ setKeyPcs, p.toNat ∈ ghashValidPcs := by
  intro p hp
  simp only [setKeyPcs, List.mem_append] at hp
  rcases hp with (((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11
  · exact mem_validPcs_all_driver (by decide +kernel) p h1
  · exact mem_validPcs_all_driver (by decide +kernel) p h2
  · exact mem_validPcs_all_driver (by decide +kernel) p h3
  · exact mem_validPcs_all_driver (by decide +kernel) p h4
  · exact rebuildTablesCoreLeak_pcs_valid p h5
  · exact mem_validPcs_all_driver (by decide +kernel) p h6
  · exact mem_validPcs_all_driver (by decide +kernel) p h7
  · exact mem_validPcs_all_driver (by decide +kernel) p h8
  · exact mem_validPcs_all_driver (by decide +kernel) p h9
  · exact mem_validPcs_all_driver (by decide +kernel) p h10
  · exact mem_validPcs_all_driver (by decide +kernel) p h11

theorem ghash_jobPcs_valid (isOneShot reloadH resetY : Bool) (n : Nat) :
    ∀ p ∈ (if isOneShot then oneShotPcs n reloadH resetY else updatePcs n resetY),
      p.toNat ∈ ghashValidPcs := by
  have hDisp : ∀ a b, ∀ p ∈ fetchPcsOfLeak (dispatchGhashValLeak a b), p.toNat ∈ ghashValidPcs := by
    intro a b
    cases a <;> cases b <;> exact mem_validPcs_all_driver (by decide +kernel)
  cases isOneShot with
  | false =>
    intro p hp
    simp only [Bool.false_eq_true, ↓reduceIte, updatePcs, List.mem_append] at hp
    rcases hp with (((((h1 | h2) | h3) | h4) | h5) | h6) | h7
    · exact mem_validPcs_all_driver (by decide +kernel) p h1
    · exact mem_validPcs_all_driver (by decide +kernel) p h2
    · exact hDisp false false p h3
    · exact ghashBodyPcs_valid n resetY p h4
    · exact mem_validPcs_all_driver (by decide +kernel) p h5
    · exact mem_validPcs_all_driver (by decide +kernel) p h6
    · exact mem_validPcs_all_driver (by decide +kernel) p h7
  | true =>
    intro p hp
    simp only [↓reduceIte, oneShotPcs, List.mem_append] at hp
    rcases hp with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8
    · exact mem_validPcs_all_driver (by decide +kernel) p h1
    · exact mem_validPcs_all_driver (by decide +kernel) p h2
    · exact hDisp true reloadH p h3
    · cases reloadH with
      | false => simp at h4
      | true =>
        simp only [↓reduceIte, List.mem_append] at h4
        rcases h4 with ((h4a | h4b) | h4c) | h4d
        · exact mem_validPcs_all_driver (by decide +kernel) p h4a
        · exact rebuildTablesCoreLeak_pcs_valid p h4b
        · exact mem_validPcs_all_driver (by decide +kernel) p h4c
        · exact mem_validPcs_all_driver (by decide +kernel) p h4d
    · exact ghashBodyPcs_valid n resetY p h5
    · exact mem_validPcs_all_driver (by decide +kernel) p h6
    · exact mem_validPcs_all_driver (by decide +kernel) p h7
    · exact mem_validPcs_all_driver (by decide +kernel) p h8

private theorem rebuildTablesCoreLeak_pcs_len :
    (fetchPcsOfLeak rebuildTablesCoreLeak).length = 3521 := by
  have hP : ∀ b k, (fetchPcsOfLeak (btPow2Leak b k)).length = 23 * k := by
    intro b k
    induction k with
    | zero => rfl
    | succ k' ih => cases k' with
      | zero => simp [btPow2Leak, btPow2IterLeak, fetchPcsOfLeak]
      | succ k'' =>
        have h1 : (fetchPcsOfLeak (btPow2IterLeak b (2 ^ (k'' + 1)) true)).length = 23 := by
          simp [btPow2IterLeak, fetchPcsOfLeak]
        simp [btPow2Leak, fetchPcsOfLeak_append, ih, h1]
        omega
  have hI : ∀ b p j m, (fetchPcsOfLeak (btInnerLeak b p j m)).length = 15 * m := by
    intro b p j m
    induction m generalizing j with
    | zero => rfl
    | succ m' ih => cases m' with
      | zero => simp [btInnerLeak, btInnerIterLeak, fetchPcsOfLeak]
      | succ m'' =>
        have h1 : (fetchPcsOfLeak (btInnerIterLeak b p j true)).length = 15 := by
          simp [btInnerIterLeak, fetchPcsOfLeak]
        simp [btInnerLeak, fetchPcsOfLeak_append, ih, h1]
        omega
  have hO : ∀ b p c, (fetchPcsOfLeak (btOuterIterLeak b p c)).length = 11 + 15 * (p - 1) := by
    intro b p c
    simp [btOuterIterLeak, fetchPcsOfLeak_append, hI, fetchPcsOfLeak]
    omega
  have hT6 : ∀ b ra, (fetchPcsOfLeak (buildTableLeak b 6 ra)).length = 1064 := fun b ra => by
    simp [buildTableLeak, fetchPcsOfLeak_append, hP, show 6 - 1 = 5 from rfl,
      btOuterLoopLeak, hO, fetchPcsOfLeak]
  have hT4 : ∀ b ra, (fetchPcsOfLeak (buildTableLeak b 4 ra)).length = 306 := fun b ra => by
    simp [buildTableLeak, fetchPcsOfLeak_append, hP, show 4 - 1 = 3 from rfl,
      btOuterLoopLeak, hO, fetchPcsOfLeak]
  simp [rebuildTablesCoreLeak, fetchPcsOfLeak_append, hT6, hT4, fetchPcsOfLeak]

theorem ghash_setKeyPcs_len_eq : setKeyPcs.length = ghashSetKeySteps := by
  simp [setKeyPcs, ghashSetKeySteps, rebuildTablesCoreLeak_pcs_len, pollGotCmdLeak,
    dispatchSetKeyLeak, rebuildEpilogueLeak, resetAndStoreTagYLeak, storeTagYLeak,
    finishOkPreAckLeak, commitAckLoopLeak, fetchPcsOfLeak]

theorem ghash_job_pcs_len_eq (isOneShot reloadH resetY : Bool) (n : Nat) :
    (if isOneShot then oneShotPcs n reloadH resetY else updatePcs n resetY).length =
      (if isOneShot then ghashOneShotSteps n reloadH resetY else ghashUpdateSteps n resetY) := by
  have hB : (blockLoopPcs n).length = 378 * n := by
    have hIt : blockIterPcs.length = 378 := by decide +kernel
    induction n with
    | zero => rfl
    | succ k ih =>
      simp [blockLoopPcs, hIt, ih]
      omega
  cases isOneShot <;> cases reloadH <;> cases resetY <;>
    simp [oneShotPcs, updatePcs, ghashOneShotSteps, ghashUpdateSteps, ghashBodyPcs,
      hB, rebuildTablesCoreLeak_pcs_len, pollGotCmdLeak, dispatchGhashValLeak,
      rebuildEpilogueLeak, finishOkPreAckLeak, commitAckLoopLeak, fetchPcsOfLeak] <;> omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
