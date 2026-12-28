/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0PcLift
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0Ntt
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0Intt
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0Subrs
import Kraken.RISCV.Regs

/-!
# Core 0 Pure Compute Subroutine `CoreIoExec 0` Lifts (`MlKem3Prod.Core0SubrLift`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

private theorem fetchPcs_pure_of_all {L : LeakTrace 32}
    (h : (fetchPcsOfLeak L).all c0PcPure = true) :
    ∀ pc ∈ fetchPcsOfLeak L, c0PcPure pc = true :=
  fun pc hpc => List.all_eq_true.mp h pc hpc

private theorem swarPl_pcs_pure (ra : BitVec 32) :
    ∀ pc ∈ fetchPcsOfLeak (swarPlLeak ra), c0PcPure pc = true := by
  have h : ∀ pc ∈ fetchPcsOfLeak (swarPlLeak 0#32), c0PcPure pc = true :=
    fetchPcs_pure_of_all (by decide)
  simpa [swarPlLeak, fetchPcsOfLeak] using h

private theorem fetchPcs_pure_const {L L0 : LeakTrace 32}
    (heq : fetchPcsOfLeak L = fetchPcsOfLeak L0)
    (h : (fetchPcsOfLeak L0).all c0PcPure = true) :
    ∀ pc ∈ fetchPcsOfLeak L, c0PcPure pc = true := by
  rw [heq]
  exact fetchPcs_pure_of_all h

private theorem radix8_pcs_pure (ra zp0 zp1 zp2 : BitVec 32) :
    ∀ pc ∈ fetchPcsOfLeak (radix8Leak ra zp0 zp1 zp2), c0PcPure pc = true := by
  have hS0 : ∀ pc ∈ fetchPcsOfLeak (radix8S0Leak zp0), c0PcPure pc = true := by
    unfold radix8S0Leak
    simp only [List.append_assoc]
    refine fetchPcs_all_pure_append (fetchPcs_pure_const (L0 :=
      [.fetch 0x210#32 2, .fetch 0x212#32 2,
      .fetch 0x214#32 4, .fetch 0x218#32 4, .fetch 0x21c#32 4, .fetch 0x220#32 2,
        .fetch 0x222#32 2])
      (by simp [fetchPcsOfLeak]) (by decide)) ?_
    exact fetchPcs_all_pure_append (swarPl_pcs_pure _) (fetchPcs_all_pure_append
      (fetchPcs_pure_of_all (by decide)) (fetchPcs_all_pure_append (swarPl_pcs_pure _)
      (fetchPcs_all_pure_append (fetchPcs_pure_of_all (by decide)) (fetchPcs_all_pure_append
      (swarPl_pcs_pure _) (fetchPcs_all_pure_append (fetchPcs_pure_of_all (by decide))
      (fetchPcs_all_pure_append (swarPl_pcs_pure _) (fetchPcs_pure_of_all (by decide))))))))
  have hS1 : ∀ pc ∈ fetchPcsOfLeak (radix8S1Leak zp1), c0PcPure pc = true := by
    unfold radix8S1Leak
    simp only [List.append_assoc]
    exact fetchPcs_all_pure_append
      (fetchPcs_pure_const (L0 := [.fetch 0x250#32 4, .fetch 0x254#32 4, .fetch 0x258#32 4,
        .fetch 0x25c#32 2, .fetch 0x25e#32 2]) (by simp [fetchPcsOfLeak]) (by decide))
      (fetchPcs_all_pure_append (swarPl_pcs_pure _) (fetchPcs_all_pure_append
      (fetchPcs_pure_of_all (by decide)) (fetchPcs_all_pure_append (swarPl_pcs_pure _)
      (fetchPcs_all_pure_append
        (fetchPcs_pure_const (L0 := [.fetch 0x26c#32 4, .fetch 0x270#32 4, .fetch 0x274#32 4,
          .fetch 0x278#32 4, .fetch 0x27c#32 4, .fetch 0x280#32 2, .fetch 0x282#32 2])
          (by simp [fetchPcsOfLeak]) (by decide))
      (fetchPcs_all_pure_append (swarPl_pcs_pure _) (fetchPcs_all_pure_append
      (fetchPcs_pure_of_all (by decide)) (fetchPcs_all_pure_append (swarPl_pcs_pure _)
      (fetchPcs_pure_of_all (by decide)))))))))
  have hS2 : ∀ pc ∈ fetchPcsOfLeak (radix8S2Leak ra zp2), c0PcPure pc = true := by
    unfold radix8S2Leak
    simp only [List.append_assoc]
    exact fetchPcs_all_pure_append
      (fetchPcs_pure_const (L0 := [.fetch 0x298#32 4, .fetch 0x29c#32 4, .fetch 0x2a0#32 4,
        .fetch 0x2a4#32 2, .fetch 0x2a6#32 2]) (by simp [fetchPcsOfLeak]) (by decide))
      (fetchPcs_all_pure_append (swarPl_pcs_pure _) (fetchPcs_all_pure_append
      (fetchPcs_pure_const (L0 := [.fetch 0x2a8#32 4, .fetch 0x2ac#32 4, .fetch 0x2b0#32 4,
        .fetch 0x2b4#32 4, .fetch 0x2b8#32 4, .fetch 0x2bc#32 2, .fetch 0x2be#32 2])
        (by simp [fetchPcsOfLeak]) (by decide))
      (fetchPcs_all_pure_append (swarPl_pcs_pure _) (fetchPcs_all_pure_append
      (fetchPcs_pure_const (L0 := [.fetch 0x2c0#32 4, .fetch 0x2c4#32 4, .fetch 0x2c8#32 4,
        .fetch 0x2cc#32 4, .fetch 0x2d0#32 4, .fetch 0x2d4#32 2, .fetch 0x2d6#32 2])
        (by simp [fetchPcsOfLeak]) (by decide))
      (fetchPcs_all_pure_append (swarPl_pcs_pure _) (fetchPcs_all_pure_append
      (fetchPcs_pure_const (L0 := [.fetch 0x2d8#32 4, .fetch 0x2dc#32 4, .fetch 0x2e0#32 4,
        .fetch 0x2e4#32 4, .fetch 0x2e8#32 4, .fetch 0x2ec#32 2, .fetch 0x2ee#32 2])
        (by simp [fetchPcsOfLeak]) (by decide))
      (fetchPcs_all_pure_append (swarPl_pcs_pure _)
      (fetchPcs_pure_const (L0 := [.fetch 0x2f0#32 4, .fetch 0x2f4#32 4, .fetch 0x2f8#32 2,
        .fetch 0x2fa#32 2]) (by simp [fetchPcsOfLeak]) (by decide)))))))))
  unfold radix8Leak
  simp only [List.append_assoc]
  exact fetchPcs_all_pure_append hS0 (fetchPcs_all_pure_append hS1 hS2)

private theorem nttPolyALeak_pcs_pure (ra : BitVec 32) :
    ∀ pc ∈ fetchPcsOfLeak (nttPolyALeak ra), c0PcPure pc = true := by
  unfold nttPolyALeak
  simp only [List.append_assoc]
  refine fetchPcs_all_pure_append (fetchPcs_pure_of_all (by decide)) ?_
  refine fetchPcs_all_pure_append (fetchPcs_all_pure_flatten_map fun _ _ =>
    fetchPcs_pure_const (L0 :=
      nttPbIterLeak 0) (by simp [nttPbIterLeak, fetchPcsOfLeak]) (by decide)) ?_
  refine fetchPcs_all_pure_append (fetchPcs_pure_of_all (by decide)) ?_
  refine fetchPcs_all_pure_append (fetchPcs_all_pure_flatten_map fun _ _ => ?_) ?_
  · unfold nttP1IterLeak
    simp only [List.append_assoc]
    exact fetchPcs_all_pure_append
      (fetchPcs_pure_const
        (L0 := [.fetch 0x334#32 2, .fetch 0x336#32 2, .fetch 0x338#32 4, .fetch 0x33c#32 4,
          .fetch 0x340#32 4, .fetch 0x344#32 4, .fetch 0x348#32 4, .fetch 0x34c#32 4,
          .fetch 0x350#32 4])
        (by simp [fetchPcsOfLeak]) (by decide))
      (fetchPcs_all_pure_append (radix8_pcs_pure _ _ _ _)
        (fetchPcs_pure_const
          (L0 := [.fetch 0x354#32 2, .fetch 0x356#32 2, .fetch 0x358#32 4, .fetch 0x35c#32 4,
            .fetch 0x360#32 4, .fetch 0x364#32 4, .fetch 0x368#32 4, .fetch 0x36c#32 4,
            .fetch 0x370#32 2, .fetch 0x372#32 2, .fetch 0x374#32 4])
          (by simp [fetchPcsOfLeak]) (by decide)))
  refine fetchPcs_all_pure_append (fetchPcs_pure_of_all (by decide)) ?_
  refine fetchPcs_all_pure_append (fetchPcs_all_pure_flatten_map fun b _ => ?_) ?_
  · have hIn : ∀ j, ∀ pc ∈ fetchPcsOfLeak (nttP2InnerLeak b j), c0PcPure pc = true := fun j => by
      unfold nttP2InnerLeak
      simp only [List.append_assoc]
      exact fetchPcs_all_pure_append
        (fetchPcs_pure_const
          (L0 := [.fetch 0x39c#32 2, .fetch 0x39e#32 2, .fetch 0x3a0#32 2, .fetch 0x3a2#32 2,
            .fetch 0x3a4#32 4, .fetch 0x3a8#32 4, .fetch 0x3ac#32 4, .fetch 0x3b0#32 4,
            .fetch 0x3b4#32 4])
          (by simp [fetchPcsOfLeak]) (by decide))
        (fetchPcs_all_pure_append (radix8_pcs_pure _ _ _ _)
          (fetchPcs_pure_const
            (L0 := [.fetch 0x3b8#32 2, .fetch 0x3ba#32 2, .fetch 0x3bc#32 2, .fetch 0x3be#32 2,
              .fetch 0x3c0#32 4, .fetch 0x3c4#32 4, .fetch 0x3c8#32 4, .fetch 0x3cc#32 4,
              .fetch 0x3d0#32 2, .fetch 0x3d2#32 2, .fetch 0x3d4#32 4])
            (by simp [fetchPcsOfLeak]) (by decide)))
    unfold nttP2OuterLeak
    simp only [List.append_assoc]
    exact fetchPcs_all_pure_append (fetchPcs_pure_of_all (by decide))
      (fetchPcs_all_pure_append (hIn 0) (fetchPcs_all_pure_append (hIn 1)
        (fetchPcs_pure_const
          (L0 := [.fetch 0x3d8#32 4, .fetch 0x3dc#32 2, .fetch 0x3de#32 2, .fetch 0x3e0#32 2,
            .fetch 0x3e2#32 2, .fetch 0x3e4#32 2, .fetch 0x3e6#32 2, .fetch 0x3e8#32 2,
            .fetch 0x3ea#32 2, .fetch 0x3ec#32 2, .fetch 0x3ee#32 2, .fetch 0x3f0#32 4])
          (by simp [fetchPcsOfLeak]) (by decide))))
  refine fetchPcs_all_pure_append (fetchPcs_pure_of_all (by decide)) ?_
  refine fetchPcs_all_pure_append (fetchPcs_all_pure_flatten_map fun _ _ =>
    fetchPcs_pure_const (L0 :=
      nttP3IterLeak 0) (by simp [nttP3IterLeak, fetchPcsOfLeak]) (by decide)) ?_
  exact fetchPcs_pure_const
    (L0 :=
      [.fetch 0x440#32 4, .fetch 0x444#32 2, .fetch 0x446#32 2, .fetch 0x448#32 2,
        .fetch 0x44a#32 2])
    (by simp [fetchPcsOfLeak]) (by decide)

private theorem inttGsLayer_pcs_pure (step offW : Nat) :
    ∀ pc ∈ fetchPcsOfLeak (inttGsLayerLeak step offW), c0PcPure pc = true := by
  unfold inttGsLayerLeak
  refine fetchPcs_all_pure_append (fetchPcs_pure_of_all (by decide))
    (fetchPcs_all_pure_flatten_map fun _ _ => ?_)
  unfold inttGsBlkLeak
  simp only [List.append_assoc]
  exact fetchPcs_all_pure_append
    (fetchPcs_pure_const
      (L0 :=
        [.fetch 0x4a0#32 4, .fetch 0x4a4#32 4, .fetch 0x4a8#32 4, .fetch 0x4ac#32 2,
          .fetch 0x4ae#32 2])
      (by simp [fetchPcsOfLeak]) (by decide))
    (fetchPcs_all_pure_append
      (fetchPcs_all_pure_flatten_map fun _ _ =>
        fetchPcs_pure_const (L0 :=
          inttGsIterLeak 1 0 0) (by simp [inttGsIterLeak, fetchPcsOfLeak]) (by decide))
      (fetchPcs_pure_const (L0 := [.fetch 0x4e8#32 4, .fetch 0x4ec#32 4])
        (by simp [fetchPcsOfLeak]) (by decide)))

private theorem intt1cLeak_pcs_pure (ra : BitVec 32) :
    ∀ pc ∈ fetchPcsOfLeak (intt1cLeak ra), c0PcPure pc = true := by
  have hMid : ∀ pc ∈ fetchPcsOfLeak inttMid8FullLeak, c0PcPure pc = true := by
    unfold inttMid8FullLeak
    simp only [List.append_assoc]
    refine fetchPcs_all_pure_append (fetchPcs_pure_of_all (by decide))
      (fetchPcs_all_pure_append (fetchPcs_all_pure_flatten_map fun b _ => ?_)
        (fetchPcs_pure_of_all (by decide)))
    unfold inttMid8BlkLeak
    simp only [List.append_assoc]
    have hW : ∀ w, ∀ pc ∈ fetchPcsOfLeak (inttMid8WordLeak b w), c0PcPure pc = true := fun _ =>
      fetchPcs_pure_const (L0 :=
        inttMid8WordLeak 0 0) (by simp [inttMid8WordLeak, fetchPcsOfLeak]) (by decide)
    exact fetchPcs_all_pure_append (hW 0) (fetchPcs_all_pure_append (hW 1)
      (fetchPcs_pure_const (L0 := [.fetch 0x534#32 4, .fetch 0x538#32 4])
        (by simp [fetchPcsOfLeak]) (by decide)))
  have hSkip : ∀ c : Bool, ∀ pc ∈ fetchPcsOfLeak
      [.fetch 0x4f0#32 4, .fetch 0x4f4#32 4, .fetch 0x4f8#32 4, .branch true,
       .fetch 0x548#32 4, .fetch 0x54c#32 4, .fetch 0x550#32 4, .branch c],
      c0PcPure pc = true := fun c => by cases c <;> exact fetchPcs_pure_of_all (by decide)
  unfold intt1cLeak
  dsimp only
  simp only [List.append_assoc]
  exact fetchPcs_all_pure_append (fetchPcs_pure_of_all (by decide))
    (fetchPcs_all_pure_append (fetchPcs_all_pure_flatten_map fun _ _ =>
      fetchPcs_pure_const (L0 :=
        inttPreIterLeak 0) (by simp [inttPreIterLeak, fetchPcsOfLeak]) (by decide))
    (fetchPcs_all_pure_append (fetchPcs_pure_of_all (by decide))
    (fetchPcs_all_pure_append (inttGsLayer_pcs_pure 64 1)
    (fetchPcs_all_pure_append (hSkip true)
    (fetchPcs_all_pure_append (inttGsLayer_pcs_pure 32 2)
    (fetchPcs_all_pure_append (hSkip true)
    (fetchPcs_all_pure_append (inttGsLayer_pcs_pure 16 4)
    (fetchPcs_all_pure_append (hSkip true)
    (fetchPcs_all_pure_append (inttGsLayer_pcs_pure 8 8)
    (fetchPcs_all_pure_append (fetchPcs_pure_of_all (by decide))
    (fetchPcs_all_pure_append hMid
    (fetchPcs_all_pure_append (fetchPcs_pure_of_all (by decide))
    (fetchPcs_all_pure_append (inttGsLayer_pcs_pure 4 16)
    (fetchPcs_all_pure_append (hSkip true)
    (fetchPcs_all_pure_append (inttGsLayer_pcs_pure 2 32)
    (fetchPcs_all_pure_append (hSkip false)
    (fetchPcs_all_pure_append (fetchPcs_pure_of_all (by decide))
    (fetchPcs_all_pure_append (fetchPcs_all_pure_flatten_map fun _ _ =>
      fetchPcs_pure_const (L0 :=
        inttL6IterLeak 0) (by simp [inttL6IterLeak, fetchPcsOfLeak]) (by decide))
      (fetchPcs_pure_const (L0 :=
        [.fetch 0x5a0#32 2, .fetch 0x5a2#32 2, .fetch 0x5a4#32 2, .fetch 0x5a6#32 2])
        (by simp [fetchPcsOfLeak]) (by decide))))))))))))))))))))

private theorem bmPairLeak_pcs_pure (ra : BitVec 32) (idx : Nat) (macZero : Bool) :
    ∀ pc ∈ fetchPcsOfLeak (bmPairLeak ra idx macZero), c0PcPure pc = true := by
  unfold bmPairLeak
  cases (idx % 2 == 0) <;> cases macZero
  · exact fetchPcs_pure_const (L0 := bmPairLeak 0#32 1 false)
      (by simp [bmPairLeak, fetchPcsOfLeak]) (by decide)
  · exact fetchPcs_pure_const (L0 := bmPairLeak 0#32 1 true)
      (by simp [bmPairLeak, fetchPcsOfLeak]) (by decide)
  · exact fetchPcs_pure_const (L0 := bmPairLeak 0#32 0 false)
      (by simp [bmPairLeak, fetchPcsOfLeak]) (by decide)
  · exact fetchPcs_pure_const (L0 := bmPairLeak 0#32 0 true)
      (by simp [bmPairLeak, fetchPcsOfLeak]) (by decide)

private theorem regInv_of_rf {c₁ : BioCoreState} {rf₁ : RegFile 32}
    (hreg₁ : ∀ r : Reg, r.toNat < 16 → c₁.regs.get r = rf₁.get r)
    (h2 : rf₁.get .x2 = c0StackBase) (h3 : rf₁.get .x3 = c0Q) (h4 : rf₁.get .x4 = c0QInv)
    (h8 : rf₁.get .x8 = c0RodataBase) (h9 : rf₁.get .x9 = c0Mask16) :
    Core0RegInv c₁.regs :=
  ⟨(hreg₁ .x2 (by decide)).trans h2, (hreg₁ .x3 (by decide)).trans h3,
   (hreg₁ .x4 (by decide)).trans h4, (hreg₁ .x8 (by decide)).trans h8,
   (hreg₁ .x9 (by decide)).trans h9⟩

local macro "dreg " hregs:ident hval:term : term =>
  `(by rw [$hregs:term, BioCoreState.toScratchRegFile_get_lt16 _ (by decide)]; exact $hval)

/-- **`.L_ntt_poly_a` (`0x2fc`) Pure `CoreIoExec 0` Theorem.** -/
theorem c0_ntt_poly_a_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf : List (BitVec 32)} {ra : BitVec 32}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = 0x2fc#32) (hx1 : c₀.regs.X1 = ra) (heven : ra.getLsbD 0 = false) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (stF : List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak (nttPolyALeak ra)).length →
        CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ [] (fetchPcsOfLeak (nttPolyALeak ra))) ∧
      Core0SramState c₁ sh₁ stF (fwNttWords polyA) vecBuf ∧
      (∀ i < 6, stF.getD i 0#32 = st.getD i 0#32) ∧
      Core0RegInv c₁.regs ∧ c₁.pc = ra ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  have hstL := hs₀.2.2.2.1
  have hpL := hs₀.2.2.2.2.1
  have hvL := hs₀.2.2.2.2.2.1
  obtain ⟨c₁, sh₁, st₁, p₁, vb₁, rf₁, hExec, hs₁, hpc₁, hreg₁, _, _,
      ⟨hStPres, hpEq, hvbEq, hx2, hx3, hx4, hx8, hx9⟩, hf₁, he₁, hfe₁⟩ :=
    c0_lift_subr_pcs (lo := 0x1f0) (hi := 0x44c) (pc₀ := 0x2fc) (ra := ra) (L := nttPolyALeak ra)
      (fun rf st₁ p₁ vb₁ =>
        (∀ i < 6, st₁.getD i 0#32 = st.getD i 0#32) ∧ p₁ = fwNttWords polyA ∧ vb₁ = vecBuf ∧
        rf.get .x2 = c0StackBase ∧ rf.get .x3 = c0Q ∧ rf.get .x4 = c0QInv ∧
        rf.get .x8 = c0RodataBase ∧ rf.get .x9 = c0Mask16)
      (by decide) (by decide) (by decide) (by decide) (nttPolyALeak_pcs_pure ra) hs₀ hpc
      (fun d R hregs hmem =>
        eventually_trans _ _ _ _
          (ntt_poly_a_ct_spec d st polyA ra (Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) []
            hstL hpL heven (dreg hregs hx1) (dreg hregs hreg₀.1) (dreg hregs hreg₀.2.1)
            (dreg hregs hreg₀.2.2.1) (dreg hregs hreg₀.2.2.2.1) (dreg hregs hreg₀.2.2.2.2)
            (by ecancel))
          fun s ⟨hpc', ⟨stF, hstFL, hstPres, hdm'⟩, hx2', hx3', hx4', hx8', hx9', hlk'⟩ =>
            .done s ⟨hpc', ⟨stF, fwNttWords polyA, vecBuf, hstFL, fwNttWords_length polyA, hvL,
              by ecancel, hstPres, rfl, rfl, hx2', hx3', hx4', hx8', hx9'⟩, hlk'⟩)
  rw [hpEq, hvbEq] at hs₁
  exact ⟨c₁, sh₁, st₁, hExec, hs₁, hStPres, regInv_of_rf hreg₁ hx2 hx3 hx4 hx8 hx9, hpc₁, hf₁, he₁,
    hfe₁⟩

/-- **`.L_intt_1c` (`0x44c`) Pure `CoreIoExec 0` Theorem.** -/
theorem c0_intt_1c_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf : List (BitVec 32)} {ra : BitVec 32}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = 0x44c#32) (hx1 : c₀.regs.X1 = ra) (heven : ra.getLsbD 0 = false) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (stF : List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak (intt1cLeak ra)).length →
        CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ [] (fetchPcsOfLeak (intt1cLeak ra))) ∧
      Core0SramState c₁ sh₁ stF (fwInttWords polyA) vecBuf ∧
      (∀ i < 12, stF.getD i 0#32 = st.getD i 0#32) ∧
      Core0RegInv c₁.regs ∧ c₁.pc = ra ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  have hstL := hs₀.2.2.2.1
  have hpL := hs₀.2.2.2.2.1
  have hvL := hs₀.2.2.2.2.2.1
  obtain ⟨c₁, sh₁, st₁, p₁, vb₁, rf₁, hExec, hs₁, hpc₁, hreg₁, _, _,
      ⟨hStPres, hpEq, hvbEq, hx2, hx3, hx4, hx8, hx9⟩, hf₁, he₁, hfe₁⟩ :=
    c0_lift_subr_pcs (lo := 0x44c) (hi := 0x5a8) (pc₀ := 0x44c) (ra := ra) (L := intt1cLeak ra)
      (fun rf st₁ p₁ vb₁ =>
        (∀ i < 12, st₁.getD i 0#32 = st.getD i 0#32) ∧ p₁ = fwInttWords polyA ∧ vb₁ = vecBuf ∧
        rf.get .x2 = c0StackBase ∧ rf.get .x3 = c0Q ∧ rf.get .x4 = c0QInv ∧
        rf.get .x8 = c0RodataBase ∧ rf.get .x9 = c0Mask16)
      (by decide) (by decide) (by decide) (by decide) (intt1cLeak_pcs_pure ra) hs₀ hpc
      (fun d R hregs hmem =>
        eventually_trans _ _ _ _
          (intt_1c_ct_spec d st polyA ra (Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) []
            hstL hpL heven (dreg hregs hx1) (dreg hregs hreg₀.1) (dreg hregs hreg₀.2.1)
            (dreg hregs hreg₀.2.2.1) (dreg hregs hreg₀.2.2.2.1) (dreg hregs hreg₀.2.2.2.2)
            (by ecancel))
          fun s ⟨hpc', ⟨stF, hstFL, hstPres, hdm'⟩, _, hx2', hx3', hx4', hx8', hx9', hlk'⟩ =>
            .done s ⟨hpc', ⟨stF, fwInttWords polyA, vecBuf, hstFL, fwInttWords_length polyA, hvL,
              by ecancel, hstPres, rfl, rfl, hx2', hx3', hx4', hx8', hx9'⟩, hlk'⟩)
  rw [hpEq, hvbEq] at hs₁
  exact ⟨c₁, sh₁, st₁, hExec, hs₁, hStPres, regInv_of_rf hreg₁ hx2 hx3 hx4 hx8 hx9, hpc₁, hf₁, he₁,
    hfe₁⟩

/-- **`.L_bm_pair` (`0x088`) Pure `CoreIoExec 0` Theorem.** -/
theorem c0_bm_pair_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf : List (BitVec 32)} {ra mac : BitVec 32} {a0 a1 idx : Nat}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = 0x088#32) (heven : ra.getLsbD 0 = false)
    (ha0 : a0 < 4096) (ha1 : a1 < 4096) (hidx : idx < 128)
    (hx1 : c₀.regs.X1 = ra) (hx10 : c₀.regs.X10 = BitVec.ofNat 32 a1)
    (hx11 : c₀.regs.X11 = c0VecBufBase + BitVec.ofNat 32 (4 * idx))
    (hx12 : c₀.regs.X12 = c0PolyABase + BitVec.ofNat 32 (4 * idx))
    (hx14 : c₀.regs.X14 = BitVec.ofNat 32 a0) (hx15 : c₀.regs.X15 = mac)
    (hx27 : c₀.eventMask = BitVec.ofNat 32 idx) :
    let vWord := vecBuf[idx]'(by have := hs₀.2.2.2.2.2.1; omega)
    let prod := bmPairWord a0 a1 (swarLo16 vWord.toNat) (swarHi16 vWord.toNat) idx
    let outWord := if mac == 0#32 then prod else prod + polyA[idx]'(by have := hs₀.2.2.2.2.1; omega)
    let pcs := fetchPcsOfLeak (bmPairLeak ra idx (mac == 0#32))
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      Core0SramState c₁ sh₁ st (polyA.set idx outWord) vecBuf ∧
      Core0RegInv c₁.regs ∧ c₁.pc = ra ∧
      (∀ r : Reg, r.toNat < 16 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x14 →
        c₁.regs.get r = c₀.regs.get r) ∧
      c₁.gpioMask = c₀.gpioMask ∧ c₁.eventMask = c₀.eventMask ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  dsimp only
  have hstL := hs₀.2.2.2.1
  have hpL := hs₀.2.2.2.2.1
  have hvL := hs₀.2.2.2.2.2.1
  let vWord := vecBuf[idx]'(by omega)
  let prod := bmPairWord a0 a1 (swarLo16 vWord.toNat) (swarHi16 vWord.toNat) idx
  let outWord := if mac == 0#32 then prod else prod + polyA[idx]'(by omega)
  obtain ⟨c₁, sh₁, st₁, p₁, vb₁, rf₁, hExec, hs₁, hpc₁, hreg₁, hgp₁, hev₁,
      ⟨hstEq, hpEq, hvbEq, hpres⟩, hf₁, he₁, hfe₁⟩ :=
    c0_lift_subr_pcs (lo := 0x088) (hi := 0x0f8) (pc₀ := 0x088) (ra := ra)
      (L := bmPairLeak ra idx (mac == 0#32))
      (fun rf st₁ p₁ vb₁ => st₁ = st ∧ p₁ = polyA.set idx outWord ∧ vb₁ = vecBuf ∧
        ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x14 →
          rf.get r = c₀.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (bmPairLeak_pcs_pure ra idx (mac == 0#32)) hs₀ hpc
      (fun d R hregs hmem =>
        eventually_trans _ _ _ _
          (bm_pair_ct_spec d ra mac a0 a1 idx polyA vecBuf
            (Eq ((words32ToBytes st).At c0StackBase) ⋆ R) []
            heven ha0 ha1 hidx hpL hvL (dreg hregs hx1) (dreg hregs hreg₀.2.1)
            (dreg hregs hreg₀.2.2.1) (dreg hregs hreg₀.2.2.2.1) (dreg hregs hx10)
            (dreg hregs hx11) (dreg hregs hx12) (dreg hregs hx14) (dreg hregs hx15)
            (by rw [hregs, c₀.toScratchRegFile_get_x27]; exact hx27) (by ecancel))
          fun s ⟨hpc', hdm', hpr', hlk'⟩ =>
            have hdm'' : s.ms.data.dmem =⋆
                Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
                Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆
                Eq ((words32ToBytes (polyA.set idx outWord)).At c0PolyABase) ⋆
                (Eq ((words32ToBytes st).At c0StackBase) ⋆ R) := hdm'
            .done s ⟨hpc', ⟨st, polyA.set idx outWord, vecBuf, hstL, by simp [hpL], hvL,
              by ecancel, rfl, rfl, rfl,
              fun r h5 h6 h7 h10 h14 => (hpr' r h5 h6 h7 h10 h14).trans (by rw [hregs])⟩, hlk'⟩)
  rw [hstEq, hpEq, hvbEq] at hs₁
  have hrc : ∀ r : Reg, r.toNat < 16 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x14 →
      c₁.regs.get r = c₀.regs.get r := fun r hr h5 h6 h7 h10 h14 => by
    rw [hreg₁ r hr, hpres r h5 h6 h7 h10 h14, c₀.toScratchRegFile_get_lt16 hr]
  exact ⟨c₁, sh₁, hExec, hs₁,
    ⟨(hrc .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hreg₀.1,
     (hrc .x3 (by decide) (by decide) (by decide) (by decide) (by decide)
       (by decide)).trans hreg₀.2.1,
     (hrc .x4 (by decide) (by decide) (by decide) (by decide) (by decide)
       (by decide)).trans hreg₀.2.2.1,
     (hrc .x8 (by decide) (by decide) (by decide) (by decide) (by decide)
       (by decide)).trans hreg₀.2.2.2.1,
     (hrc .x9 (by decide) (by decide) (by decide) (by decide) (by decide)
       (by decide)).trans hreg₀.2.2.2.2⟩,
    hpc₁, hrc,
    hgp₁.trans ((hpres .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      c₀.toScratchRegFile_get_x26),
    hev₁.trans ((hpres .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      c₀.toScratchRegFile_get_x27),
    hf₁, he₁, hfe₁⟩

/-- **`.L_d12_e2` (`0x978`) Pure `CoreIoExec 0` Theorem.** -/
theorem c0_d12_e2_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf : List (BitVec 32)} {ra raw acc : BitVec 32} {i : Nat}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = 0x978#32) (heven : ra.getLsbD 0 = false) (hi : i < 128)
    (hx1 : c₀.regs.X1 = ra)
    (hx10 : c₀.regs.X10 = c0PolyABase + BitVec.ofNat 32 (4 * i))
    (hx12 : c₀.regs.X12 = raw) (hx15 : c₀.regs.X15 = 0xfff#32)
    (hx26 : c₀.gpioMask = acc) :
    let c0 := raw &&& 0xfff#32
    let c1 := (raw >>> 12) &&& 0xfff#32
    let acc' := (acc &&& (c0 - c0Q)) &&& (c1 - c0Q)
    let packed := c0 ||| (c1 <<< 16)
    let addr := c0PolyABase + BitVec.ofNat 32 (4 * i)
    let pcs := fetchPcsOfLeak (d12E2Leak ra addr)
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      Core0SramState c₁ sh₁ st (polyA.set i packed) vecBuf ∧
      Core0RegInv c₁.regs ∧ c₁.pc = ra ∧
      c₁.regs.X10 = addr + 4#32 ∧ c₁.gpioMask = acc' ∧
      (∀ r : Reg, r.toNat < 16 → r ≠ .x5 → r ≠ .x10 → r ≠ .x12 → r ≠ .x13 →
        c₁.regs.get r = c₀.regs.get r) ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  dsimp only
  have hstL := hs₀.2.2.2.1
  have hpL := hs₀.2.2.2.2.1
  have hvL := hs₀.2.2.2.2.2.1
  let c0 := raw &&& 0xfff#32
  let c1 := (raw >>> 12) &&& 0xfff#32
  let acc' := (acc &&& (c0 - c0Q)) &&& (c1 - c0Q)
  let packed := c0 ||| (c1 <<< 16)
  let addr := c0PolyABase + BitVec.ofNat 32 (4 * i)
  obtain ⟨c₁, sh₁, st₁, p₁, vb₁, rf₁, hExec, hs₁, hpc₁, hreg₁, hgp₁, _,
      ⟨hstEq, hpEq, hvbEq, hrfEq⟩, hf₁, he₁, hfe₁⟩ :=
    c0_lift_subr (lo := 0x978) (hi := 0x99c) (pc₀ := 0x978) (ra := ra)
      (L := d12E2Leak ra addr)
      (fun rf st₁ p₁ vb₁ => st₁ = st ∧ p₁ = polyA.set i packed ∧ vb₁ = vecBuf ∧
        rf = ((((c₀.toScratchRegFile.set .x5 (c1 - c0Q)).set .x10 (addr + 4#32)).set
          .x12 (c1 <<< 16)).set .x13 packed).set .x26 acc')
      (by decide) (by decide) (by decide) (by decide) c0D12E2Bytes_pure hs₀ hpc
      (fun d R hregs hmem =>
        eventually_trans _ _ _ _
          (d12_e2_ct_spec d ra raw acc polyA i
            (Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
             Eq ((words32ToBytes st).At c0StackBase) ⋆
             Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) []
            heven hpL hi (dreg hregs hx1) (dreg hregs hreg₀.2.1) (dreg hregs hx10)
            (dreg hregs hx12) (dreg hregs hx15)
            (by rw [hregs, c₀.toScratchRegFile_get_x26]; exact hx26) (by ecancel))
          fun s ⟨hpc', hdm', hrf', hlk'⟩ =>
            have hdm'' : s.ms.data.dmem =⋆
                Eq ((words32ToBytes (polyA.set i packed)).At c0PolyABase) ⋆
                (Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
                 Eq ((words32ToBytes st).At c0StackBase) ⋆
                 Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) := hdm'
            .done s ⟨hpc', ⟨st, polyA.set i packed, vecBuf, hstL, by simp [hpL], hvL,
              by ecancel, rfl, rfl, rfl, hrf'.trans (by rw [hregs])⟩, hlk'⟩)
  rw [hstEq, hpEq, hvbEq] at hs₁
  have hrc : ∀ r : Reg, r.toNat < 16 → r ≠ .x5 → r ≠ .x10 → r ≠ .x12 → r ≠ .x13 →
      c₁.regs.get r = c₀.regs.get r := fun r hr h5 h10 h12 h13 => by
    rw [hreg₁ r hr, hrfEq]
    have h26 : r ≠ .x26 := fun h => by
      rw [h] at hr
      exact absurd hr (by decide)
    rw [RegFile.get_set_of_ne _ (Ne.symm h26), RegFile.get_set_of_ne _ (Ne.symm h13),
      RegFile.get_set_of_ne _ (Ne.symm h12), RegFile.get_set_of_ne _ (Ne.symm h10),
      RegFile.get_set_of_ne _ (Ne.symm h5), c₀.toScratchRegFile_get_lt16 hr]
  exact ⟨c₁, sh₁, hExec, hs₁,
    ⟨(hrc .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hreg₀.1,
     (hrc .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hreg₀.2.1,
     (hrc .x4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hreg₀.2.2.1,
     (hrc .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hreg₀.2.2.2.1,
     (hrc .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hreg₀.2.2.2.2⟩,
    hpc₁,
    by rw [show c₁.regs.X10 = c₁.regs.get .x10 from rfl, hreg₁ .x10 (by decide), hrfEq,
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
    by rw [hgp₁, hrfEq, RegFile.get_set_same _ (by decide)],
    hrc, hf₁, he₁, hfe₁⟩

/-- **CMD 9 `.L_cmd_unscale_to_vec` (`0x858`) Pure `CoreIoExec 0` Theorem.** -/
theorem c0_cmd_unscale_to_vec_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf : List (BitVec 32)}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = 0x858#32) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak unscaleFullLeak).length →
        CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ [] (fetchPcsOfLeak unscaleFullLeak)) ∧
      Core0SramState c₁ sh₁ st polyA (unscalePolyWords polyA) ∧
      Core0RegInv c₁.regs ∧ c₁.pc = 0x020#32 ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  have hstL := hs₀.2.2.2.1
  have hpL := hs₀.2.2.2.2.1
  have hvL := hs₀.2.2.2.2.2.1
  obtain ⟨c₁, sh₁, st₁, p₁, vb₁, rf₁, hExec, hs₁, hpc₁, hreg₁, _, _,
      ⟨hstEq, hpEq, hvbEq, hx2, hx3, hx4, hx8, hx9⟩, hf₁, he₁, hfe₁⟩ :=
    c0_lift_subr (lo := 0x858) (hi := 0x894) (pc₀ := 0x858) (ra := 0x020#32)
      (L := unscaleFullLeak)
      (fun rf st₁ p₁ vb₁ => st₁ = st ∧ p₁ = polyA ∧ vb₁ = unscalePolyWords polyA ∧
        rf.get .x2 = c0StackBase ∧ rf.get .x3 = c0Q ∧ rf.get .x4 = c0QInv ∧
        rf.get .x8 = c0RodataBase ∧ rf.get .x9 = c0Mask16)
      (by decide) (by decide) (by decide) (by decide) c0UnscaleBytes_pure hs₀ hpc
      (fun d R hregs hmem =>
        eventually_trans _ _ _ _
          (unscale_to_vec_ct_spec d polyA vecBuf
            (Eq ((words32ToBytes st).At c0StackBase) ⋆ R) [] hpL hvL
            (dreg hregs hreg₀.1) (dreg hregs hreg₀.2.1)
            (dreg hregs hreg₀.2.2.2.1) (dreg hregs hreg₀.2.2.2.2) (by ecancel))
          fun s ⟨hpc', hdm', hx2', hx3', hx4', hx8', hx9', hlk'⟩ =>
            .done s ⟨hpc'.trans (int64_ofNat_eq_zeroExtend 0x020 (by decide)).symm,
              ⟨st, polyA, unscalePolyWords polyA, hstL, hpL, by simp [unscalePolyWords, hpL],
               by ecancel, rfl, rfl, rfl, hx2', hx3',
               by rw [hx4', hregs, c₀.toScratchRegFile_get_lt16 (by decide)]; exact hreg₀.2.2.1,
               hx8', hx9'⟩, hlk'⟩)
  rw [hstEq, hpEq, hvbEq] at hs₁
  exact ⟨c₁, sh₁, hExec, hs₁, regInv_of_rf hreg₁ hx2 hx3 hx4 hx8 hx9, hpc₁, hf₁, he₁, hfe₁⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
