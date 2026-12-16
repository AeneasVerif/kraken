/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.HandshakeClient
import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `cw_ensure_hs_buf` (`Proofs.Ssl.HandshakeClient.cw_ensure_hs_buf`)

Deterministic 4-branch proof against `cwEnsureHsBufSpec`, completely eliminating the legacy
vacuous `hEnsPt` quantifier.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HandshakeClient
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem region8_elim {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 8 ⋆ R) m) : ∃ v : BitVec 64, (cell64 p v ⋆ R) m := by
  obtain ⟨bs, hbsL, hm0⟩ := region_sep_elim hm
  refine ⟨BitVec.ofInt 64 (Int.ofBytes bs), ?_⟩
  have heq : bs = Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes bs)).toInt := by
    have h1 := FC.toBytes_ofInt_ofBytes 64 8 rfl hbsL
    simpa [BitVec.toInt_ofInt] using h1.symm
  rw [heq] at hm0; exact hm0

/-- Canonical deterministic WP proof for `cw_ensure_hs_buf` against `cwEnsureHsBufSpec`. -/
public theorem cw_ensure_hs_buf_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, cwEnsureHsBufSpec a m Q X →
      Func.wpRoInd ro Γ Ψ cw_ensure_hs_buf_body a m Q X := by
  rintro ⟨hsPtr, ptBufOutPtr, ptCapOutPtr, ⟨⟩⟩ m Q X ⟨hs, R, hm, hQ⟩
  obtain ⟨oldB, hm1⟩ := region8_elim (by fperm hm : (region ptBufOutPtr 8 ⋆ _) m)
  obtain ⟨oldC, hm2⟩ := region8_elim (by fperm hm1 : (region ptCapOutPtr 8 ⋆ _) m)
  clear hm hm1
  unfold Func.wpRoInd cw_ensure_hs_buf_body
  unfold ensureHsBufPure at hQ
  by_cases h1 : hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64
  · have hcapPos : 0#64 < hs.hs_buf_cap := by
      rw [BitVec.lt_def]; have : hs.hs_buf_cap.toNat ≠ 0 := fun hz =>
        h1.2 (BitVec.eq_of_toNat_eq hz); simp; omega
    have hnn := h1.1
    rw [ite_eq_left h1] at hQ; dsimp only at hQ
    sym => fsteps; framecalc
  · rw [ite_eq_right h1] at hQ
    have h1Or : hs.hs_buf = 0#64 ∨ hs.hs_buf_cap = 0#64 := by
      by_cases ha : hs.hs_buf = 0#64
      · exact Or.inl ha
      · exact Or.inr (Classical.byContradiction fun hb => h1 ⟨ha, hb⟩)
    by_cases h2 : hs.work_buf ≠ 0#64 ∧ 34000 ≤ hs.work_cap.toNat
    · have hnnW := h2.1
      have hge34 : ¬ (hs.work_cap < 34000#64) := by rw [BitVec.lt_def]; simp; omega
      rw [ite_eq_left h2] at hQ; dsimp only at hQ
      rcases h1Or with hnull | hzero
      · sym => fsteps; framecalc
      · sym => fsteps <;> framecalc
    · rw [ite_eq_right h2] at hQ
      by_cases h3 : hs.work_buf ≠ 0#64 ∧ 16384 ≤ hs.work_cap.toNat
      · have hnnW := h3.1
        have hlt34 : hs.work_cap < 34000#64 := by
          rw [BitVec.lt_def]; simp
          by_cases hge : 34000 ≤ hs.work_cap.toNat
          · exact absurd ⟨hnnW, hge⟩ h2
          · omega
        have hge16 : ¬ (hs.work_cap < 16384#64) := by rw [BitVec.lt_def]; simp; omega
        rw [ite_eq_left h3] at hQ; dsimp only at hQ
        rcases h1Or with hnull | hzero
        · sym => fsteps; framecalc
        · sym => fsteps <;> framecalc
      · rw [ite_eq_right h3] at hQ; dsimp only at hQ
        by_cases hw0 : hs.work_buf = 0#64
        · rcases h1Or with hnull | hzero
          · sym => fsteps; framecalc
          · sym => fsteps <;> framecalc
        · have hlt16 : hs.work_cap < 16384#64 := by
            rw [BitVec.lt_def]; simp
            by_cases hge : 16384 ≤ hs.work_cap.toNat
            · exact absurd ⟨hw0, hge⟩ h3
            · omega
          have hlt34 : hs.work_cap < 34000#64 := by
            rw [BitVec.lt_def] at hlt16 ⊢; simp at hlt16 ⊢; omega
          rcases h1Or with hnull | hzero
          · sym => fsteps; framecalc
          · sym => fsteps <;> framecalc

#assert_std3 cw_ensure_hs_buf_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient
