/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
-- c0-scc: vg_rd8 vg_rd16 vg_rd32 vg_wr8 vg_wr16 vg_wr32
-- c0-scc: vg_popcnt32 vg_expected_mask vg_clear_marks

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# Coalesced Memory-Accessor & Leaf WP Proofs (`Vibesat.Proofs.XorGaussWasm.MemAccess`)

Symmetric little-endian Wasm linear-memory load/store proofs (`vg_rd32`, `vg_wr32`, `vg_rd16`,
`vg_wr16`, `vg_rd8`, `vg_wr8`), pure SWAR/parity-mask helpers (`vg_popcnt32`, `vg_expected_mask`),
and sparse mark clearing (`vg_clear_marks`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

/-! ## 1. Symmetric Unaligned Little-Endian Loads (`vg_rd8`, `vg_rd16`, `vg_rd32`) -/

public theorem vg_rd8_wp (Γ : Env) :
    ∀ a m Q X, vgRd8Spec a m Q X → Func.wp Γ Part1.vg_rd8_body a m Q X := by
  rintro ⟨memBase, off, ⟨⟩⟩ m Q X ⟨wmem, R, hoff, hlen, hm, hQ⟩
  unfold Func.wp Part1.vg_rd8_body
  sym =>
    fsteps
    tactic =>
      refine Eq.mpr ?_ hQ; congr 2
      change (BitVec.setWidth 32
        (BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop off.toNat wmem))))) = _
      rw [int_ofBytes_take1_drop_eq_rdU8 hoff]
      exact (bv32_ofNat_u8 _ (rdU8 wmem off.toNat).toNat_lt).symm

public theorem vg_rd16_wp (Γ : Env) :
    ∀ a m Q X, vgRd16Spec a m Q X → Func.wp Γ Part1.vg_rd16_body a m Q X := by
  rintro ⟨memBase, off, ⟨⟩⟩ m Q X ⟨wmem, R, hoff, hlen, hm, hQ⟩
  unfold Func.wp Part1.vg_rd16_body
  sym =>
    fsteps
    tactic =>
      refine Eq.mpr ?_ hQ; congr 2
      change (BitVec.setWidth 32
        (BitVec.ofInt 16 (Int.ofBytes (List.take 2 (List.drop off.toNat wmem))))) = _
      rw [int_ofBytes_take2_drop_eq_rdU16At hoff]
      have hlt := rdU16At_lt16 wmem off.toNat
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide : 2 ^ 16 < 2 ^ 32))]

public theorem vg_rd32_wp (Γ : Env) :
    ∀ a m Q X, vgRd32Spec a m Q X → Func.wp Γ Part1.vg_rd32_body a m Q X := by
  rintro ⟨memBase, off, ⟨⟩⟩ m Q X ⟨wmem, R, hoff, hlen, hm, hQ⟩
  unfold wasmMemBytes at hm
  unfold Func.wp Part1.vg_rd32_body
  sym =>
    fsteps
    tactic =>
      refine Eq.mpr ?_ hQ; congr 2
      exact int_ofBytes_take4_drop_eq_rdU32At hoff

/-! ## 2. Symmetric Unaligned Little-Endian Stores (`vg_wr8`, `vg_wr16`, `vg_wr32`) -/

public theorem vg_wr8_wp (Γ : Env) :
    ∀ a m Q X, vgWr8Spec a m Q X → Func.wp Γ Part1.vg_wr8_body a m Q X := by
  rintro ⟨memBase, off, v, ⟨⟩⟩ m Q X ⟨wmem, R, hoff, hlen, hm, hQ⟩
  unfold Func.wp Part1.vg_wr8_body
  sym =>
    fsteps
    tactic =>
      rename_i m' pk hpk_eq hpk_len hm'
      rw [take_toBytes1_drop_eq_set (by omega)] at hpk_eq
      refine hQ pk m' hpk_len ?_ ?_ hm'
      · simp only [hpk_eq, rdU8, List.getElem?_set_self (by omega : off.toNat < wmem.length),
          Option.getD_some]
      · intro i _ hne
        rw [hpk_eq, List.getElem?_set_ne (Ne.symm hne)]

public theorem vg_wr16_wp (Γ : Env) :
    ∀ a m Q X, vgWr16Spec a m Q X → Func.wp Γ Part1.vg_wr16_body a m Q X := by
  rintro ⟨memBase, off, v, ⟨⟩⟩ m Q X ⟨wmem, R, hoff, hlen, hm, hQ⟩
  unfold wasmMemBytes at hm
  unfold Func.wp Part1.vg_wr16_body
  sym =>
    fsteps
    tactic =>
      rename_i m' pk hpk_eq hpk_len hm'
      refine hQ pk m' hpk_len ?_ ?_ hm'
      · rw [hpk_eq, ← BitVec.truncate_eq_setWidth, take_toBytes2_drop_eq_wrU16Bytes]
        exact rdU16At_wrU16Bytes_self hoff
      · intro i _ hout
        rw [hpk_eq, ← BitVec.truncate_eq_setWidth, take_toBytes2_drop_eq_wrU16Bytes]
        exact wrU16Bytes_getElem?_ne hoff hout

public theorem vg_wr32_wp (Γ : Env) :
    ∀ a m Q X, vgWr32Spec a m Q X → Func.wp Γ Part1.vg_wr32_body a m Q X := by
  rintro ⟨memBase, off, v, ⟨⟩⟩ m Q X ⟨wmem, R, hoff, hlen, hm, hQ⟩
  unfold wasmMemBytes at hm
  unfold Func.wp Part1.vg_wr32_body
  sym =>
    fsteps
    tactic =>
      rename_i m' pk hpk_eq hpk_len hm'
      refine hQ pk m' hpk_len ?_ ?_ hm'
      · rw [hpk_eq, take_toBytes4_drop_eq_wrU32Bytes]
        exact rdU32At_wrU32Bytes_self hoff
      · intro i _ hout
        rw [hpk_eq, take_toBytes4_drop_eq_wrU32Bytes]
        exact wrU32Bytes_getElem?_ne hoff hout

/-! ## 3. Pure SWAR Popcount, Parity Mask & Sparse Mark Clearing -/

public theorem vg_popcnt32_wp (Γ : Env) :
    ∀ a m Q X, vgPopcnt32Spec a m Q X → Func.wp Γ Part1.vg_popcnt32_body a m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X hQ
  unfold Func.wp Part1.vg_popcnt32_body
  sym =>
    fsteps
    tactic => exact hQ

public theorem vg_expected_mask_wp (Γ : Env) :
    ∀ a m Q X, vgExpectedMaskSpec a m Q X → Func.wp Γ Part1.vg_expected_mask_body a m Q X := by
  rintro ⟨k, rhs, ⟨⟩⟩ m Q X hQ
  unfold vgExpectedMaskSpec at hQ; dsimp only at hQ
  unfold Func.wp Part1.vg_expected_mask_body
  sym =>
    fsteps <;> ftactic =>
      refine Eq.mpr ?_ hQ; congr 2; dsimp only [vgExpectedMask]
      repeat' first | rfl | wnf_omega | split

public theorem vg_clear_marks_wp (Γ : Env) :
    ∀ a m Q X, vgClearMarksSpec a m Q X → Func.wp Γ Part1.vg_clear_marks_body a m Q X := by
  rintro ⟨mrkPtr, tqPtr, cnt, ⟨⟩⟩ m Q X ⟨mrk, tq, R, hcnt, htq, hmrk, hlt, hm, hQ⟩
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml =>
    ∃ mrkCur, i.toNat ≤ cnt.toNat ∧ mrkCur.length = mrk.length ∧
      (∀ j < i.toNat, mrkCur[(tq[j]?.getD 0#32).toNat]? = some 0#8) ∧
      (∀ v < mrk.length, (∀ j < i.toNat, (tq[j]?.getD 0#32).toNat ≠ v) → mrkCur[v]? = mrk[v]?) ∧
      (array (t := i8) mrkPtr mrkCur ⋆ array (t := i32) tqPtr tq ⋆ R) ml
  unfold Func.wp Part1.vg_clear_marks_body
  refine wp_loop_inv Inv (fun (i, ()) _ => cnt.toNat - i.toNat) ?_ ?_
  · intro _ _
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨mrk, Nat.zero_le _, rfl, (fun _ h => by cases h), (fun _ _ _ => rfl), hm⟩
  · rintro Js ⟨i, ⟨⟩⟩ ml ⟨mrkCur, hi, hlen, hclr, hpres, hml⟩ ih
    peel_blocks
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : i.toNat < cnt.toNat := ‹_›
          have htq_i : i.toNat < tq.length := Nat.lt_of_lt_of_le hi_lt hcnt
          have hv_lt : (tq[i.toNat]'htq_i).toNat < mrkCur.length := by
            have h0 := hlt i.toNat hi_lt; flist at h0; omega
          have hv64_lt : (BitVec.setWidth 64 (tq[i.toNat]'htq_i)).toNat < mrkCur.length := by
            wnf_omega
          sym =>
            fsteps_nogrp
            · ftactic => wnf_omega
            · ftactic =>
                rename_i mNext pk hpk _ hmNext
                have hi_inc : (i + 1 : BitVec 64).toNat = i.toNat + 1 := by wnf_omega
                rw [hpk] at hmNext
                refine ⟨mrkCur.set (tq[i.toNat]'htq_i).toNat 0#8, by omega, by simp [hlen],
                  ?_, ?_, by fperm hmNext⟩
                · intro j hj
                  rcases (by omega : j < i.toNat ∨ j = i.toNat) with hj' | rfl <;> flist <;> grind
                · intro v hv hne
                  have h1 := hne i.toNat (by omega); flist at h1; flist; grind
      · ftactic =>
          have hi_eq : i.toNat = cnt.toNat := by omega
          rw [← hi_eq] at hQ
          exact hQ mrkCur ml hlen hclr hpres hml

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
