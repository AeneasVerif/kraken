/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bio.BioMem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bio.BioMem
import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proof of `bssl_bio_mem_bread`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bio.BioMem
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bio.BioMem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bssl_bio_mem_bread` against `bsslBioMemBreadSpec`. -/
public theorem bssl_bio_mem_bread_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ xs m Q X, bsslBioMemBreadSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_bio_mem_bread_body xs m Q X := by
  rintro ⟨b, d, l, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bssl_bio_mem_bread_body, bsslBioMemBreadSpec] at hpre ⊢
  by_cases hbad : b = 0#64 ∨ d = 0#64 ∨ l.slt 0#32
  · rw [ite_eq_left hbad] at hpre; rcases hbad with rfl | rfl | hneg
    · sym => fsteps
    · by_cases hb : b = 0#64 <;> ((try subst hb); sym => fsteps)
    · by_cases hb : b = 0#64
      · subst hb; sym => fsteps
      · by_cases hd : d = 0#64 <;> ((try subst hd); sym => fsteps)
  · rw [ite_eq_right hbad] at hpre
    have hb : b ≠ 0#64 := fun h => hbad (Or.inl h)
    have hd : d ≠ 0#64 := fun h => hbad (Or.inr (Or.inl h))
    have hnn : l.slt 0#32 = false := by
      cases h : l.slt 0#32; rfl; exact absurd h (fun hc => hbad (Or.inr (Or.inr hc)))
    by_cases hl0 : l = 0#32
    · subst hl0; rw [ite_eq_left rfl] at hpre; sym => fsteps
    · rw [ite_eq_right hl0] at hpre
      rcases hpre with ⟨bio, R0, hm0, hrest⟩
      by_cases hbadBio : bio.buf = 0#64 ∨ bio.wr.ult bio.rd
      · rw [ite_eq_left hbadBio] at hrest
        rw [bioMem_At_eq_cells] at hm0
        rcases hbadBio with hbuf0 | hwrlt
        · rw [hbuf0] at hm0; sym => fsteps
        · by_cases hbuf0 : bio.buf = 0#64
          · rw [hbuf0] at hm0; sym => fsteps
          · sym => fsteps
      · rw [ite_eq_right hbadBio] at hrest
        have hbufNe : bio.buf ≠ 0#64 := fun h => hbadBio (Or.inl h)
        have hwrGe : bio.wr.ult bio.rd = false := by
          cases h : bio.wr.ult bio.rd; rfl; exact absurd h (fun hc => hbadBio (Or.inr hc))
        have hrdLe : bio.rd.toNat ≤ bio.wr.toNat := by
          simp only [BitVec.ult, decide_eq_false_iff_not] at hwrGe; omega
        by_cases hav0 : bio.wr.toNat - bio.rd.toNat = 0
        · rw [ite_eq_left hav0] at hrest
          rw [bioMem_At_eq_cells] at hm0
          have heq : bio.wr = bio.rd := BitVec.eq_of_toNat_eq (by omega)
          by_cases heof : bio.eof = 0#32
          · simp only [heof, ne_eq, not_true_eq_false, ↓reduceIte] at hrest; sym => fsteps
          · simp only [heof, ne_eq, not_false_eq_true, ↓reduceIte] at hrest; sym => fsteps
        · rw [ite_eq_right hav0] at hrest
          rcases hrest with ⟨buf, R, ⟨_, hcap, _, hwrLe, hbufLt⟩, hm, hQ⟩
          clear hm0
          have hlLt : l.toNat < 2 ^ 31 := bv32_slt0_false_lt hnn
          have hlPos : 0 < l.toNat := Nat.pos_of_ne_zero fun h => hl0 (BitVec.eq_of_toNat_eq h)
          have hsext := bv32_sext64_pos hlLt
          dsimp only [BioMemState] at hm; rw [bioMem_At_eq_cells] at hm
          let avail := bio.wr.toNat - bio.rd.toNat; let n := min l.toNat avail
          have hsub : bio.wr - bio.rd = BitVec.ofNat 64 avail := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hrdLe), BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : avail < 2 ^ 64)]
          have hsubN : (bio.wr - bio.rd).toNat = avail := by
            rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : avail < 2 ^ 64)]
          have hsextN : (BitVec.signExtend 64 l).toNat = l.toNat := by
            rw [hsext, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : l.toNat < 2 ^ 64)]
          have hrdAdd : bio.rd + BitVec.ofNat 64 n = BitVec.ofNat 64 (bio.rd.toNat + n) := by
            rw [← bv64_add_ofNat (by omega : bio.rd.toNat + n < 2 ^ 64)]; simp
          have hrc : BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n :=
            bv64_trunc32_ofNat (by omega : n < 2 ^ 32)
          sym => fsteps <;> tactic =>
            try rw [show BitVec.signExtend 64 l = BitVec.ofNat 64 n by rw [hsext]; congr 1; omega]
            try rw [show bio.wr - bio.rd = BitVec.ofNat 64 n by rw [hsub]; congr 1; omega]
            let slice := (buf.drop bio.rd.toNat).take n
            let F := cell64 b bio.buf ⋆ cell64 (b + 8#64) bio.cap ⋆ cell64 (b + 16#64) bio.rd ⋆
              cell64 (b + 24#64) bio.wr ⋆ cell (t := i32) (b + 32#64) bio.flags ⋆
              cell (t := i32) (b + 36#64) bio.eof ⋆ Eq (buf.At bio.buf) ⋆ R
            refine wpRoInd_call_m hCopy (Or.inr (Or.inr ⟨slice, F,
              by dsimp only [Arg.val, slice]; rw [List.length_take_of_le (by simp; omega),
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)],
              by dsimp only [Arg.val, F]; rw [BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]; fperm hm,
              Or.inl (fun mr hmr => by
                have hf := sep_slice_focus bio.buf buf buf.length bio.rd.toNat n _ mr rfl
                  (by omega) hbufLt (by dsimp only [F] at hmr; fperm hmr)
                rw [show BitVec.ofNat 64 bio.rd.toNat = bio.rd by simp] at hf
                exact ⟨_, hf⟩),
              fun m1 hm1 => ?_⟩))
            dsimp only [Arg.val, F] at hm1
            by_cases hdrain : bio.rd.toNat + n = bio.wr.toNat
            · have hQ' := hQ
              rw [ite_eq_left hdrain] at hQ'
              have heqW : BitVec.ofNat 64 (bio.rd.toNat + n) = bio.wr := by rw [hdrain]; simp
              sym => fsteps; tactic =>
                rw [hrc]; refine hQ' _ ⟨hbufNe, hcap, Nat.le_refl _, Nat.zero_le _, hbufLt⟩ ?_
                dsimp only [BioMemState]; rw [bioMem_At_eq_cells]; fperm
            · have hQ' := hQ
              rw [ite_eq_right hdrain] at hQ'
              have hneW : BitVec.ofNat 64 (bio.rd.toNat + n) ≠ bio.wr := fun h => hdrain (by
                have := congrArg BitVec.toNat h
                rw [BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : bio.rd.toNat + n < 2 ^ 64)] at this
                exact this)
              sym => fsteps <;> tactic =>
                rw [hrc]; refine hQ' _ ⟨hbufNe, hcap, (by
                  dsimp only; rw [BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : bio.rd.toNat + n < 2 ^ 64)]; omega),
                  hwrLe, hbufLt⟩ ?_
                dsimp only [BioMemState]; rw [bioMem_At_eq_cells, ← hrdAdd]; fperm

#assert_std3 bssl_bio_mem_bread_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem
