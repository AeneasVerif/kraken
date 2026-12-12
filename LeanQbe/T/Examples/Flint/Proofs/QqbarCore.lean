/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Qqbar
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarAuxMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarHeap
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Proofs for FLINT `qqbar` Layer 1 Core & Ball Geometry (`1`–`14`)
(`Proofs/QqbarCore.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `1`–`14` of `Flint/Src/Qqbar.lean`:
* Scalar helpers: `qqbar_clamp_prec`, `qqbar_set_mid_point`, `qqbar_u64_gcd`, `qqbar_u64_isqrt`
* Arena allocators & scratch-bridge commit: `qqbar_alloc_zp`, `qqbar_alloc_qp`, `qqbar_poly_commit`
* Rigorous ball geometry: `qqbar_arf_set_mag`, `qqbar_arb_contains`, `qqbar_acb_contains`,
  `qqbar_arb_hull`, `qqbar_acb_hull`, `qqbar_arb_intersect`, `qqbar_acb_intersect`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Qqbar
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.QqbarDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

/-! ## Private Scratch-Frame Carve/Collapse Helpers for `QqbarCore` -/

public section

theorem region_split_two_mag {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 32 ⋆ R) m) : (MagSlot p ⋆ MagSlot (p + 16#64) ⋆ R) m := by
  have hm' : (region p (16 + 16) ⋆ R) m := hm
  rw [region_split (by decide)] at hm'
  have h1 := sep_mono (P' := MagSlot p) (fun _ h => region16_to_magSlot h)
    (by framecalc using hm' : (region p 16 ⋆ _) m)
  have h2 := sep_mono (P' := MagSlot (p + 16#64)) (fun _ h => region16_to_magSlot h)
    (by framecalc using h1 : (region (p + 16#64) 16 ⋆ _) m)
  framecalc using h2

theorem collapse_arf_two_mag {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArfSlot p ⋆ MagSlot (p + 24#64) ⋆ MagSlot (p + 40#64) ⋆ R) m) :
    (region p 56 ⋆ R) m := by
  have h1 := sep_mono (P' := region p 24) (fun _ h => arfSlot_to_region24 h)
    (by framecalc using hm : (ArfSlot p ⋆ _) m)
  have h2 := sep_mono (P' := region (p + 24#64) 16) (fun _ h => magSlot_to_region16 h)
    (by framecalc using h1 : (MagSlot (p + 24#64) ⋆ _) m)
  have h3 := sep_mono (P' := region (p + 40#64) 16) (fun _ h => magSlot_to_region16 h)
    (by framecalc using h2 : (MagSlot (p + 40#64) ⋆ _) m)
  have hp40 : p + 24#64 + 16#64 = p + 40#64 := by rw [BitVec.add_assoc]; rfl
  rw [← hp40] at h3
  have hm1 := region_merge_step (m := m) (a := 16) (b := 16) (by decide)
    (by framecalc using h3 : (region (p + 24#64) 16 ⋆ region (p + 24#64 + 16#64) 16 ⋆ _) m)
  have hm2 := region_merge_step (m := m) (a := 24) (b := 32) (by decide)
    (by framecalc using hm1 : (region p 24 ⋆ region (p + 24#64) 32 ⋆ _) m)
  framecalc using hm2

theorem magAt_load_pair {p : BitVec 64} {v : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MagAt p v ⋆ R) m) :
    ∃ man exp : BitVec 64, MagWord.Wf man exp ∧ MagWord.val man exp = v ∧
      loadVal m i64 p = some man ∧ loadVal m i64 (p + 8#64) = some exp := by
  obtain ⟨man, exp, hw, hv, hc⟩ := q_magAt_unpack hm
  exact ⟨man, exp, hw, hv, loadVal_cell64 (by framecalc using hc),
    loadVal_cell64 (by framecalc using hc)⟩

theorem magReads_load_pair {m : Mem 64} {p : BitVec 64} {v : Option Rat}
    (h : MagReads m p v) :
    ∃ man exp : BitVec 64, MagWord.Wf man exp ∧ MagWord.val man exp = v ∧
      loadVal m i64 p = some man ∧ loadVal m i64 (p + 8#64) = some exp := by
  obtain ⟨R, hm⟩ := h
  exact magAt_load_pair hm

theorem magLe_some_imp {a : Option Rat} {b : Rat} (h : magLe a (some b)) :
    ∃ av : Rat, a = some av ∧ av ≤ b := by
  cases a with
  | none => simp [magLe] at h
  | some av => exact ⟨av, rfl, h⟩

theorem magAddOpt_some_le {a b : Option Rat} {c : Rat} (h : magLe (magAddOpt a b) (some c)) :
    ∃ av bv : Rat, a = some av ∧ b = some bv ∧ av + bv ≤ c := by
  cases a with
  | none => simp [magAddOpt, magLe] at h
  | some av =>
    cases b with
    | none => simp [magAddOpt, magLe] at h
    | some bv => exact ⟨av, bv, rfl, rfl, h⟩

theorem magMul2Exp_neg1_le {a : Option Rat} {c : Rat}
    (h : magLe (magMul2ExpOpt a (BitVec.ofInt 64 (-1)).toInt) (some c)) :
    ∃ av : Rat, a = some av ∧ av * (1 / 2) ≤ c := by
  have he : (BitVec.ofInt 64 (-1)).toInt = -1 := by decide
  rw [he] at h
  cases a with
  | none => simp [magMul2ExpOpt, magLe] at h
  | some av =>
    refine ⟨av, rfl, ?_⟩
    unfold magMul2ExpOpt magLe at h
    have hd : dyadicVal 1 (-1) = 1 / 2 := by unfold dyadicVal; simp
    rw [hd] at h; dsimp only at h; split at h <;> grind

theorem dyadicVal_1_neg1 : dyadicVal 1 (BitVec.ofInt 64 (-1)).toInt = 1 / 2 := by
  have he : (BitVec.ofInt 64 (-1)).toInt = -1 := by decide
  rw [he]; unfold dyadicVal; simp

theorem magAt_to_slot_sepQ {p : BitVec 64} {v : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MagAt p v ⋆ R) m) : (MagSlot p ⋆ R) m :=
  sep_mono (P' := MagSlot p) (fun _ h => magAt_to_slot h) hm

theorem arfAt_to_slot_sepQ {st : PoolState} {p : BitVec 64} {v : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArfAt st p v ⋆ R) m) : (ArfSlot p ⋆ R) m :=
  sep_mono (P' := ArfSlot p) (fun _ h => arfAt_to_slot h) hm

theorem arfReads_of_arfAt {st : PoolState} {p : BitVec 64} {v : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArfAt st p v ⋆ R) m) : ArfReads st m p v := by
  obtain ⟨man, exp, spec, hwf, hc⟩ := arfAt_unpack hm
  exact ⟨man, exp, spec, hwf, loadVal_cell64 (by framecalc using hc),
    loadVal_cell64 (by framecalc using hc), loadVal_cell64 (by framecalc using hc)⟩

theorem q_region_to_array64_sep (n : Nat) (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : 8 * n ≤ 2 ^ 64) (hm : (region p (8 * n) ⋆ R) m) :
    ∃ ws : List (BitVec 64), ws.length = n ∧ (array64 p ws ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨ws, hlen, hws⟩ := q_region_to_array64 n p hfit h1
  exact ⟨ws, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, hws, h2⟩⟩

/-! ## 1–4. `qqbar_clamp_prec`, `qqbar_set_mid_point`, `qqbar_u64_gcd`, `qqbar_u64_isqrt` -/

theorem qqbar_clamp_prec_wp (Γ : Env) :
    ∀ xs m Q X, qqbarClampPrecSpec xs m Q X → Func.wp Γ qqbar_clamp_prec.body xs m Q X := by
  rintro ⟨wp, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, qqbar_clamp_prec, qqbar_clamp_prec_body]
  fjoin_vars (inv := fun r m0 =>
    m0 = m ∧ r = if arbPrecMax < wp.toNat then BitVec.ofNat 64 arbPrecMax else wp)
  · rintro ⟨rfl, rfl⟩; wp_unfold; exact hQ
  · fbranch hgt hle
    · have hlt : arbPrecMax < wp.toNat := by
        unfold arbPrecMax; exact hgt
      wp_unfold; exact hJ (BitVec.ofNat 64 arbPrecMax) m ⟨rfl, by simp [hlt]⟩
    · have hle' : ¬ arbPrecMax < wp.toNat := by
        unfold arbPrecMax
        have h65 : (65536 : BitVec 64).toNat = 65536 := rfl
        omega
      wp_unfold; exact hJ wp m ⟨rfl, by simp [hle']⟩

theorem qqbar_set_mid_point_wp (Γ : Env)
    (hArfSet : Γ.Has "arf_set" arfSetAliasSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec) :
    ∀ xs m Q X, qqbarSetMidPointSpec xs m Q X → Func.wp Γ qqbar_set_mid_point.body xs m Q X := by
  rintro ⟨dst, src, isReal, ⟨⟩⟩ m Q X ⟨st, vSrc, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, qqbar_set_mid_point, qqbar_set_mid_point_body]
  have h1 := q_acbSlot_unpack (by framecalc using hm : (AcbSlot dst ⋆ (AcbAt st src vSrc ⋆ R)) m)
  have h2 := q_acbAt_unpack (by framecalc using h1 : (AcbAt st src vSrc ⋆ _) m)
  obtain ⟨mr, rr, hrelR, h3⟩ := q_arbAt_unpack (by framecalc using h2 : (ArbAt st src vSrc.1 ⋆ _) m)
  obtain ⟨mi, ri, hrelI, h4⟩ := q_arbAt_unpack
    (by framecalc using h3 : (ArbAt st (src + 40#64) vSrc.2 ⋆ _) m)
  have h5 := q_arbSlot_unpack (by framecalc using h4 : (ArbSlot dst ⋆ _) m)
  have hneR : dst ≠ src := by
    obtain ⟨_, _, _, _, ha⟩ := arfAt_unpack (by framecalc using h5 : (ArfAt st src mr ⋆ _) m)
    obtain ⟨_, _, _, hs⟩ := arfSlot_unpack (by framecalc using ha : (ArfSlot dst ⋆ _) m)
    exact cell64_sep_ne (by framecalc using hs : (cell64 dst _ ⋆ cell64 src _ ⋆ _) m)
  refine wp_call_spec hArfSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, mr, MagSlot (dst + 24#64) ⋆ ArbSlot (dst + 40#64) ⋆ MagAt (src + 24#64) rr ⋆
    ArfAt st (src + 40#64) mi ⋆ MagAt (src + 40#64 + 24#64) ri ⋆ R, hwf, ?_, fun m1 hm1 => ?_⟩
  · unfold ArfUnaryPre; simp only [hneR, ↓reduceIte]; framecalc using h5
  · unfold ArfUnaryRest at hm1; simp only [hneR, ↓reduceIte] at hm1
    wp_unfold
    refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
    refine ⟨ArfAt st dst mr ⋆ ArfAt st src mr ⋆ ArbSlot (dst + 40#64) ⋆ MagAt (src + 24#64) rr ⋆
      ArfAt st (src + 40#64) mi ⋆ MagAt (src + 40#64 + 24#64) ri ⋆ R,
      by framecalc using hm1, fun m2 hm2 => ?_⟩
    dsimp only
    let vr : ArbVal := match (generalizing := false) mr with
      | .finite q => .ball (RatBall.point q) | _ => .indet
    have hrelR' : match vr with
        | .ball b => mr = .finite b.mid ∧ some (0 : Rat) = some b.rad
        | .indet => (∀ q, mr ≠ .finite q) ∨ some (0 : Rat) = none := by
      cases mr with
      | finite q => exact ⟨rfl, rfl⟩
      | posInf => exact Or.inl (fun _ h => by cases h)
      | negInf => exact Or.inl (fun _ h => by cases h)
      | nan => exact Or.inl (fun _ h => by cases h)
    have hm2r := q_arbAt_pack (v := vr) hrelR'
      (by framecalc using hm2 : (ArfAt st dst mr ⋆ MagAt (dst + 24#64) (some 0) ⋆ _) m2)
    refine wp_join_group (fun _ mJ =>
      ∃ vDst : AcbVal,
        (∀ br bi : RatBall, vSrc = (.ball br, .ball bi) →
          vDst = (.ball (RatBall.point br.mid),
            if isReal = 0#64 then .ball (RatBall.point bi.mid) else .ball (RatBall.point 0))) ∧
        (AcbAt st dst vDst ⋆ AcbAt st src vSrc ⋆ R) mJ) ?_ ?_
    · rintro _ _ mJ ⟨vDst, hvEq, hmJ⟩; wp_unfold; exact hQ vDst mJ hvEq hmJ
    · intro J hJ; fbranch hreal hcmplx
      · wp_unfold
        refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
        refine ⟨st, ArbAt st dst vr ⋆ ArfAt st src mr ⋆ MagAt (src + 24#64) rr ⋆
          ArfAt st (src + 40#64) mi ⋆ MagAt (src + 40#64 + 24#64) ri ⋆ R, hwf,
          by framecalc using hm2r, fun m3 hm3 => ?_⟩
        dsimp only; wp_unfold
        have hsrcR := q_arbAt_pack hrelR
          (by framecalc using hm3 : (ArfAt st src mr ⋆ MagAt (src + 24#64) rr ⋆ _) m3)
        have hsrcI := q_arbAt_pack hrelI
          (by framecalc using hsrcR :
            (ArfAt st (src + 40#64) mi ⋆ MagAt (src + 40#64 + 24#64) ri ⋆ _) m3)
        have hsrcA := q_acbAt_pack
          (by framecalc using hsrcI : (ArbAt st src vSrc.1 ⋆ ArbAt st (src + 40#64) vSrc.2 ⋆ _) m3)
        have hdstA := q_acbAt_pack (by framecalc using hsrcA :
          (ArbAt st dst vr ⋆ ArbAt st (dst + 40#64) (.ball (RatBall.point 0)) ⋆ _) m3)
        refine hJ () m3 ⟨(vr, .ball (RatBall.point 0)), fun br bi hEq => ?_, by
          framecalc using hdstA⟩
        rw [hEq] at hrelR; rcases hrelR with ⟨rfl, _⟩
        have hne0 : isReal ≠ 0#64 := hreal
        simp only [vr, hne0, ↓reduceIte]
      · wp_unfold
        have h6 := q_arbSlot_unpack (by framecalc using hm2r : (ArbSlot (dst + 40#64) ⋆ _) m2)
        have hneI : dst + (40 : BitVec 64) ≠ src + (40 : BitVec 64) := fun h => hneR (by grind)
        refine wp_call_spec hArfSet ?_; dsimp only [vals, Arg.val]
        refine ⟨st, mi, MagSlot (dst + 40#64 + 24#64) ⋆ ArbAt st dst vr ⋆
          ArfAt st src mr ⋆ MagAt (src + 24#64) rr ⋆ MagAt (src + 40#64 + 24#64) ri ⋆ R, hwf, ?_,
          fun m3 hm3 => ?_⟩
        · unfold ArfUnaryPre; simp only [hneI, ↓reduceIte]; framecalc using h6
        · unfold ArfUnaryRest at hm3; simp only [hneI, ↓reduceIte] at hm3
          wp_unfold
          refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
          refine ⟨ArfAt st (dst + 40#64) mi ⋆ ArfAt st (src + 40#64) mi ⋆ ArbAt st dst vr ⋆
            ArfAt st src mr ⋆ MagAt (src + 24#64) rr ⋆ MagAt (src + 40#64 + 24#64) ri ⋆ R,
            by rw [show dst + 40#64 + 24#64 = dst + 64#64 by rw [BitVec.add_assoc]; rfl] at hm3
               framecalc using hm3, fun m4 hm4 => ?_⟩
          dsimp only; wp_unfold
          let vi : ArbVal := match (generalizing := false) mi with
            | .finite q => .ball (RatBall.point q) | _ => .indet
          have hrelI' : match vi with
              | .ball b => mi = .finite b.mid ∧ some (0 : Rat) = some b.rad
              | .indet => (∀ q, mi ≠ .finite q) ∨ some (0 : Rat) = none := by
            cases mi with
            | finite q => exact ⟨rfl, rfl⟩
            | posInf => exact Or.inl (fun _ h => by cases h)
            | negInf => exact Or.inl (fun _ h => by cases h)
            | nan => exact Or.inl (fun _ h => by cases h)
          have hm4' : (ArfAt st (dst + 40#64) mi ⋆ MagAt (dst + 40#64 + 24#64) (some 0) ⋆
              (ArfAt st (src + 40#64) mi ⋆ ArbAt st dst vr ⋆ ArfAt st src mr ⋆
               MagAt (src + 24#64) rr ⋆ MagAt (src + 40#64 + 24#64) ri ⋆ R)) m4 := by
            rw [show dst + (64 : BitVec 64) = dst + 40#64 + 24#64 by
              rw [BitVec.add_assoc]; rfl] at hm4
            framecalc using hm4
          have hm4i := q_arbAt_pack (v := vi) hrelI' hm4'
          have hsrcR := q_arbAt_pack hrelR
            (by framecalc using hm4i : (ArfAt st src mr ⋆ MagAt (src + 24#64) rr ⋆ _) m4)
          have hsrcI := q_arbAt_pack hrelI
            (by framecalc using hsrcR :
              (ArfAt st (src + 40#64) mi ⋆ MagAt (src + 40#64 + 24#64) ri ⋆ _) m4)
          have hsrcA := q_acbAt_pack
            (by framecalc using hsrcI :
              (ArbAt st src vSrc.1 ⋆ ArbAt st (src + 40#64) vSrc.2 ⋆ _) m4)
          have hdstA := q_acbAt_pack (by framecalc using hsrcA :
            (ArbAt st dst vr ⋆ ArbAt st (dst + 40#64) vi ⋆ _) m4)
          refine hJ () m4 ⟨(vr, vi), fun br bi hEq => ?_, by framecalc using hdstA⟩
          rw [hEq] at hrelR hrelI; rcases hrelR with ⟨rfl, _⟩; rcases hrelI with ⟨rfl, _⟩
          have hz0 : isReal = 0#64 := hcmplx
          simp only [vr, vi, hz0, ↓reduceIte]

theorem qqbar_u64_gcd_wp (Γ : Env) :
    ∀ xs m Q X, qqbarU64GcdSpec xs m Q X → Func.wp Γ qqbar_u64_gcd.body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, qqbar_u64_gcd, qqbar_u64_gcd_body]
  fwhile_vars (μ := fun _ b0 => b0.toNat)
    (inv := fun a0 b0 m0 => m = m0 ∧ Nat.gcd a0.toNat b0.toNat = Nat.gcd a.toNat b.toNat)
  · rintro ⟨rfl, hgcd⟩
    fbranch hnz hz
    · have hbPos : 0 < b0.toNat := by
        have : b0.toNat ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq h); omega
      have hmod : (a0 % b0).toNat = a0.toNat % b0.toNat := BitVec.toNat_umod
      have hlt : (a0 % b0).toNat < b0.toNat := hmod ▸ Nat.mod_lt _ hbPos
      have hgcd' : Nat.gcd b0.toNat (a0 % b0).toNat = Nat.gcd a.toNat b.toNat := by
        rw [hmod, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]; exact hgcd
      rw [wp_let_urem_eq]; dsimp only [Arg.val]; refine ⟨hnz, ?_⟩
      wp_unfold; exact hBack b0 (a0 % b0) m hlt ⟨rfl, hgcd'⟩
    · subst hz
      have hret : a0 = BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat) := by
        apply BitVec.eq_of_toNat_eq
        have h0n : (0 : BitVec 64).toNat = 0 := rfl
        rw [BitVec.toNat_ofNat, ← hgcd, h0n, Nat.gcd_zero_right, Nat.mod_eq_of_lt (BitVec.isLt a0)]
      wp_unfold; rw [hret]; exact hQ
  · wp_unfold; exact hJ a b m ⟨rfl, rfl⟩

theorem qqbar_u64_isqrt_wp (Γ : Env) :
    ∀ xs m Q X, qqbarU64IsqrtSpec xs m Q X → Func.wp Γ qqbar_u64_isqrt.body xs m Q X := by
  rintro ⟨n, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, qqbar_u64_isqrt, qqbar_u64_isqrt_body]
  fbranch hle1 hgt1
  · have hn1 : n.toNat ≤ 1 := hle1
    wp_unfold
    refine hQ n ?_ ?_ (by omega)
    · cases hn : n.toNat with
      | zero => simp
      | succ k => cases k with | zero => simp | succ _ => omega
    · cases hn : n.toNat with
      | zero => simp
      | succ k => cases k with | zero => simp | succ _ => omega
  · have hnGt1 : 1 < n.toNat := hgt1
    fjoin_vars (inv := fun hi0 m0 =>
      m = m0 ∧ hi0.toNat = min n.toNat 0xFFFFFFFF ∧ 1 ≤ hi0.toNat ∧ hi0.toNat ≤ 0xFFFFFFFF ∧
      n.toNat < (hi0.toNat + 1) * (hi0.toNat + 1))
    · rintro ⟨rfl, _, hhi1, hhiMax, hhiSq⟩
      fwhile_vars (μ := fun lo0 hi0 => hi0.toNat - lo0.toNat)
        (inv := fun lo0 hi0 m0 =>
          m = m0 ∧ 1 ≤ lo0.toNat ∧ lo0.toNat ≤ hi0.toNat ∧ hi0.toNat ≤ 0xFFFFFFFF ∧
          lo0.toNat * lo0.toNat ≤ n.toNat ∧ n.toNat < (hi0.toNat + 1) * (hi0.toNat + 1))
      · rintro ⟨rfl, hlo1, hloHi, hhiM, hloSq, hhiSq'⟩
        fbranch hlt hge
        · have hltNat : lo0.toNat < hi0.toNat := hlt
          let midN := lo0.toNat + (hi0.toNat - lo0.toNat + 1) / 2
          have hmidBv : (lo0 + ((hi0 - lo0 + 1#64) >>> 1#64)).toNat = midN := by
            have hsub : (hi0 - lo0).toNat = hi0.toNat - lo0.toNat :=
              BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
            have hadd1 : (hi0 - lo0 + 1#64).toNat = hi0.toNat - lo0.toNat + 1 := by
              rw [BitVec.toNat_add, hsub, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hshr : ((hi0 - lo0 + 1#64) >>> 1#64).toNat =
                (hi0.toNat - lo0.toNat + 1) / 2 := by
              rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, hadd1,
                Nat.shiftRight_eq_div_pow]; rfl
            rw [BitVec.toNat_add, hshr, Nat.mod_eq_of_lt (by omega)]
          have hmidPos : 1 ≤ midN := by dsimp only [midN]; omega
          have hmidLeHi : midN ≤ hi0.toNat := by dsimp only [midN]; omega
          have hloLtMid : lo0.toNat < midN := by dsimp only [midN]; omega
          have hdivNat : (n / (lo0 + ((hi0 - lo0 + 1#64) >>> 1#64))).toNat =
              n.toNat / midN := by
            rw [BitVec.toNat_udiv, hmidBv]
          have hmidNe0 : lo0 + ((hi0 - lo0 + 1#64) >>> 1#64) ≠ 0#64 := fun h => by
            have := congrArg BitVec.toNat h; rw [hmidBv] at this; simp at this; omega
          wp_unfold
          fjoin_vars (inv := fun lo1 hi1 m1 =>
            m = m1 ∧ hi1.toNat - lo1.toNat < hi0.toNat - lo0.toNat ∧
            1 ≤ lo1.toNat ∧ lo1.toNat ≤ hi1.toNat ∧ hi1.toNat ≤ 0xFFFFFFFF ∧
            lo1.toNat * lo1.toNat ≤ n.toNat ∧ n.toNat < (hi1.toNat + 1) * (hi1.toNat + 1))
          · rintro ⟨rfl, hdec, h1, h2, h3, h4, h5⟩; wp_unfold
            exact hBack lo1 hi1 m hdec ⟨rfl, h1, h2, h3, h4, h5⟩
          · rw [wp_let_udiv_eq]; dsimp only [Arg.val]; refine ⟨hmidNe0, ?_⟩
            fbranch hleDiv hgtDiv
            · have hsqMid : midN * midN ≤ n.toNat := by
                have h1 : midN ≤ n.toNat / midN := by
                  change (lo0 + (hi0 - lo0 + 1#64) >>> 1#64).toNat ≤
                    (n / (lo0 + (hi0 - lo0 + 1#64) >>> 1#64)).toNat at hleDiv
                  rw [hmidBv, hdivNat] at hleDiv; exact hleDiv
                have h2 := Nat.mul_le_mul_right midN h1
                have h3 := Nat.div_mul_le_self n.toNat midN
                omega
              wp_unfold
              exact hJ (lo0 + ((hi0 - lo0 + 1#64) >>> 1#64)) hi0 m
                ⟨rfl, by rw [hmidBv]; omega, by rw [hmidBv]; omega, by rw [hmidBv]; omega, hhiM,
                  by rw [hmidBv]; exact hsqMid, hhiSq'⟩
            · have hsqMid : n.toNat < midN * midN := by
                have h1 : n.toNat / midN < midN := by
                  change (n / (lo0 + (hi0 - lo0 + 1#64) >>> 1#64)).toNat <
                    (lo0 + (hi0 - lo0 + 1#64) >>> 1#64).toNat at hgtDiv
                  rw [hmidBv, hdivNat] at hgtDiv; exact hgtDiv
                have hdm := Nat.div_add_mod n.toNat midN
                rw [Nat.mul_comm midN (n.toNat / midN)] at hdm
                have hml := Nat.mod_lt n.toNat (by omega : 0 < midN)
                have h2 : n.toNat / midN + 1 ≤ midN := by omega
                have h3 := Nat.mul_le_mul_right midN h2
                rw [Nat.add_mul, Nat.one_mul] at h3; omega
              have hmidSub1 : ((lo0 + ((hi0 - lo0 + 1#64) >>> 1#64)) - 1#64).toNat =
                  midN - 1 := by
                rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hmidBv]; exact hmidPos),
                  hmidBv, show (1#64 : BitVec 64).toNat = 1 from rfl]
              wp_unfold
              exact hJ lo0 ((lo0 + ((hi0 - lo0 + 1#64) >>> 1#64)) - 1#64) m
                ⟨rfl, by rw [hmidSub1]; omega, hlo1, by rw [hmidSub1]; omega, by
                  rw [hmidSub1]; omega, hloSq,
                  by rw [hmidSub1, show midN - 1 + 1 = midN by omega]; exact hsqMid⟩
        · have heq : lo0.toNat = hi0.toNat := by omega
          wp_unfold
          exact hQ lo0 hloSq (heq ▸ hhiSq') (by omega)
      · wp_unfold
        have h1n : (1#64 : BitVec 64).toNat = 1 := rfl
        exact hJ 1#64 hi0 m ⟨rfl, by omega, by omega, hhiMax, by rw [h1n]; omega, hhiSq⟩
    · fbranch hlt hge
      · have hltN : n.toNat < 0xFFFFFFFF := hlt
        wp_unfold
        exact hJ n m ⟨rfl, by omega, by omega, by omega, by
          have : 1 ≤ n.toNat := by omega
          have := Nat.mul_le_mul (show n.toNat ≤ n.toNat + 1 by omega)
            (show 1 ≤ n.toNat + 1 by omega)
          grind⟩
      · have hgeN : 0xFFFFFFFF ≤ n.toNat := hge
        wp_unfold
        have hbound : n.toNat < (0xFFFFFFFF + 1) * (0xFFFFFFFF + 1) := by
          have := BitVec.isLt n; omega
        exact hJ 0xFFFFFFFF#64 m ⟨rfl, by change 0xFFFFFFFF = _; omega, by decide, by decide,
          hbound⟩

private theorem cells3_to_region24 {p a b c : BitVec 64} {m : Mem 64}
    (h : (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c) m) : region p 24 m := by
  have h0 : (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆ emp) m := by
    framecalc using h
  have r0 := sep_mono (P' := region p 8) (fun _ x => cell64_to_region8 x)
    (by framecalc using h0 : (cell64 p a ⋆ _) m)
  have r1 := sep_mono (P' := region (p + 8#64) 8) (fun _ x => cell64_to_region8 x)
    (by framecalc using r0 : (cell64 (p + 8#64) b ⋆ _) m)
  have r2 := sep_mono (P' := region (p + 16#64) 8) (fun _ x => cell64_to_region8 x)
    (by framecalc using r1 : (cell64 (p + 16#64) c ⋆ _) m)
  have m1 := region_merge_step (m := m) (a := 8) (b := 8) (by decide)
    (by framecalc using r2 : (region p 8 ⋆ region (p + 8#64) 8 ⋆ _) m)
  have m2 := region_merge_step (m := m) (a := 16) (b := 8) (by decide)
    (by framecalc using m1 : (region p 16 ⋆ region (p + 16#64) 8 ⋆ _) m)
  framecalc using m2

private theorem cells4_to_region32 {p a b c d : BitVec 64} {m : Mem 64}
    (h : (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆ cell64 (p + 24#64) d) m) :
    region p 32 m := by
  have h0 :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆ cell64 (p + 24#64) d ⋆ emp) m := by
    framecalc using h
  have r0 := sep_mono (P' := region p 8) (fun _ x => cell64_to_region8 x)
    (by framecalc using h0 : (cell64 p a ⋆ _) m)
  have r1 := sep_mono (P' := region (p + 8#64) 8) (fun _ x => cell64_to_region8 x)
    (by framecalc using r0 : (cell64 (p + 8#64) b ⋆ _) m)
  have r2 := sep_mono (P' := region (p + 16#64) 8) (fun _ x => cell64_to_region8 x)
    (by framecalc using r1 : (cell64 (p + 16#64) c ⋆ _) m)
  have r3 := sep_mono (P' := region (p + 24#64) 8) (fun _ x => cell64_to_region8 x)
    (by framecalc using r2 : (cell64 (p + 24#64) d ⋆ _) m)
  have m1 := region_merge_step (m := m) (a := 8) (b := 8) (by decide)
    (by framecalc using r3 : (region p 8 ⋆ region (p + 8#64) 8 ⋆ _) m)
  have m2 := region_merge_step (m := m) (a := 16) (b := 8) (by decide)
    (by framecalc using m1 : (region p 16 ⋆ region (p + 16#64) 8 ⋆ _) m)
  have m3 := region_merge_step (m := m) (a := 24) (b := 8) (by decide)
    (by framecalc using m2 : (region p 24 ⋆ region (p + 24#64) 8 ⋆ _) m)
  framecalc using m3

/-! ## 5–7. `qqbar_alloc_zp`, `qqbar_alloc_qp`, & `qqbar_poly_commit` -/

theorem qqbar_alloc_zp_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec) :
    ∀ xs m Q X, qqbarAllocZpSpec xs m Q X → Func.wp Γ qqbar_alloc_zp.body xs m Q X := by
  rintro ⟨arena, cap, ⟨⟩⟩ m Q X ⟨ar, R, hwf, hcapLt, hm, hQ⟩
  let c := if cap.toNat = 0 then 1 else cap.toNat
  dsimp only [Func.wp, qqbar_alloc_zp, qqbar_alloc_zp_body]
  fjoin_vars (inv := fun cBv m0 => m = m0 ∧ cBv.toNat = c ∧ 1 ≤ c ∧ c < 2 ^ 54)
  · rintro ⟨rfl, hcEq, hc1, hcLt⟩
    have hcBytes : (cBv * 8#64).toNat = 8 * c := by
      rw [BitVec.toNat_mul, hcEq, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hcAl : (((if (cBv * 8).toNat = 0 then 8 else (cBv * 8).toNat) + 7) / 8) * 8 =
        8 * c := by rw [show (8 : BitVec 64) = 8#64 from rfl, hcBytes]; split <;> omega
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar, R, hwf, hm, fun p m1 hpRes => ?_⟩
    dsimp only; wp_unfold
    rcases hpRes with ⟨rfl, hm1⟩ | ⟨hpEq, hpNe, h24Le, hwf1, hExt1, hm1⟩
    · refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar, R, hwf, hm1, fun buf m2 hbufRes => ?_⟩
      dsimp only; wp_unfold
      refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      rcases hbufRes with ⟨_, hm2⟩ | ⟨hbufEq, _, halLe, hwf2, hExt2, hm2⟩
      · exact hQ 0#64 ar m2 hwf (ArenaState.Extends.refl ar)
          (Or.inl ⟨rfl, ArenaState.Conserves.refl ar _, hm2⟩)
      · rw [hcAl] at halLe hwf2 hExt2 hm2
        have hm2r := arena_absorb_region (by omega)
          (by framecalc using hm2 :
            (FlintArenaAt arena (ar.bump (8 * c)) ⋆ region buf (8 * c) ⋆ R) m2)
        have hExt2' :=
          ArenaState.Extends.trans hExt2
            (ArenaState.Extends.retire (ar.bump (8 * c)) (inRange buf (8 * c)))
        refine hQ 0#64 _ m2 (ArenaState.Wf.retire hwf2) hExt2' (Or.inl ⟨rfl, ?_, hm2r⟩)
        intro k; simp only [ArenaState.retire, ArenaState.Delta, ArenaState.bump, false_or, hbufEq,
          Nat.add_sub_cancel_left]
    · have h24Al : (((if (24 : BitVec 64).toNat = 0 then 8 else (24 : BitVec 64).toNat) + 7)
          / 8) * 8 = 24 := by decide
      rw [h24Al] at h24Le hwf1 hExt1 hm1
      refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar.bump 24, region p 24 ⋆ R, hwf1, by framecalc using hm1, fun buf m2 hbufRes => ?_⟩
      dsimp only; wp_unfold
      refine ⟨fun hp0 => absurd hp0 hpNe, fun _ => ⟨fun hbuf0 => ?_, fun hbufNe => ?_⟩⟩
      · rcases hbufRes with ⟨_, hm2⟩ | ⟨_, hne, _⟩
        · have hm2r := arena_absorb_region (by decide)
            (by framecalc using hm2 : (FlintArenaAt arena (ar.bump 24) ⋆ region p 24 ⋆ R) m2)
          have hExt' :=
            ArenaState.Extends.trans hExt1 (ArenaState.Extends.retire (ar.bump 24) (inRange p 24))
          refine hQ 0#64 _ m2 (ArenaState.Wf.retire hwf1) hExt' (Or.inl ⟨rfl, ?_, hm2r⟩)
          intro k
          simp only [ArenaState.retire, ArenaState.Delta, ArenaState.bump, false_or, hpEq,
            Nat.add_sub_cancel_left]
        · exact absurd hbuf0 hne
      · rcases hbufRes with ⟨hbuf0, _⟩ | ⟨hbufEq, _, halLe, hwf2, hExt2, hm2⟩
        · exact absurd hbuf0 hbufNe
        · rw [hcAl] at halLe hwf2 hExt2 hm2
          have hbufPtrEq : buf = p + 24#64 := by
            rw [hbufEq, hpEq]; dsimp only [ArenaState.bump]
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          have hwfBump : (ar.bump (24 + 8 * c)).Wf := by
            have heq : (ar.bump 24).bump (8 * c) = ar.bump (24 + 8 * c) := by
              simp [ArenaState.bump, Nat.add_assoc]
            rwa [← heq]
          have harEq : (ar.bump 24).bump (8 * c) = ar.bump (24 + 8 * c) := by
            simp [ArenaState.bump, Nat.add_assoc]
          rw [harEq] at hm2
          obtain ⟨ws, hwsLen, hm2Arr⟩ := q_region_to_array64_sep c buf (by omega)
            (by framecalc using hm2 : (region buf (8 * c) ⋆ _) m2)
          have hhdr := sep_mono (P' := ArfSlot p) (fun _ h => region24_to_arfSlot h)
            (by framecalc using hm2Arr : (region p 24 ⋆ _) m2)
          obtain ⟨w0, w1, w2, hm2c⟩ := arfSlot_unpack (by framecalc using hhdr : (ArfSlot p ⋆ _) m2)
          obtain ⟨hok0, ms0⟩ := store_cell64 buf (by framecalc using hm2c : (cell64 p w0 ⋆ _) m2)
          obtain ⟨hok1, ms1⟩ := store_cell64 0#64
            (by framecalc using ms0 : (cell64 (p + 8#64) w1 ⋆ _) (storeMem m2 i64 p buf))
          obtain ⟨hok2, ms2⟩ := store_cell64 cBv
            (by framecalc using ms1 :
              (cell64 (p + 16#64) w2 ⋆ _) (storeMem (storeMem m2 i64 p buf) i64 (p + 8#64) 0#64))
          have hcBvEq : cBv = BitVec.ofNat 64 ws.length :=
            BitVec.eq_of_toNat_eq (by rw [hcEq, hwsLen, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)])
          refine ⟨hok0, hok1, hok2, ?_⟩
          rw [hcBvEq] at ms2 ⊢
          have hbufAt : (WithDom (FmpzPolyBufAt p 0 ws) (inRange p (24 + 8 * c)) ⋆
              (FlintArenaAt arena (ar.bump (24 + 8 * c)) ⋆ R))
              (storeMem (storeMem (storeMem m2 i64 p buf) i64 (p + 8#64) 0#64) i64
                (p + 16#64) (BitVec.ofNat 64 ws.length)) := by
            have hraw : ((cell64 p buf ⋆ cell64 (p + 8#64) 0#64 ⋆
                cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 buf ws) ⋆
                (FlintArenaAt arena (ar.bump (24 + 8 * c)) ⋆ R))
                (storeMem (storeMem (storeMem m2 i64 p buf) i64 (p + 8#64) 0#64) i64
                  (p + 16#64) (BitVec.ofNat 64 ws.length)) := by framecalc using ms2
            obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hraw
            refine sep_iff.mpr ⟨mA, mB, hu, hd, ⟨?_, ?_⟩, hB⟩
            · exact ⟨buf, Nat.zero_le _, by omega, hA⟩
            · have hreg : region p (24 + 8 * c) mA := by
                rw [region_split (by omega)]
                obtain ⟨mH, mArr, huH, hdH, hH, hArr⟩ := sep_iff.mp
                  (by framecalc using hA :
                    ((cell64 p buf ⋆ cell64 (p + 8#64) 0#64 ⋆
                      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length)) ⋆ array64 buf ws) mA)
                refine sep_iff.mpr ⟨mH, mArr, huH, hdH, ?_, ?_⟩
                · exact cells3_to_region24 hH
                · rw [← hbufPtrEq, ← hwsLen]; exact array64_to_region (by omega) hArr
              exact region_to_memDom (by omega) hreg
          exact hQ p (ar.bump (24 + 8 * c)) _ hwfBump (ArenaState.Extends.bump ar _)
            (Or.inr ⟨hpEq, hpNe, rfl, ws, hwsLen, by framecalc using hbufAt⟩)
  · fbranch h0 hnz
    · have h0n : cap.toNat = 0 := q_bv64_eq_zero_toNat h0
      have hcEq1 : c = 1 := by simp [c, h0n]
      wp_unfold; exact hJ 1#64 m ⟨rfl, by rw [hcEq1]; rfl, by omega, by omega⟩
    · have hnzn : cap.toNat ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq h)
      have hcEqN : c = cap.toNat := by simp [c, hnzn]
      wp_unfold; exact hJ cap m ⟨rfl, hcEqN.symm, by omega, by omega⟩

theorem qqbar_alloc_qp_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec) :
    ∀ xs m Q X, qqbarAllocQpSpec xs m Q X → Func.wp Γ qqbar_alloc_qp.body xs m Q X := by
  rintro ⟨arena, cap, ⟨⟩⟩ m Q X ⟨ar, R, hwf, hcapLt, hm, hQ⟩
  let c := if cap.toNat = 0 then 1 else cap.toNat
  dsimp only [Func.wp, qqbar_alloc_qp, qqbar_alloc_qp_body]
  fjoin_vars (inv := fun cBv m0 => m = m0 ∧ cBv.toNat = c ∧ 1 ≤ c ∧ c < 2 ^ 54)
  · rintro ⟨rfl, hcEq, hc1, hcLt⟩
    have hcBytes : (cBv * 8#64).toNat = 8 * c := by
      rw [BitVec.toNat_mul, hcEq, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hcAl : (((if (cBv * 8).toNat = 0 then 8 else (cBv * 8).toNat) + 7) / 8) * 8 =
        8 * c := by rw [show (8 : BitVec 64) = 8#64 from rfl, hcBytes]; split <;> omega
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar, R, hwf, hm, fun p m1 hpRes => ?_⟩
    dsimp only; wp_unfold
    rcases hpRes with ⟨rfl, hm1⟩ | ⟨hpEq, hpNe, h32Le, hwf1, hExt1, hm1⟩
    · refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar, R, hwf, hm1, fun buf m2 hbufRes => ?_⟩
      dsimp only; wp_unfold
      refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      rcases hbufRes with ⟨_, hm2⟩ | ⟨hbufEq, _, halLe, hwf2, hExt2, hm2⟩
      · exact hQ 0#64 ar m2 hwf (ArenaState.Extends.refl ar)
          (Or.inl ⟨rfl, ArenaState.Conserves.refl ar _, hm2⟩)
      · rw [hcAl] at halLe hwf2 hExt2 hm2
        have hm2r := arena_absorb_region (by omega)
          (by framecalc using hm2 :
            (FlintArenaAt arena (ar.bump (8 * c)) ⋆ region buf (8 * c) ⋆ R) m2)
        refine hQ 0#64 _ m2 (ArenaState.Wf.retire hwf2)
          (ArenaState.Extends.trans hExt2
            (ArenaState.Extends.retire (ar.bump (8 * c)) (inRange buf (8 * c))))
          (Or.inl ⟨rfl, ?_, hm2r⟩)
        intro k; simp only [ArenaState.retire, ArenaState.Delta, ArenaState.bump, false_or, hbufEq,
          Nat.add_sub_cancel_left]
    · have h32Al : (((if (32 : BitVec 64).toNat = 0 then 8 else (32 : BitVec 64).toNat) + 7)
          / 8) * 8 = 32 := by decide
      rw [h32Al] at h32Le hwf1 hExt1 hm1
      refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar.bump 32, region p 32 ⋆ R, hwf1, by framecalc using hm1, fun buf m2 hbufRes => ?_⟩
      dsimp only; wp_unfold
      refine ⟨fun hp0 => absurd hp0 hpNe, fun _ => ⟨fun hbuf0 => ?_, fun hbufNe => ?_⟩⟩
      · rcases hbufRes with ⟨_, hm2⟩ | ⟨_, hne, _⟩
        · have hm2r := arena_absorb_region (by decide)
            (by framecalc using hm2 : (FlintArenaAt arena (ar.bump 32) ⋆ region p 32 ⋆ R) m2)
          refine hQ 0#64 _ m2 (ArenaState.Wf.retire hwf1)
            (ArenaState.Extends.trans hExt1 (ArenaState.Extends.retire (ar.bump 32) (inRange p 32)))
            (Or.inl ⟨rfl, ?_, hm2r⟩)
          intro k; simp only [ArenaState.retire, ArenaState.Delta, ArenaState.bump, false_or, hpEq,
            Nat.add_sub_cancel_left]
        · exact absurd hbuf0 hne
      · rcases hbufRes with ⟨hbuf0, _⟩ | ⟨hbufEq, _, halLe, hwf2, hExt2, hm2⟩
        · exact absurd hbuf0 hbufNe
        · rw [hcAl] at halLe hwf2 hExt2 hm2
          have hbufPtrEq : buf = p + 32#64 := by
            rw [hbufEq, hpEq]; dsimp only [ArenaState.bump];
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          have harEq : (ar.bump 32).bump (8 * c) = ar.bump (32 + 8 * c) := by
            simp [ArenaState.bump, Nat.add_assoc]
          have hwfBump : (ar.bump (32 + 8 * c)).Wf := harEq ▸ hwf2
          rw [harEq] at hm2
          obtain ⟨ws, hwsLen, hm2Arr⟩ := q_region_to_array64_sep c buf (by omega)
            (by framecalc using hm2 : (region buf (8 * c) ⋆ _) m2)
          obtain ⟨ws4, hws4, hm2h⟩ := q_region_to_array64_sep 4 p (by decide)
            (by framecalc using hm2Arr : (region p 32 ⋆ _) m2)
          rcases ws4 with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;> simp at hws4
          have hm2h' := sep_mono
            (P' :=
              cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3)
            (fun _ h => by
              simp only [array64, BitVec.add_assoc] at h
              rw [show (8 : BitVec 64) + 8 = 16#64 by decide,
                  show (8 : BitVec 64) + 16#64 = 24#64 by decide] at h
              framecalc using h)
            (by framecalc using hm2h : (array64 p [w0, w1, w2, w3] ⋆ _) m2)
          obtain ⟨hok0, ms0⟩ := store_cell64 buf
            (by framecalc using hm2h' : (cell64 p w0 ⋆ _) m2)
          obtain ⟨hok1, ms1⟩ := store_cell64 3#64
            (by framecalc using ms0 : (cell64 (p + 8#64) w1 ⋆ _) (storeMem m2 i64 p buf))
          obtain ⟨hok2, ms2⟩ := store_cell64 0#64
            (by framecalc using ms1 :
              (cell64 (p + 16#64) w2 ⋆ _) (storeMem (storeMem m2 i64 p buf) i64 (p + 8#64) 3#64))
          obtain ⟨hok3, ms3⟩ := store_cell64 cBv
            (by framecalc using ms2 :
              (cell64 (p + 24#64) w3 ⋆ _)
                (storeMem (storeMem (storeMem m2 i64 p buf) i64 (p + 8#64) 3#64) i64 (p +
                  16#64) 0#64))
          have hcBvEq : cBv = BitVec.ofNat 64 c :=
            BitVec.eq_of_toNat_eq (by rw [hcEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
          refine ⟨hok0, hok1, hok2, hok3, ?_⟩
          rw [hcBvEq] at ms3 ⊢
          have hqpSlot : (WithDom (FmpqPolySlotCap p c) (inRange p (32 + 8 * c)) ⋆
              (FlintArenaAt arena (ar.bump (32 + 8 * c)) ⋆ R))
              (storeMem (storeMem (storeMem (storeMem m2 i64 p buf) i64 (p + 8#64) 3#64)
                i64 (p + 16#64) 0#64) i64 (p + 24#64) (BitVec.ofNat 64 c)) := by
            have hraw : ((cell64 p buf ⋆ cell64 (p + 8#64) 3#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
                cell64 (p + 24#64) (BitVec.ofNat 64 c) ⋆ array64 buf ws) ⋆
                (FlintArenaAt arena (ar.bump (32 + 8 * c)) ⋆ R))
                (storeMem (storeMem (storeMem (storeMem m2 i64 p buf) i64 (p + 8#64) 3#64)
                  i64 (p + 16#64) 0#64) i64 (p + 24#64) (BitVec.ofNat 64 c)) := by
                    framecalc using ms3
            obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hraw
            refine sep_iff.mpr ⟨mA, mB, hu, hd, ⟨⟨buf, 3#64, 0, ws, Nat.zero_le _, hwsLen,
              by omega, hA⟩, ?_⟩, hB⟩
            have hreg : region p (32 + 8 * c) mA := by
              rw [region_split (by omega)]
              obtain ⟨mH, mArr, huH, hdH, hH, hArr⟩ := sep_iff.mp
                (by framecalc using hA :
                  ((cell64 p buf ⋆ cell64 (p + 8#64) 3#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
                    cell64 (p + 24#64) (BitVec.ofNat 64 c)) ⋆ array64 buf ws) mA)
              refine sep_iff.mpr ⟨mH, mArr, huH, hdH, ?_, ?_⟩
              · exact cells4_to_region32 hH
              · rw [← hbufPtrEq, ← hwsLen]; exact array64_to_region (by omega) hArr
            exact region_to_memDom (by omega) hreg
          exact hQ p (ar.bump (32 + 8 * c)) _ hwfBump (ArenaState.Extends.bump ar _)
            (Or.inr ⟨hpEq, hpNe, rfl, by framecalc using hqpSlot⟩)
  · fbranch h0 hnz
    · have h0n : cap.toNat = 0 := q_bv64_eq_zero_toNat h0
      have hcEq1 : c = 1 := by simp [c, h0n]
      wp_unfold; exact hJ 1#64 m ⟨rfl, by rw [hcEq1]; rfl, by omega, by omega⟩
    · have hnzn : cap.toNat ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq h)
      have hcEqN : c = cap.toNat := by simp [c, hnzn]
      wp_unfold; exact hJ cap m ⟨rfl, hcEqN.symm, by omega, by omega⟩

theorem qqbar_poly_commit_wp (Γ : Env)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec) :
    ∀ xs m Q X, qqbarPolyCommitFullSpec xs m Q X → Func.wp Γ qqbar_poly_commit.body xs m Q X := by
  rintro ⟨ctx, dst, src, savedTop, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, P, allocDst, dDst, dFrame, R,
     hwfSt, hwfAr, hSavedLe, hSavedMod, hBranch, hQ⟩
  let arSaved : ArenaState := ⟨ar.bufPtr, savedTop.toNat, ar.cap, fun _ => False⟩
  have hwfSaved : arSaved.Wf := by
    dsimp only [ArenaState.Wf, arSaved]
    exact ⟨by have := hwfAr.1; omega, hwfAr.2.1, hSavedMod, hwfAr.2.2.2.1, hwfAr.2.2.2.2⟩
  have hUnif : ∃ dDead : BitVec 64 → Prop,
      (∀ k, (dDead k ∨ ar.retired k) ↔
        inRange (ar.bufPtr + BitVec.ofNat 64 savedTop.toNat) (ar.top - savedTop.toNat) k) ∧
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       fun mR => FmpzPolyReads st mR src P ∧
         (WithDom (FmpzPolySlotCap dst allocDst) dDst ⋆ MemDom dDead ⋆ R) mR) m := by
    rcases hBranch with ⟨dSrc, hcov, hm⟩ | ⟨hcov, hm⟩
    · have hsep : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
          (WithDom (FmpzPolySlotCap dst allocDst) dDst ⋆
           WithDom (FmpzPolyAt st src P) dSrc ⋆ MemDom dFrame ⋆ R)) m := by framecalc using hm
      obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hsep
      have hReads2 := fmpzPolyAt_reads (m := m2) (by
        have h' :=
          withDom_elim (by framecalc using h2 : (WithDom (FmpzPolyAt st src P) dSrc ⋆ _) m2)
        framecalc using h')
      have h2' :=
        withDom_toMemDom (by framecalc using h2 : (WithDom (FmpzPolyAt st src P) dSrc ⋆ _) m2)
      have h2'' := memDom_merge (by framecalc using h2' : (MemDom dSrc ⋆ MemDom dFrame ⋆ _) m2)
      refine ⟨fun k => dSrc k ∨ dFrame k, fun k => by have := hcov k; grind,
        sep_iff.mpr ⟨m1, m2, hu, hd, h1, ⟨hReads2, by framecalc using h2''⟩⟩⟩
    · exact ⟨dFrame, hcov, hm⟩
  obtain ⟨dDead, hcov, hmRest⟩ := hUnif
  obtain ⟨mCtx0, mR0, rfl, hd0, hCtx0, hReads0, hRest0⟩ := sep_iff.mp hmRest
  obtain ⟨cPtrS, hsS, allocS, hPnorm, hhsSLen, hPlenLeS, hallocSLt, hdenS,
    hldSrcPtr0, hldSrcLen0, _, hldSrcElem0⟩ := hReads0
  have hLdR : ∀ {F : Mem 64 → Prop} {M : Mem 64} {a : BitVec 64} {v : BitVec 64},
      (F ⋆ Eq mR0) M → loadVal mR0 i64 a = some v → loadVal M i64 a = some v := by
    intro F M a v hM hv
    exact loadVal_frame (by framecalc using hM : (Eq mR0 ⋆ F) M) hv
  have hmEq : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ Eq mR0)
      (mCtx0.union mR0) := sep_iff.mpr ⟨mCtx0, mR0, rfl, hd0, hCtx0, rfl⟩
  have hm : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      (WithDom (FmpzPolySlotCap dst allocDst) dDst ⋆ MemDom dDead ⋆ R)) (mCtx0.union mR0) :=
    sep_iff.mpr ⟨mCtx0, mR0, rfl, hd0, hCtx0, hRest0⟩
  obtain ⟨hcap58, hscrPos, hscrFit, hctxU⟩ := qqbarCtxPtrs_unpack hm
  obtain ⟨_, _, _, hctxUR⟩ := qqbarCtxPtrs_unpack hmEq
  have hldPoly : loadVal (mCtx0.union mR0) i64 ctx = some polyPtr :=
    loadVal_cell64 (by framecalc using hctxU)
  have hldArena : loadVal (mCtx0.union mR0) i64 (polyPtr + 8#64) = some arenaPtr :=
    loadVal_cell64 (by framecalc using hctxU)
  have hldArb : loadVal (mCtx0.union mR0) i64 (ctx + 8#64) = some arbPtr :=
    loadVal_cell64 (by framecalc using hctxU)
  have hldScr : loadVal (mCtx0.union mR0) i64 (arbPtr + 8#64) = some scrPtr :=
    loadVal_cell64 (by framecalc using hctxU)
  have hldScrCap : loadVal (mCtx0.union mR0) i64 (arbPtr + 16#64) = some (BitVec.ofNat 64 scrCap) :=
    loadVal_cell64 (by framecalc using hctxU)
  have hldSrcLen : loadVal (mCtx0.union mR0) i64 (src + 8#64) = some (BitVec.ofNat 64 P.length) :=
    hLdR hmEq hldSrcLen0
  have hSavedBv : BitVec.ofNat 64 savedTop.toNat = savedTop :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
  dsimp only [Func.wp, qqbar_poly_commit, qqbar_poly_commit_body]
  wp_unfold; refine ⟨polyPtr, hldPoly, arenaPtr, hldArena, BitVec.ofNat 64 P.length, hldSrcLen, ?_⟩
  fbranch hlen0 hlenPos
  · have hPnil : P = [] := by
      have h0 : P.length = 0 := by
        have := congrArg BitVec.toNat hlen0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
      exact List.eq_nil_of_length_eq_zero h0
    subst hPnil
    obtain ⟨hokRel, hmRel⟩ := arena_release_to_saved hwfAr hSavedLe hcov
      (by framecalc using hctxU : (FlintArenaAt arenaPtr ar ⋆ MemDom dDead ⋆ _) (mCtx0.union mR0))
    obtain ⟨nD, wsD, hwsDLen, hbufD⟩ := q_fmpzPolySlotCap_to_bufAt_withDom
      (by framecalc using hmRel : (WithDom (FmpzPolySlotCap dst allocDst) dDst ⋆ _)
        (storeMem (mCtx0.union mR0) i64 (arenaPtr + 8#64) (BitVec.ofNat 64 savedTop.toNat)))
    obtain ⟨cPtrD, hnDLe, hallocDLt, hdDstU, hflatD⟩ := q_fmpzPolyBufAt_withDom_unpack
      (by framecalc using hbufD : (WithDom (FmpzPolyBufAt dst nD wsD) dDst ⋆ _)
        (storeMem (mCtx0.union mR0) i64 (arenaPtr + 8#64) (BitVec.ofNat 64 savedTop.toNat)))
    obtain ⟨hokLen, hmFin⟩ := store_cell64 0#64
      (by framecalc using hflatD : (cell64 (dst + 8#64) (BitVec.ofNat 64 nD) ⋆ _)
        (storeMem (mCtx0.union mR0) i64 (arenaPtr + 8#64) (BitVec.ofNat 64 savedTop.toNat)))
    rw [hSavedBv] at hokLen hmFin
    refine ⟨hokRel, hokLen, ?_⟩
    have hmFin' : (cell64 dst cPtrD ⋆ cell64 (dst + 8#64) (BitVec.ofNat 64 0) ⋆
        cell64 (dst + 16#64) (BitVec.ofNat 64 allocDst) ⋆ array64 cPtrD ([] ++ wsD) ⋆
        (FlintArenaAt arenaPtr arSaved ⋆ cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
         cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
         BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆ R))
        (storeMem (storeMem (mCtx0.union mR0) i64 (arenaPtr + 8#64) savedTop) i64 (dst +
          8#64) 0#64) := by
      rw [hwsDLen] at hmFin; simp only [List.nil_append]; framecalc using hmFin
    have hAt0 := q_fmpzPolyAtCap_withDom_pack (st := st) (P := []) (hs := []) (tail := wsD)
      (alloc := allocDst) rfl rfl (by show 0 + wsD.length = allocDst; omega) (by omega) trivial
      (by rw [← hwsDLen]; exact hdDstU) hmFin'
    have hctxF :=
      qqbarCtxPtrs_pack (m :=
        storeMem (storeMem (mCtx0.union mR0) i64 (arenaPtr + 8#64) savedTop) i64 (dst + 8#64) 0#64)
      hcap58 hscrPos hscrFit (by framecalc using hAt0)
    exact (hQ 1#64 arSaved allocDst dDst _ (Or.inr rfl) hwfSaved (ArenaState.Extends.refl arSaved)
      (ArenaState.Conserves.refl arSaved dDst) (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl
      (by framecalc using hctxF)
  · have hPpos : 0 < P.length := by
      have hne : P.length ≠ 0 := fun h => hlenPos (by rw [h]; rfl)
      omega
    have hlenBytes : (BitVec.ofNat 64 P.length * 8).toNat = 8 * P.length := by
      rw [show (8 : BitVec 64) = 8#64 from rfl, BitVec.toNat_mul, BitVec.toNat_ofNat,
        show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hlenAl : (((if (BitVec.ofNat 64 P.length * 8).toNat = 0 then 8
        else (BitVec.ofNat 64 P.length * 8).toNat) + 7) / 8) * 8 = 8 * P.length := by
      rw [hlenBytes]; split <;> omega
    refine ⟨arbPtr, hldArb, scrPtr, hldScr, BitVec.ofNat 64 scrCap, hldScrCap, ?_⟩
    refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr, scrCap,
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆ Eq mR0,
      hcap58, hscrPos, hscrFit, by framecalc using hctxUR, fun tmp m1 htmpRes => ?_⟩
    dsimp only
    fbranch hnull hnn
    · rcases htmpRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
      · have hm1' : (cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
            cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
            cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
            BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆
            WithDom (FmpzPolySlotCap dst allocDst) dDst ⋆ MemDom dDead ⋆ R) m1 := by
          obtain ⟨ma, mb, hu, hd, hA, hEq⟩ := sep_iff.mp
            (by framecalc using hm1 : (_ ⋆ Eq mR0) m1)
          have hB : (WithDom (FmpzPolySlotCap dst allocDst) dDst ⋆ MemDom dDead ⋆ R) mb :=
            hEq ▸ hRest0
          have h0 := sep_iff.mpr ⟨ma, mb, hu, hd, hA, hB⟩; framecalc using h0
        obtain ⟨hokRel, hmRel⟩ := arena_release_to_saved hwfAr hSavedLe hcov
          (by framecalc using hm1' : (FlintArenaAt arenaPtr ar ⋆ MemDom dDead ⋆ _) m1)
        wp_unfold; rw [hSavedBv] at hmRel
        refine ⟨hokRel, ?_⟩
        have hctxF := qqbarCtxPtrs_pack (m := storeMem m1 i64 (arenaPtr + 8#64) savedTop)
          hcap58 hscrPos hscrFit (by framecalc using hmRel)
        exact
          (hQ 0#64 arSaved allocDst dDst _ (Or.inl rfl) hwfSaved (ArenaState.Extends.refl arSaved)
          (ArenaState.Conserves.refl arSaved dDst) (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl rfl rfl
          (by framecalc using hctxF)
      · exact absurd hnull hne
    · rcases htmpRes with ⟨h0, _⟩ | ⟨htmpEq, _, h8Le, hm1⟩
      · exact absurd h0 hnn
      · obtain ⟨tmpWs0, htmpLen0, hm1Arr⟩ := q_region_to_array64_sep P.length tmp (by omega)
          (by rw [hlenAl] at hm1; framecalc using hm1 : (region tmp (8 * P.length) ⋆ _) m1)
        rw [hlenAl] at h8Le
        fwhile_vars (μ := fun i => P.length - i.toNat)
          (inv := fun i ml =>
            ∃ tmpWs : List (BitVec 64),
              i.toNat ≤ P.length ∧ tmpWs.length = P.length ∧
              tmpWs.take i.toNat = hsS.take i.toNat ∧
              (cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
               cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
               cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (8 * P.length)) ⋆
               cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 8 * P.length)) ⋆
               BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆
               array64 tmp tmpWs ⋆
               region (scrPtr + BitVec.ofNat 64 (8 * P.length)) (scrCap - 8 * P.length) ⋆
               Eq mR0) ml)
        · rintro ⟨tmpWs, hiLe, htmpL, htake, hml⟩
          fbranch hilt hige
          · have hiNat : i.toNat < P.length := by
              rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hilt
            have hi8 : i * 8 = BitVec.ofNat 64 (8 * i.toNat) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            have hldC : loadVal ml i64 src = some cPtrS := hLdR hml hldSrcPtr0
            have hldElem : loadVal ml i64 (cPtrS + i * 8) =
                some (hsS[i.toNat]'(by omega)) := by
              rw [hi8]; exact hLdR hml (hldSrcElem0 i.toNat (by omega))
            obtain ⟨hokS, hml'⟩ := store_array64 (i := i.toNat) (hsS[i.toNat]'(by omega)) (by omega)
              (by framecalc using hml : (array64 tmp tmpWs ⋆ _) ml)
            rw [← hi8] at hokS hml'
            wp_unfold; refine ⟨cPtrS, hldC, hsS[i.toNat]'(by omega), hldElem, hokS, ?_⟩
            exact hBack (i + 1#64) _ (by rw [q_bv64_add1_toNat (by omega)]; omega)
              ⟨tmpWs.set i.toNat (hsS[i.toNat]'(by omega)),
               by rw [q_bv64_add1_toNat (by omega)]; omega,
               by simp [htmpL],
               by rw [q_bv64_add1_toNat (by omega)]
                  exact q_list_take_set_eq htake (by omega) rfl (by omega),
               by framecalc using hml'⟩
          · have hiEq : i.toNat = P.length := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hige; omega
            have htmpEqHs : tmpWs = hsS := by
              rw [← List.take_length (l := tmpWs), ← List.take_length (l := hsS), htmpL, hhsSLen,
                ← hiEq, htake]
            rw [htmpEqHs] at hml
            have hml' : (cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
                cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
                cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (8 * P.length)) ⋆
                cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 8 * P.length)) ⋆
                BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆
                array64 tmp hsS ⋆
                region (scrPtr + BitVec.ofNat 64 (8 * P.length)) (scrCap - 8 * P.length) ⋆
                WithDom (FmpzPolySlotCap dst allocDst) dDst ⋆ MemDom dDead ⋆ R) ml := by
              obtain ⟨ma, mb, hu, hd, hA, hEq⟩ := sep_iff.mp
                (by framecalc using hml : (_ ⋆ Eq mR0) ml)
              have hB : (WithDom (FmpzPolySlotCap dst allocDst) dDst ⋆ MemDom dDead ⋆ R) mb :=
                hEq ▸ hRest0
              have h0 := sep_iff.mpr ⟨ma, mb, hu, hd, hA, hB⟩; framecalc using h0
            obtain ⟨hokRel, hmRel⟩ := arena_release_to_saved hwfAr hSavedLe hcov
              (by framecalc using hml' : (FlintArenaAt arenaPtr ar ⋆ MemDom dDead ⋆ _) ml)
            wp_unfold; rw [hSavedBv] at hmRel
            refine ⟨hokRel, ?_⟩
            obtain ⟨nD, wsD, hwsDLen, hmFitPre⟩ := q_fmpzPolySlotCap_to_bufAt_withDom
              (by framecalc using hmRel : (WithDom (FmpzPolySlotCap dst allocDst) dDst ⋆ _)
                (storeMem ml i64 (arenaPtr + 8#64) savedTop))
            refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
            refine ⟨arSaved, nD, wsD, dDst,
              cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
              cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
              cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (8 * P.length)) ⋆
              cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 8 * P.length)) ⋆
              BiPool.At poolPtr st ⋆ array64 tmp hsS ⋆
              region (scrPtr + BitVec.ofNat 64 (8 * P.length)) (scrCap - 8 * P.length) ⋆ R,
              hwfSaved, by framecalc using hmFitPre,
              fun ok ar' ws' dDst' m2 hok01 hwf' hExt' hCons' hNoRealloc =>
                let JoinScr : BitVec 64 → Mem 64 → Prop := fun _ mJ =>
                  (ok = 1#64 →
                    (cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
                     cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
                     cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (8 * P.length)) ⋆
                     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 8 * P.length)) ⋆
                     BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar' ⋆
                     region scrPtr (8 * P.length) ⋆
                     region (scrPtr + BitVec.ofNat 64 (8 * P.length)) (scrCap - 8 * P.length) ⋆
                     WithDom (FmpzPolyAtCap st dst P ws'.length) dDst' ⋆ R) mJ) ∧
                  (ok = 0#64 → ar' = arSaved ∧ dDst' = dDst ∧
                    (cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
                     cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
                     cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (8 * P.length)) ⋆
                     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 8 * P.length)) ⋆
                     BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr arSaved ⋆
                     region scrPtr (8 * P.length) ⋆
                     region (scrPtr + BitVec.ofNat 64 (8 * P.length)) (scrCap - 8 * P.length) ⋆
                     WithDom (FmpzPolySlotCap dst allocDst) dDst ⋆ R) mJ)
                ⟨fun h1 hwsGe hlenLe _ hm2 => ?_, fun h0 harEq hdEq hm2 => ?_⟩⟩
            · subst h1; dsimp only
              fjoin_vars (inv := JoinScr)
              · intro hInv
                rename_i mJ
                have hmJ := hInv.1 rfl
                have hsub := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h8Le
                have ha := acbCtxPtrs_to_arbCtx (m := mJ) hsub.1 hsub.2.1 hsub.2.2
                  (by unfold AcbCtxPtrs; framecalc using hmJ :
                    (AcbCtxPtrs arbPtr poolPtr st (scrPtr + BitVec.ofNat 64 (8 * P.length))
                      (scrCap - 8 * P.length) ⋆ _) mJ)
                obtain ⟨hokS1, hokS2, hm5⟩ := arbCtxPtrs_restore_region (m := mJ)
                  hcap58 hscrPos hscrFit h8Le (by framecalc using ha)
                wp_unfold; refine ⟨hokS1, hokS2, ?_⟩
                have hctxF := qqbarCtxPtrs_of_arbCtx
                  (m := storeMem (storeMem mJ i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64)
                    (BitVec.ofNat 64 scrCap)) (by framecalc using hm5)
                exact (hQ 1#64 ar' ws'.length dDst' _ (Or.inr rfl) hwf' hExt' hCons'
                  (fun h => by
                    have hle : (BitVec.ofNat 64 P.length).toNat ≤ wsD.length := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hwsDLen]; exact h
                    obtain ⟨ha', hb', hc'⟩ := hNoRealloc hle
                    exact ⟨ha', hb', by rw [hc', hwsDLen]⟩)).1
                  rfl (by framecalc using hctxF)
              · fbranch hnz hz
                · obtain ⟨cPtrD', _, hws'Lt, hdDst', hflat2⟩ := q_fmpzPolyBufAt_withDom_unpack
                    (by framecalc using hm2 : (WithDom (FmpzPolyBufAt dst nD ws') dDst' ⋆ _) m2)
                  fwhile_vars (μ := fun j => P.length - j.toNat)
                    (inv := fun j m3 =>
                      ∃ wsC : List (BitVec 64),
                        j.toNat ≤ P.length ∧ wsC.length = ws'.length ∧
                        wsC.take j.toNat = hsS.take j.toNat ∧
                        (cell64 dst cPtrD' ⋆ cell64 (dst + 8#64) (BitVec.ofNat 64 nD) ⋆
                         cell64 (dst + 16#64) (BitVec.ofNat 64 ws'.length) ⋆ array64 cPtrD' wsC ⋆
                         FlintArenaAt arenaPtr ar' ⋆ array64 tmp hsS ⋆
                         cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
                         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
                         cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (8 * P.length)) ⋆
                         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 8 * P.length)) ⋆
                         BiPool.At poolPtr st ⋆
                         region (scrPtr + BitVec.ofNat 64 (8 * P.length)) (scrCap - 8 * P.length) ⋆
                         R) m3)
                  · rintro ⟨wsC, hjLe, hwsCLen, htakeC, hm3⟩
                    fbranch hjlt hjge
                    · have hjNat : j.toNat < P.length := by
                        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hjlt
                      have hj8 : j * 8 = BitVec.ofNat 64 (8 * j.toNat) := by
                        apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
                          show (8 : BitVec 64).toNat = 8 from rfl,
                          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                      have hldT := loadVal_array64 (i := j.toNat) (by omega)
                        (by framecalc using hm3 : (array64 tmp hsS ⋆ _) m3)
                      have hldDstPtr :=
                        loadVal_cell64 (by framecalc using hm3 : (cell64 dst cPtrD' ⋆ _) m3)
                      obtain ⟨hokC, hm3'⟩ :=
                        store_array64 (i := j.toNat) (hsS[j.toNat]'(by omega)) (by omega)
                        (by framecalc using hm3 : (array64 cPtrD' wsC ⋆ _) m3)
                      rw [← hj8] at hldT hokC hm3'
                      wp_unfold; refine ⟨cPtrD', hldDstPtr, hsS[j.toNat]'(by omega), hldT, hokC, ?_⟩
                      exact hBack (j + 1#64) _ (by rw [q_bv64_add1_toNat (by omega)]; omega)
                        ⟨wsC.set j.toNat (hsS[j.toNat]'(by omega)),
                         by rw [q_bv64_add1_toNat (by omega)]; omega,
                         by simp [hwsCLen],
                         by rw [q_bv64_add1_toNat (by omega)]
                            exact q_list_take_set_eq htakeC (by omega) rfl (by omega),
                         by framecalc using hm3'⟩
                    · have hjEq : j.toNat = P.length := by
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hjge; omega
                      obtain ⟨hokL, hm4⟩ := store_cell64 (BitVec.ofNat 64 P.length)
                        (by framecalc using hm3 : (cell64 (dst + 8#64) (BitVec.ofNat 64 nD) ⋆ _) m3)
                      wp_unfold; refine ⟨hokL, ?_⟩
                      have hwsCsplit : hsS ++ wsC.drop P.length = wsC := by
                        have htake' : wsC.take P.length = hsS := by
                          rw [← hjEq, htakeC, hjEq, List.take_of_length_le (by omega)]
                        rw [← htake', List.take_append_drop]
                      have htmpReg := sep_mono (P' := region tmp (8 * hsS.length))
                        (fun _ h => array64_to_region (by omega) h)
                        (by framecalc using hm4 : (array64 tmp hsS ⋆ _)
                          (storeMem m3 i64 (dst + 8#64) (BitVec.ofNat 64 P.length)))
                      rw [hhsSLen, htmpEq] at htmpReg
                      have hPlenLeW : P.length ≤ ws'.length := by
                        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hlenLe
                      have hWithDomP := q_fmpzPolyAtCap_withDom_pack
                        (m := storeMem m3 i64 (dst + 8#64) (BitVec.ofNat 64 P.length))
                        (tail := wsC.drop P.length)
                        hPnorm hhsSLen (by simp [hhsSLen, hwsCLen]; omega) hws'Lt hdenS hdDst'
                        (by rw [hwsCsplit]; framecalc using htmpReg)
                      exact hJ j (storeMem m3 i64 (dst + 8#64) (BitVec.ofNat 64 P.length))
                        ⟨fun _ => by framecalc using hWithDomP, fun h => absurd h (by decide)⟩
                  · wp_unfold;
                    exact hJ 0#64 m2 ⟨ws', Nat.zero_le _, rfl, rfl, by framecalc using hflat2⟩
                · cases hz
            · subst h0; dsimp only
              fjoin_vars (inv := JoinScr)
              · intro hInv
                rename_i mJ
                obtain ⟨_, _, hmJ⟩ := hInv.2 rfl
                have hsub := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h8Le
                have ha := acbCtxPtrs_to_arbCtx (m := mJ) hsub.1 hsub.2.1 hsub.2.2
                  (by unfold AcbCtxPtrs; framecalc using hmJ :
                    (AcbCtxPtrs arbPtr poolPtr st (scrPtr + BitVec.ofNat 64 (8 * P.length))
                      (scrCap - 8 * P.length) ⋆ _) mJ)
                obtain ⟨hokS1, hokS2, hm3⟩ := arbCtxPtrs_restore_region (m := mJ)
                  hcap58 hscrPos hscrFit h8Le (by framecalc using ha)
                wp_unfold; refine ⟨hokS1, hokS2, ?_⟩
                have hctxF := qqbarCtxPtrs_of_arbCtx
                  (m := storeMem (storeMem mJ i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64)
                    (BitVec.ofNat 64 scrCap)) (by framecalc using hm3)
                exact (hQ 0#64 arSaved allocDst dDst _ (Or.inl rfl) hwfSaved
                  (ArenaState.Extends.refl arSaved) (ArenaState.Conserves.refl arSaved dDst)
                  (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl rfl rfl (by framecalc using hctxF)
              · fbranch hnz hz
                · exact absurd hnz (by decide)
                · wp_unfold
                  have htmpReg := sep_mono (P' := region tmp (8 * hsS.length))
                    (fun _ h => array64_to_region (by omega) h)
                    (by framecalc using hm2 : (array64 tmp hsS ⋆ _) m2)
                  rw [hhsSLen, htmpEq] at htmpReg
                  have hslotD := withDom_mono_pred (P' := FmpzPolySlotCap dst allocDst)
                    (fun _ hb => ⟨nD, wsD, hwsDLen, hb⟩)
                    (by framecalc using htmpReg : (WithDom (FmpzPolyBufAt dst nD wsD) dDst ⋆ _) m2)
                  exact hJ i m2 ⟨fun h => absurd h (by decide),
                    fun _ => ⟨harEq, hdEq, by framecalc using hslotD⟩⟩
        · wp_unfold;
          exact hJ 0#64 m1 ⟨tmpWs0, Nat.zero_le _, htmpLen0, rfl, by framecalc using hm1Arr⟩

/-! ## 8–14. `qqbar_arf_set_mag`, `contains`, `hull`, & `intersect` -/

theorem qqbar_arf_set_mag_wp (Γ : Env)
    (hMagFin : Γ.Has "mag_is_finite" magIsFiniteSpec)
    (hArfZero : Γ.Has "arf_zero" arfZeroSpec)
    (hBiFromI64 : Γ.Has "bi_from_i64" biFromI64OomSpec) :
    ∀ xs m Q X, qqbarArfSetMagSpec xs m Q X → Func.wp Γ qqbar_arf_set_mag.body xs m Q X := by
  rintro ⟨pool, res, mPtr, ⟨⟩⟩ m Q X ⟨st, vm, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, qqbar_arf_set_mag, qqbar_arf_set_mag_body]
  refine wp_call_spec hMagFin ?_; dsimp only [vals, Arg.val]
  refine ⟨vm, BiPool.At pool st ⋆ ArfSlot res ⋆ R, by framecalc using hm, ?_⟩
  dsimp only; fbranch hinf hfin
  · wp_unfold
    exact (hQ 0#64 st m (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl hm
  · cases hvm : vm with
    | none => simp [hvm] at hfin
    | some r =>
      have hmR : (BiPool.At pool st ⋆ ArfSlot res ⋆ MagAt mPtr (some r) ⋆ R) m := hvm ▸ hm
      obtain ⟨man, exp, hmwf, hmval, hmCells⟩ :=
        q_magAt_unpack (by framecalc using hmR : (MagAt mPtr (some r) ⋆ _) m)
      have hldMan : loadVal m i64 mPtr = some man := loadVal_cell64 (by framecalc using hmCells)
      have hldExp : loadVal m i64 (mPtr + 8#64) = some exp :=
        loadVal_cell64 (by framecalc using hmCells)
      wp_unfold; refine ⟨man, hldMan, ?_⟩
      fbranch hman0 hmanNz
      · subst hman0
        refine wp_call_spec hArfZero ?_; dsimp only [vals, Arg.val]
        refine ⟨st, BiPool.At pool st ⋆ MagAt mPtr (some r) ⋆ R, hwf,
          by framecalc using hmR, fun m1 hm1 => ?_⟩
        dsimp only; wp_unfold
        have hr0 : r = 0 := by
          unfold MagWord.val at hmval; simp at hmval; exact hmval.2.symm
        subst hr0
        exact (hQ 1#64 st m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl 0 hvm
          (by rw [hvm]; framecalc using hm1)
      · refine ⟨exp, hldExp, ?_⟩
        fbranch hsmall hokExp
        · exact (hQ 0#64 st m (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl hm
        · refine ⟨man, hldMan, ?_⟩
          refine wp_call_spec hBiFromI64 ?_; dsimp only [vals, Arg.val]
          refine ⟨st, ArfSlot res ⋆ cell64 mPtr man ⋆ cell64 (mPtr + 8#64) exp ⋆ R, hwf,
            by framecalc using hmCells, fun h st1 m1 hwf1 hExt1 hRes hm1 => ?_⟩
          have hRepackMag : ∀ {F : Mem 64 → Prop} {m' : Mem 64},
              (cell64 mPtr man ⋆ cell64 (mPtr + 8#64) exp ⋆ F) m' → (MagAt mPtr vm ⋆ F) m' := by
            intro F m' h'
            obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp
              (by framecalc using h' : ((cell64 mPtr man ⋆ cell64 (mPtr + 8#64) exp) ⋆ F) m')
            exact sep_iff.mpr ⟨mA, mB, hu, hd, ⟨man, exp, hmwf, hmval.trans hvm.symm, hA⟩, hB⟩
          dsimp only; fbranch hoom hokH
          · wp_unfold
            have hm1p :=
              hRepackMag (by framecalc using hm1 :
                (cell64 mPtr man ⋆ cell64 (mPtr + 8#64) exp ⋆ _) m1)
            exact (hQ 0#64 st1 m1 (Or.inl rfl) hwf1 hExt1).2 rfl (by framecalc using hm1p)
          · rcases hRes with h0 | hDen
            · exact absurd h0 hokH
            · obtain ⟨w0, w1, w2, hsR⟩ := arfSlot_unpack
                (by framecalc using hm1 : (ArfSlot res ⋆ _) m1)
              obtain ⟨hok0, ms0⟩ := store_cell64 h (by framecalc using hsR : (cell64 res w0 ⋆ _) m1)
              have hldExp1 : loadVal (storeMem m1 i64 res h) i64 (mPtr + 8#64) = some exp :=
                loadVal_cell64 (by framecalc using ms0 :
                  (cell64 (mPtr + 8#64) exp ⋆ _) (storeMem m1 i64 res h))
              obtain ⟨hok1, ms1⟩ := store_cell64 (exp - 30#64)
                (by framecalc using ms0 : (cell64 (res + 8#64) w1 ⋆ _) (storeMem m1 i64 res h))
              obtain ⟨hok2, ms2⟩ := store_cell64 0#64
                (by framecalc using ms1 :
                  (cell64 (res + 16#64) w2 ⋆ _)
                    (storeMem (storeMem m1 i64 res h) i64 (res + 8#64) (exp - 30#64)))
              wp_unfold; refine ⟨hok0, exp, hldExp1, hok1, hok2, ?_⟩
              have hmanRange : magLimbMin ≤ man.toNat ∧ man.toNat < magLimbTop ∧
                  -magExpBound ≤ exp.toInt ∧ exp.toInt ≤ magExpBound := by
                rcases hmwf with ⟨h0, _⟩ | ⟨hinf', _⟩ | h3
                · exact absurd h0 hmanNz
                · unfold MagWord.val at hmval; simp [hinf'] at hmval
                · exact h3
              have hmanInt : man.toInt = (man.toNat : Int) := by
                unfold magLimbTop at hmanRange; exact q_bv64_toInt_of_lt_2_63 (by omega)
              have hexpSub : (exp - 30#64).toInt = exp.toInt - 30 := by
                rw [BitVec.toInt_sub]; unfold magExpBound at hmanRange
                have he30 : (30#64 : BitVec 64).toInt = 30 := by decide
                rw [he30, Int.bmod_eq_of_le (by omega) (by omega)]
              have hrVal : r = dyadicVal man.toInt (exp - 30#64).toInt := by
                unfold MagWord.val at hmval
                have hneInf : man ≠ magInfMan := fun h => by
                  rw [h] at hmanRange; unfold magLimbTop magInfMan at hmanRange; simp at hmanRange
                have hmanNz' : man ≠ 0#64 := hmanNz
                simp only [hneInf, hmanNz', ↓reduceIte, Option.some.injEq] at hmval
                rw [← hmval, hmanInt, hexpSub]
              have harfWf : ArfWord.Wf st1 h (exp - 30#64) 0#64 (.finite r) := by
                refine ⟨rfl, man.toInt, hDen, fun hz => by
                  unfold magLimbMin at hmanRange; omega, ?_, ?_, hrVal⟩
                · have hlo :
                    ((0 : BitVec 64) - 288230376151711744 +
                      BitVec.signExtend 64 (64 : BitVec 32)).toInt =
                      -288230376151711680 := by decide
                  rw [hlo] at hokExp; rw [hexpSub]; unfold arfExpBound; omega
                · rw [hexpSub]; unfold arfExpBound magExpBound at *; omega
              have hArf := arfAt_pack
                (m :=
                  storeMem (storeMem (storeMem m1 i64 res h) i64 (res + 8#64) (exp - 30#64)) i64
                    (res + 16#64) 0#64)
                harfWf (by framecalc using ms2)
              have hMag :=
                hRepackMag (by framecalc using hArf :
                  (cell64 mPtr man ⋆ cell64 (mPtr + 8#64) exp ⋆ _)
                (storeMem (storeMem (storeMem m1 i64 res h) i64 (res + 8#64) (exp - 30#64)) i64
                  (res + 16#64) 0#64))
              exact (hQ 1#64 st1 _ (Or.inr rfl) hwf1 hExt1).1 rfl r hvm
                (by framecalc using hMag)

theorem qqbar_arb_contains_wp (Γ : Env)
    (hArbFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hArfSub : Γ.Has "arf_sub_err" arfSubErrOomSpec)
    (hArfGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hMagCmp : Γ.Has "mag_cmp" magCmpSpec) :
    ∀ xs m Q X, qqbarArbContainsSpec xs m Q X → Func.wp Γ qqbar_arb_contains.body xs m Q X := by
  rintro ⟨ctx, outerPtr, innerPtr, ⟨⟩⟩ m Q X ⟨pool, scrPtr, scrCap, st, vOut, vIn, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, qqbar_arb_contains, qqbar_arb_contains_body]
  have ⟨hReadOut, hReadIn⟩ := q_arbCmpPair_reads_both
    (by framecalc using hm : (ArbCmpPair st outerPtr innerPtr vOut vIn ⋆ _) m)
  refine wp_call_spec hArbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vOut, hwf, hReadOut, ?_⟩
  dsimp only; fbranch houtInf houtFin
  · wp_unfold
    have hvOut : vOut = .indet := by
      cases vOut with | indet => rfl | ball _ => simp [ArbVal.isFinite] at houtInf
    exact hQ 1#64 st m (Or.inr rfl) hwf (PoolState.Extends.refl st)
      (fun _ _ _ => by rw [hvOut]; trivial) hm
  · refine wp_call_spec hArbFin ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vIn, hwf, hReadIn, ?_⟩
    dsimp only; fbranch hinInf hinFin
    · wp_unfold
      exact hQ 0#64 st m (Or.inl rfl) hwf (PoolState.Extends.refl st)
        (fun h => absurd h (by decide)) hm
    · cases hvo : vOut with
      | indet => simp [hvo, ArbVal.isFinite] at houtFin
      | ball bo =>
        cases hvi : vIn with
        | indet => simp [hvi, ArbVal.isFinite] at hinFin
        | ball bi =>
          have hmB : (ArbCtxPtrs ctx pool st scrPtr scrCap ⋆
              (ArbCmpPair st outerPtr innerPtr (.ball bo) (.ball bi) ⋆ R)) m := by
            rw [hvo, hvi] at hm; framecalc using hm
          obtain ⟨hcap58, hscrPos, hscrFit, hctxA⟩ := arbCtxPtrs_to_acbCtx hmB
          have hldScr : loadVal m i64 (ctx + 8#64) = some scrPtr := arbCtxPtrs_load_scr hmB
          have hldCap : loadVal m i64 (ctx + 16#64) = some (BitVec.ofNat 64 scrCap) :=
            arbCtxPtrs_load_cap hmB
          wp_unfold; refine ⟨scrPtr, hldScr, BitVec.ofNat 64 scrCap, hldCap, ?_⟩
          refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, scrPtr, scrCap,
            BiPool.At pool st ⋆ ArbCmpPair st outerPtr innerPtr (.ball bo) (.ball bi) ⋆ R,
            hcap58, hscrPos, hscrFit, by unfold AcbCtxPtrs at hctxA; framecalc using hctxA,
            fun dm m1 hdmRes => ?_⟩
          dsimp only; wp_unfold
          -- Helper to join all exit paths restoring `ctx->scratch = scrPtr; ctx->scratch_cap =
          -- scrCap`
          let JoinInv : BitVec 64 → Mem 64 → Prop := fun res mJ =>
            ∃ (stJ : PoolState) (used : Nat),
              (res = 0#64 ∨ res = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧ used ≤ scrCap ∧
              (res = 1#64 → ∀ r : CReal, CReal.inBall r bi → CReal.inBall r bo) ∧
              (ArbCtxPtrs ctx pool stJ (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
               region scrPtr used ⋆ ArbCmpPair stJ outerPtr innerPtr (.ball bo) (.ball bi) ⋆ R) mJ
          have hJoinBody : ∀ (res : BitVec 64) (mJ : Mem 64), JoinInv res mJ →
              storeOk mJ i64 (ctx + 8#64) ∧
              storeOk (storeMem mJ i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
              Q (res, ()) (storeMem (storeMem mJ i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
                (BitVec.ofNat 64 scrCap)) := by
            rintro res mJ ⟨stJ, used, hr01, hwfJ, hExtJ, hleU, hSnd, hmJ⟩
            obtain ⟨hok1, hok2, hmR⟩ :=
              arbCtxPtrs_restore_region (pool := pool) (st := stJ) (m := mJ)
              hcap58 hscrPos hscrFit hleU (by framecalc using hmJ)
            refine ⟨hok1, hok2,
              hQ res stJ _ hr01 hwfJ hExtJ ?_ (by rw [hvo, hvi]; framecalc using hmR)⟩
            intro h1 r hr; rw [hvi] at hr; rw [hvo]; exact hSnd h1 r hr
          rcases hdmRes with ⟨rfl, hm1⟩ | ⟨hdmEq, hdmNe, h24Le, hm1⟩
          · refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, scrPtr, scrCap,
              BiPool.At pool st ⋆ ArbCmpPair st outerPtr innerPtr (.ball bo) (.ball bi) ⋆ R,
              hcap58, hscrPos, hscrFit, by framecalc using hm1, fun mw m2 hmwRes => ?_⟩
            dsimp only
            fjoin_vars (inv := JoinInv)
            · intro hInv; wp_unfold; exact hJoinBody _ _ hInv
            · wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
              rcases hmwRes with ⟨_, hm2⟩ | ⟨_, _, h32Le, hm2⟩
              · exact hJ 0#64 m2 ⟨st, 0, Or.inl rfl, hwf, PoolState.Extends.refl st, Nat.zero_le _,
                  fun h => absurd h (by decide), by
                    have h0 := acbCtxPtrs_to_arbCtx (m := m2) hcap58 hscrPos hscrFit
                      (by unfold AcbCtxPtrs; framecalc using hm2 :
                        (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ _) m2)
                    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero,
                      region_zero]; framecalc using h0⟩
              · have h32Al :
                  (((if (2 * 16 : BitVec 64).toNat = 0 then 8 else (2 * 16 : BitVec 64).toNat) +
                    7) / 8) * 8 = 32 := by decide
                rw [h32Al] at h32Le hm2
                have h32b := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h32Le
                exact hJ 0#64 m2 ⟨st, 32, Or.inl rfl, hwf, PoolState.Extends.refl st, h32Le,
                  fun h => absurd h (by decide), by
                    have h0 := acbCtxPtrs_to_arbCtx (m := m2) h32b.1 h32b.2.1 h32b.2.2
                      (by unfold AcbCtxPtrs; framecalc using hm2 :
                        (AcbCtxPtrs ctx pool st (scrPtr + 32#64) (scrCap - 32) ⋆ _) m2)
                    framecalc using h0⟩
          · have h24Al :
              (((if (24 : BitVec 64).toNat = 0 then 8 else (24 : BitVec 64).toNat) + 7) / 8) * 8 =
                24 := by decide
            rw [h24Al] at h24Le hm1
            have hsub1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h24Le
            refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, scrPtr + 24#64, scrCap - 24,
              region scrPtr 24 ⋆ BiPool.At pool st ⋆
              ArbCmpPair st outerPtr innerPtr (.ball bo) (.ball bi) ⋆ R,
              hsub1.1, hsub1.2.1, hsub1.2.2, by framecalc using hm1, fun mw m2 hmwRes => ?_⟩
            dsimp only
            fjoin_vars (inv := JoinInv)
            · intro hInv; wp_unfold; exact hJoinBody _ _ hInv
            · fbranch hdmNz hdmZ
              · fbranch hmwNz hmwZ
                · rcases hmwRes with ⟨hmw0, _⟩ | ⟨hmwEq, _, h32Le, hm2⟩
                  · exact absurd hmw0 hmwNz
                  · have h32Al :
                      (((if (2 * 16 : BitVec 64).toNat = 0 then 8 else (2 * 16 : BitVec 64).toNat) +
                        7) / 8) * 8 = 32 := by decide
                    rw [h32Al] at h32Le hm2
                    have h56Le : 56 ≤ scrCap := by omega
                    have hsub2 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h56Le
                    have hdmSlot :=
                      sep_mono (P' := ArfSlot scrPtr) (fun _ h => region24_to_arfSlot h)
                      (by framecalc using hm2 : (region scrPtr 24 ⋆ _) m2)
                    have hmw2 := region_split_two_mag
                      (by framecalc using hdmSlot : (region (scrPtr + 24#64) 32 ⋆ _) m2)
                    have h56p : scrPtr + 24#64 + 32#64 = scrPtr + 56#64 := by
                      rw [BitVec.add_assoc]; rfl
                    have h56c : scrCap - 24 - 32 = scrCap - 56 := by omega
                    rw [h56p, h56c] at hmw2
                    have hctx56 := acbCtxPtrs_to_arbCtx (m := m2) hsub2.1 hsub2.2.1 hsub2.2.2
                      (by unfold AcbCtxPtrs; framecalc using hmw2 :
                        (AcbCtxPtrs ctx pool st (scrPtr + 56#64) (scrCap - 56) ⋆ _) m2)
                    have hsplit :
                      ((ArfSlot scrPtr ⋆ ArbCmpPair st outerPtr innerPtr (.ball bo) (.ball bi) ⋆
                        R) ⋆
                        (ArbCtxPtrs ctx pool st (scrPtr + 56#64) (scrCap - 56) ⋆
                         MagSlot (scrPtr + 24#64) ⋆ MagSlot (scrPtr + 24#64 + 16#64))) m2 := by
                      framecalc using hctx56
                    obtain ⟨mA2, mB2, rfl, hd2, hA2, hB2⟩ := sep_iff.mp hsplit
                    obtain ⟨Rmag, hArfPairA, hRejoinArbA, hRejoinFailA⟩ :=
                      q_arbCmpPair_to_arfBin_fresh hA2
                    have hArfPair : (ArbCtxPtrs ctx pool st (scrPtr + 56#64) (scrCap - 56) ⋆
                        MagSlot mw ⋆
                          ArfBinPre st dm innerPtr outerPtr (.finite bi.mid) (.finite bo.mid) ⋆
                        (MagSlot (scrPtr + 24#64 + 16#64) ⋆ Rmag)) (mA2.union mB2) := by
                      have h0 := sep_iff.mpr ⟨mA2, mB2, rfl, hd2, hArfPairA, hB2⟩
                      rw [hdmEq, hmwEq]; framecalc using h0
                    refine wp_call_spec hArfSub ?_; dsimp only [vals, Arg.val]
                    refine ⟨pool, scrPtr + 56#64, st, scrCap - 56, .finite bi.mid, .finite bo.mid,
                      MagSlot (scrPtr + 24#64 + 16#64) ⋆ Rmag, hwf, hArfPair,
                      fun rc st1 vr er m3 _ hwf1 hExt1 => ⟨fun h1 hcov hm3 => ?_, fun h0 hm3 => ?_⟩⟩
                    · subst h1; dsimp only; fbranch hokSub hbadSub
                      · have hcov0 := hcov bi.mid bo.mid rfl rfl trivial
                        have hldP : loadVal m3 i64 ctx = some pool :=
                          arbCtxPtrs_load_pool (by framecalc using hm3 :
                            (ArbCtxPtrs ctx pool st1 _ _ ⋆ _) m3)
                        wp_unfold; refine ⟨pool, hldP, ?_⟩
                        refine wp_call_spec hArfGetMag ?_; dsimp only [vals, Arg.val]
                        refine ⟨st1, vr, _, hwf1,
                          arfReads_of_arfAt (by rw [hdmEq]; framecalc using hm3),
                          by obtain ⟨_, _, _, ha⟩ := arbCtxPtrs_to_acbCtx
                               (by framecalc using hm3 : (ArbCtxPtrs ctx pool st1 _ _ ⋆ _) m3)
                             unfold AcbCtxPtrs at ha; rw [hmwEq]; framecalc using ha,
                          fun vm1 m4 hle1 _ hm4 => ?_⟩
                        dsimp only; wp_unfold
                        obtain ⟨m1m, m1e, hw1, hv1, hl10, hl11⟩ := magAt_load_pair
                          (by framecalc using hm4 : (MagAt (mw + 16#64) vm1 ⋆ _) m4)
                        obtain ⟨em, ee, hwe, hve, hle0, hle1'⟩ := magAt_load_pair
                          (by framecalc using hm4 : (MagAt mw er ⋆ _) m4)
                        refine wp_call_spec hMagAdd ?_; dsimp only [vals, Arg.val]
                        refine ⟨m1m, m1e, em, ee, _, hl10, hl11, hle0, hle1', hw1, hwe,
                          magAt_to_slot_sepQ (by framecalc using hm4 :
                            (MagAt (mw + 16#64) vm1 ⋆ _) m4),
                          fun vm2 m5 hle2 hm5 => ?_⟩
                        dsimp only; wp_unfold
                        have hRejoinSep : ∀ {F : Mem 64 → Prop} {m' : Mem 64},
                            (ArfAt st1 scrPtr vr ⋆
                              ArfBinRest st1 scrPtr innerPtr outerPtr (.finite bi.mid)
                                (.finite bo.mid) ⋆ Rmag ⋆ F) m' →
                            MagReads m' (innerPtr + 24#64) (some bi.rad) ∧
                            MagReads m' (outerPtr + 24#64) (some bo.rad) ∧
                            (ArfAt st1 scrPtr vr ⋆
                              ArbCmpPair st1 outerPtr innerPtr (.ball bo) (.ball bi) ⋆ R ⋆ F) m' :=
                                by
                          intro F m' h'
                          obtain ⟨ma, mb, rfl, hd', ha', hb'⟩ := sep_iff.mp
                            (by framecalc using h' :
                              ((ArfAt st1 scrPtr vr ⋆
                                ArfBinRest st1 scrPtr innerPtr outerPtr (.finite bi.mid)
                                  (.finite bo.mid) ⋆ Rmag) ⋆ F) m')
                          obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, h3⟩ := hRejoinArbA st1 vr ma hExt1 ha'
                          refine ⟨⟨R1 ⋆ F, by
                              have h0 := sep_iff.mpr ⟨ma, mb, rfl, hd', h1, hb'⟩
                              framecalc using h0⟩,
                            ⟨R2 ⋆ F, by
                              have h0 := sep_iff.mpr ⟨ma, mb, rfl, hd', h2, hb'⟩
                              framecalc using h0⟩,
                            by
                              have h0 := sep_iff.mpr ⟨ma, mb, rfl, hd', h3, hb'⟩
                              framecalc using h0⟩
                        obtain ⟨hReadIn5, _, _⟩ := hRejoinSep
                          (F := MagAt (mw + 16#64) vm2 ⋆ MagAt mw er ⋆ BiPool.At pool st1 ⋆
                            cell64 ctx pool ⋆ cell64 (ctx + 8#64) (scrPtr + 56#64) ⋆
                            cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 56)) ⋆
                            region (scrPtr + 56#64) (scrCap - 56)) (m' := m5)
                          (by rw [hdmEq] at hm5; framecalc using hm5)
                        obtain ⟨m2m, m2e, hw2, hv2, hl20, hl21⟩ := magAt_load_pair
                          (by framecalc using hm5 : (MagAt (mw + 16#64) vm2 ⋆ _) m5)
                        obtain ⟨im, ie, hwi, hvi, hli0, hli1⟩ := magReads_load_pair hReadIn5
                        refine wp_call_spec hMagAdd ?_; dsimp only [vals, Arg.val]
                        refine ⟨m2m, m2e, im, ie, _, hl20, hl21, hli0, hli1, hw2, hwi,
                          magAt_to_slot_sepQ (by framecalc using hm5 :
                            (MagAt (mw + 16#64) vm2 ⋆ _) m5),
                          fun vm3 m6 hle3 hm6 => ?_⟩
                        dsimp only
                        obtain ⟨_, hReadOut6, hm6rest⟩ := hRejoinSep
                          (F := MagAt (mw + 16#64) vm3 ⋆ MagAt mw er ⋆ BiPool.At pool st1 ⋆
                            cell64 ctx pool ⋆ cell64 (ctx + 8#64) (scrPtr + 56#64) ⋆
                            cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 56)) ⋆
                            region (scrPtr + 56#64) (scrCap - 56)) (m' := m6)
                          (by rw [hdmEq] at hm6; framecalc using hm6)
                        obtain ⟨m3m, m3e, hw3, hv3, hl30, hl31⟩ := magAt_load_pair
                          (by framecalc using hm6 : (MagAt (mw + 16#64) vm3 ⋆ _) m6)
                        obtain ⟨om, oe, hwo, hvo, hlo0, hlo1⟩ := magReads_load_pair hReadOut6
                        refine wp_join_group (fun xs mJ => JoinInv xs.1 mJ)
                          (fun _ xs mJ hInv => by wp_unfold; exact hJ xs.1 mJ hInv) (fun J2 hJ2 =>
                            ?_)
                        wp_unfold
                        refine wp_call_spec hMagCmp ?_; dsimp only [vals, Arg.val]
                        refine ⟨m3m, m3e, om, oe, hl30, hl31, hlo0, hlo1, hw3, hwo, ?_⟩
                        dsimp only
                        have hreg56 : (ArbCtxPtrs ctx pool st1 (scrPtr + 56#64) (scrCap - 56) ⋆
                            region scrPtr 56 ⋆
                              ArbCmpPair st1 outerPtr innerPtr (.ball bo) (.ball bi) ⋆ R) m6 := by
                          have hr := collapse_arf_two_mag (p := scrPtr)
                            (R := ArbCmpPair st1 outerPtr innerPtr (.ball bo) (.ball bi) ⋆ R ⋆
                              BiPool.At pool st1 ⋆ cell64 ctx pool ⋆
                              cell64 (ctx + 8#64) (scrPtr + 56#64) ⋆
                              cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 56)) ⋆
                              region (scrPtr + 56#64) (scrCap - 56)) (m := m6)
                            (by rw [hmwEq] at hm6rest
                                have h0 :=
                                  arfAt_to_slot_sepQ (by framecalc using hm6rest :
                                    (ArfAt st1 scrPtr vr ⋆ _) m6)
                                have h1 :=
                                  magAt_to_slot_sepQ (by framecalc using h0 :
                                    (MagAt (scrPtr + 24#64) er ⋆ _) m6)
                                have h2 :=
                                  magAt_to_slot_sepQ (by framecalc using h1 :
                                    (MagAt (scrPtr + 24#64 + 16#64) vm3 ⋆ _) m6)
                                rw [show scrPtr + 24#64 + 16#64 = scrPtr + 40#64 by
                                  rw [BitVec.add_assoc]; rfl] at h2
                                framecalc using h2)
                          have ha := acbCtxPtrs_to_arbCtx (m := m6)
                            (R :=
                              region scrPtr 56 ⋆
                                ArbCmpPair st1 outerPtr innerPtr (.ball bo) (.ball bi) ⋆ R)
                            hsub2.1 hsub2.2.1 hsub2.2.2
                            (by unfold AcbCtxPtrs; framecalc using hr)
                          rw [← sep_assoc, ← sep_assoc] at ha; exact ha
                        fbranch hleCmp hgtCmp
                        · wp_unfold;
                          refine hJ2 (1#64, ()) m6 ⟨st1, 56, Or.inr rfl, hwf1, hExt1, h56Le,
                            fun _ r hr => ?_, hreg56⟩
                          cases hv3m : vm3 with
                          | none =>
                              rw [hv3m] at hv3; rw [hv3, hvo] at hleCmp; simp [magCmpVal] at hleCmp
                          | some v3 =>
                            have hv3le : v3 ≤ bo.rad := by
                              rw [hv3m] at hv3; rw [hv3, hvo] at hleCmp
                              exact q_magCmpVal_sle0_le (BitVec.sle_iff_toInt_le.mpr hleCmp)
                            rw [hv3m, hv2, hvi] at hle3
                            obtain ⟨v2, _, hv2eq, hbiEq, hle3'⟩ := magAddOpt_some_le hle3
                            rw [hv2eq, hv1, hve] at hle2
                            obtain ⟨v1, erv, hv1eq, herEq, hle2'⟩ := magAddOpt_some_le hle2
                            rw [hv1eq] at hle1
                            cases vr with
                            | finite dmv =>
                              have hdmv : dmv.abs ≤ v1 := by
                                simpa [ArfVal.absMagOpt, magLe] using hle1
                              rw [herEq] at hcov0; cases hbiEq
                              exact qqbar_arb_contains_sound hcov0 (by grind) hv3le r hr
                            | posInf | negInf | nan => simp [ArfVal.absMagOpt, magLe] at hle1
                        · wp_unfold;
                          exact hJ2 (0#64, ()) m6 ⟨st1, 56, Or.inl rfl, hwf1, hExt1, h56Le,
                            fun h => absurd h (by decide), hreg56⟩
                      · cases hbadSub
                    · subst h0; dsimp only; fbranch hbadSub hokSub
                      · exact absurd hbadSub (by decide)
                      · wp_unfold
                        have hm3rest :
                          (ArfSlot scrPtr ⋆ ArbCmpPair st1 outerPtr innerPtr (.ball bo) (.ball bi) ⋆
                            R ⋆
                            (ArbCtxPtrs ctx pool st1 (scrPtr + 56#64) (scrCap - 56) ⋆
                             MagSlot mw ⋆ MagSlot (scrPtr + 24#64 + 16#64))) m3 := by
                          obtain ⟨ma, mb, rfl, hd', ha', hb'⟩ := sep_iff.mp
                            (by rw [hdmEq] at hm3; framecalc using hm3 :
                              ((ArfSlot scrPtr ⋆
                                ArfBinRest st1 scrPtr innerPtr outerPtr (.finite bi.mid)
                                  (.finite bo.mid) ⋆ Rmag) ⋆
                               (ArbCtxPtrs ctx pool st1 (scrPtr + 56#64) (scrCap - 56) ⋆
                                MagSlot mw ⋆ MagSlot (scrPtr + 24#64 + 16#64))) m3)
                          have h0 :=
                            sep_iff.mpr ⟨ma, mb, rfl, hd', hRejoinFailA st1 ma hExt1 ha', hb'⟩
                          framecalc using h0
                        rw [hmwEq, show scrPtr + 24#64 + 16#64 = scrPtr + 40#64 by
                          rw [BitVec.add_assoc]; rfl] at hm3rest
                        have hreg56 := collapse_arf_two_mag
                          (by framecalc using hm3rest :
                            (ArfSlot scrPtr ⋆ MagSlot (scrPtr + 24#64) ⋆ MagSlot (scrPtr + 40#64) ⋆
                              _) m3)
                        exact hJ 0#64 m3 ⟨st1, 56, Or.inl rfl, hwf1, hExt1, h56Le,
                          fun h => absurd h (by decide), by framecalc using hreg56⟩
                · rcases hmwRes with ⟨_, hm2⟩ | ⟨_, hne, _⟩
                  · wp_unfold
                    exact hJ 0#64 m2 ⟨st, 24, Or.inl rfl, hwf, PoolState.Extends.refl st, h24Le,
                      fun h => absurd h (by decide), by
                        have h0 := acbCtxPtrs_to_arbCtx (m := m2) hsub1.1 hsub1.2.1 hsub1.2.2
                          (by unfold AcbCtxPtrs; framecalc using hm2 :
                            (AcbCtxPtrs ctx pool st (scrPtr + 24#64) (scrCap - 24) ⋆ _) m2)
                        framecalc using h0⟩
                  · exact absurd hmwZ hne
              · exact absurd hdmZ hdmNe

theorem qqbar_acb_contains_wp (Γ : Env)
    (hArbCon : Γ.Has "qqbar_arb_contains" qqbarArbContainsSpec) :
    ∀ xs m Q X, qqbarAcbContainsSpec xs m Q X → Func.wp Γ qqbar_acb_contains.body xs m Q X := by
  rintro ⟨ctx, outPtr, inPtr, ⟨⟩⟩ m Q X ⟨pool, scrPtr, scrCap, st, vOut, vIn, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, qqbar_acb_contains, qqbar_acb_contains_body]
  fjoin_vars (inv := fun rc mJ =>
    ∃ stJ : PoolState,
      (rc = 0#64 ∨ rc = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
      (rc = 1#64 → ∀ w : CComplex, vIn.contains w → vOut.contains w) ∧
      (ArbCtxPtrs ctx pool stJ scrPtr scrCap ⋆ AcbAt stJ outPtr vOut ⋆
        AcbAt stJ inPtr vIn ⋆ R) mJ)
  · rintro ⟨stJ, hr01, hwfJ, hExtJ, hSnd, hmJ⟩; wp_unfold
    exact hQ _ stJ mJ hr01 hwfJ hExtJ hSnd hmJ
  · have h1 := q_acbAt_unpack (by framecalc using hm : (AcbAt st outPtr vOut ⋆ _) m)
    have h2 := q_acbAt_unpack (by framecalc using h1 : (AcbAt st inPtr vIn ⋆ _) m)
    have hneO : outPtr ≠ inPtr := by
      intro heq; subst heq
      obtain ⟨_, _, _, ha1⟩ :=
        q_arbAt_unpack (by framecalc using h2 : (ArbAt st outPtr vOut.1 ⋆ _) m)
      obtain ⟨_, _, _, ha2⟩ :=
        q_arbAt_unpack (by framecalc using ha1 : (ArbAt st outPtr vIn.1 ⋆ _) m)
      obtain ⟨_, _, _, _, hf1⟩ := arfAt_unpack (by framecalc using ha2 : (ArfAt st outPtr _ ⋆ _) m)
      obtain ⟨_, _, _, _, hf2⟩ :=
        arfAt_unpack (by framecalc using hf1 : (ArfAt st outPtr _ ⋆ (cell64 outPtr _ ⋆ _)) m)
      exact cell64_sep_ne (by framecalc using hf2 : (cell64 outPtr _ ⋆ cell64 outPtr _ ⋆ _) m) rfl
    have hneI : outPtr + 40#64 ≠ inPtr + 40#64 := fun h => hneO (by grind)
    refine wp_call_spec hArbCon ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scrPtr, scrCap, st, vOut.1, vIn.1,
      ArbAt st (outPtr + 40#64) vOut.2 ⋆ ArbAt st (inPtr + 40#64) vIn.2 ⋆ R, hwf,
      by have hp := q_arbCmpPair_of_disj (by framecalc using h2 : (ArbAt st outPtr vOut.1 ⋆
           ArbAt st inPtr vIn.1 ⋆ (ArbCtxPtrs ctx pool st scrPtr scrCap ⋆
           ArbAt st (outPtr + 40#64) vOut.2 ⋆ ArbAt st (inPtr + 40#64) vIn.2 ⋆ R)) m)
         framecalc using hp, fun rc1 st1 m1 hrc101 hwf1 hExt1 hCon1 hm1 => ?_⟩
    dsimp only; fbranch h1nz h1z
    · have hm1' :=
        q_arbCmpPair_to_disj hneO (by framecalc using hm1 :
          (ArbCmpPair st1 outPtr inPtr vOut.1 vIn.1 ⋆ _) m1)
      have hm1a :=
        sep_mono (P' := ArbAt st1 (outPtr + 40#64) vOut.2) (fun _ h => q_arbAt_mono hExt1 h)
        (by framecalc using hm1' : (ArbAt st (outPtr + 40#64) vOut.2 ⋆ _) m1)
      have hm1b :=
        sep_mono (P' := ArbAt st1 (inPtr + 40#64) vIn.2) (fun _ h => q_arbAt_mono hExt1 h)
        (by framecalc using hm1a : (ArbAt st (inPtr + 40#64) vIn.2 ⋆ _) m1)
      wp_unfold
      refine wp_call_spec hArbCon ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scrPtr, scrCap, st1, vOut.2, vIn.2,
        ArbAt st1 outPtr vOut.1 ⋆ ArbAt st1 inPtr vIn.1 ⋆ R, hwf1,
        by have hp :=
          q_arbCmpPair_of_disj (by framecalc using hm1b : (ArbAt st1 (outPtr + 40#64) vOut.2 ⋆
             ArbAt st1 (inPtr + 40#64) vIn.2 ⋆ (ArbCtxPtrs ctx pool st1 scrPtr scrCap ⋆
             ArbAt st1 outPtr vOut.1 ⋆ ArbAt st1 inPtr vIn.1 ⋆ R)) m1)
           framecalc using hp, fun rc2 st2 m2 hrc201 hwf2 hExt2 hCon2 hm2 => ?_⟩
      dsimp only
      have hm2' :=
        q_arbCmpPair_to_disj hneI (by framecalc using hm2 :
          (ArbCmpPair st2 (outPtr + 40#64) (inPtr + 40#64) vOut.2 vIn.2 ⋆ _) m2)
      have hm2a := sep_mono (P' := ArbAt st2 outPtr vOut.1) (fun _ h => q_arbAt_mono hExt2 h)
        (by framecalc using hm2' : (ArbAt st1 outPtr vOut.1 ⋆ _) m2)
      have hm2b := sep_mono (P' := ArbAt st2 inPtr vIn.1) (fun _ h => q_arbAt_mono hExt2 h)
        (by framecalc using hm2a : (ArbAt st1 inPtr vIn.1 ⋆ _) m2)
      have hp1 := q_acbAt_pack (by framecalc using hm2b : (ArbAt st2 outPtr vOut.1 ⋆
        ArbAt st2 (outPtr + 40#64) vOut.2 ⋆ _) m2)
      have hp2 := q_acbAt_pack (by framecalc using hp1 : (ArbAt st2 inPtr vIn.1 ⋆
        ArbAt st2 (inPtr + 40#64) vIn.2 ⋆ _) m2)
      fbranch h2nz h2z
      · wp_unfold
        have hrc1 : rc1 = 1#64 := by rcases hrc101 with h | h; exact absurd h h1nz; exact h
        have hrc2 : rc2 = 1#64 := by rcases hrc201 with h | h; exact absurd h h2nz; exact h
        exact hJ 1#64 m2 ⟨st2, Or.inr rfl, hwf2, PoolState.Extends.trans hExt1 hExt2,
          fun _ w hw => ⟨hCon1 hrc1 w.1 hw.1, hCon2 hrc2 w.2 hw.2⟩, by framecalc using hp2⟩
      · wp_unfold
        exact hJ 0#64 m2 ⟨st2, Or.inl rfl, hwf2, PoolState.Extends.trans hExt1 hExt2,
          fun h => absurd h (by decide), by framecalc using hp2⟩
    · have hm1' :=
        q_arbCmpPair_to_disj hneO (by framecalc using hm1 :
          (ArbCmpPair st1 outPtr inPtr vOut.1 vIn.1 ⋆ _) m1)
      have hm1a :=
        sep_mono (P' := ArbAt st1 (outPtr + 40#64) vOut.2) (fun _ h => q_arbAt_mono hExt1 h)
        (by framecalc using hm1' : (ArbAt st (outPtr + 40#64) vOut.2 ⋆ _) m1)
      have hm1b :=
        sep_mono (P' := ArbAt st1 (inPtr + 40#64) vIn.2) (fun _ h => q_arbAt_mono hExt1 h)
        (by framecalc using hm1a : (ArbAt st (inPtr + 40#64) vIn.2 ⋆ _) m1)
      have hp1 := q_acbAt_pack (by framecalc using hm1b : (ArbAt st1 outPtr vOut.1 ⋆
        ArbAt st1 (outPtr + 40#64) vOut.2 ⋆ _) m1)
      have hp2 := q_acbAt_pack (by framecalc using hp1 : (ArbAt st1 inPtr vIn.1 ⋆
        ArbAt st1 (inPtr + 40#64) vIn.2 ⋆ _) m1)
      wp_unfold
      exact hJ 0#64 m1 ⟨st1, Or.inl rfl, hwf1, hExt1, fun h => absurd h (by decide), by
        framecalc using hp2⟩


end

end LeanQbe.T.Examples.Flint.Proofs
