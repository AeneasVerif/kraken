/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Qqbar
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarAuxMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarHeap
public import LeanQbe.T.Examples.Flint.Proofs.QqbarCore
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Examples.Flint.Proofs.QqbarGeomBody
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
# FrameCalc WP Proofs for FLINT `qqbar` Hull & Intersection Geometry (`11`–`14`)
(`Proofs/QqbarGeom.lean`)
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

public section
theorem qqbar_arb_hull_wp (Γ : Env)
    (hArbFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hArbIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hArfAdd : Γ.Has "arf_add_err" arfAddErrOomSpec)
    (hArfSub : Γ.Has "arf_sub_err" arfSubErrOomSpec)
    (hArfGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hMagMul2 : Γ.Has "mag_mul_2exp_si" magMul2ExpSiSpec)
    (hMagMax : Γ.Has "mag_max" magMaxSpec)
    (hArfSet : Γ.Has "arf_set" arfSetAliasSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hArbMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiPointSpec)
    (hMagSet : Γ.Has "mag_set" magSetSpec) :
    ∀ xs m Q X, qqbarArbHullSpec xs m Q X → Func.wp Γ qqbar_arb_hull.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, yPtr, prec, ⟨⟩⟩ m Q X
    ⟨pool, scrPtr, scrCap, st, vx, vy, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, qqbar_arb_hull, qqbar_arb_hull_body]
  refine wp_join_group (fun _ mJ => m = mJ) (fun _ _ mJ hmEq => by
    subst hmEq
    refine wp_call_spec hArbIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx pool st scrPtr scrCap ⋆ ArbAt st xPtr vx ⋆ ArbAt st yPtr vy ⋆ R,
      hwf, by framecalc using hm, fun m1 hm1 => by
        dsimp only; wp_unfold
        exact (hQ 1#64 st .indet m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
          (fun _ _ => trivial) (fun _ _ => trivial) (by framecalc using hm1)⟩)
    (fun J hJ => ?_)
  refine wp_call_spec hArbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vx, hwf, q_arbReads_of_arbAt (by framecalc using hm), ?_⟩
  dsimp only; fbranch hxInf hxFin
  · wp_unfold; exact hJ () m rfl
  refine wp_call_spec hArbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vy, hwf, q_arbReads_of_arbAt (by framecalc using hm), ?_⟩
  dsimp only; fbranch hyInf hyFin
  · wp_unfold; exact hJ () m rfl
  cases hvx : vx with
  | indet => simp [hvx, ArbVal.isFinite] at hxFin
  | ball bx =>
  cases hvy : vy with
  | indet => simp [hvy, ArbVal.isFinite] at hyFin
  | ball by_ =>
  have hmB : (ArbCtxPtrs ctx pool st scrPtr scrCap ⋆
      (ArbSlot resPtr ⋆ ArbAt st xPtr (.ball bx) ⋆ ArbAt st yPtr (.ball by_) ⋆ R)) m := by
    rw [hvx, hvy] at hm; framecalc using hm
  obtain ⟨hcap58, hscrPos, hscrFit, hctxA⟩ := arbCtxPtrs_to_acbCtx hmB
  have hldScr := arbCtxPtrs_load_scr hmB
  have hldCap := arbCtxPtrs_load_cap hmB
  wp_unfold; refine ⟨scrPtr, hldScr, BitVec.ofNat 64 scrCap, hldCap, ?_⟩
  let JoinInv := HullJoinInv ctx pool resPtr xPtr yPtr scrPtr scrCap st bx by_ R
  have hJoinBody := hull_join_body hcap58 hscrPos hscrFit hvx hvy hQ
  refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr, scrCap,
    BiPool.At pool st ⋆ ArbSlot resPtr ⋆ ArbAt st xPtr (.ball bx) ⋆
      ArbAt st yPtr (.ball by_) ⋆ R, hcap58, hscrPos, hscrFit,
    by unfold AcbCtxPtrs at hctxA; framecalc using hctxA, fun aw m1 hawRes => ?_⟩
  dsimp only; wp_unfold
  rcases hawRes with ⟨rfl, hm1⟩ | ⟨hawEq, hawNe, h48Le, hm1⟩
  · refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scrPtr, scrCap,
      BiPool.At pool st ⋆ ArbSlot resPtr ⋆ ArbAt st xPtr (.ball bx) ⋆
        ArbAt st yPtr (.ball by_) ⋆ R, hcap58, hscrPos, hscrFit, by framecalc using hm1,
      fun mw m2 hmwRes => ?_⟩
    dsimp only
    fjoin_vars (inv := JoinInv)
    · intro hInv; wp_unfold; exact hJoinBody _ _ hInv
    wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
    rcases hmwRes with ⟨_, hm2⟩ | ⟨_, _, h64Le, hm2⟩
    · exact hJ 0#64 m2 (hull_mw_oom0_pack hcap58 hscrPos hscrFit hwf
        (by unfold AcbCtxPtrs; framecalc using hm2))
    · have h64Al :
        (((if (4 * 16 : BitVec 64).toNat = 0 then 8 else (4 * 16 : BitVec 64).toNat) + 7) / 8) * 8 =
          64 := by decide
      rw [h64Al] at h64Le hm2
      exact hJ 0#64 m2 (hull_mw_oom_sub_pack hcap58 hscrPos hscrFit hwf h64Le
        (by unfold AcbCtxPtrs; framecalc using hm2))
  have h48Al :
    (((if (2 * 24 : BitVec 64).toNat = 0 then 8 else (2 * 24 : BitVec 64).toNat) + 7) / 8) * 8 =
      48 := by decide
  rw [h48Al] at h48Le hm1
  have hsub1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h48Le
  refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr + 48#64, scrCap - 48,
    region scrPtr 48 ⋆ BiPool.At pool st ⋆ ArbSlot resPtr ⋆
      ArbAt st xPtr (.ball bx) ⋆ ArbAt st yPtr (.ball by_) ⋆ R,
    hsub1.1, hsub1.2.1, hsub1.2.2, by framecalc using hm1, fun mw m2 hmwRes => ?_⟩
  dsimp only
  fjoin_vars (inv := JoinInv)
  · intro hInv; wp_unfold; exact hJoinBody _ _ hInv
  fbranch hawNz hawZ; rotate_left 1
  · exact absurd hawZ hawNe
  fbranch hmwNz hmwZ; rotate_left 1
  · rcases hmwRes with ⟨_, hm2⟩ | ⟨_, hne, _⟩
    · wp_unfold
      exact hJ 0#64 m2 (hull_mw_oom_sub_pack hcap58 hscrPos hscrFit hwf h48Le
        (by unfold AcbCtxPtrs; framecalc using hm2))
    · exact absurd hmwZ hne
  rcases hmwRes with ⟨hmw0, _⟩ | ⟨hmwEq, _, h64Le, hm2⟩
  · exact absurd hmw0 hmwNz
  have h64Al :
    (((if (4 * 16 : BitVec 64).toNat = 0 then 8 else (4 * 16 : BitVec 64).toNat) + 7) / 8) * 8 =
      64 := by decide
  rw [h64Al] at h64Le hm2
  have h112Le : 112 ≤ scrCap := by omega
  have hsub2 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h112Le
  rw [show scrPtr + 48#64 + 64#64 = scrPtr + 112#64 by rw [BitVec.add_assoc]; rfl,
      show scrCap - 48 - 64 = scrCap - 112 by omega] at hm2
  have hcarved := region_carve_hull_frame
    (by framecalc using hm2 : (region scrPtr 48 ⋆ region (scrPtr + 48#64) 64 ⋆ _) m2)
  obtain ⟨_, _, ⟨rfl, rfl⟩, hxU⟩ := q_arbAt_unpack
    (by framecalc using hcarved : (ArbAt st xPtr (.ball bx) ⋆ _) m2)
  obtain ⟨_, _, ⟨rfl, rfl⟩, hyU⟩ := q_arbAt_unpack
    (by framecalc using hxU : (ArbAt st yPtr (.ball by_) ⋆ _) m2)
  have hneXY := arf_ne_arf_arf (by framecalc using hyU :
    (ArfAt st xPtr (.finite bx.mid) ⋆ ArfAt st yPtr (.finite by_.mid) ⋆ _) m2)
  have hneA0X := arf_ne_slot_arf (by framecalc using hyU :
    (ArfSlot scrPtr ⋆ ArfAt st xPtr (.finite bx.mid) ⋆ _) m2)
  have hneA0Y := arf_ne_slot_arf (by framecalc using hyU :
    (ArfSlot scrPtr ⋆ ArfAt st yPtr (.finite by_.mid) ⋆ _) m2)
  have hneA1X := arf_ne_slot_arf (by framecalc using hyU :
    (ArfSlot (scrPtr + 24#64) ⋆ ArfAt st xPtr (.finite bx.mid) ⋆ _) m2)
  have hneA1Y := arf_ne_slot_arf (by framecalc using hyU :
    (ArfSlot (scrPtr + 24#64) ⋆ ArfAt st yPtr (.finite by_.mid) ⋆ _) m2)
  have hneRA0 := arf_ne_arbSlot_arfSlot (by framecalc using hyU :
    (ArbSlot resPtr ⋆ ArfSlot scrPtr ⋆ _) m2)
  have ha1 : aw + BitVec.signExtend 64 (1 : BitVec 32) * 24 = scrPtr + 24#64 := by
    rw [hawEq, show BitVec.signExtend 64 (1 : BitVec 32) * 24 = 24#64 by decide]
  have hm1p : mw + BitVec.signExtend 64 (1 : BitVec 32) * 16 = scrPtr + 64#64 := by
    rw [hmwEq, show BitVec.signExtend 64 (1 : BitVec 32) * 16 = 16#64 by
      decide, BitVec.add_assoc]; rfl
  have hm2p : mw + BitVec.signExtend 64 (2 : BitVec 32) * 16 = scrPtr + 80#64 := by
    rw [hmwEq, show BitVec.signExtend 64 (2 : BitVec 32) * 16 = 32#64 by
      decide, BitVec.add_assoc]; rfl
  have hm3p : mw + BitVec.signExtend 64 (3 : BitVec 32) * 16 = scrPtr + 96#64 := by
    rw [hmwEq, show BitVec.signExtend 64 (3 : BitVec 32) * 16 = 48#64 by
      decide, BitVec.add_assoc]; rfl
  have hyUctx := acbCtxPtrs_to_arbCtx (m := m2) hsub2.1 hsub2.2.1 hsub2.2.2
    (by unfold AcbCtxPtrs; framecalc using hyU :
      (AcbCtxPtrs ctx pool st (scrPtr + 112#64) (scrCap - 112) ⋆ _) m2)
  subst aw; subst hmwEq; wp_unfold
  refine intersect_arf_add_wp hArfAdd hwf rfl rfl ⟨hneA0X, hneA0Y, hneXY⟩
    (by framecalc using hyUctx) (fun rc1 st1 sm es m3 hwf1 hExt1 hOk1 hF1 => ?_)
  dsimp only; fbranch hok1 hbad1; rotate_left 1
  · wp_unfold; have h := hF1 hbad1
    exact hJ 0#64 m3 (hull_arf_fail1_pack h112Le hwf1 hExt1 (by framecalc using h))
  obtain ⟨hSum0, hm3⟩ := hOk1 hok1
  wp_unfold; rw [ha1, hm1p]
  refine intersect_arf_sub_wp hArfSub hwf1 rfl rfl ⟨hneA1X, hneA1Y, hneXY⟩
    (by framecalc using hm3) (fun rc2 st2 dm ed m4 hwf2 hExt2 hOk2 hF2 => ?_)
  dsimp only; fbranch hok2 hbad2; rotate_left 1
  · wp_unfold; have h := hF2 hbad2
    exact hJ 0#64 m4 (hull_arf_fail2_pack h112Le hwf2 (PoolState.Extends.trans hExt1 hExt2) hExt2
      (by framecalc using h))
  obtain ⟨hDiff0, hm4⟩ := hOk2 hok2
  have hExt12 := PoolState.Extends.trans hExt1 hExt2
  have hldP : loadVal m4 i64 ctx = some pool :=
    arbCtxPtrs_load_pool (by framecalc using hm4 : (ArbCtxPtrs ctx pool st2 _ _ ⋆ _) m4)
  wp_unfold; refine ⟨pool, hldP, ?_⟩
  refine wp_call_spec hArfGetMag ?_; dsimp only [vals, Arg.val]
  refine ⟨st2, dm, _, hwf2, arfReads_of_arfAt (by rw [ha1]; framecalc using hm4),
    by obtain ⟨_, _, _, ha⟩ := arbCtxPtrs_to_acbCtx
         (by framecalc using hm4 : (ArbCtxPtrs ctx pool st2 _ _ ⋆ _) m4)
       unfold AcbCtxPtrs at ha; rw [hm2p]; framecalc using ha,
    fun v1 m5 hv1 _ hm5 => ?_⟩
  wp_unfold; rw [hm2p, hm1p]
  refine intersect_mag_add_self_wp hMagAdd (by framecalc using hm5) (fun v2 m6 hv2 hm6 => ?_)
  wp_unfold; rw [hm2p]
  refine intersect_mag_mul2_wp hMagMul2 (by framecalc using hm6) (fun v3 m7 hv3 hm7 => ?_)
  wp_unfold
  refine intersect_mag_mul2_wp hMagMul2 (by framecalc using hm7) (fun es2 m8 hes2 hm8 => ?_)
  wp_unfold; rw [hm3p]
  refine intersect_mag_max_wp hMagMax (by framecalc using hm8) (fun m0 m9 hm0x hm0y hm9 => ?_)
  wp_unfold; rw [hm3p, hm2p]
  refine intersect_mag_add_self_wp hMagAdd (by framecalc using hm9) (fun m1v m10 hm1 hm10 => ?_)
  wp_unfold; rw [hm3p]
  refine intersect_mag_add_self_wp hMagAdd (by framecalc using hm10) (fun m2v m11 hm2 hm11 => ?_)
  have hresU := q_arbSlot_unpack (by framecalc using hm11 : (ArbSlot resPtr ⋆ _) m11)
  refine wp_call_spec hArfSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st2, sm, _, hwf2, by
    unfold ArfUnaryPre; simp only [hneRA0, ↓reduceIte]
    have hsm2 := sep_mono (P' := ArfAt st2 scrPtr sm) (fun _ h => ArfAt.mono hExt2 h)
      (by framecalc using hresU : (ArfAt st1 scrPtr sm ⋆ _) m11)
    framecalc using hsm2, fun m12 hm12 => ?_⟩
  unfold ArfUnaryRest at hm12; simp only [hneRA0, ↓reduceIte] at hm12
  wp_unfold; refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
  refine ⟨_, by framecalc using hm12, fun m13 hm13 => ?_⟩
  wp_unfold
  let vRes0 : ArbVal := match (generalizing := false) sm with
    | .finite q => .ball (RatBall.point q) | _ => .indet
  have hrel0 : match vRes0 with
      | .ball b => sm = .finite b.mid ∧ some (0 : Rat) = some b.rad
      | .indet => (∀ q, sm ≠ .finite q) ∨ some (0 : Rat) = none := by
    cases sm with | finite _ => exact ⟨rfl, rfl⟩ | posInf | negInf
      | nan => exact Or.inl (fun _ h => by cases h)
  have hm13p := q_arbAt_pack (v := vRes0) hrel0
    (by framecalc using hm13 : (ArfAt st2 resPtr sm ⋆ MagAt (resPtr + 24#64) (some 0) ⋆ _) m13)
  refine wp_call_spec hArbMul2 ?_; dsimp only [vals, Arg.val]
  refine ⟨st2, vRes0, _, hwf2, by unfold ArbUnaryPre; simp only [↓reduceIte]; framecalc using hm13p,
    fun vRes1 m14 _ hMulFin hMulMid hm14 => ?_⟩
  unfold ArbUnaryRest at hm14; simp only [↓reduceIte] at hm14
  let PostIf1Inv : Mem 64 → Prop := fun mA =>
    ∃ vA : ArbVal,
      (∀ br2 : RatBall, vA = .ball br2 →
        (∀ r : CReal, CReal.inBall r bx → CReal.inBall r br2) ∧
        (∀ r : CReal, CReal.inBall r by_ → CReal.inBall r br2)) ∧
      (ArbCtxPtrs ctx pool st2 (scrPtr + 112#64) (scrCap - 112) ⋆ ArbAt st2 resPtr vA ⋆
       ArfAt st2 scrPtr sm ⋆ ArfAt st2 (scrPtr + 24#64) dm ⋆
       MagAt (scrPtr + 48#64) es2 ⋆ MagAt (scrPtr + 64#64) ed ⋆
       MagAt (scrPtr + 80#64) v3 ⋆ MagAt (scrPtr + 96#64) m2v ⋆
       ArfAt st2 xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆
       ArfAt st2 yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆ R) mA
  refine wp_join_group (fun _ mA => PostIf1Inv mA) (fun _ _ mA ⟨vA, hSndA, hmA⟩ => by
    let PostIf2Inv : Mem 64 → Prop := fun mB =>
      ∃ vB : ArbVal,
        (∀ r : CReal, CReal.inBall r bx → vB.contains r) ∧
        (∀ r : CReal, CReal.inBall r by_ → vB.contains r) ∧
        (ArbCtxPtrs ctx pool st2 (scrPtr + 112#64) (scrCap - 112) ⋆ ArbAt st2 resPtr vB ⋆
         ArfAt st2 scrPtr sm ⋆ ArfAt st2 (scrPtr + 24#64) dm ⋆
         MagAt (scrPtr + 48#64) es2 ⋆ MagAt (scrPtr + 64#64) ed ⋆
         MagAt (scrPtr + 80#64) v3 ⋆ MagAt (scrPtr + 96#64) m2v ⋆
         ArfAt st2 xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆
         ArfAt st2 yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆ R) mB
    refine wp_join_group (fun _ mB => PostIf2Inv mB) (fun _ _ mB ⟨vB, hbxB, hbyB, hmB⟩ => by
      wp_unfold;
      exact hJ 1#64 mB (hull_post_collapse h112Le hwf2 hExt12 hbxB hbyB (by framecalc using hmB)))
      (fun J2 hJ2 => ?_)
    refine wp_call_spec hArbFin ?_; dsimp only [vals, Arg.val]
    refine ⟨st2, vA, hwf2, q_arbReads_of_arbAt (by framecalc using hmA), ?_⟩
    dsimp only; fbranch hInf2 hFin2
    · refine wp_call_spec hArbIndet ?_; dsimp only [vals, Arg.val]
      refine ⟨st2, _, hwf2,
        q_arbAt_to_slot_sep (by framecalc using hmA : (ArbAt st2 resPtr vA ⋆ _) mA),
        fun mB hmB => by
          wp_unfold;
          exact hJ2 () mB ⟨.indet, fun _ _ => trivial, fun _ _ => trivial, by framecalc using hmB⟩⟩
    wp_unfold; cases hvAb : vA with
    | indet => simp [hvAb, ArbVal.isFinite] at hFin2
    | ball br2 =>
      have hS := hSndA br2 hvAb
      exact hJ2 () mA ⟨.ball br2, hS.1, hS.2, by rw [hvAb] at hmA; framecalc using hmA⟩)
    (fun J1 hJ1 => ?_)
  refine wp_call_spec hArbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st2, vRes1, hwf2, q_arbReads_of_arbAt (by framecalc using hm14), ?_⟩
  dsimp only; fbranch hFin1 hInf1; rotate_left 1
  · wp_unfold
    have hvInd : vRes1 = .indet := by
      cases vRes1 with
      | indet => rfl
      | ball _ => simp [ArbVal.isFinite] at hInf1
    rw [hvInd] at hm14
    have hm14ctx := acbCtxPtrs_to_arbCtx (m := m14) hsub2.1 hsub2.2.1 hsub2.2.2
      (by unfold AcbCtxPtrs; framecalc using hm14 :
        (AcbCtxPtrs ctx pool st2 (scrPtr + 112#64) (scrCap - 112) ⋆ _) m14)
    exact hJ1 () m14 ⟨.indet, (fun _ h => by cases h), by framecalc using hm14ctx⟩
  cases hv1b : vRes1 with
  | indet => simp [hv1b, ArbVal.isFinite] at hFin1
  | ball br1 =>
  rw [hv1b] at hm14 hMulFin hMulMid
  obtain ⟨mv1, rv1, ⟨rfl, rfl⟩, hres1U⟩ := q_arbAt_unpack
    (by framecalc using hm14 : (ArbAt st2 resPtr (.ball br1) ⋆ _) m14)
  obtain ⟨m2m, m2e, hwm2, hvm2, hlm20, hlm21⟩ := magAt_load_pair
    (by framecalc using hres1U : (MagAt (scrPtr + 96#64) m2v ⋆ _) m14)
  wp_unfold; refine wp_call_spec hMagSet ?_; dsimp only [vals, Arg.val]
  refine ⟨m2m, m2e, _, by rw [hm3p]; exact hlm20, by rw [hm3p]; exact hlm21, hwm2,
    magAt_to_slot_sepQ
      (by framecalc using hres1U : (MagAt (resPtr + 24#64) (some br1.rad) ⋆ _) m14),
    fun m15 hm15 => ?_⟩
  wp_unfold
  obtain ⟨vRes2, hrel2, hm15p⟩ := arb_pack_mid_mag (m := m15)
    (fun r hr => magWord_val_nonneg (hvm2.trans hr))
    (by rw [hvm2] at hm15; framecalc using hm15 :
      (ArfAt st2 resPtr (.finite br1.mid) ⋆ MagAt (resPtr + 24#64) m2v ⋆ _) m15)
  have hm15ctx := acbCtxPtrs_to_arbCtx (m := m15) hsub2.1 hsub2.2.1 hsub2.2.2
    (by unfold AcbCtxPtrs; framecalc using hm15p :
      (AcbCtxPtrs ctx pool st2 (scrPtr + 112#64) (scrCap - 112) ⋆ _) m15)
  refine hJ1 () m15 ⟨vRes2, fun br2 hEq => ?_, by framecalc using hm15ctx⟩
  obtain ⟨hmid2, hrad2⟩ := hrel2 br2 hEq
  exact arb_hull_finish_sound hSum0 hDiff0 hv1 hv2 hv3 hes2 hm0x hm0y hm1 hm2
    hMulFin (fun bx0 hb => hMulMid bx0 br1 hb rfl) hmid2 hrad2

theorem qqbar_acb_hull_wp (Γ : Env)
    (hArbHull : Γ.Has "qqbar_arb_hull" qqbarArbHullSpec) :
    ∀ xs m Q X, qqbarAcbHullSpec xs m Q X → Func.wp Γ qqbar_acb_hull.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, yPtr, prec, ⟨⟩⟩ m Q X
    ⟨pool, scrPtr, scrCap, st, vx, vy, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, qqbar_acb_hull, qqbar_acb_hull_body]
  fjoin_vars (inv := fun rc mJ =>
    ∃ (stJ : PoolState) (vJ : AcbVal),
      (rc = 0#64 ∨ rc = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
      (rc = 1#64 →
        (∀ w : CComplex, vx.contains w → vJ.contains w) ∧
        (∀ w : CComplex, vy.contains w → vJ.contains w) ∧
        (ArbCtxPtrs ctx pool stJ scrPtr scrCap ⋆ AcbAt stJ resPtr vJ ⋆
          AcbAt stJ xPtr vx ⋆ AcbAt stJ yPtr vy ⋆ R) mJ) ∧
      (rc = 0#64 →
        (ArbCtxPtrs ctx pool stJ scrPtr scrCap ⋆ AcbSlot resPtr ⋆
          AcbAt stJ xPtr vx ⋆ AcbAt stJ yPtr vy ⋆ R) mJ))
  · rintro ⟨stJ, vJ, hr01, hwfJ, hExtJ, h1, h0⟩; wp_unfold
    rcases hr01 with rfl | rfl
    · exact (hQ 0#64 stJ vJ mJ (Or.inl rfl) hwfJ hExtJ).2 rfl (h0 rfl)
    · obtain ⟨hx, hy, hmJ⟩ := h1 rfl
      exact (hQ 1#64 stJ vJ mJ (Or.inr rfl) hwfJ hExtJ).1 rfl hx hy hmJ
  · have h1 := q_acbSlot_unpack (by framecalc using hm : (AcbSlot resPtr ⋆ _) m)
    have h2 := q_acbAt_unpack (by framecalc using h1 : (AcbAt st xPtr vx ⋆ _) m)
    have h3 := q_acbAt_unpack (by framecalc using h2 : (AcbAt st yPtr vy ⋆ _) m)
    refine wp_call_spec hArbHull ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scrPtr, scrCap, st, vx.1, vy.1,
      ArbSlot (resPtr + 40#64) ⋆ ArbAt st (xPtr + 40#64) vx.2 ⋆ ArbAt st (yPtr + 40#64) vy.2 ⋆ R,
      hwf, by framecalc using h3,
      fun rc1 st1 vr1 m1 _ hwf1 hExt1 => ⟨fun h1 hx1 hy1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩
    · subst h1; dsimp only; fbranch hnz hz
      · have hm1a :=
          sep_mono (P' := ArbAt st1 (xPtr + 40#64) vx.2) (fun _ h => q_arbAt_mono hExt1 h)
          (by framecalc using hm1 : (ArbAt st (xPtr + 40#64) vx.2 ⋆ _) m1)
        have hm1m :=
          sep_mono (P' := ArbAt st1 (yPtr + 40#64) vy.2) (fun _ h => q_arbAt_mono hExt1 h)
          (by framecalc using hm1a : (ArbAt st (yPtr + 40#64) vy.2 ⋆ _) m1)
        wp_unfold
        refine wp_call_spec hArbHull ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, scrPtr, scrCap, st1, vx.2, vy.2,
          ArbAt st1 resPtr vr1 ⋆ ArbAt st1 xPtr vx.1 ⋆ ArbAt st1 yPtr vy.1 ⋆ R,
          hwf1, by framecalc using hm1m,
          fun rc2 st2 vr2 m2 _ hwf2 hExt2 => ⟨fun h2 hx2 hy2 hm2 => ?_, fun h0 hm2 => ?_⟩⟩
        · subst h2; dsimp only; fbranch hnz2 hz2
          · wp_unfold
            have hm2a := sep_mono (P' := ArbAt st2 resPtr vr1) (fun _ h => q_arbAt_mono hExt2 h)
              (by framecalc using hm2 : (ArbAt st1 resPtr vr1 ⋆ _) m2)
            have hm2b := sep_mono (P' := ArbAt st2 xPtr vx.1) (fun _ h => q_arbAt_mono hExt2 h)
              (by framecalc using hm2a : (ArbAt st1 xPtr vx.1 ⋆ _) m2)
            have hm2m := sep_mono (P' := ArbAt st2 yPtr vy.1) (fun _ h => q_arbAt_mono hExt2 h)
              (by framecalc using hm2b : (ArbAt st1 yPtr vy.1 ⋆ _) m2)
            have hp1 :=
              q_acbAt_pack (by framecalc using hm2m :
                (ArbAt st2 resPtr vr1 ⋆ ArbAt st2 (resPtr + 40#64) vr2 ⋆ _) m2)
            have hp2 :=
              q_acbAt_pack (by framecalc using hp1 :
                (ArbAt st2 xPtr vx.1 ⋆ ArbAt st2 (xPtr + 40#64) vx.2 ⋆ _) m2)
            have hp3 :=
              q_acbAt_pack (by framecalc using hp2 :
                (ArbAt st2 yPtr vy.1 ⋆ ArbAt st2 (yPtr + 40#64) vy.2 ⋆ _) m2)
            exact hJ 1#64 m2 ⟨st2, (vr1, vr2), Or.inr rfl, hwf2,
              PoolState.Extends.trans hExt1 hExt2,
              fun _ => ⟨fun w hw => ⟨hx1 w.1 hw.1, hx2 w.2 hw.2⟩,
                fun w hw => ⟨hy1 w.1 hw.1, hy2 w.2 hw.2⟩, by framecalc using hp3⟩,
              fun h => absurd h (by decide)⟩
          · exact absurd hz2 (by decide)
        · subst h0; dsimp only; fbranch hnz2 hz2
          · exact absurd hnz2 (by decide)
          · wp_unfold
            have hs := q_arbAt_to_slot_sep (by framecalc using hm2 : (ArbAt st1 resPtr vr1 ⋆ _) m2)
            have hm2a := sep_mono (P' := ArbAt st2 xPtr vx.1) (fun _ h => q_arbAt_mono hExt2 h)
              (by framecalc using hs : (ArbAt st1 xPtr vx.1 ⋆ _) m2)
            have hm2m := sep_mono (P' := ArbAt st2 yPtr vy.1) (fun _ h => q_arbAt_mono hExt2 h)
              (by framecalc using hm2a : (ArbAt st1 yPtr vy.1 ⋆ _) m2)
            have hp1 :=
              q_acbSlot_pack (by framecalc using hm2m :
                (ArbSlot resPtr ⋆ ArbSlot (resPtr + 40#64) ⋆ _) m2)
            have hp2 :=
              q_acbAt_pack (by framecalc using hp1 :
                (ArbAt st2 xPtr vx.1 ⋆ ArbAt st2 (xPtr + 40#64) vx.2 ⋆ _) m2)
            have hp3 :=
              q_acbAt_pack (by framecalc using hp2 :
                (ArbAt st2 yPtr vy.1 ⋆ ArbAt st2 (yPtr + 40#64) vy.2 ⋆ _) m2)
            exact hJ 0#64 m2 ⟨st2, (.indet, .indet), Or.inl rfl, hwf2,
              PoolState.Extends.trans hExt1 hExt2,
              fun h => absurd h (by decide), fun _ => by framecalc using hp3⟩
      · exact absurd hz (by decide)
    · subst h0; dsimp only; fbranch hnz hz
      · exact absurd hnz (by decide)
      · wp_unfold
        have hm1a :=
          sep_mono (P' := ArbAt st1 (xPtr + 40#64) vx.2) (fun _ h => q_arbAt_mono hExt1 h)
          (by framecalc using hm1 : (ArbAt st (xPtr + 40#64) vx.2 ⋆ _) m1)
        have hm1m :=
          sep_mono (P' := ArbAt st1 (yPtr + 40#64) vy.2) (fun _ h => q_arbAt_mono hExt1 h)
          (by framecalc using hm1a : (ArbAt st (yPtr + 40#64) vy.2 ⋆ _) m1)
        have hp1 :=
          q_acbSlot_pack (by framecalc using hm1m :
            (ArbSlot resPtr ⋆ ArbSlot (resPtr + 40#64) ⋆ _) m1)
        have hp2 :=
          q_acbAt_pack (by framecalc using hp1 :
            (ArbAt st1 xPtr vx.1 ⋆ ArbAt st1 (xPtr + 40#64) vx.2 ⋆ _) m1)
        have hp3 :=
          q_acbAt_pack (by framecalc using hp2 :
            (ArbAt st1 yPtr vy.1 ⋆ ArbAt st1 (yPtr + 40#64) vy.2 ⋆ _) m1)
        exact hJ 0#64 m1 ⟨st1, (.indet, .indet), Or.inl rfl, hwf1, hExt1,
          fun h => absurd h (by decide), fun _ => by framecalc using hp3⟩

/-- Strengthened `qqbar_arb_intersect` contract preserving finiteness when `y` is finite. -/
@[expose] def qqbarArbIntersectFinSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, yPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx vy : ArbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbSlot resPtr ⋆
        ArbAt st xPtr vx ⋆ ArbAt st yPtr vy ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ r : CReal, vx.contains r → vy.contains r → vres.contains r) →
          (vy.isFinite = true → vres.isFinite = true) →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆
            ArbAt st' xPtr vx ⋆ ArbAt st' yPtr vy ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆
            ArbAt st' xPtr vx ⋆ ArbAt st' yPtr vy ⋆ R) m' → Q (0#64, ()) m')

/-- Strengthened `qqbar_acb_intersect` contract preserving finiteness when `y` is finite. -/
@[expose] def qqbarAcbIntersectFinSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, yPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx vy : AcbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ AcbSlot resPtr ⋆
        AcbAt st xPtr vx ⋆ AcbAt st yPtr vy ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ w : CComplex, vx.contains w → vy.contains w → vres.contains w) →
          (vy.isFinite = true → vres.isFinite = true) →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' resPtr vres ⋆
            AcbAt st' xPtr vx ⋆ AcbAt st' yPtr vy ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot resPtr ⋆
            AcbAt st' xPtr vx ⋆ AcbAt st' yPtr vy ⋆ R) m' → Q (0#64, ()) m')

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
theorem qqbar_arb_intersect_fin_wp (Γ : Env)
    (hArbFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hArbSet : Γ.Has "arb_set" arbSetFullSpec)
    (hArbCon : Γ.Has "qqbar_arb_contains" qqbarArbContainsSpec)
    (hArbOvl : Γ.Has "arb_overlaps" arbOverlapsFullSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hArfSetMag : Γ.Has "qqbar_arf_set_mag" qqbarArfSetMagSpec)
    (hMagCmp : Γ.Has "mag_cmp" magCmpSpec)
    (hArfAdd : Γ.Has "arf_add_err" arfAddErrOomSpec)
    (hArfSub : Γ.Has "arf_sub_err" arfSubErrOomSpec)
    (hArfCmp : Γ.Has "arf_cmp" arfCmpOomSpec)
    (hMagMax : Γ.Has "mag_max" magMaxSpec)
    (hArfSet : Γ.Has "arf_set" arfSetAliasSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hArbMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiPointSpec)
    (hArfGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hMagMul2 : Γ.Has "mag_mul_2exp_si" magMul2ExpSiSpec) :
    ∀ xs m Q X, qqbarArbIntersectFinSpec xs m Q X → Func.wp Γ qqbar_arb_intersect.body xs m Q X :=
      by
  rintro ⟨ctx, resPtr, xPtr, yPtr, prec, ⟨⟩⟩ m Q X
    ⟨pool, scrPtr, scrCap, st, vx, vy, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, qqbar_arb_intersect, qqbar_arb_intersect_body]
  obtain ⟨hneRX, hneRY, hneXY⟩ := intersect_init_unpack hm
  refine wp_call_spec hArbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vx, hwf, q_arbReads_of_arbAt (by framecalc using hm), ?_⟩
  dsimp only; fbranch hxInf hxFin
  · refine intersect_ret_arb_set hArbSet (vsrc := vy) (R := ArbAt st xPtr vx ⋆ R) hwf hneRY
      (by framecalc using hm) (fun m1 hm1 => by
        wp_unfold
        exact (hQ 1#64 st vy m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
          (fun _ _ hy => hy) (fun h => h) (by framecalc using hm1))
  refine wp_join_group
    (fun _ mJ => ∃ stJ : PoolState, stJ.Wf ∧ st.Extends stJ ∧
      (ArbCtxPtrs ctx pool stJ scrPtr scrCap ⋆ ArbSlot resPtr ⋆ ArbAt stJ xPtr vx ⋆
        ArbAt stJ yPtr vy ⋆ R) mJ)
    (fun _ _ mJ ⟨stJ, hwfJ, hExtJ, hmJ⟩ =>
      intersect_ret_arb_set hArbSet (ctx := ctx) (pool := pool) (scrPtr := scrPtr)
        (scrCap := scrCap) (vsrc := vx) (R := ArbAt stJ yPtr vy ⋆ R) hwfJ hneRX
        (by framecalc using hmJ) (fun m1 hm1 => by
          wp_unfold
          exact (hQ 1#64 stJ vx m1 (Or.inr rfl) hwfJ hExtJ).1 rfl (fun _ hx _ => hx)
            (fun _ => by
              cases hvx : vx with | ball _ => rfl | indet => simp [hvx, ArbVal.isFinite] at hxFin)
            (by framecalc using hm1)))
    (fun Jx hJx => ?_)
  refine wp_call_spec hArbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vy, hwf, q_arbReads_of_arbAt (by framecalc using hm), ?_⟩
  dsimp only; fbranch hyInf hyFin
  · wp_unfold; exact hJx () m ⟨st, hwf, PoolState.Extends.refl st, hm⟩
  refine intersect_arb_con_wp hArbCon hwf (Ne.symm hneXY) (by framecalc using hm)
    (fun rc1 st1 m1 hwf1 hExt1 hm1 => ?_)
  dsimp only; fbranch hconYX hncYX
  · wp_unfold; exact hJx () m1 ⟨st1, hwf1, hExt1, by framecalc using hm1⟩
  refine intersect_arb_con_wp hArbCon hwf1 hneXY (by framecalc using hm1)
    (fun rc2 st2 m2 hwf2 hExt2 hm2 => ?_)
  have hExt12 := PoolState.Extends.trans hExt1 hExt2
  dsimp only; fbranch hconXY hncXY
  · refine intersect_ret_arb_set hArbSet (scrCap := scrCap) (vsrc := vy)
      (R := ArbAt st2 xPtr vx ⋆ R) hwf2 hneRY (by framecalc using hm2) (fun m3 hm3 => by
        wp_unfold
        exact (hQ 1#64 st2 vy m3 (Or.inr rfl) hwf2 hExt12).1 rfl (fun _ _ hy => hy) (fun h => h)
          (by framecalc using hm3))
  refine intersect_arb_ovl_wp hArbOvl hwf2 hneXY (by framecalc using hm2)
    (fun rc3 st3 m3 hwf3 hExt3 hm3 => ?_)
  have hExt13 := PoolState.Extends.trans hExt12 hExt3
  dsimp only; fbranch hdisj hovl
  · wp_unfold; exact (hQ 0#64 st3 .indet m3 (Or.inl rfl) hwf3 hExt13).2 rfl (by framecalc using hm3)
  cases hvx : vx with
  | indet => simp [hvx, ArbVal.isFinite] at hxFin
  | ball bx =>
  cases hvy : vy with
  | indet => simp [hvy, ArbVal.isFinite] at hyFin
  | ball by_ =>
  rw [hvx, hvy] at hm3
  obtain ⟨hcap58, hscrPos, hscrFit, hctxA⟩ := arbCtxPtrs_to_acbCtx
    (by framecalc using hm3 : (ArbCtxPtrs ctx pool st3 scrPtr scrCap ⋆ _) m3)
  have hldScr :=
    arbCtxPtrs_load_scr (by framecalc using hm3 : (ArbCtxPtrs ctx pool st3 scrPtr scrCap ⋆ _) m3)
  have hldCap :=
    arbCtxPtrs_load_cap (by framecalc using hm3 : (ArbCtxPtrs ctx pool st3 scrPtr scrCap ⋆ _) m3)
  wp_unfold; refine ⟨scrPtr, hldScr, BitVec.ofNat 64 scrCap, hldCap, ?_⟩
  let JoinInv := IntersectJoinInv ctx pool resPtr xPtr yPtr scrPtr scrCap st3 bx by_ R
  have hJoinBody := intersect_join_body hcap58 hscrPos hscrFit hvx hvy hExt13 hQ
  obtain ⟨h192Al, h128Al, h40Al⟩ := intersect_al_consts
  have hFail := intersect_mk_fail0 (ctx := ctx) (pool := pool) (resPtr := resPtr) (xPtr := xPtr)
    (yPtr := yPtr) (bx := bx) (by_ := by_) (R := R) hcap58 hscrPos hscrFit hwf3
  refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr, scrCap,
    BiPool.At pool st3 ⋆ ArbSlot resPtr ⋆ ArbAt st3 xPtr (.ball bx) ⋆ ArbAt st3 yPtr (.ball by_) ⋆
      R,
    hcap58, hscrPos, hscrFit, by unfold AcbCtxPtrs at hctxA; framecalc using hctxA,
    fun aw m4 hawRes => ?_⟩
  dsimp only; wp_unfold
  rcases hawRes with ⟨rfl, hm4⟩ | ⟨hawEq, hawNe, h192Le, hm4⟩
  · refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit, by
      framecalc using hm4, fun mw m5 hmwRes => ?_⟩
    dsimp only
    rcases hmwRes with ⟨_, hm5⟩ | ⟨_, _, h128Le, hm5⟩
    · refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit, by
        framecalc using hm5, fun cand m6 hcandRes => ?_⟩
      dsimp only; wp_unfold
      have hldP : loadVal m6 i64 ctx = some pool := by
        rcases hcandRes with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> exact loadVal_cell64 (by framecalc using h)
      refine ⟨pool, hldP, ?_⟩; fjoin_vars (inv := JoinInv)
      · intro hI; wp_unfold; exact hJoinBody _ _ hI
      fbranch h0 hnz; · exact absurd rfl h0
      wp_unfold
      exact hJ 0#64 m6
        (intersect_oom_cand0_pack cand hcap58 hscrPos hscrFit hwf3 h40Al hFail hcandRes
          (fun _ h => by framecalc using h))
    · rw [h128Al] at h128Le hm5; have hs1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h128Le
      refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scrPtr + 128#64, scrCap - 128, _, hs1.1, hs1.2.1, hs1.2.2, by
        framecalc using hm5, fun cand m6 hcandRes => ?_⟩
      dsimp only; wp_unfold
      have hldP : loadVal m6 i64 ctx = some pool := by
        rcases hcandRes with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> exact loadVal_cell64 (by framecalc using h)
      refine ⟨pool, hldP, ?_⟩; fjoin_vars (inv := JoinInv)
      · intro hI; wp_unfold; exact hJoinBody _ _ hI
      fbranch h0 hnz; · exact absurd rfl h0
      wp_unfold
      exact hJ 0#64 m6
        (intersect_oom_cand_pack cand hcap58 hscrPos hscrFit hwf3 h128Le h40Al hFail hcandRes
          (fun _ h => by framecalc using h))
  rw [h192Al] at h192Le hm4; have hs1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h192Le
  refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr + 192#64, scrCap - 192, _, hs1.1, hs1.2.1, hs1.2.2, by
    framecalc using hm4, fun mw m5 hmwRes => ?_⟩
  dsimp only
  rcases hmwRes with ⟨rfl, hm5⟩ | ⟨hmwEq, hmwNe, h128Le, hm5⟩
  · refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scrPtr + 192#64, scrCap - 192, _, hs1.1, hs1.2.1, hs1.2.2, by
      framecalc using hm5, fun cand m6 hcandRes => ?_⟩
    dsimp only; wp_unfold
    have hldP : loadVal m6 i64 ctx = some pool := by
      rcases hcandRes with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> exact loadVal_cell64 (by framecalc using h)
    refine ⟨pool, hldP, ?_⟩; fjoin_vars (inv := JoinInv)
    · intro hI; wp_unfold; exact hJoinBody _ _ hI
    fbranch hawNz hawZ; rotate_left 1
    · exact absurd hawZ hawNe
    fbranch h0 hnz; · exact absurd rfl h0
    wp_unfold
    exact hJ 0#64 m6
      (intersect_oom_cand_pack cand hcap58 hscrPos hscrFit hwf3 h192Le h40Al hFail hcandRes
        (fun _ h => by framecalc using h))
  rw [h128Al] at h128Le hm5; have h320Le : 320 ≤ scrCap := by omega
  have hs2 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h320Le
  rw [show scrPtr + 192#64 + 128#64 = scrPtr + 320#64 by rw [BitVec.add_assoc]; rfl,
      show scrCap - 192 - 128 = scrCap - 320 by omega] at hm5
  refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr + 320#64, scrCap - 320, _, hs2.1, hs2.2.1, hs2.2.2, by
    framecalc using hm5, fun cand m6 hcandRes => ?_⟩
  dsimp only; wp_unfold
  have hldP : loadVal m6 i64 ctx = some pool := by
    rcases hcandRes with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> exact loadVal_cell64 (by framecalc using h)
  refine ⟨pool, hldP, ?_⟩; fjoin_vars (inv := JoinInv)
  · intro hI; wp_unfold; exact hJoinBody _ _ hI
  fbranch hawNz hawZ; rotate_left 1
  · exact absurd hawZ hawNe
  fbranch hmwNz hmwZ; rotate_left 1
  · exact absurd hmwZ hmwNe
  fbranch hcandNz hcandZ; rotate_left 1
  · rcases hcandRes with ⟨_, hm6⟩ | ⟨_, hne, _⟩
    · have hm6' := region_merge_step (m := m6) (a := 192) (b := 128) (by omega)
        (by framecalc using hm6 : (region scrPtr 192 ⋆ region (scrPtr + 192#64) 128 ⋆ _) m6)
      exact hJ 0#64 m6 (hFail 320 m6 h320Le (by unfold AcbCtxPtrs; framecalc using hm6'))
    · exact absurd hcandZ hne
  rcases hcandRes with ⟨hc0, _⟩ | ⟨hcandEq, _, h40Le, hm6⟩
  · exact absurd hc0 hcandNz
  rw [h40Al] at h40Le hm6; have h360Le : 360 ≤ scrCap := by omega
  have hs3 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h360Le
  rw [show scrPtr + 320#64 + 40#64 = scrPtr + 360#64 by rw [BitVec.add_assoc]; rfl,
      show scrCap - 320 - 40 = scrCap - 360 by omega] at hm6
  have hm6r := intersect_merge360 (p := scrPtr) (m := m6)
    (by framecalc using hm6 : (region scrPtr 192 ⋆ region _ 128 ⋆ region _ 40 ⋆ _) m6)
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, hm1p, hm2p, hm3p, hm4p, hm5p, hm6p, hm7p⟩ :=
    intersect_ptr_offsets hawEq hmwEq
  subst hcandEq; subst hmwEq; subst aw
  refine wp_join_group (fun xs mJ => JoinInv xs.1 mJ)
    (fun _ xs mJ hI => by wp_unfold; exact hJ xs.1 mJ hI) (fun Jbody hJbody => ?_)
  wp_unfold
  refine wp_join_group
    (fun _ mF => ∃ stF : PoolState, stF.Wf ∧ st3.Extends stF ∧
      (ArbCtxPtrs ctx pool stF (scrPtr + 360#64) (scrCap - 360) ⋆ region scrPtr 360 ⋆
       ArbSlot resPtr ⋆ ArbAt stF xPtr (.ball bx) ⋆ ArbAt stF yPtr (.ball by_) ⋆ R) mF)
    (fun _ _ mF ⟨stF, hwfF, hExtF, hmF⟩ => by
      refine wp_join_group (fun _ mF2 => JoinInv 1#64 mF2)
        (fun _ _ mF2 hI => by wp_unfold; exact hJbody (1#64, ()) mF2 hI) (fun Jfb2 hJfb2 => ?_)
      wp_unfold;
      refine intersect_choose_best_cmp_wp hMagCmp rfl rfl (by framecalc using hmF) (fun _ => ?_)
      dsimp only; fbranch hbrA hbrB
      · refine intersect_ret_arb_set hArbSet (scrCap := scrCap - 360) (vsrc := .ball bx)
          (R := region scrPtr 360 ⋆ ArbAt stF yPtr (.ball by_) ⋆ R) hwfF hneRX
          (by framecalc using hmF) (fun mF2 hmF2 => by
            wp_unfold; exact hJfb2 () mF2 ⟨stF, 360, .ball bx, Or.inr rfl, hwfF, hExtF, h360Le,
              fun _ => ⟨fun _ h _ => h, rfl, by framecalc using hmF2⟩, fun h =>
                absurd h (by decide)⟩)
      · refine intersect_ret_arb_set hArbSet (scrCap := scrCap - 360) (vsrc := .ball by_)
          (R := region scrPtr 360 ⋆ ArbAt stF xPtr (.ball bx) ⋆ R) hwfF hneRY
          (by framecalc using hmF) (fun mF2 hmF2 => by
            wp_unfold; exact hJfb2 () mF2 ⟨stF, 360, .ball by_, Or.inr rfl, hwfF, hExtF, h360Le,
              fun _ => ⟨fun _ _ h => h, rfl, by framecalc using hmF2⟩, fun h =>
                absurd h (by decide)⟩))
    (fun Jfb hJfb => ?_)
  -- Phase A
  have hm6a := intersect_split_a01 (p := scrPtr) (m := m6)
    (by framecalc using hm6r : (region scrPtr 360 ⋆ _) m6)
  obtain ⟨_, _, ⟨rfl, rfl⟩, hxU⟩ :=
    q_arbAt_unpack (by framecalc using hm6a : (ArbAt _ xPtr _ ⋆ _) m6)
  obtain ⟨_, _, ⟨rfl, rfl⟩, hyU⟩ :=
    q_arbAt_unpack (by framecalc using hxU : (ArbAt _ yPtr _ ⋆ _) m6)
  wp_unfold
  refine intersect_arf_set_mag_wp hArfSetMag hwf3 (by framecalc using hyU)
    (fun rcA st4 m7 hwf4 hExt4 hOkA hFA => ?_)
  dsimp only; fbranch h0z h1nz
  · have h := hFA h0z
    exact hJfb () m7 ⟨st4, hwf4, hExt4,
      intersect_fb_pack hs3 hExt4 (by unfold AcbCtxPtrs; framecalc using h)⟩
  have hm7 := hOkA h1nz
  wp_unfold; rw [ha1]
  refine intersect_arf_set_mag_wp hArfSetMag hwf4 (by framecalc using hm7)
    (fun rcB st5 m8 hwf5 hExt5 hOkB hFB => ?_)
  dsimp only; fbranch h0z2 h1nz2
  · exact hJfb () m8 ⟨st5, hwf5, PoolState.Extends.trans hExt4 hExt5,
      intersect_fb_pack hs3 hExt5 (by
      have h := hFB h0z2
      have := intersect_phase_b_mono2 hExt4 (by framecalc using h :
        (ArfAt st3 xPtr (.finite bx.mid) ⋆ ArfAt st3 yPtr (.finite by_.mid) ⋆ _) m8)
      have :=
        arfAt_to_slot_sepQ (by framecalc using this : (ArfAt st4 scrPtr (.finite bx.rad) ⋆ _) m8)
      unfold AcbCtxPtrs; framecalc using this)⟩
  have hm8 := hOkB h1nz2
  -- Phase B
  have hExt35 := PoolState.Extends.trans hExt4 hExt5
  obtain ⟨hm8ctx, hneA2X, hneA2A0, hneXA0, hneA3Y, hneA3A1, hneYA1, hneA4X, hneA4A0, hneA5Y,
    hneA5A1⟩ :=
    intersect_phase_b_prep hs3 hExt4 hExt5 (m8 := m8) (by unfold AcbCtxPtrs; framecalc using hm8)
  refine wp_join_group (fun xs mJ => JoinInv xs.1 mJ)
    (fun _ xs mJ hI => by wp_unfold; exact hJbody xs mJ hI) (fun Jelse hJelse => ?_)
  wp_unfold; rw [ha2]
  refine intersect_arf_sub_wp hArfSub hwf5 rfl rfl ⟨hneA2X, hneA2A0, hneXA0⟩
    (by framecalc using hm8ctx) (fun rc1 st6 vLx eLx m9 hwf6 hExt6 hOk1 hF1 => ?_)
  dsimp only; fbranch hk1 hb1; rotate_left 1
  · exact hJelse (0#64, ()) m9 (intersect_fail_1_pack h360Le hwf6 (hExt35.trans hExt6) hExt6
      (by have h := hF1 hb1; framecalc using h))
  obtain ⟨hLx0, hm9⟩ := hOk1 hk1
  have hm9b := intersect_phase_b_mono2 hExt6
    (by framecalc using hm9 : (ArfAt _ yPtr _ ⋆ ArfAt _ (scrPtr + 24#64) _ ⋆ _) m9)
  wp_unfold; rw [ha3, ha1, hm1p]
  refine intersect_arf_sub_wp hArfSub hwf6 rfl rfl ⟨hneA3Y, hneA3A1, hneYA1⟩
    (by framecalc using hm9b) (fun rc2 st7 vLy eLy m10 hwf7 hExt7 hOk2 hF2 => ?_)
  dsimp only; fbranch hk2 hb2; rotate_left 1
  · exact hJelse (0#64, ()) m10 (intersect_fail_2_pack h360Le hwf7
      (hExt35.trans (hExt6.trans hExt7)) hExt7 (by have h := hF2 hb2; framecalc using h))
  obtain ⟨hLy0, hm10⟩ := hOk2 hk2
  have hm10b := intersect_phase_b_mono2 hExt7
    (by framecalc using hm10 : (ArfAt _ xPtr _ ⋆ ArfAt _ scrPtr _ ⋆ _) m10)
  wp_unfold; rw [ha4, hm2p]
  refine intersect_arf_add_wp hArfAdd hwf7 rfl rfl ⟨hneA4X, hneA4A0, hneXA0⟩
    (by framecalc using hm10b) (fun rc3 st8 vHx eHx m11 hwf8 hExt8 hOk3 hF3 => ?_)
  dsimp only; fbranch hk3 hb3; rotate_left 1
  · exact hJelse (0#64, ()) m11 (intersect_fail_3_pack h360Le hwf8
      (hExt35.trans (hExt6.trans (hExt7.trans hExt8))) hExt8
      (by have h := hF3 hb3; framecalc using h))
  obtain ⟨hHx0, hm11⟩ := hOk3 hk3
  have hm11b := intersect_phase_b_mono2 hExt8
    (by framecalc using hm11 : (ArfAt _ yPtr _ ⋆ ArfAt _ (scrPtr + 24#64) _ ⋆ _) m11)
  wp_unfold; rw [ha5, ha1, hm3p]
  refine intersect_arf_add_wp hArfAdd hwf8 rfl rfl ⟨hneA5Y, hneA5A1, hneYA1⟩
    (by framecalc using hm11b) (fun rc4 st9 vHy eHy m12 hwf9 hExt9 hOk4 hF4 => ?_)
  dsimp only; fbranch hk4 hb4; rotate_left 1
  · exact hJelse (0#64, ()) m12 (intersect_fail_4_pack h360Le hwf9
      (hExt35.trans (hExt6.trans (hExt7.trans (hExt8.trans hExt9)))) hExt9
      (by have h := hF4 hb4; framecalc using h))
  obtain ⟨hHy0, hm12⟩ := hOk4 hk4
  obtain ⟨hExt59, h12a4⟩ := intersect_b4_to_cmp_prep (ctx := ctx) (pool := pool) (resPtr := resPtr)
    (xPtr := xPtr) (yPtr := yPtr) (scrPtr := scrPtr) (scrCap := scrCap) (bx := bx) (by_ := by_)
    (vLx := vLx) (vLy := vLy) (vHx := vHx) (vHy := vHy) (eLx := eLx) (eLy := eLy) (eHx := eHx)
    (eHy := eHy) (R := R) (m12 := m12) hExt6 hExt7 hExt8 hExt9 (by framecalc using hm12)
  have hExt39 := PoolState.Extends.trans hExt35 hExt59
  fjoin_vars (inv := fun loM mLo =>
    IntersectLoInv ctx pool resPtr xPtr yPtr scrPtr scrCap st9 bx by_
    vLx vLy vHx vHy eLx eLy eHx eHy R loM mLo); rotate_left 1
  · wp_unfold
    refine intersect_lo_cmp_wp hArfCmp hs3 hwf9 ha2 ha3 (by framecalc using h12a4)
      (fun rcC _ _ _ _ mLo hLoInv hge hlt => ?_)
    dsimp only; fbranch hbrA hbrB
    · have := hge (by omega)
      subst this; wp_unfold; exact hJ _ mLo hLoInv
    · have := hlt (by omega)
      subst this; wp_unfold; exact hJ _ mLo hLoInv
  rintro ⟨stLo, loO, vLo, hwfLo, hExtLo, hLoCh, hmLo⟩
  fjoin_vars (inv := fun hiM mHi => IntersectHiInv ctx pool resPtr xPtr yPtr scrPtr loM loO scrCap
    stLo bx by_ vLo vHx vHy eLx eLy eHx eHy R hiM mHi); rotate_left 1
  · wp_unfold
    refine intersect_hi_cmp_wp hArfCmp hs3 hwfLo ha4 ha5 (by framecalc using hmLo)
      (fun rcC _ _ _ _ mHi hHiInv hle hgt => ?_)
    dsimp only; fbranch hbrA hbrB
    · have := hle (by omega)
      subst this; wp_unfold; exact hJ _ mHi hHiInv
    · have := hgt (by omega)
      subst this; wp_unfold; exact hJ _ mHi hHiInv
  rintro ⟨stHi, hiO, vHi, hwfHi, hExtHi, hHiCh, hmHi⟩
  have hLoSlots := hLoCh.imp (fun h => And.intro h.1 h.2.1) (fun h => And.intro h.1 h.2.1)
  have hHiSlots := hHiCh.imp (fun h => And.intro h.1 h.2.1) (fun h => And.intro h.1 h.2.1)
  have hExt3Hi := PoolState.Extends.trans hExt39 (PoolState.Extends.trans hExtLo hExtHi)
  have hmHiM := intersect_split_m45 (p := scrPtr) (m := mHi)
    (by framecalc using hmHi : (region (scrPtr + 256#64) 104 ⋆ _) mHi)
  wp_unfold; rw [hm4p, hm1p]
  refine intersect_mag_max_wp hMagMax (by framecalc using hmHiM) (fun eLo m13 heLo1 heLo2 hm13 =>
    ?_)
  wp_unfold; rw [hm5p, hm2p, hm3p]
  refine intersect_mag_max_wp hMagMax (by framecalc using hm13) (fun eHi m14 heHi1 heHi2 hm14 => ?_)
  have hm14m := intersect_m14_collapse (p := scrPtr) (m14 := m14) (by framecalc using hm14)
  refine wp_join_group (fun xs mJ => JoinInv xs.1 mJ)
    (fun _ xs mJ hI => by wp_unfold; exact hJelse xs mJ hI) (fun Jfin hJfin => ?_)
  wp_unfold
  obtain ⟨specLo, hldSLo, hfinLo⟩ :=
    arfAt_load_special_finite (by framecalc using hm14m : (ArfAt _ loM _ ⋆ _) m14)
  obtain ⟨specHi, hldSHi, hfinHi⟩ :=
    arfAt_load_special_finite (by framecalc using hm14m : (ArfAt _ hiM _ ⋆ _) m14)
  refine ⟨specLo, hldSLo, ?_⟩; fbranch hspecLo0 hspecLoNz; rotate_left 1
  · exact hJfin (0#64, ()) m14
      (intersect_fail_c0_pack h360Le hwfHi hExt3Hi hLoSlots hHiSlots (by framecalc using hm14m))
  refine ⟨specHi, hldSHi, ?_⟩; fbranch hspecHi0 hspecHiNz; rotate_left 1
  · exact hJfin (0#64, ()) m14
      (intersect_fail_c0_pack h360Le hwfHi hExt3Hi hLoSlots hHiSlots (by framecalc using hm14m))
  obtain ⟨loMVal, hvLoEq⟩ := hfinLo hspecLo0; obtain ⟨hiMVal, hvHiEq⟩ := hfinHi hspecHi0
  have hm14c := intersect_split_c (p := scrPtr) (m := m14)
    (by framecalc using hm14m : (region (scrPtr + 144#64) 48 ⋆ region (scrPtr + 288#64) 72 ⋆ _) m14)
  obtain ⟨hneA6Lo, hneA6Hi, hneLoHi, hneA7Hi, hneA7Lo⟩ :=
    intersect_c_ne (p := scrPtr) (loM := loM) (hiM := hiM) (m := m14) (by framecalc using hm14c)
  rw [ha6, hm6p]
  refine intersect_arf_add_wp hArfAdd hwfHi hvLoEq hvHiEq ⟨hneA6Lo, hneA6Hi, hneLoHi⟩
    (by framecalc using hm14c) (fun rc5 st10 vSum eSum m15 hwf10 hExt10 hOk5 hF5 => ?_)
  dsimp only; fbranch hk5 hb5; rotate_left 1
  · exact hJfin (0#64, ()) m15 (intersect_fail_5_pack h360Le hwf10 hExt3Hi hExt10 hLoSlots hHiSlots
      (by have h := hF5 hb5; framecalc using h))
  obtain ⟨hSum0, hm15⟩ := hOk5 hk5
  wp_unfold; rw [ha7, hm7p]
  refine intersect_arf_sub_wp hArfSub hwf10 hvHiEq hvLoEq ⟨hneA7Hi, hneA7Lo, Ne.symm hneLoHi⟩
    (by framecalc using hm15) (fun rc6 st11 vDif eDif m16 hwf11 hExt11 hOk6 hF6 => ?_)
  dsimp only; fbranch hk6 hb6; rotate_left 1
  · exact hJfin (0#64, ()) m16 (intersect_fail_6_pack h360Le hwf11 hExt3Hi (hExt10.trans hExt11)
      hExt11 hLoSlots hHiSlots (by have h := hF6 hb6; framecalc using h))
  obtain ⟨hDif0, hm16⟩ := hOk6 hk6
  have hExtHi11 := PoolState.Extends.trans hExt10 hExt11
  obtain ⟨hExt311, hneCA6, hcandU⟩ :=
    intersect_c_finish_prep hExt3Hi hExt10 hExt11 hLoSlots hHiSlots (m16 := m16)
    (by framecalc using hm16)
  wp_unfold
  refine intersect_cand_arf_set_wp hArfSet hwf11 rfl ha6 hneCA6 (by framecalc using hcandU)
    (fun m17 hm17 => ?_)
  wp_unfold; refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
  refine ⟨_, by framecalc using hm17, fun m18 hm18 => ?_⟩
  wp_unfold
  refine intersect_cand_mul2_wp hArbMul2 hwf11 rfl (by framecalc using hm18)
    (fun vCand1 m19 hMulFin hMulMid hm19 => ?_)
  wp_unfold
  refine intersect_arf_get_mag_wp hArfGetMag hs3 hwf11 rfl ha7 (by framecalc using hm19)
    (fun v0 m20 hv0 hm20 => ?_)
  wp_unfold; rw [hm7p]
  refine intersect_mag_add_self_wp hMagAdd (by framecalc using hm20) (fun v1 m21 hv1 hm21 => ?_)
  wp_unfold
  refine intersect_mag_mul2_wp hMagMul2 (by framecalc using hm21) (fun v2 m22 hv2 hm22 => ?_)
  wp_unfold; rw [hm6p]
  refine intersect_mag_mul2_wp hMagMul2 (by framecalc using hm22) (fun v3 m23 hv3 hm23 => ?_)
  wp_unfold; rw [hm4p]
  refine intersect_mag_add_self_wp hMagAdd (by framecalc using hm23) (fun v4 m24 hv4 hm24 => ?_)
  wp_unfold; rw [hm5p]
  refine intersect_mag_add_self_wp hMagAdd (by framecalc using hm24) (fun v5 m25 hv5 hm25 => ?_)
  refine wp_join_group
    (fun _ mC => ∃ vCand2 : ArbVal,
      (∀ r : CReal, CReal.inBall r bx → CReal.inBall r by_ → vCand2.contains r) ∧
      (ArbCtxPtrs ctx pool st11 (scrPtr + 360#64) (scrCap - 360) ⋆ ArbSlot resPtr ⋆
       ArbAt st11 xPtr (.ball bx) ⋆ ArbAt st11 yPtr (.ball by_) ⋆
       ArbAt st11 (scrPtr + 320#64) vCand2 ⋆ region scrPtr 320 ⋆ R) mC)
    (fun _ _ mC ⟨vCand2, hSndC, hmC⟩ => by
      fjoin_vars (inv := fun bestP mB => (bestP = xPtr ∨ bestP = yPtr) ∧ mC = mB); rotate_left 1
      · wp_unfold
        refine intersect_choose_best_cmp_wp hMagCmp rfl rfl (by framecalc using hmC) (fun _ => ?_)
        dsimp only; fbranch hbrA hbrB
        · exact hJ xPtr mC ⟨Or.inl rfl, rfl⟩
        · exact hJ yPtr mC ⟨Or.inr rfl, rfl⟩
      rintro ⟨hBestXY, rfl⟩
      fjoin_vars (inv := fun chP mCh =>
        ((chP = scrPtr + 320#64 ∧ vCand2.isFinite = true) ∨ chP = xPtr ∨ chP = yPtr) ∧ mC = mCh);
        rotate_left 1
      · refine intersect_choose_cand_cmp_wp hArbFin hwf11 rfl (by framecalc using hmC) ?_
        dsimp only; fbranch hbrA hbrB; rotate_left 1
        · exact hJ bestP mC ⟨Or.inr hBestXY, rfl⟩
        have hC2Fin : vCand2.isFinite = true := by
          cases hvc : vCand2 with | ball _ => rfl | indet => simp [hvc, ArbVal.isFinite] at hbrA
        refine intersect_cand_cmp_rad_wp hMagCmp rfl rfl rfl hBestXY (by framecalc using hmC)
          (fun _ => ?_)
        dsimp only; fbranch hbrA2 hbrB2
        · exact hJ _ mC ⟨Or.inl ⟨rfl, hC2Fin⟩, rfl⟩
        · exact hJ bestP mC ⟨Or.inr hBestXY, rfl⟩
      rintro ⟨hCh, rfl⟩
      have hneRC := intersect_choose_ne (by framecalc using hmC :
        (ArbSlot resPtr ⋆ ArbAt st11 (scrPtr + 320#64) vCand2 ⋆ _) mC)
      rcases hCh with ⟨hChEq, hC2Fin⟩ | hChEq | hChEq
      · rw [hChEq]
        exact intersect_choose_set_cand hArbSet h360Le hwf11 hExt311 rfl hC2Fin hSndC
          hneRC (by framecalc using hmC)
          (fun mF hmF => by wp_unfold; exact hJfin (1#64, ()) mF hmF)
      · rw [hChEq]
        exact intersect_choose_set_ball hArbSet h360Le hwf11 hExt311 hneRX
          (Or.inl ⟨rfl, rfl⟩) (fun _ h _ => h) (by framecalc using hmC)
          (fun mF hmF => by wp_unfold; exact hJfin (1#64, ()) mF hmF)
      · rw [hChEq]
        exact intersect_choose_set_ball hArbSet h360Le hwf11 hExt311 hneRY
          (Or.inr ⟨rfl, rfl⟩) (fun _ _ h => h) (by framecalc using hmC)
          (fun mF hmF => by wp_unfold; exact hJfin (1#64, ()) mF hmF))
    (fun Jc hJc => ?_)
  refine intersect_choose_cand_cmp_wp hArbFin hwf11 rfl (by framecalc using hm25) ?_
  dsimp only; fbranch hcf hci; rotate_left 1
  · have hvI : vCand1 = .indet := by
      cases vCand1 with
      | indet => rfl
      | ball _ => simp [ArbVal.isFinite] at hci
    rw [hvI] at hm25
    exact hJc () m25 ⟨.indet, fun _ _ _ => trivial, intersect_m25_drop (by framecalc using hm25)⟩
  cases hvc1 : vCand1 with
  | indet => simp [hvc1, ArbVal.isFinite] at hcf
  | ball bc1 =>
  rw [hvc1] at hm25 hMulFin hMulMid
  have hm25u := intersect_cand_unpack_rad (by framecalc using hm25 :
    (ArbAt st11 (scrPtr + 320#64) (.ball bc1) ⋆ _) m25)
  wp_unfold; rw [hm6p]
  refine intersect_mag_add_dst_wp hMagAdd (by framecalc using hm25u) (fun vRad m26 hvRad hm26 => ?_)
  wp_unfold
  obtain ⟨vCand2, hrelC2, hm26p⟩ := arb_pack_mid_mag_auto (m := m26)
    (by framecalc using hm26 : (ArfAt _ (scrPtr + 320#64) _ ⋆ MagAt _ vRad ⋆ _) m26)
  refine hJc () m26 ⟨vCand2, fun r hrx hry => ?_, intersect_m25_drop (by framecalc using hm26p)⟩
  cases hvC2 : vCand2 with
  | indet => trivial
  | ball bc2 =>
  obtain ⟨hmid2, hrad2⟩ := hrelC2 bc2 hvC2
  have hse : BitVec.signExtend 64 (-1 : BitVec 32) = BitVec.ofInt 64 (-1) := by decide
  exact arb_intersect_finish_sound hLx0 hLy0 hHx0 hHy0
    (hLoCh.imp (fun h => h.2.2) (fun h => h.2.2)) (hHiCh.imp (fun h => h.2.2) (fun h => h.2.2))
    hvLoEq hvHiEq heLo1 heLo2 heHi1 heHi2 hSum0 hDif0 hv0 hv1 hv2 hv3 hv4 hv5 hvRad hMulFin
    (fun bx0 hb => by simpa [hse] using hMulMid bx0 hb bc1 rfl)
    hmid2 hrad2 r hrx hry

theorem qqbar_arb_intersect_wp (Γ : Env)
    (hArbFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hArbSet : Γ.Has "arb_set" arbSetFullSpec)
    (hArbCon : Γ.Has "qqbar_arb_contains" qqbarArbContainsSpec)
    (hArbOvl : Γ.Has "arb_overlaps" arbOverlapsFullSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hArfSetMag : Γ.Has "qqbar_arf_set_mag" qqbarArfSetMagSpec)
    (hMagCmp : Γ.Has "mag_cmp" magCmpSpec)
    (hArfAdd : Γ.Has "arf_add_err" arfAddErrOomSpec)
    (hArfSub : Γ.Has "arf_sub_err" arfSubErrOomSpec)
    (hArfCmp : Γ.Has "arf_cmp" arfCmpOomSpec)
    (hMagMax : Γ.Has "mag_max" magMaxSpec)
    (hArfSet : Γ.Has "arf_set" arfSetAliasSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hArbMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiPointSpec)
    (hArfGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hMagMul2 : Γ.Has "mag_mul_2exp_si" magMul2ExpSiSpec) :
    ∀ xs m Q X, qqbarArbIntersectSpec xs m Q X → Func.wp Γ qqbar_arb_intersect.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, yPtr, prec, ⟨⟩⟩ m Q X
    ⟨pool, scrPtr, scrCap, st, vx, vy, R, hwf, hm, hQ⟩
  exact qqbar_arb_intersect_fin_wp Γ hArbFin hArbSet hArbCon hArbOvl hScrAlloc hArfSetMag
    hMagCmp hArfAdd hArfSub hArfCmp hMagMax hArfSet hMagZero hArbMul2 hArfGetMag hMagAdd
    hMagMul2 _ m Q X
    ⟨pool, scrPtr, scrCap, st, vx, vy, R, hwf, hm, fun rc st' vres m' h01 hwf' hExt' =>
      ⟨fun h1 hi _ hm' => (hQ rc st' vres m' h01 hwf' hExt').1 h1 hi hm',
       (hQ rc st' vres m' h01 hwf' hExt').2⟩⟩

theorem qqbar_acb_intersect_fin_wp (Γ : Env)
    (hArbInt : Γ.Has "qqbar_arb_intersect" qqbarArbIntersectFinSpec) :
    ∀ xs m Q X, qqbarAcbIntersectFinSpec xs m Q X → Func.wp Γ qqbar_acb_intersect.body xs m Q X :=
      by
  rintro ⟨ctx, resPtr, xPtr, yPtr, prec, ⟨⟩⟩ m Q X
    ⟨pool, scrPtr, scrCap, st, vx, vy, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, qqbar_acb_intersect, qqbar_acb_intersect_body]
  fjoin_vars (inv := fun rc mJ =>
    ∃ (stJ : PoolState) (vJ : AcbVal),
      (rc = 0#64 ∨ rc = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
      (rc = 1#64 →
        (∀ w : CComplex, vx.contains w → vy.contains w → vJ.contains w) ∧
        (vy.isFinite = true → vJ.isFinite = true) ∧
        (ArbCtxPtrs ctx pool stJ scrPtr scrCap ⋆ AcbAt stJ resPtr vJ ⋆
          AcbAt stJ xPtr vx ⋆ AcbAt stJ yPtr vy ⋆ R) mJ) ∧
      (rc = 0#64 →
        (ArbCtxPtrs ctx pool stJ scrPtr scrCap ⋆ AcbSlot resPtr ⋆
          AcbAt stJ xPtr vx ⋆ AcbAt stJ yPtr vy ⋆ R) mJ))
  · rintro ⟨stJ, vJ, hr01, hwfJ, hExtJ, h1, h0⟩; wp_unfold
    rcases hr01 with rfl | rfl
    · exact (hQ 0#64 stJ vJ mJ (Or.inl rfl) hwfJ hExtJ).2 rfl (h0 rfl)
    · obtain ⟨hi, hfin, hmJ⟩ := h1 rfl
      exact (hQ 1#64 stJ vJ mJ (Or.inr rfl) hwfJ hExtJ).1 rfl hi hfin hmJ
  · have h1 := q_acbSlot_unpack (by framecalc using hm : (AcbSlot resPtr ⋆ _) m)
    have h2 := q_acbAt_unpack (by framecalc using h1 : (AcbAt st xPtr vx ⋆ _) m)
    have h3 := q_acbAt_unpack (by framecalc using h2 : (AcbAt st yPtr vy ⋆ _) m)
    refine wp_call_spec hArbInt ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scrPtr, scrCap, st, vx.1, vy.1,
      ArbSlot (resPtr + 40#64) ⋆ ArbAt st (xPtr + 40#64) vx.2 ⋆ ArbAt st (yPtr + 40#64) vy.2 ⋆ R,
      hwf, by framecalc using h3,
      fun rc1 st1 vr1 m1 _ hwf1 hExt1 => ⟨fun h1 hi1 hfin1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩
    · subst h1; dsimp only; fbranch hnz hz
      · have hm1a :=
          sep_mono (P' := ArbAt st1 (xPtr + 40#64) vx.2) (fun _ h => q_arbAt_mono hExt1 h)
          (by framecalc using hm1 : (ArbAt st (xPtr + 40#64) vx.2 ⋆ _) m1)
        have hm1m :=
          sep_mono (P' := ArbAt st1 (yPtr + 40#64) vy.2) (fun _ h => q_arbAt_mono hExt1 h)
          (by framecalc using hm1a : (ArbAt st (yPtr + 40#64) vy.2 ⋆ _) m1)
        wp_unfold
        refine wp_call_spec hArbInt ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, scrPtr, scrCap, st1, vx.2, vy.2,
          ArbAt st1 resPtr vr1 ⋆ ArbAt st1 xPtr vx.1 ⋆ ArbAt st1 yPtr vy.1 ⋆ R,
          hwf1, by framecalc using hm1m,
          fun rc2 st2 vr2 m2 _ hwf2 hExt2 => ⟨fun h2 hi2 hfin2 hm2 => ?_, fun h0 hm2 => ?_⟩⟩
        · subst h2; dsimp only; fbranch hnz2 hz2
          · wp_unfold
            have hm2a := sep_mono (P' := ArbAt st2 resPtr vr1) (fun _ h => q_arbAt_mono hExt2 h)
              (by framecalc using hm2 : (ArbAt st1 resPtr vr1 ⋆ _) m2)
            have hm2b := sep_mono (P' := ArbAt st2 xPtr vx.1) (fun _ h => q_arbAt_mono hExt2 h)
              (by framecalc using hm2a : (ArbAt st1 xPtr vx.1 ⋆ _) m2)
            have hm2m := sep_mono (P' := ArbAt st2 yPtr vy.1) (fun _ h => q_arbAt_mono hExt2 h)
              (by framecalc using hm2b : (ArbAt st1 yPtr vy.1 ⋆ _) m2)
            have hp1 :=
              q_acbAt_pack (by framecalc using hm2m :
                (ArbAt st2 resPtr vr1 ⋆ ArbAt st2 (resPtr + 40#64) vr2 ⋆ _) m2)
            have hp2 :=
              q_acbAt_pack (by framecalc using hp1 :
                (ArbAt st2 xPtr vx.1 ⋆ ArbAt st2 (xPtr + 40#64) vx.2 ⋆ _) m2)
            have hp3 :=
              q_acbAt_pack (by framecalc using hp2 :
                (ArbAt st2 yPtr vy.1 ⋆ ArbAt st2 (yPtr + 40#64) vy.2 ⋆ _) m2)
            exact hJ 1#64 m2 ⟨st2, (vr1, vr2), Or.inr rfl, hwf2,
              PoolState.Extends.trans hExt1 hExt2,
              fun _ => ⟨fun w hwx hwy => ⟨hi1 w.1 hwx.1 hwy.1, hi2 w.2 hwx.2 hwy.2⟩,
                fun hvyf => by
                  simp only [AcbVal.isFinite, Bool.and_eq_true] at hvyf ⊢
                  exact ⟨hfin1 hvyf.1, hfin2 hvyf.2⟩,
                by framecalc using hp3⟩,
              fun h => absurd h (by decide)⟩
          · exact absurd hz2 (by decide)
        · subst h0; dsimp only; fbranch hnz2 hz2
          · exact absurd hnz2 (by decide)
          · wp_unfold
            have hs := q_arbAt_to_slot_sep (by framecalc using hm2 : (ArbAt st1 resPtr vr1 ⋆ _) m2)
            have hm2a := sep_mono (P' := ArbAt st2 xPtr vx.1) (fun _ h => q_arbAt_mono hExt2 h)
              (by framecalc using hs : (ArbAt st1 xPtr vx.1 ⋆ _) m2)
            have hm2m := sep_mono (P' := ArbAt st2 yPtr vy.1) (fun _ h => q_arbAt_mono hExt2 h)
              (by framecalc using hm2a : (ArbAt st1 yPtr vy.1 ⋆ _) m2)
            have hp1 :=
              q_acbSlot_pack (by framecalc using hm2m :
                (ArbSlot resPtr ⋆ ArbSlot (resPtr + 40#64) ⋆ _) m2)
            have hp2 :=
              q_acbAt_pack (by framecalc using hp1 :
                (ArbAt st2 xPtr vx.1 ⋆ ArbAt st2 (xPtr + 40#64) vx.2 ⋆ _) m2)
            have hp3 :=
              q_acbAt_pack (by framecalc using hp2 :
                (ArbAt st2 yPtr vy.1 ⋆ ArbAt st2 (yPtr + 40#64) vy.2 ⋆ _) m2)
            exact hJ 0#64 m2 ⟨st2, (.indet, .indet), Or.inl rfl, hwf2,
              PoolState.Extends.trans hExt1 hExt2,
              fun h => absurd h (by decide), fun _ => by framecalc using hp3⟩
      · exact absurd hz (by decide)
    · subst h0; dsimp only; fbranch hnz hz
      · exact absurd hnz (by decide)
      · wp_unfold
        have hm1a :=
          sep_mono (P' := ArbAt st1 (xPtr + 40#64) vx.2) (fun _ h => q_arbAt_mono hExt1 h)
          (by framecalc using hm1 : (ArbAt st (xPtr + 40#64) vx.2 ⋆ _) m1)
        have hm1m :=
          sep_mono (P' := ArbAt st1 (yPtr + 40#64) vy.2) (fun _ h => q_arbAt_mono hExt1 h)
          (by framecalc using hm1a : (ArbAt st (yPtr + 40#64) vy.2 ⋆ _) m1)
        have hp1 :=
          q_acbSlot_pack (by framecalc using hm1m :
            (ArbSlot resPtr ⋆ ArbSlot (resPtr + 40#64) ⋆ _) m1)
        have hp2 :=
          q_acbAt_pack (by framecalc using hp1 :
            (ArbAt st1 xPtr vx.1 ⋆ ArbAt st1 (xPtr + 40#64) vx.2 ⋆ _) m1)
        have hp3 :=
          q_acbAt_pack (by framecalc using hp2 :
            (ArbAt st1 yPtr vy.1 ⋆ ArbAt st1 (yPtr + 40#64) vy.2 ⋆ _) m1)
        exact hJ 0#64 m1 ⟨st1, (.indet, .indet), Or.inl rfl, hwf1, hExt1,
          fun h => absurd h (by decide), fun _ => by framecalc using hp3⟩

theorem qqbar_acb_intersect_wp (Γ : Env)
    (hArbInt : Γ.Has "qqbar_arb_intersect" qqbarArbIntersectSpec) :
    ∀ xs m Q X, qqbarAcbIntersectSpec xs m Q X → Func.wp Γ qqbar_acb_intersect.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, yPtr, prec, ⟨⟩⟩ m Q X
    ⟨pool, scrPtr, scrCap, st, vx, vy, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, qqbar_acb_intersect, qqbar_acb_intersect_body]
  fjoin_vars (inv := fun rc mJ =>
    ∃ (stJ : PoolState) (vJ : AcbVal),
      (rc = 0#64 ∨ rc = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
      (rc = 1#64 →
        (∀ w : CComplex, vx.contains w → vy.contains w → vJ.contains w) ∧
        (ArbCtxPtrs ctx pool stJ scrPtr scrCap ⋆ AcbAt stJ resPtr vJ ⋆
          AcbAt stJ xPtr vx ⋆ AcbAt stJ yPtr vy ⋆ R) mJ) ∧
      (rc = 0#64 →
        (ArbCtxPtrs ctx pool stJ scrPtr scrCap ⋆ AcbSlot resPtr ⋆
          AcbAt stJ xPtr vx ⋆ AcbAt stJ yPtr vy ⋆ R) mJ))
  · rintro ⟨stJ, vJ, hr01, hwfJ, hExtJ, h1, h0⟩; wp_unfold
    rcases hr01 with rfl | rfl
    · exact (hQ 0#64 stJ vJ mJ (Or.inl rfl) hwfJ hExtJ).2 rfl (h0 rfl)
    · obtain ⟨hi, hmJ⟩ := h1 rfl
      exact (hQ 1#64 stJ vJ mJ (Or.inr rfl) hwfJ hExtJ).1 rfl hi hmJ
  · have h1 := q_acbSlot_unpack (by framecalc using hm : (AcbSlot resPtr ⋆ _) m)
    have h2 := q_acbAt_unpack (by framecalc using h1 : (AcbAt st xPtr vx ⋆ _) m)
    have h3 := q_acbAt_unpack (by framecalc using h2 : (AcbAt st yPtr vy ⋆ _) m)
    refine wp_call_spec hArbInt ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scrPtr, scrCap, st, vx.1, vy.1,
      ArbSlot (resPtr + 40#64) ⋆ ArbAt st (xPtr + 40#64) vx.2 ⋆ ArbAt st (yPtr + 40#64) vy.2 ⋆ R,
      hwf, by framecalc using h3,
      fun rc1 st1 vr1 m1 _ hwf1 hExt1 => ⟨fun h1 hi1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩
    · subst h1; dsimp only; fbranch hnz hz
      · have hm1a :=
          sep_mono (P' := ArbAt st1 (xPtr + 40#64) vx.2) (fun _ h => q_arbAt_mono hExt1 h)
          (by framecalc using hm1 : (ArbAt st (xPtr + 40#64) vx.2 ⋆ _) m1)
        have hm1m :=
          sep_mono (P' := ArbAt st1 (yPtr + 40#64) vy.2) (fun _ h => q_arbAt_mono hExt1 h)
          (by framecalc using hm1a : (ArbAt st (yPtr + 40#64) vy.2 ⋆ _) m1)
        wp_unfold
        refine wp_call_spec hArbInt ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, scrPtr, scrCap, st1, vx.2, vy.2,
          ArbAt st1 resPtr vr1 ⋆ ArbAt st1 xPtr vx.1 ⋆ ArbAt st1 yPtr vy.1 ⋆ R,
          hwf1, by framecalc using hm1m,
          fun rc2 st2 vr2 m2 _ hwf2 hExt2 => ⟨fun h2 hi2 hm2 => ?_, fun h0 hm2 => ?_⟩⟩
        · subst h2; dsimp only; fbranch hnz2 hz2
          · wp_unfold
            have hm2a := sep_mono (P' := ArbAt st2 resPtr vr1) (fun _ h => q_arbAt_mono hExt2 h)
              (by framecalc using hm2 : (ArbAt st1 resPtr vr1 ⋆ _) m2)
            have hm2b := sep_mono (P' := ArbAt st2 xPtr vx.1) (fun _ h => q_arbAt_mono hExt2 h)
              (by framecalc using hm2a : (ArbAt st1 xPtr vx.1 ⋆ _) m2)
            have hm2m := sep_mono (P' := ArbAt st2 yPtr vy.1) (fun _ h => q_arbAt_mono hExt2 h)
              (by framecalc using hm2b : (ArbAt st1 yPtr vy.1 ⋆ _) m2)
            have hp1 :=
              q_acbAt_pack (by framecalc using hm2m :
                (ArbAt st2 resPtr vr1 ⋆ ArbAt st2 (resPtr + 40#64) vr2 ⋆ _) m2)
            have hp2 :=
              q_acbAt_pack (by framecalc using hp1 :
                (ArbAt st2 xPtr vx.1 ⋆ ArbAt st2 (xPtr + 40#64) vx.2 ⋆ _) m2)
            have hp3 :=
              q_acbAt_pack (by framecalc using hp2 :
                (ArbAt st2 yPtr vy.1 ⋆ ArbAt st2 (yPtr + 40#64) vy.2 ⋆ _) m2)
            exact hJ 1#64 m2 ⟨st2, (vr1, vr2), Or.inr rfl, hwf2,
              PoolState.Extends.trans hExt1 hExt2,
              fun _ => ⟨fun w hwx hwy => ⟨hi1 w.1 hwx.1 hwy.1, hi2 w.2 hwx.2 hwy.2⟩, by
                framecalc using hp3⟩,
              fun h => absurd h (by decide)⟩
          · exact absurd hz2 (by decide)
        · subst h0; dsimp only; fbranch hnz2 hz2
          · exact absurd hnz2 (by decide)
          · wp_unfold
            have hs := q_arbAt_to_slot_sep (by framecalc using hm2 : (ArbAt st1 resPtr vr1 ⋆ _) m2)
            have hm2a := sep_mono (P' := ArbAt st2 xPtr vx.1) (fun _ h => q_arbAt_mono hExt2 h)
              (by framecalc using hs : (ArbAt st1 xPtr vx.1 ⋆ _) m2)
            have hm2m := sep_mono (P' := ArbAt st2 yPtr vy.1) (fun _ h => q_arbAt_mono hExt2 h)
              (by framecalc using hm2a : (ArbAt st1 yPtr vy.1 ⋆ _) m2)
            have hp1 :=
              q_acbSlot_pack (by framecalc using hm2m :
                (ArbSlot resPtr ⋆ ArbSlot (resPtr + 40#64) ⋆ _) m2)
            have hp2 :=
              q_acbAt_pack (by framecalc using hp1 :
                (ArbAt st2 xPtr vx.1 ⋆ ArbAt st2 (xPtr + 40#64) vx.2 ⋆ _) m2)
            have hp3 :=
              q_acbAt_pack (by framecalc using hp2 :
                (ArbAt st2 yPtr vy.1 ⋆ ArbAt st2 (yPtr + 40#64) vy.2 ⋆ _) m2)
            exact hJ 0#64 m2 ⟨st2, (.indet, .indet), Or.inl rfl, hwf2,
              PoolState.Extends.trans hExt1 hExt2,
              fun h => absurd h (by decide), fun _ => by framecalc using hp3⟩
      · exact absurd hz (by decide)
    · subst h0; dsimp only; fbranch hnz hz
      · exact absurd hnz (by decide)
      · wp_unfold
        have hm1a :=
          sep_mono (P' := ArbAt st1 (xPtr + 40#64) vx.2) (fun _ h => q_arbAt_mono hExt1 h)
          (by framecalc using hm1 : (ArbAt st (xPtr + 40#64) vx.2 ⋆ _) m1)
        have hm1m :=
          sep_mono (P' := ArbAt st1 (yPtr + 40#64) vy.2) (fun _ h => q_arbAt_mono hExt1 h)
          (by framecalc using hm1a : (ArbAt st (yPtr + 40#64) vy.2 ⋆ _) m1)
        have hp1 :=
          q_acbSlot_pack (by framecalc using hm1m :
            (ArbSlot resPtr ⋆ ArbSlot (resPtr + 40#64) ⋆ _) m1)
        have hp2 :=
          q_acbAt_pack (by framecalc using hp1 :
            (ArbAt st1 xPtr vx.1 ⋆ ArbAt st1 (xPtr + 40#64) vx.2 ⋆ _) m1)
        have hp3 :=
          q_acbAt_pack (by framecalc using hp2 :
            (ArbAt st1 yPtr vy.1 ⋆ ArbAt st1 (yPtr + 40#64) vy.2 ⋆ _) m1)
        exact hJ 0#64 m1 ⟨st1, (.indet, .indet), Or.inl rfl, hwf1, hExt1,
          fun h => absurd h (by decide), fun _ => by framecalc using hp3⟩

end

end LeanQbe.T.Examples.Flint.Proofs
