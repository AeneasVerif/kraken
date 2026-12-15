/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.QqbarGeom
public import LeanQbe.T.Examples.BRep.Spec.QqbarGeom
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
import LeanQbe.T.Examples.BRep.Proofs.QqbarGeomMath
import LeanQbe.T.Examples.BRep.Proofs.QqbarGeomWp
import LeanQbe.T.Examples.BRep.Proofs.QqbarGeomOpsWp
import LeanQbe.T.Examples.BRep.Proofs.QqbarGeomPredWp
import LeanQbe.T.Examples.Flint.Proofs.QqbarHeap
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 WP Proofs — 3D Orientation & Knife-Edge Sector Ordering (`Fns 19–23`)
  (`BRep/Proofs/QqbarGeomSectorWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`set_option framecalc.check true`,
`set_option framecalc.foldPk true`, `<= std3`, `0` `sorry`, `100%` `#assert_std3`) WP proofs for
Functions `19`–`23` of `BRep/Src/QqbarGeom.lean`:
* `19`: `brep_qqbar_det3_sgn_wp`
* `20`: `brep_qqbar_orient3d_wp`
* `21`: `brep_qqbar_halfplane_wp`
* `22`: `brep_qqbar_radial_cmp_wp`
* `23`: `brep_qqbar_sector_jet_cmp_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.QqbarGeom
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

/-! ## 1. `Arb`-Filtered Exact 3D Determinant & Orientation (`19`–`20`) -/

private theorem qg_arbVec3At_mono_sep {st st' : PoolState} {p : BitVec 64} {v0 v1 v2 : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (ArbVec3At st p v0 v1 v2 ⋆ R) m) : (ArbVec3At st' p v0 v1 v2 ⋆ R) m := by
  unfold ArbVec3At at hm ⊢
  have h0 := qg_arbAt_mono_sep hExt (by framecalc using hm : (ArbAt st p v0 ⋆ _) m)
  have h1 := qg_arbAt_mono_sep hExt (by framecalc using h0 : (ArbAt st (p + 40#64) v1 ⋆ _) m)
  have h2 := qg_arbAt_mono_sep hExt (by framecalc using h1 : (ArbAt st (p + 80#64) v2 ⋆ _) m)
  framecalc using h2

/-- `19`: `brep_qqbar_det3_sgn` WP proof. -/
public theorem brep_qqbar_det3_sgn_wp (Γ : Env)
    (hArbAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hArbDet2 : Γ.Has "brep_arb_det2" brepArbDet2Spec)
    (hArbDot3 : Γ.Has "brep_arb_dot3" brepArbDot3Spec)
    (hSgnFilt : Γ.Has "brep_arb_sgn_filter" brepArbSgnFilterSpec)
    (hArenaAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hVec3Init : Γ.Has "brep_qqbar_vec3_init" brepQqbarVec3InitSpec)
    (hInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hCross3d : Γ.Has "brep_qqbar_cross3d" brepQqbarCross3dSpec)
    (hDot3d : Γ.Has "brep_qqbar_dot3d" brepQqbarDot3dSpec)
    (hSgn : Γ.Has "brep_qqbar_sgn" brepQqbarSgnSpec) :
    ∀ xs m Q X, brepQqbarDet3SgnSpec xs m Q X →
      Func.wp Γ brep_qqbar_det3_sgn.body xs m Q X := by
  rintro ⟨ctxPtr, sgnPtr, uPtr, vPtr, wPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, oldSgn, vu, vv, vw, dU, dV, dW, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, brep_qqbar_det3_sgn, brep_qqbar_det3_sgn_body]
  rw [qg_qqbarCtx_eq] at hm
  have hArb0 := qqbarCtxPtrs_to_arbCtx (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  obtain ⟨hc0Lt, hsPos, hsFit, hmAcb⟩ := arbCtxPtrs_to_acbCtx hArb0
  have hldArb : loadVal m i64 (ctxPtr + 8#64) = some arbPtr :=
    loadVal_cell64 (by framecalc using hArb0)
  have hldS0 : loadVal m i64 (arbPtr + 8#64) = some s0 := arbCtxPtrs_load_scr hArb0
  have hldC0 : loadVal m i64 (arbPtr + 16#64) = some (BitVec.ofNat 64 c0) :=
    arbCtxPtrs_load_cap hArb0
  wp_unfold; refine ⟨arbPtr, hldArb, s0, hldS0, BitVec.ofNat 64 c0, hldC0, ?_⟩
  refine wp_call_spec hArbAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0, c0, BiPool.At poolPtr st ⋆ cell64 ctxPtr polyPtr ⋆
    cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
    FlintArenaAt arenaPtr ar ⋆ cell64 sgnPtr oldSgn ⋆
    WithDom (QqbarVec3At st uPtr vu) dU ⋆ WithDom (QqbarVec3At st vPtr vv) dV ⋆
    WithDom (QqbarVec3At st wPtr vw) dW ⋆ R,
    hc0Lt, hsPos, hsFit, by unfold AcbCtxPtrs at hmAcb; framecalc using hmAcb,
    fun a m1 haRes => ?_⟩
  dsimp only
  fjoin_vars (inv := fun fastOk mJ =>
    ∃ (stJ : PoolState) (sgnJ : BitVec 64),
      (fastOk = 0#64 ∨ fastOk = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
      (fastOk = 1#64 → sgnJ = BitVec.ofInt 64 (det3Sgn vu vv vw)) ∧
      ((a = 0#64 ∧
        (ArbCtxPtrs arbPtr poolPtr stJ s0 c0 ⋆ cell64 ctxPtr polyPtr ⋆
          cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
          cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆ cell64 sgnPtr sgnJ ⋆
         WithDom (QqbarVec3At stJ uPtr vu) dU ⋆ WithDom (QqbarVec3At stJ vPtr vv) dV ⋆
         WithDom (QqbarVec3At stJ wPtr vw) dW ⋆ R) mJ) ∨
       (a = s0 ∧ 160 ≤ c0 ∧
        (ArbCtxPtrs arbPtr poolPtr stJ (s0 + 160#64) (c0 - 160) ⋆ region s0 160 ⋆
          cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
          cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
         cell64 sgnPtr sgnJ ⋆ WithDom (QqbarVec3At stJ uPtr vu) dU ⋆
         WithDom (QqbarVec3At stJ vPtr vv) dV ⋆ WithDom (QqbarVec3At stJ wPtr vw) dW ⋆ R) mJ)))
  · rintro ⟨stJ, sgnJ, h01, hwfJ, hExtJ, hFastCert, hCase⟩
    obtain ⟨hokS, hokC, hmR⟩ := qg_arb_restore_to_qqbar (m := mJ) (used := 160)
      (R := cell64 sgnPtr sgnJ ⋆ WithDom (QqbarVec3At stJ uPtr vu) dU ⋆
      WithDom (QqbarVec3At stJ vPtr vv) dV ⋆ WithDom (QqbarVec3At stJ wPtr vw) dW ⋆
        R) hc0Lt hsPos hsFit
      (hCase.imp (fun ⟨h0, hm⟩ => ⟨h0, by framecalc using hm⟩)
        (fun ⟨h0, hL, hm⟩ => ⟨h0, hL, by framecalc using hm⟩))
    wp_unfold; refine ⟨hokS, hokC, ?_⟩
    fbranch hFastNz hFastZ
    · have h1 : fastOk = 1#64 := h01.resolve_left hFastNz
      exact hQ 1#64 sgnJ stJ _ (Or.inr (Or.inl rfl)) hwfJ hExtJ
        (fun _ => hFastCert h1) (by rw [qg_qqbarCtx_eq]; framecalc using hmR)
    · let ar0 : ArenaState := ar.clearRetired
      have hwf0 : ar0.Wf := ArenaState.Wf.clearRetired hwfAr
      have hret0 : ∀ k, ar0.retired k ↔ False := fun _ => Iff.rfl
      obtain ⟨hc0Lt', hsPos', hsFit', hldPoly, hldAr, hldTop, hu0⟩ := qg_enter_frame_unpack hmR
      refine ⟨polyPtr, hldPoly, arenaPtr, hldAr, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
      refine wp_call_spec hArenaAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar0, _, hwf0, by framecalc using hu0, fun t m2 htRes => ?_⟩
      dsimp only; fbranch htZ htNz
      · rcases htRes with ⟨_, hm2⟩ | ⟨_, hne, _⟩
        · wp_unfold
          have hBack := qg_arena_fail_back (m := m2) hc0Lt' hsPos' hsFit'
            (by dsimp only [ar0] at hm2; framecalc using hm2)
          exact hQ 0#64 sgnJ stJ m2 (Or.inl rfl) hwfJ hExtJ
            (fun h => absurd h (by decide)) (by framecalc using hBack)
        · exact absurd htZ hne
      · rcases htRes with ⟨h0, _⟩ | ⟨htEq, _, h416Le, hwf1, hExt01, hm2⟩
        · exact absurd h0 htNz
        have hal416 : (((if (4#64 * 104#64 : BitVec 64).toNat = 0 then 8
            else (4#64 * 104#64 : BitVec 64).toNat) + 7) / 8) * 8 = 416 := by decide
        rw [show (4 : BitVec 64) * 104 = 4#64 * 104#64 from rfl, hal416] at h416Le hwf1 hExt01 hm2
        let ar1 : ArenaState := ar0.bump 416
        have hCons01 : ar0.Conserves ar1 (fun _ => False) (inRange t 416) :=
          qg_conserves_bump hret0 (fun k => by rw [htEq])
        have hCons01' : ar0.Conserves ar1 (fun _ => False)
            (fun k => inRange t 312 k ∨ inRange (t + 312#64) 104 k) :=
          qg_conserves_congr hCons01 (fun _ => Iff.rfl)
            (fun k => inRange_add_iff (n1 := 312) (n2 := 104) (by decide))
        have hHdr := qg_region_split_qqbarVec3_and_hdr
          (by framecalc using hm2 : (region t 416 ⋆ _) m2)
        wp_unfold
        rw [show BitVec.signExtend 64 (3 : BitVec 32) * (104 : BitVec 64) = 312#64 by decide]
        refine wp_call_spec hVec3Init ?_; dsimp only [vals, Arg.val]
        refine ⟨_, by framecalc using hHdr, fun m3 hm3 => ?_⟩
        dsimp only
        refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
        refine ⟨_, by framecalc using hm3, fun m4 hm4 => ?_⟩
        dsimp only
        have hS0 := qg_vec3EmptySlot_to_withDom
          (by framecalc using hm4 : (QqbarVec3EmptySlot t ⋆ _) m4)
        have hS1 := qg_emptySlot_to_withDom_slot
          (by framecalc using hS0 : (QqbarEmptySlot (t + 312#64) ⋆ _) m4)
        have hCtx4 := qqbarCtxPtrs_pack hc0Lt' hsPos' hsFit' (m := m4) (by framecalc using hS1 :
          (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
           cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
           cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr stJ ⋆
           FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ _) m4)
        fjoin_vars (inv := fun rc mK =>
          ∃ (sgnK : BitVec 64) (stK : PoolState) (arK : ArenaState) (dDead : BitVec 64 → Prop),
            (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) ∧ stK.Wf ∧ stJ.Extends stK ∧
            arK.Wf ∧ ar0.Extends arK ∧ ar0.Conserves arK (fun _ => False) dDead ∧
            (rc = 1#64 → sgnK = BitVec.ofInt 64 (det3Sgn vu vv vw)) ∧
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stK arK s0 c0 ⋆
             cell64 sgnPtr sgnK ⋆ WithDom (QqbarVec3At stK uPtr vu) dU ⋆
             WithDom (QqbarVec3At stK vPtr vv) dV ⋆ WithDom (QqbarVec3At stK wPtr vw) dW ⋆
             MemDom dDead ⋆ MemDom ar.retired ⋆ R) mK)
        · rintro ⟨sgnK, stK, arK, dDead, hTri, hwfK, hExtJK, hwfArK, hExtArK, hConsK, hCertK, hmK⟩
          obtain ⟨hokRel, hmRel⟩ := qg_release_frame_ok hwfArK hExtArK hConsK
            (by framecalc using hmK :
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stK arK s0 c0 ⋆
               MemDom dDead ⋆ MemDom ar.retired ⋆ _) mK)
          wp_unfold; refine ⟨hokRel, ?_⟩
          exact hQ rc sgnK stK _ hTri hwfK (PoolState.Extends.trans hExtJ hExtJK) hCertK
            (by framecalc using hmRel)
        · refine wp_call_spec hCross3d ?_; dsimp only [vals, Arg.val]
          refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, stJ, ar1, vv, vw,
            inRange t 312, dV, dW, _, hwfJ, hwf1, by rw [qg_qqbarCtx_eq]; framecalc using hCtx4,
            fun rc1 st5 ar2 dCx m5 _ hwf5 hExtJ5 hwfAr2 hExt12 hCons12 =>
              ⟨fun h1 hm5 => ?_, fun h0 hm5 => ?_⟩⟩
          · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
            rw [qg_qqbarCtx_eq] at hm5
            have hExtAr02 := ArenaState.Extends.trans hExt01 hExt12
            have hCons02 := ArenaState.Conserves.trans hExt01 hExt12 hwfAr2 hCons01'
              (qg_conserves_or_right hCons12)
            have hU5 := qg_withDom_qqbarVec3_mono_sep hExtJ5
              (by framecalc using hm5 : (WithDom (QqbarVec3At stJ uPtr vu) dU ⋆ _) m5)
            refine wp_call_spec hDot3d ?_; dsimp only [vals, Arg.val]
            refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st5, ar2, vu, cross3dVal vv vw,
              inRange (t + 312#64) 104, dU, dCx, _, hwf5, hwfAr2,
              by rw [qg_qqbarCtx_eq]; framecalc using hU5,
              fun rc2 st6 ar3 dDet m6 _ hwf6 hExt56 hwfAr3 hExt23 hCons23 =>
                ⟨fun h1 hm6 => ?_, fun h0 hm6 => ?_⟩⟩
            · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
              rw [qg_qqbarCtx_eq] at hm6
              have hExtJ6 := PoolState.Extends.trans hExtJ5 hExt56
              have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExt23
              have hCons03 := ArenaState.Conserves.trans hExtAr02 hExt23 hwfAr3 hCons02
                (qg_conserves_or_left hCons23)
              refine wp_call_spec hSgn ?_; dsimp only [vals, Arg.val]
              refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st6, ar3, sgnJ,
                det3Val vu vv vw, dDet, _, hwf6, hwfAr3,
                by rw [qg_qqbarCtx_eq]; unfold det3Val; framecalc using hm6,
                fun rcS sgnS st7 m7 hTri hwf7 hExt67 hCertS hm7 => ?_⟩
              dsimp only; wp_unfold; rw [qg_qqbarCtx_eq] at hm7
              have hExt57 := PoolState.Extends.trans hExt56 hExt67
              have hU7 := qg_withDom_qqbarVec3_mono_sep hExt67
                (by framecalc using hm7 : (WithDom (QqbarVec3At st6 uPtr vu) dU ⋆ _) m7)
              have hV7 := qg_withDom_qqbarVec3_mono_sep hExt57
                (by framecalc using hU7 : (WithDom (QqbarVec3At st5 vPtr vv) dV ⋆ _) m7)
              have hW7 := qg_withDom_qqbarVec3_mono_sep hExt57
                (by framecalc using hV7 : (WithDom (QqbarVec3At st5 wPtr vw) dW ⋆ _) m7)
              have hDead := qg_memDom_of_2 (by framecalc using hW7 :
                (WithDom (QqbarVec3At st6 t (cross3dVal vv vw)) dCx ⋆
                 WithDom (QqbarRealAt st7 (t + 312#64) (det3Val vu vv vw)) dDet ⋆ _) m7)
              exact hJ rcS m7 ⟨sgnS, st7, ar3, fun k => dCx k ∨ dDet k, hTri, hwf7,
                PoolState.Extends.trans hExtJ6 hExt67, hwfAr3, hExtAr03, hCons03,
                fun h1' => hCertS h1', by framecalc using hDead⟩
            · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
              rw [qg_qqbarCtx_eq] at hm6
              have hExtJ6 := PoolState.Extends.trans hExtJ5 hExt56
              have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExt23
              have hCons03 := ArenaState.Conserves.trans hExtAr02 hExt23 hwfAr3 hCons02
                (qg_conserves_or_left hCons23)
              have hV6 := qg_withDom_qqbarVec3_mono_sep hExt56
                (by framecalc using hm6 : (WithDom (QqbarVec3At st5 vPtr vv) dV ⋆ _) m6)
              have hW6 := qg_withDom_qqbarVec3_mono_sep hExt56
                (by framecalc using hV6 : (WithDom (QqbarVec3At st5 wPtr vw) dW ⋆ _) m6)
              have hDead := qg_memDom_of_2 (by framecalc using hW6 :
                (WithDom (QqbarVec3At st6 t (cross3dVal vv vw)) dCx ⋆
                 WithDom (QqbarSlot (t + 312#64)) dDet ⋆ _) m6)
              exact hJ 0#64 m6 ⟨sgnJ, st6, ar3, fun k => dCx k ∨ dDet k, Or.inl rfl, hwf6, hExtJ6,
                hwfAr3, hExtAr03, hCons03, fun h => absurd h (by decide), by framecalc using hDead⟩
          · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
            rw [qg_qqbarCtx_eq] at hm5
            have hExtAr02 := ArenaState.Extends.trans hExt01 hExt12
            have hCons02 := ArenaState.Conserves.trans hExt01 hExt12 hwfAr2 hCons01'
              (qg_conserves_or_right hCons12)
            have hU5 := qg_withDom_qqbarVec3_mono_sep hExtJ5
              (by framecalc using hm5 : (WithDom (QqbarVec3At stJ uPtr vu) dU ⋆ _) m5)
            have hDead := qg_memDom_of_2 (by framecalc using hU5 :
              (WithDom (QqbarVec3Slot t) dCx ⋆
               WithDom (QqbarSlot (t + 312#64)) (inRange (t + 312#64) 104) ⋆ _) m5)
            exact hJ 0#64 m5 ⟨sgnJ, st5, ar2, fun k => dCx k ∨ inRange (t + 312#64) 104 k,
              Or.inl rfl, hwf5, hExtJ5, hwfAr2, hExtAr02, hCons02,
              fun h => absurd h (by decide), by framecalc using hDead⟩
  · fbranch haNz haZ
    · rcases haRes with ⟨h0, _⟩ | ⟨haEq, _, h160Le, hm1⟩
      · exact absurd h0 haNz
      subst a
      have hal160 : (((if (4#64 * 40#64 : BitVec 64).toNat = 0 then 8
          else (4#64 * 40#64 : BitVec 64).toNat) + 7) / 8) * 8 = 160 := by decide
      rw [show (4 : BitVec 64) * 40 = 4#64 * 40#64 from rfl, hal160] at h160Le hm1
      obtain ⟨hLt', hPos', hFit'⟩ := arbCtxPtrs_sub_bounds hc0Lt hsPos hsFit h160Le
      have hSubCtx := acbCtxPtrs_to_arbCtx hLt' hPos' hFit'
        (by unfold AcbCtxPtrs; framecalc using hm1 :
          (AcbCtxPtrs arbPtr poolPtr st (s0 + 160#64) (c0 - 160) ⋆
            (region s0 160 ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
              cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
              FlintArenaAt arenaPtr ar ⋆ cell64 sgnPtr oldSgn ⋆
             WithDom (QqbarVec3At st uPtr vu) dU ⋆ WithDom (QqbarVec3At st vPtr vv) dV ⋆
             WithDom (QqbarVec3At st wPtr vw) dW ⋆ R)) m1)
      have hSl := qg_region_split_arb4 (by framecalc using hSubCtx : (region s0 160 ⋆ _) m1)
      obtain ⟨ux, uy, uz, Ru, huC, hmU, hPackU⟩ := qg_withDom_vec3_unpack_re
        (by framecalc using hSl : (WithDom (QqbarVec3At st uPtr vu) dU ⋆ _) m1)
      obtain ⟨vx, vy, vz, Rv, hvC, hmV, hPackV⟩ := qg_withDom_vec3_unpack_re
        (by framecalc using hmU : (WithDom (QqbarVec3At st vPtr vv) dV ⋆ _) m1)
      obtain ⟨wx, wy, wz, Rw, hwC, hmW, hPackW⟩ := qg_withDom_vec3_unpack_re
        (by framecalc using hmV : (WithDom (QqbarVec3At st wPtr vw) dW ⋆ _) m1)
      fjoin_vars (inv := fun fastOk mJ =>
        ∃ (stJ : PoolState) (sgnJ : BitVec 64),
          (fastOk = 0#64 ∨ fastOk = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
          (fastOk = 1#64 → sgnJ = BitVec.ofInt 64 (det3Sgn vu vv vw)) ∧
          (ArbCtxPtrs arbPtr poolPtr stJ (s0 + 160#64) (c0 - 160) ⋆ ArbSlot s0 ⋆
           ArbSlot (s0 + 40#64) ⋆ ArbSlot (s0 + 80#64) ⋆ ArbSlot (s0 + 120#64) ⋆
             cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
             cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
           cell64 sgnPtr sgnJ ⋆
           ArbAt stJ (uPtr + 24#64) ux ⋆ ArbAt stJ (uPtr + 128#64) uy ⋆
             ArbAt stJ (uPtr + 232#64) uz ⋆
           ArbAt stJ (vPtr + 24#64) vx ⋆ ArbAt stJ (vPtr + 128#64) vy ⋆
             ArbAt stJ (vPtr + 232#64) vz ⋆
           ArbAt stJ (wPtr + 24#64) wx ⋆ ArbAt stJ (wPtr + 128#64) wy ⋆
             ArbAt stJ (wPtr + 232#64) wz ⋆
           Ru ⋆ Rv ⋆ Rw ⋆ R) mJ)
      · rintro ⟨stJ, sgnJ, h01, hwfJ, hExtJ, hFastCert, hmJ⟩
        have hReg := qg_collapse_arb4 (p := s0) (m := mJ) (by framecalc using hmJ :
          (ArbSlot s0 ⋆ ArbSlot (s0 + 40#64) ⋆ ArbSlot (s0 + 80#64) ⋆ ArbSlot (s0 + 120#64) ⋆ _) mJ)
        have hW' := hPackW stJ _ mJ hExtJ (by framecalc using hReg)
        have hV' := hPackV stJ _ mJ hExtJ (by framecalc using hW')
        have hU' := hPackU stJ _ mJ hExtJ (by framecalc using hV')
        exact hJ fastOk mJ ⟨stJ, sgnJ, h01, hwfJ, hExtJ, hFastCert,
          Or.inr ⟨rfl, h160Le, by framecalc using hU'⟩⟩
      · refine wp_call_spec hArbDet2 ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨poolPtr, s0 + 160#64, st, c0 - 160, vy, vz, wy, wz, _, hwfSt,
          by rw [qg_arbCtx_eq]; framecalc using hmW,
          fun rc1 st2 c0v m2 _ hwf2 hExt12 => ⟨fun h1 hI0 hm2 => ?_, fun h0 hm2 => ?_⟩⟩
        · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          rw [show BitVec.signExtend 64 (1 : BitVec 32) * (40 : BitVec 64) = 40#64 by decide]
          rw [qg_arbCtx_eq] at hm2
          have hVx := qg_arbAt_mono_sep hExt12
            (by framecalc using hm2 : (ArbAt st (vPtr + 24#64) vx ⋆ _) m2)
          have hWx := qg_arbAt_mono_sep hExt12
            (by framecalc using hVx : (ArbAt st (wPtr + 24#64) wx ⋆ _) m2)
          refine wp_call_spec hArbDet2 ?_; dsimp only [vals, Arg.val]
          refine ⟨poolPtr, s0 + 160#64, st2, c0 - 160, vz, vx, wz, wx, _, hwf2,
            by rw [qg_arbCtx_eq]; framecalc using hWx,
            fun rc2 st3 c1v m3 _ hwf3 hExt23 => ⟨fun h1 hI1 hm3 => ?_, fun h0 hm3 => ?_⟩⟩
          · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
            rw [show BitVec.signExtend 64 (2 : BitVec 32) * (40 : BitVec 64) = 80#64 by decide]
            rw [qg_arbCtx_eq] at hm3
            have hExt13 := PoolState.Extends.trans hExt12 hExt23
            have hVy := qg_arbAt_mono_sep hExt23
              (by framecalc using hm3 : (ArbAt st2 (vPtr + 128#64) vy ⋆ _) m3)
            have hWy := qg_arbAt_mono_sep hExt23
              (by framecalc using hVy : (ArbAt st2 (wPtr + 128#64) wy ⋆ _) m3)
            refine wp_call_spec hArbDet2 ?_; dsimp only [vals, Arg.val]
            refine ⟨poolPtr, s0 + 160#64, st3, c0 - 160, vx, vy, wx, wy, _, hwf3,
              by rw [qg_arbCtx_eq]; framecalc using hWy,
              fun rc3 st4 c2v m4 _ hwf4 hExt34 => ⟨fun h1 hI2 hm4 => ?_, fun h0 hm4 => ?_⟩⟩
            · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
              rw [show BitVec.signExtend 64 (3 : BitVec 32) * (40 : BitVec 64) = 120#64 by decide]
              rw [qg_arbCtx_eq] at hm4
              have hExt14 := PoolState.Extends.trans hExt13 hExt34
              have hExt24 := PoolState.Extends.trans hExt23 hExt34
              have hUx := qg_arbAt_mono_sep hExt14
                (by framecalc using hm4 : (ArbAt st (uPtr + 24#64) ux ⋆ _) m4)
              have hUy := qg_arbAt_mono_sep hExt14
                (by framecalc using hUx : (ArbAt st (uPtr + 128#64) uy ⋆ _) m4)
              have hUz := qg_arbAt_mono_sep hExt14
                (by framecalc using hUy : (ArbAt st (uPtr + 232#64) uz ⋆ _) m4)
              have hC0 := qg_arbAt_mono_sep hExt24
                (by framecalc using hUz : (ArbAt st2 s0 c0v ⋆ _) m4)
              have hC1 := qg_arbAt_mono_sep hExt34
                (by framecalc using hC0 : (ArbAt st3 (s0 + 40#64) c1v ⋆ _) m4)
              refine wp_call_spec hArbDot3 ?_; dsimp only [vals, Arg.val]
              refine ⟨poolPtr, s0 + 160#64, st4, c0 - 160, ux, uy, uz, c0v, c1v, c2v, _, hwf4,
                by rw [qg_arbCtx_eq]; unfold ArbVec3At; framecalc using hC1,
                fun rc4 st5 vdet m5 _ hwf5 hExt45 => ⟨fun h1 hID hm5 => ?_, fun h0 hm5 => ?_⟩⟩
              · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                rw [show BitVec.signExtend 64 (3 : BitVec 32) * (40 : BitVec 64) = 120#64 by decide]
                rw [qg_arbCtx_eq] at hm5
                refine qg_arb_sgn_filter_step hSgnFilt hwf5 (by framecalc using hm5 :
                  (ArbCtxPtrs arbPtr poolPtr st5 (s0 + 160#64) (c0 - 160) ⋆
                   cell64 sgnPtr oldSgn ⋆ ArbAt st5 (s0 + 120#64) vdet ⋆ _) m5)
                  (fun rcF sgn6 m6 hF01 hFCert hm6 => ?_)
                dsimp only; wp_unfold
                have hExt15 := PoolState.Extends.trans hExt14 hExt45
                have hExt35 := PoolState.Extends.trans hExt34 hExt45
                have hVz := qg_arbAt_mono_sep hExt35
                  (by framecalc using hm6 : (ArbAt st3 (vPtr + 232#64) vz ⋆ _) m6)
                have hWz := qg_arbAt_mono_sep hExt35
                  (by framecalc using hVz : (ArbAt st3 (wPtr + 232#64) wz ⋆ _) m6)
                have hVx' := qg_arbAt_mono_sep hExt45
                  (by framecalc using hWz : (ArbAt st4 (vPtr + 24#64) vx ⋆ _) m6)
                have hVy' := qg_arbAt_mono_sep hExt45
                  (by framecalc using hVx' : (ArbAt st4 (vPtr + 128#64) vy ⋆ _) m6)
                have hWx' := qg_arbAt_mono_sep hExt45
                  (by framecalc using hVy' : (ArbAt st4 (wPtr + 24#64) wx ⋆ _) m6)
                have hWy' := qg_arbAt_mono_sep hExt45
                  (by framecalc using hWx' : (ArbAt st4 (wPtr + 128#64) wy ⋆ _) m6)
                have hS3 := q_arbAt_to_slot_sep
                  (by framecalc using hWy' : (ArbAt st5 (s0 + 120#64) vdet ⋆ _) m6)
                have hS012 := qg_arbVec3At_to_slot_sep
                  (by framecalc using hS3 : (ArbVec3At st5 s0 c0v c1v c2v ⋆ _) m6)
                unfold ArbVec3Slot at hS012
                exact hJ rcF m6 ⟨st5, sgn6, hF01, hwf5, hExt15,
                  fun h1' => hFCert h1' (det3Val vu vv vw)
                    (hID vu (cross3dVal vv vw) huC
                      ⟨hI0 _ _ _ _ hvC.2.1 hvC.2.2 hwC.2.1 hwC.2.2,
                       hI1 _ _ _ _ hvC.2.2 hvC.1 hwC.2.2 hwC.1,
                       hI2 _ _ _ _ hvC.1 hvC.2.1 hwC.1 hwC.2.1⟩),
                  by framecalc using hS012⟩
              · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
                rw [qg_arbCtx_eq] at hm5
                have hExt15 := PoolState.Extends.trans hExt14 hExt45
                have hExt35 := PoolState.Extends.trans hExt34 hExt45
                have hVz := qg_arbAt_mono_sep hExt35
                  (by framecalc using hm5 : (ArbAt st3 (vPtr + 232#64) vz ⋆ _) m5)
                have hWz := qg_arbAt_mono_sep hExt35
                  (by framecalc using hVz : (ArbAt st3 (wPtr + 232#64) wz ⋆ _) m5)
                have hVx' := qg_arbAt_mono_sep hExt45
                  (by framecalc using hWz : (ArbAt st4 (vPtr + 24#64) vx ⋆ _) m5)
                have hVy' := qg_arbAt_mono_sep hExt45
                  (by framecalc using hVx' : (ArbAt st4 (vPtr + 128#64) vy ⋆ _) m5)
                have hWx' := qg_arbAt_mono_sep hExt45
                  (by framecalc using hVy' : (ArbAt st4 (wPtr + 24#64) wx ⋆ _) m5)
                have hWy' := qg_arbAt_mono_sep hExt45
                  (by framecalc using hWx' : (ArbAt st4 (wPtr + 128#64) wy ⋆ _) m5)
                have hS012 := qg_arbVec3At_to_slot_sep
                  (by framecalc using hWy' : (ArbVec3At st5 s0 c0v c1v c2v ⋆ _) m5)
                unfold ArbVec3Slot at hS012
                exact hJ 0#64 m5 ⟨st5, oldSgn, Or.inl rfl, hwf5, hExt15,
                  fun h => absurd h (by decide), by framecalc using hS012⟩
            · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
              rw [qg_arbCtx_eq] at hm4
              have hExt14 := PoolState.Extends.trans hExt13 hExt34
              have hUx := qg_arbAt_mono_sep hExt14
                (by framecalc using hm4 : (ArbAt st (uPtr + 24#64) ux ⋆ _) m4)
              have hUy := qg_arbAt_mono_sep hExt14
                (by framecalc using hUx : (ArbAt st (uPtr + 128#64) uy ⋆ _) m4)
              have hUz := qg_arbAt_mono_sep hExt14
                (by framecalc using hUy : (ArbAt st (uPtr + 232#64) uz ⋆ _) m4)
              have hVz := qg_arbAt_mono_sep hExt34
                (by framecalc using hUz : (ArbAt st3 (vPtr + 232#64) vz ⋆ _) m4)
              have hWz := qg_arbAt_mono_sep hExt34
                (by framecalc using hVz : (ArbAt st3 (wPtr + 232#64) wz ⋆ _) m4)
              have hS0 := q_arbAt_to_slot_sep (by framecalc using hWz : (ArbAt st2 s0 c0v ⋆ _) m4)
              have hS1 := q_arbAt_to_slot_sep
                (by framecalc using hS0 : (ArbAt st3 (s0 + 40#64) c1v ⋆ _) m4)
              exact hJ 0#64 m4 ⟨st4, oldSgn, Or.inl rfl, hwf4, hExt14,
                fun h => absurd h (by decide), by framecalc using hS1⟩
          · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
            rw [qg_arbCtx_eq] at hm3
            have hExt13 := PoolState.Extends.trans hExt12 hExt23
            have hUx := qg_arbAt_mono_sep hExt13
              (by framecalc using hm3 : (ArbAt st (uPtr + 24#64) ux ⋆ _) m3)
            have hUy := qg_arbAt_mono_sep hExt13
              (by framecalc using hUx : (ArbAt st (uPtr + 128#64) uy ⋆ _) m3)
            have hUz := qg_arbAt_mono_sep hExt13
              (by framecalc using hUy : (ArbAt st (uPtr + 232#64) uz ⋆ _) m3)
            have hVy := qg_arbAt_mono_sep hExt23
              (by framecalc using hUz : (ArbAt st2 (vPtr + 128#64) vy ⋆ _) m3)
            have hWy := qg_arbAt_mono_sep hExt23
              (by framecalc using hVy : (ArbAt st2 (wPtr + 128#64) wy ⋆ _) m3)
            have hS0 := q_arbAt_to_slot_sep (by framecalc using hWy : (ArbAt st2 s0 c0v ⋆ _) m3)
            exact hJ 0#64 m3 ⟨st3, oldSgn, Or.inl rfl, hwf3, hExt13,
              fun h => absurd h (by decide), by framecalc using hS0⟩
        · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
          rw [qg_arbCtx_eq] at hm2
          have hUx := qg_arbAt_mono_sep hExt12
            (by framecalc using hm2 : (ArbAt st (uPtr + 24#64) ux ⋆ _) m2)
          have hUy := qg_arbAt_mono_sep hExt12
            (by framecalc using hUx : (ArbAt st (uPtr + 128#64) uy ⋆ _) m2)
          have hUz := qg_arbAt_mono_sep hExt12
            (by framecalc using hUy : (ArbAt st (uPtr + 232#64) uz ⋆ _) m2)
          have hVx := qg_arbAt_mono_sep hExt12
            (by framecalc using hUz : (ArbAt st (vPtr + 24#64) vx ⋆ _) m2)
          have hWx := qg_arbAt_mono_sep hExt12
            (by framecalc using hVx : (ArbAt st (wPtr + 24#64) wx ⋆ _) m2)
          exact hJ 0#64 m2 ⟨st2, oldSgn, Or.inl rfl, hwf2, hExt12,
            fun h => absurd h (by decide), by framecalc using hWx⟩
    · rcases haRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
      · have hCtx := acbCtxPtrs_to_arbCtx hc0Lt hsPos hsFit
          (by unfold AcbCtxPtrs; framecalc using hm1 :
            (AcbCtxPtrs arbPtr poolPtr st s0 c0 ⋆
              (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
                cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
                cell64 sgnPtr oldSgn ⋆ WithDom (QqbarVec3At st uPtr vu) dU ⋆
               WithDom (QqbarVec3At st vPtr vv) dV ⋆ WithDom (QqbarVec3At st wPtr vw) dW ⋆ R)) m1)
        exact hJ 0#64 m1 ⟨st, oldSgn, Or.inl rfl, hwfSt, PoolState.Extends.refl st,
          fun h => absurd h (by decide), Or.inl ⟨haZ, by framecalc using hCtx⟩⟩
      · exact absurd haZ hne

/-- `20`: `brep_qqbar_orient3d` WP proof. -/
public theorem brep_qqbar_orient3d_wp (Γ : Env)
    (hArbAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hArbSub3 : Γ.Has "brep_arb_vec3_sub" brepArbVec3SubSpec)
    (hArbDet3 : Γ.Has "brep_arb_det3" brepArbDet3Spec)
    (hSgnFilt : Γ.Has "brep_arb_sgn_filter" brepArbSgnFilterSpec)
    (hArenaAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hVec3Init : Γ.Has "brep_qqbar_vec3_init" brepQqbarVec3InitSpec)
    (hVec3Sub : Γ.Has "brep_qqbar_vec3_sub" brepQqbarVec3SubSpec)
    (hDet3Sgn : Γ.Has "brep_qqbar_det3_sgn" brepQqbarDet3SgnSpec) :
    ∀ xs m Q X, brepQqbarOrient3dSpec xs m Q X →
      Func.wp Γ brep_qqbar_orient3d.body xs m Q X := by
  rintro ⟨ctxPtr, sgnPtr, aPtr, bPtr, cPtr, dPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, oldSgn, va, vb, vc, vd,
     dA, dB, dC, dD, R, hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, brep_qqbar_orient3d, brep_qqbar_orient3d_body]
  rw [qg_qqbarCtx_eq] at hm
  have hArb0 := qqbarCtxPtrs_to_arbCtx (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  obtain ⟨hc0Lt, hsPos, hsFit, hmAcb⟩ := arbCtxPtrs_to_acbCtx hArb0
  have hldArb : loadVal m i64 (ctxPtr + 8#64) = some arbPtr :=
    loadVal_cell64 (by framecalc using hArb0)
  have hldS0 : loadVal m i64 (arbPtr + 8#64) = some s0 := arbCtxPtrs_load_scr hArb0
  have hldC0 : loadVal m i64 (arbPtr + 16#64) = some (BitVec.ofNat 64 c0) :=
    arbCtxPtrs_load_cap hArb0
  wp_unfold; refine ⟨arbPtr, hldArb, s0, hldS0, BitVec.ofNat 64 c0, hldC0, ?_⟩
  refine wp_call_spec hArbAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0, c0, BiPool.At poolPtr st ⋆ cell64 ctxPtr polyPtr ⋆
    cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
    FlintArenaAt arenaPtr ar ⋆ cell64 sgnPtr oldSgn ⋆
    WithDom (QqbarVec3At st aPtr va) dA ⋆ WithDom (QqbarVec3At st bPtr vb) dB ⋆
    WithDom (QqbarVec3At st cPtr vc) dC ⋆ WithDom (QqbarVec3At st dPtr vd) dD ⋆ R,
    hc0Lt, hsPos, hsFit, by unfold AcbCtxPtrs at hmAcb; framecalc using hmAcb,
    fun w m1 hwRes => ?_⟩
  dsimp only
  fjoin_vars (inv := fun fastOk mJ =>
    ∃ (stJ : PoolState) (sgnJ : BitVec 64),
      (fastOk = 0#64 ∨ fastOk = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
      (fastOk = 1#64 → sgnJ = BitVec.ofInt 64 (orient3dSgn va vb vc vd)) ∧
      ((w = 0#64 ∧
        (ArbCtxPtrs arbPtr poolPtr stJ s0 c0 ⋆ cell64 ctxPtr polyPtr ⋆
          cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
          cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆ cell64 sgnPtr sgnJ ⋆
         WithDom (QqbarVec3At stJ aPtr va) dA ⋆ WithDom (QqbarVec3At stJ bPtr vb) dB ⋆
         WithDom (QqbarVec3At stJ cPtr vc) dC ⋆ WithDom (QqbarVec3At stJ dPtr vd) dD ⋆ R) mJ) ∨
       (w = s0 ∧ 400 ≤ c0 ∧
        (ArbCtxPtrs arbPtr poolPtr stJ (s0 + 400#64) (c0 - 400) ⋆ region s0 400 ⋆
          cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
          cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
         cell64 sgnPtr sgnJ ⋆ WithDom (QqbarVec3At stJ aPtr va) dA ⋆
         WithDom (QqbarVec3At stJ bPtr vb) dB ⋆ WithDom (QqbarVec3At stJ cPtr vc) dC ⋆
         WithDom (QqbarVec3At stJ dPtr vd) dD ⋆ R) mJ)))
  · rintro ⟨stJ, sgnJ, h01, hwfJ, hExtJ, hFastCert, hCase⟩
    obtain ⟨hokS, hokC, hmR⟩ := qg_arb_restore_to_qqbar (m := mJ) (used := 400)
      (R := cell64 sgnPtr sgnJ ⋆ WithDom (QqbarVec3At stJ aPtr va) dA ⋆
      WithDom (QqbarVec3At stJ bPtr vb) dB ⋆ WithDom (QqbarVec3At stJ cPtr vc) dC ⋆
      WithDom (QqbarVec3At stJ dPtr vd) dD ⋆ R) hc0Lt hsPos hsFit
      (hCase.imp (fun ⟨h0, hm⟩ => ⟨h0, by framecalc using hm⟩)
        (fun ⟨h0, hL, hm⟩ => ⟨h0, hL, by framecalc using hm⟩))
    wp_unfold; refine ⟨hokS, hokC, ?_⟩
    fbranch hFastNz hFastZ
    · have h1 : fastOk = 1#64 := h01.resolve_left hFastNz
      exact hQ 1#64 sgnJ stJ _ (Or.inr (Or.inl rfl)) hwfJ hExtJ
        (fun _ => hFastCert h1) (by rw [qg_qqbarCtx_eq]; framecalc using hmR)
    · let ar0 : ArenaState := ar.clearRetired
      have hwf0 : ar0.Wf := ArenaState.Wf.clearRetired hwfAr
      have hret0 : ∀ k, ar0.retired k ↔ False := fun _ => Iff.rfl
      obtain ⟨hc0Lt', hsPos', hsFit', hldPoly, hldAr, hldTop, hu0⟩ := qg_enter_frame_unpack hmR
      refine ⟨polyPtr, hldPoly, arenaPtr, hldAr, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
      refine wp_call_spec hArenaAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar0, _, hwf0, by framecalc using hu0, fun dv m2 hdvRes => ?_⟩
      dsimp only; fbranch hdvZ hdvNz
      · rcases hdvRes with ⟨_, hm2⟩ | ⟨_, hne, _⟩
        · wp_unfold
          have hBack := qg_arena_fail_back (m := m2) hc0Lt' hsPos' hsFit'
            (by dsimp only [ar0] at hm2; framecalc using hm2)
          exact hQ 0#64 sgnJ stJ m2 (Or.inl rfl) hwfJ hExtJ
            (fun h => absurd h (by decide)) (by framecalc using hBack)
        · exact absurd hdvZ hne
      · rcases hdvRes with ⟨h0, _⟩ | ⟨hdvEq, _, h936Le, hwf1, hExt01, hm2⟩
        · exact absurd h0 hdvNz
        have hal936 : (((if (3#64 * 312#64 : BitVec 64).toNat = 0 then 8
            else (3#64 * 312#64 : BitVec 64).toNat) + 7) / 8) * 8 = 936 := by decide
        rw [show (3 : BitVec 64) * 312 = 3#64 * 312#64 from rfl, hal936] at h936Le hwf1 hExt01 hm2
        let ar1 : ArenaState := ar0.bump 936
        have hCons01 : ar0.Conserves ar1 (fun _ => False) (inRange dv 936) :=
          qg_conserves_bump hret0 (fun k => by rw [hdvEq])
        have hCons01' : ar0.Conserves ar1 (fun _ => False)
            (fun k => inRange dv 312 k ∨ inRange (dv + 312#64) 312 k ∨
              inRange (dv + 624#64) 312 k) :=
          qg_conserves_congr hCons01 (fun _ => Iff.rfl) (qg_inRange936_iff dv)
        have hHdr := qg_region_split_qqbarVec3_3
          (by framecalc using hm2 : (region dv 936 ⋆ _) m2)
        refine wp_call_spec hVec3Init ?_; dsimp only [vals, Arg.val]
        refine ⟨_, by framecalc using hHdr, fun m3 hm3 => ?_⟩
        dsimp only; wp_unfold
        rw [show BitVec.signExtend 64 (1 : BitVec 32) * (312 : BitVec 64) = 312#64 by decide]
        refine wp_call_spec hVec3Init ?_; dsimp only [vals, Arg.val]
        refine ⟨_, by framecalc using hm3, fun m4 hm4 => ?_⟩
        dsimp only; wp_unfold
        rw [show BitVec.signExtend 64 (2 : BitVec 32) * (312 : BitVec 64) = 624#64 by decide]
        refine wp_call_spec hVec3Init ?_; dsimp only [vals, Arg.val]
        refine ⟨_, by framecalc using hm4, fun m5 hm5 => ?_⟩
        dsimp only
        have hS0 := qg_vec3EmptySlot_to_withDom
          (by framecalc using hm5 : (QqbarVec3EmptySlot dv ⋆ _) m5)
        have hS1 := qg_vec3EmptySlot_to_withDom
          (by framecalc using hS0 : (QqbarVec3EmptySlot (dv + 312#64) ⋆ _) m5)
        have hS2 := qg_vec3EmptySlot_to_withDom
          (by framecalc using hS1 : (QqbarVec3EmptySlot (dv + 624#64) ⋆ _) m5)
        have hCtx5 := qqbarCtxPtrs_pack hc0Lt' hsPos' hsFit' (m := m5) (by framecalc using hS2 :
          (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
           cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
           cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr stJ ⋆
           FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ _) m5)
        fjoin_vars (inv := fun rc mK =>
          ∃ (sgnK : BitVec 64) (stK : PoolState) (arK : ArenaState) (dDead : BitVec 64 → Prop),
            (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) ∧ stK.Wf ∧ stJ.Extends stK ∧
            arK.Wf ∧ ar0.Extends arK ∧ ar0.Conserves arK (fun _ => False) dDead ∧
            (rc = 1#64 → sgnK = BitVec.ofInt 64 (orient3dSgn va vb vc vd)) ∧
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stK arK s0 c0 ⋆
             cell64 sgnPtr sgnK ⋆ WithDom (QqbarVec3At stK aPtr va) dA ⋆
             WithDom (QqbarVec3At stK bPtr vb) dB ⋆ WithDom (QqbarVec3At stK cPtr vc) dC ⋆
             WithDom (QqbarVec3At stK dPtr vd) dD ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆ R) mK)
        · rintro ⟨sgnK, stK, arK, dDead, hTri, hwfK, hExtJK, hwfArK, hExtArK, hConsK, hCertK, hmK⟩
          obtain ⟨hokRel, hmRel⟩ := qg_release_frame_ok hwfArK hExtArK hConsK
            (by framecalc using hmK :
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stK arK s0 c0 ⋆
               MemDom dDead ⋆ MemDom ar.retired ⋆ _) mK)
          wp_unfold; refine ⟨hokRel, ?_⟩
          exact hQ rc sgnK stK _ hTri hwfK (PoolState.Extends.trans hExtJ hExtJK) hCertK
            (by framecalc using hmRel)
        · refine wp_call_spec hVec3Sub ?_; dsimp only [vals, Arg.val]
          refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, stJ, ar1, vb, va,
            inRange dv 312, dB, dA, _, hwfJ, hwf1, by rw [qg_qqbarCtx_eq]; framecalc using hCtx5,
            fun rc1 st6 ar2 d0' m6 _ hwf6 hExtJ6 hwfAr2 hExt12 hCons12 =>
              ⟨fun h1 hm6 => ?_, fun h0 hm6 => ?_⟩⟩
          · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
            rw [show BitVec.signExtend 64 (1 : BitVec 32) * (312 : BitVec 64) = 312#64 by decide]
            rw [qg_qqbarCtx_eq] at hm6
            have hExtAr02 := ArenaState.Extends.trans hExt01 hExt12
            have hCons02 := ArenaState.Conserves.trans hExt01 hExt12 hwfAr2 hCons01'
              (qg_conserves_or_right hCons12)
            have hC6 := qg_withDom_qqbarVec3_mono_sep hExtJ6
              (by framecalc using hm6 : (WithDom (QqbarVec3At stJ cPtr vc) dC ⋆ _) m6)
            refine wp_call_spec hVec3Sub ?_; dsimp only [vals, Arg.val]
            refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st6, ar2, vc, va,
              inRange (dv + 312#64) 312, dC, dA, _, hwf6, hwfAr2,
              by rw [qg_qqbarCtx_eq]; framecalc using hC6,
              fun rc2 st7 ar3 d1' m7 _ hwf7 hExt67 hwfAr3 hExt23 hCons23 =>
                ⟨fun h1 hm7 => ?_, fun h0 hm7 => ?_⟩⟩
            · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
              rw [show BitVec.signExtend 64 (2 : BitVec 32) * (312 : BitVec 64) = 624#64 by decide]
              rw [qg_qqbarCtx_eq] at hm7
              have hExtJ7 := PoolState.Extends.trans hExtJ6 hExt67
              have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExt23
              have hCons03 := ArenaState.Conserves.trans hExtAr02 hExt23 hwfAr3 hCons02
                (qg_conserves_or_left (qg_conserves_or_right hCons23))
              have hD7 := qg_withDom_qqbarVec3_mono_sep hExtJ7
                (by framecalc using hm7 : (WithDom (QqbarVec3At stJ dPtr vd) dD ⋆ _) m7)
              refine wp_call_spec hVec3Sub ?_; dsimp only [vals, Arg.val]
              refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st7, ar3, vd, va,
                inRange (dv + 624#64) 312, dD, dA, _, hwf7, hwfAr3,
                by rw [qg_qqbarCtx_eq]; framecalc using hD7,
                fun rc3 st8 ar4 d2' m8 _ hwf8 hExt78 hwfAr4 hExt34 hCons34 =>
                  ⟨fun h1 hm8 => ?_, fun h0 hm8 => ?_⟩⟩
              · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                rw [show BitVec.signExtend 64 (1 : BitVec 32) * (312 :
                  BitVec 64) = 312#64 by decide]
                rw [show BitVec.signExtend 64 (2 : BitVec 32) * (312 :
                  BitVec 64) = 624#64 by decide]
                rw [qg_qqbarCtx_eq] at hm8
                have hExtJ8 := PoolState.Extends.trans hExtJ7 hExt78
                have hExt68 := PoolState.Extends.trans hExt67 hExt78
                have hExtAr04 := ArenaState.Extends.trans hExtAr03 hExt34
                have hCons04 := ArenaState.Conserves.trans hExtAr03 hExt34 hwfAr4 hCons03
                  (qg_conserves_or_left (qg_conserves_or_left hCons34))
                have hV0 := qg_withDom_qqbarVec3_mono_sep hExt68
                  (by framecalc using hm8 : (WithDom (QqbarVec3At st6 dv (vec3Sub vb va)) d0' ⋆
                    _) m8)
                have hV1 := qg_withDom_qqbarVec3_mono_sep hExt78
                  (by framecalc using hV0 :
                    (WithDom (QqbarVec3At st7 (dv + 312#64) (vec3Sub vc va)) d1' ⋆ _) m8)
                refine wp_call_spec hDet3Sgn ?_; dsimp only [vals, Arg.val]
                refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st8, ar4, sgnJ,
                  vec3Sub vb va, vec3Sub vc va, vec3Sub vd va, d0', d1', d2', _, hwf8, hwfAr4,
                  by rw [qg_qqbarCtx_eq]; framecalc using hV1,
                  fun rcD sgnD st9 m9 hTri hwf9 hExt89 hCertD hm9 => ?_⟩
                dsimp only; wp_unfold; rw [qg_qqbarCtx_eq] at hm9
                have hExt69 := PoolState.Extends.trans hExt68 hExt89
                have hExt79 := PoolState.Extends.trans hExt78 hExt89
                have hA9 := qg_withDom_qqbarVec3_mono_sep hExt89
                  (by framecalc using hm9 : (WithDom (QqbarVec3At st8 aPtr va) dA ⋆ _) m9)
                have hB9 := qg_withDom_qqbarVec3_mono_sep hExt69
                  (by framecalc using hA9 : (WithDom (QqbarVec3At st6 bPtr vb) dB ⋆ _) m9)
                have hC9 := qg_withDom_qqbarVec3_mono_sep hExt79
                  (by framecalc using hB9 : (WithDom (QqbarVec3At st7 cPtr vc) dC ⋆ _) m9)
                have hD9 := qg_withDom_qqbarVec3_mono_sep hExt89
                  (by framecalc using hC9 : (WithDom (QqbarVec3At st8 dPtr vd) dD ⋆ _) m9)
                have hDead := qg_memDom_of_3 (by framecalc using hD9 :
                  (WithDom (QqbarVec3At st9 dv (vec3Sub vb va)) d0' ⋆
                   WithDom (QqbarVec3At st9 (dv + 312#64) (vec3Sub vc va)) d1' ⋆
                   WithDom (QqbarVec3At st9 (dv + 624#64) (vec3Sub vd va)) d2' ⋆ _) m9)
                exact hJ rcD m9 ⟨sgnD, st9, ar4, fun k => d0' k ∨ d1' k ∨ d2' k, hTri, hwf9,
                  PoolState.Extends.trans hExtJ8 hExt89, hwfAr4, hExtAr04, hCons04,
                  fun h1' => hCertD h1', by framecalc using hDead⟩
              · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
                rw [qg_qqbarCtx_eq] at hm8
                have hExtJ8 := PoolState.Extends.trans hExtJ7 hExt78
                have hExt68 := PoolState.Extends.trans hExt67 hExt78
                have hExtAr04 := ArenaState.Extends.trans hExtAr03 hExt34
                have hCons04 := ArenaState.Conserves.trans hExtAr03 hExt34 hwfAr4 hCons03
                  (qg_conserves_or_left (qg_conserves_or_left hCons34))
                have hB8 := qg_withDom_qqbarVec3_mono_sep hExt68
                  (by framecalc using hm8 : (WithDom (QqbarVec3At st6 bPtr vb) dB ⋆ _) m8)
                have hC8 := qg_withDom_qqbarVec3_mono_sep hExt78
                  (by framecalc using hB8 : (WithDom (QqbarVec3At st7 cPtr vc) dC ⋆ _) m8)
                have hDead := qg_memDom_of_3 (by framecalc using hC8 :
                  (WithDom (QqbarVec3At st6 dv (vec3Sub vb va)) d0' ⋆
                   WithDom (QqbarVec3At st7 (dv + 312#64) (vec3Sub vc va)) d1' ⋆
                   WithDom (QqbarVec3Slot (dv + 624#64)) d2' ⋆ _) m8)
                exact hJ 0#64 m8 ⟨sgnJ, st8, ar4, fun k => d0' k ∨ d1' k ∨ d2' k, Or.inl rfl,
                  hwf8, hExtJ8, hwfAr4, hExtAr04, hCons04, fun h => absurd h (by decide),
                  by framecalc using hDead⟩
            · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
              rw [qg_qqbarCtx_eq] at hm7
              have hExtJ7 := PoolState.Extends.trans hExtJ6 hExt67
              have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExt23
              have hCons03 := ArenaState.Conserves.trans hExtAr02 hExt23 hwfAr3 hCons02
                (qg_conserves_or_left (qg_conserves_or_right hCons23))
              have hB7 := qg_withDom_qqbarVec3_mono_sep hExt67
                (by framecalc using hm7 : (WithDom (QqbarVec3At st6 bPtr vb) dB ⋆ _) m7)
              have hD7 := qg_withDom_qqbarVec3_mono_sep hExtJ7
                (by framecalc using hB7 : (WithDom (QqbarVec3At stJ dPtr vd) dD ⋆ _) m7)
              have hDead := qg_memDom_of_3 (by framecalc using hD7 :
                (WithDom (QqbarVec3At st6 dv (vec3Sub vb va)) d0' ⋆
                 WithDom (QqbarVec3Slot (dv + 312#64)) d1' ⋆
                 WithDom (QqbarVec3Slot (dv + 624#64)) (inRange (dv + 624#64) 312) ⋆ _) m7)
              exact hJ 0#64 m7 ⟨sgnJ, st7, ar3,
                fun k => d0' k ∨ d1' k ∨ inRange (dv + 624#64) 312 k,
                Or.inl rfl, hwf7, hExtJ7, hwfAr3, hExtAr03, hCons03,
                fun h => absurd h (by decide), by framecalc using hDead⟩
          · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
            rw [qg_qqbarCtx_eq] at hm6
            have hExtAr02 := ArenaState.Extends.trans hExt01 hExt12
            have hCons02 := ArenaState.Conserves.trans hExt01 hExt12 hwfAr2 hCons01'
              (qg_conserves_or_right hCons12)
            have hC6 := qg_withDom_qqbarVec3_mono_sep hExtJ6
              (by framecalc using hm6 : (WithDom (QqbarVec3At stJ cPtr vc) dC ⋆ _) m6)
            have hD6 := qg_withDom_qqbarVec3_mono_sep hExtJ6
              (by framecalc using hC6 : (WithDom (QqbarVec3At stJ dPtr vd) dD ⋆ _) m6)
            have hDead := qg_memDom_of_3 (by framecalc using hD6 :
              (WithDom (QqbarVec3Slot dv) d0' ⋆
               WithDom (QqbarVec3Slot (dv + 312#64)) (inRange (dv + 312#64) 312) ⋆
               WithDom (QqbarVec3Slot (dv + 624#64)) (inRange (dv + 624#64) 312) ⋆ _) m6)
            exact hJ 0#64 m6 ⟨sgnJ, st6, ar2,
              fun k => d0' k ∨ inRange (dv + 312#64) 312 k ∨ inRange (dv + 624#64) 312 k,
              Or.inl rfl, hwf6, hExtJ6, hwfAr2, hExtAr02, hCons02,
              fun h => absurd h (by decide), by framecalc using hDead⟩
  · fbranch hwNz hwZ
    · rcases hwRes with ⟨h0, _⟩ | ⟨hwEq, _, h400Le, hm1⟩
      · exact absurd h0 hwNz
      subst w
      have hal400 : (((if (10#64 * 40#64 : BitVec 64).toNat = 0 then 8
          else (10#64 * 40#64 : BitVec 64).toNat) + 7) / 8) * 8 = 400 := by decide
      rw [show (10 : BitVec 64) * 40 = 10#64 * 40#64 from rfl, hal400] at h400Le hm1
      obtain ⟨hLt', hPos', hFit'⟩ := arbCtxPtrs_sub_bounds hc0Lt hsPos hsFit h400Le
      have hSubCtx := acbCtxPtrs_to_arbCtx hLt' hPos' hFit'
        (by unfold AcbCtxPtrs; framecalc using hm1 :
          (AcbCtxPtrs arbPtr poolPtr st (s0 + 400#64) (c0 - 400) ⋆
            (region s0 400 ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
              cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
              FlintArenaAt arenaPtr ar ⋆ cell64 sgnPtr oldSgn ⋆
             WithDom (QqbarVec3At st aPtr va) dA ⋆ WithDom (QqbarVec3At st bPtr vb) dB ⋆
             WithDom (QqbarVec3At st cPtr vc) dC ⋆ WithDom (QqbarVec3At st dPtr vd) dD ⋆ R)) m1)
      have hSl := qg_region_split_arb10 (by framecalc using hSubCtx : (region s0 400 ⋆ _) m1)
      fjoin_vars (inv := fun fastOk mJ =>
        ∃ (stJ : PoolState) (sgnJ : BitVec 64),
          (fastOk = 0#64 ∨ fastOk = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
          (fastOk = 1#64 → sgnJ = BitVec.ofInt 64 (orient3dSgn va vb vc vd)) ∧
          (ArbCtxPtrs arbPtr poolPtr stJ (s0 + 400#64) (c0 - 400) ⋆
           ArbVec3Slot s0 ⋆ ArbVec3Slot (s0 + 120#64) ⋆ ArbVec3Slot (s0 + 240#64) ⋆
           ArbSlot (s0 + 360#64) ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
             cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
             FlintArenaAt arenaPtr ar ⋆ cell64 sgnPtr sgnJ ⋆
           WithDom (QqbarVec3At stJ aPtr va) dA ⋆ WithDom (QqbarVec3At stJ bPtr vb) dB ⋆
           WithDom (QqbarVec3At stJ cPtr vc) dC ⋆ WithDom (QqbarVec3At stJ dPtr vd) dD ⋆ R) mJ)
      · rintro ⟨stJ, sgnJ, h01, hwfJ, hExtJ, hFastCert, hmJ⟩
        have hReg := qg_collapse_arb10 (p := s0) (m := mJ) (by framecalc using hmJ :
          (ArbVec3Slot s0 ⋆ ArbVec3Slot (s0 + 120#64) ⋆ ArbVec3Slot (s0 + 240#64) ⋆
           ArbSlot (s0 + 360#64) ⋆ _) mJ)
        exact hJ fastOk mJ ⟨stJ, sgnJ, h01, hwfJ, hExtJ, hFastCert,
          Or.inr ⟨rfl, h400Le, by framecalc using hReg⟩⟩
      · refine wp_call_spec hArbSub3 ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, s0 + 400#64, st, c0 - 400, vb, va, dB, dA, _, hwfSt,
          by rw [qg_arbCtx_eq]; framecalc using hSl,
          fun rc1 st2 u0 u1 u2 m2 _ hwf2 hExt12 => ⟨fun h1 hIU hm2 => ?_, fun h0 hm2 => ?_⟩⟩
        · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          rw [show BitVec.signExtend 64 (3 : BitVec 32) * (40 : BitVec 64) = 120#64 by decide]
          rw [qg_arbCtx_eq] at hm2
          have hC2 := qg_withDom_qqbarVec3_mono_sep hExt12
            (by framecalc using hm2 : (WithDom (QqbarVec3At st cPtr vc) dC ⋆ _) m2)
          refine wp_call_spec hArbSub3 ?_; dsimp only [vals, Arg.val]
          refine ⟨poolPtr, s0 + 400#64, st2, c0 - 400, vc, va, dC, dA, _, hwf2,
            by rw [qg_arbCtx_eq]; framecalc using hC2,
            fun rc2 st3 v0 v1 v2 m3 _ hwf3 hExt23 => ⟨fun h1 hIV hm3 => ?_, fun h0 hm3 => ?_⟩⟩
          · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
            rw [show BitVec.signExtend 64 (6 : BitVec 32) * (40 : BitVec 64) = 240#64 by decide]
            rw [qg_arbCtx_eq] at hm3
            have hExt13 := PoolState.Extends.trans hExt12 hExt23
            have hD3 := qg_withDom_qqbarVec3_mono_sep hExt13
              (by framecalc using hm3 : (WithDom (QqbarVec3At st dPtr vd) dD ⋆ _) m3)
            refine wp_call_spec hArbSub3 ?_; dsimp only [vals, Arg.val]
            refine ⟨poolPtr, s0 + 400#64, st3, c0 - 400, vd, va, dD, dA, _, hwf3,
              by rw [qg_arbCtx_eq]; framecalc using hD3,
              fun rc3 st4 w0 w1 w2 m4 _ hwf4 hExt34 => ⟨fun h1 hIW hm4 => ?_, fun h0 hm4 => ?_⟩⟩
            · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
              rw [show BitVec.signExtend 64 (9 : BitVec 32) * (40 : BitVec 64) = 360#64 by decide]
              rw [show BitVec.signExtend 64 (3 : BitVec 32) * (40 : BitVec 64) = 120#64 by decide]
              rw [show BitVec.signExtend 64 (6 : BitVec 32) * (40 : BitVec 64) = 240#64 by decide]
              rw [qg_arbCtx_eq] at hm4
              have hExt14 := PoolState.Extends.trans hExt13 hExt34
              have hExt24 := PoolState.Extends.trans hExt23 hExt34
              have hU4 := qg_arbVec3At_mono_sep hExt24
                (by framecalc using hm4 : (ArbVec3At st2 s0 u0 u1 u2 ⋆ _) m4)
              have hV4 := qg_arbVec3At_mono_sep hExt34
                (by framecalc using hU4 : (ArbVec3At st3 (s0 + 120#64) v0 v1 v2 ⋆ _) m4)
              refine wp_call_spec hArbDet3 ?_; dsimp only [vals, Arg.val]
              refine ⟨poolPtr, s0 + 400#64, st4, c0 - 400, u0, u1, u2, v0, v1, v2, w0, w1, w2, _,
                hwf4, by rw [qg_arbCtx_eq]; framecalc using hV4,
                fun rc4 st5 vdet m5 _ hwf5 hExt45 => ⟨fun h1 hID hm5 => ?_, fun h0 hm5 => ?_⟩⟩
              · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                rw [show BitVec.signExtend 64 (9 : BitVec 32) * (40 : BitVec 64) = 360#64 by decide]
                rw [qg_arbCtx_eq] at hm5
                refine qg_arb_sgn_filter_step hSgnFilt hwf5 (by framecalc using hm5 :
                  (ArbCtxPtrs arbPtr poolPtr st5 (s0 + 400#64) (c0 - 400) ⋆
                   cell64 sgnPtr oldSgn ⋆ ArbAt st5 (s0 + 360#64) vdet ⋆ _) m5)
                  (fun rcF sgn6 m6 hF01 hFCert hm6 => ?_)
                dsimp only; wp_unfold
                have hExt15 := PoolState.Extends.trans hExt14 hExt45
                have hExt25 := PoolState.Extends.trans hExt24 hExt45
                have hExt35 := PoolState.Extends.trans hExt34 hExt45
                have hA6 := qg_withDom_qqbarVec3_mono_sep hExt45
                  (by framecalc using hm6 : (WithDom (QqbarVec3At st4 aPtr va) dA ⋆ _) m6)
                have hB6 := qg_withDom_qqbarVec3_mono_sep hExt25
                  (by framecalc using hA6 : (WithDom (QqbarVec3At st2 bPtr vb) dB ⋆ _) m6)
                have hC6 := qg_withDom_qqbarVec3_mono_sep hExt35
                  (by framecalc using hB6 : (WithDom (QqbarVec3At st3 cPtr vc) dC ⋆ _) m6)
                have hD6 := qg_withDom_qqbarVec3_mono_sep hExt45
                  (by framecalc using hC6 : (WithDom (QqbarVec3At st4 dPtr vd) dD ⋆ _) m6)
                have hS0 := qg_arbVec3At_to_slot_sep
                  (by framecalc using hD6 : (ArbVec3At st5 s0 u0 u1 u2 ⋆ _) m6)
                have hS1 := qg_arbVec3At_to_slot_sep
                  (by framecalc using hS0 : (ArbVec3At st5 (s0 + 120#64) v0 v1 v2 ⋆ _) m6)
                have hS2 := qg_arbVec3At_to_slot_sep
                  (by framecalc using hS1 : (ArbVec3At st5 (s0 + 240#64) w0 w1 w2 ⋆ _) m6)
                have hS3 := q_arbAt_to_slot_sep
                  (by framecalc using hS2 : (ArbAt st5 (s0 + 360#64) vdet ⋆ _) m6)
                exact hJ rcF m6 ⟨st5, sgn6, hF01, hwf5, hExt15,
                  fun h1' => hFCert h1' (orient3dVal va vb vc vd)
                    (hID _ _ _ hIU hIV hIW), by framecalc using hS3⟩
              · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
                rw [qg_arbCtx_eq] at hm5
                have hExt15 := PoolState.Extends.trans hExt14 hExt45
                have hExt25 := PoolState.Extends.trans hExt24 hExt45
                have hExt35 := PoolState.Extends.trans hExt34 hExt45
                have hA5 := qg_withDom_qqbarVec3_mono_sep hExt45
                  (by framecalc using hm5 : (WithDom (QqbarVec3At st4 aPtr va) dA ⋆ _) m5)
                have hB5 := qg_withDom_qqbarVec3_mono_sep hExt25
                  (by framecalc using hA5 : (WithDom (QqbarVec3At st2 bPtr vb) dB ⋆ _) m5)
                have hC5 := qg_withDom_qqbarVec3_mono_sep hExt35
                  (by framecalc using hB5 : (WithDom (QqbarVec3At st3 cPtr vc) dC ⋆ _) m5)
                have hD5 := qg_withDom_qqbarVec3_mono_sep hExt45
                  (by framecalc using hC5 : (WithDom (QqbarVec3At st4 dPtr vd) dD ⋆ _) m5)
                have hS0 := qg_arbVec3At_to_slot_sep
                  (by framecalc using hD5 : (ArbVec3At st5 s0 u0 u1 u2 ⋆ _) m5)
                have hS1 := qg_arbVec3At_to_slot_sep
                  (by framecalc using hS0 : (ArbVec3At st5 (s0 + 120#64) v0 v1 v2 ⋆ _) m5)
                have hS2 := qg_arbVec3At_to_slot_sep
                  (by framecalc using hS1 : (ArbVec3At st5 (s0 + 240#64) w0 w1 w2 ⋆ _) m5)
                exact hJ 0#64 m5 ⟨st5, oldSgn, Or.inl rfl, hwf5, hExt15,
                  fun h => absurd h (by decide), by framecalc using hS2⟩
            · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
              rw [qg_arbCtx_eq] at hm4
              have hExt14 := PoolState.Extends.trans hExt13 hExt34
              have hExt24 := PoolState.Extends.trans hExt23 hExt34
              have hB4 := qg_withDom_qqbarVec3_mono_sep hExt24
                (by framecalc using hm4 : (WithDom (QqbarVec3At st2 bPtr vb) dB ⋆ _) m4)
              have hC4 := qg_withDom_qqbarVec3_mono_sep hExt34
                (by framecalc using hB4 : (WithDom (QqbarVec3At st3 cPtr vc) dC ⋆ _) m4)
              have hS0 := qg_arbVec3At_to_slot_sep
                (by framecalc using hC4 : (ArbVec3At st2 s0 u0 u1 u2 ⋆ _) m4)
              have hS1 := qg_arbVec3At_to_slot_sep
                (by framecalc using hS0 : (ArbVec3At st3 (s0 + 120#64) v0 v1 v2 ⋆ _) m4)
              exact hJ 0#64 m4 ⟨st4, oldSgn, Or.inl rfl, hwf4, hExt14,
                fun h => absurd h (by decide), by framecalc using hS1⟩
          · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
            rw [qg_arbCtx_eq] at hm3
            have hExt13 := PoolState.Extends.trans hExt12 hExt23
            have hB3 := qg_withDom_qqbarVec3_mono_sep hExt23
              (by framecalc using hm3 : (WithDom (QqbarVec3At st2 bPtr vb) dB ⋆ _) m3)
            have hD3 := qg_withDom_qqbarVec3_mono_sep hExt13
              (by framecalc using hB3 : (WithDom (QqbarVec3At st dPtr vd) dD ⋆ _) m3)
            have hS0 := qg_arbVec3At_to_slot_sep
              (by framecalc using hD3 : (ArbVec3At st2 s0 u0 u1 u2 ⋆ _) m3)
            exact hJ 0#64 m3 ⟨st3, oldSgn, Or.inl rfl, hwf3, hExt13,
              fun h => absurd h (by decide), by framecalc using hS0⟩
        · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
          rw [qg_arbCtx_eq] at hm2
          have hC2 := qg_withDom_qqbarVec3_mono_sep hExt12
            (by framecalc using hm2 : (WithDom (QqbarVec3At st cPtr vc) dC ⋆ _) m2)
          have hD2 := qg_withDom_qqbarVec3_mono_sep hExt12
            (by framecalc using hC2 : (WithDom (QqbarVec3At st dPtr vd) dD ⋆ _) m2)
          exact hJ 0#64 m2 ⟨st2, oldSgn, Or.inl rfl, hwf2, hExt12,
            fun h => absurd h (by decide), by framecalc using hD2⟩
    · rcases hwRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
      · have hCtx := acbCtxPtrs_to_arbCtx hc0Lt hsPos hsFit
          (by unfold AcbCtxPtrs; framecalc using hm1 :
            (AcbCtxPtrs arbPtr poolPtr st s0 c0 ⋆
              (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
                cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
                cell64 sgnPtr oldSgn ⋆ WithDom (QqbarVec3At st aPtr va) dA ⋆
               WithDom (QqbarVec3At st bPtr vb) dB ⋆ WithDom (QqbarVec3At st cPtr vc) dC ⋆
               WithDom (QqbarVec3At st dPtr vd) dD ⋆ R)) m1)
        exact hJ 0#64 m1 ⟨st, oldSgn, Or.inl rfl, hwfSt, PoolState.Extends.refl st,
          fun h => absurd h (by decide), Or.inl ⟨hwZ, by framecalc using hCtx⟩⟩
      · exact absurd hwZ hne

/-! ## 2. Layer 4: Exact Knife-Edge Radial & Curvature-Jet Sector Ordering (`21`–`23`) -/

/-- `21`: `brep_qqbar_halfplane` WP proof. -/
public theorem brep_qqbar_halfplane_wp (Γ : Env)
    (hSgn : Γ.Has "brep_qqbar_sgn" brepQqbarSgnSpec) :
    ∀ xs m Q X, brepQqbarHalfplaneSpec xs m Q X →
      Func.wp Γ brep_qqbar_halfplane.body xs m Q X := by
  rintro ⟨ctxPtr, tmpPtr, rPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, oldTmp, vr, dR, R, hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, brep_qqbar_halfplane, brep_qqbar_halfplane_body]
  rw [qg_qqbarCtx_eq] at hm
  obtain ⟨dX, dY, hdR, hmR⟩ := qg_withDom_vec2At_unpack
    (by framecalc using hm : (WithDom (QqbarVec2At st rPtr vr) dR ⋆ _) m)
  have hRepack : ∀ (st' : PoolState) (tmpV : BitVec 64) (m' : Mem 64),
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
       cell64 tmpPtr tmpV ⋆ WithDom (QqbarRealAt st' rPtr vr.1) dX ⋆
       WithDom (QqbarRealAt st' (rPtr + 104#64) vr.2) dY ⋆ R) m' →
      (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
       cell64 tmpPtr tmpV ⋆ WithDom (QqbarVec2At st' rPtr vr) dR ⋆ R) m' := by
    intro st' tmpV m' hIn
    have hV := qg_withDom_vec2At_pack (p := rPtr) (v := vr) (m := m') (by framecalc using hIn :
      (WithDom (QqbarRealAt st' rPtr vr.1) dX ⋆
       WithDom (QqbarRealAt st' (rPtr + 104#64) vr.2) dY ⋆ _) m')
    rw [withDom_congr (fun k => (hdR k).symm)] at hV
    rw [qg_qqbarCtx_eq]; framecalc using hV
  wp_unfold; refine wp_call_spec hSgn ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, oldTmp, vr.2, dY, _, hwfSt, hwfAr,
    by rw [qg_qqbarCtx_eq]; framecalc using hmR,
    fun rc1 sy st1 m1 _ hwf1 hExt1 hSy hm1 => ?_⟩
  dsimp only; rw [qg_qqbarCtx_eq] at hm1
  have hX1 := qg_withDom_qqbarReal_mono_sep hExt1
    (by framecalc using hm1 : (WithDom (QqbarRealAt st rPtr vr.1) dX ⋆ _) m1)
  fbranch hrc1Ne hrc1Eq
  · exact hQ 3#64 sy st1 m1 (Or.inr (Or.inr (Or.inr rfl))) hwf1 hExt1
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) (hRepack st1 sy m1 (by framecalc using hX1))
  · have hSyEq : sy = BitVec.ofInt 64 (cRealSgn vr.2) := hSy hrc1Eq
    have hldY : loadVal m1 i64 tmpPtr = some sy := loadVal_cell64 (by framecalc using hX1)
    refine ⟨sy, hldY, ?_⟩
    fbranch hSyPos hSyNPos
    · have hyPos : (0 : CReal) < vr.2 := by
        rw [hSyEq] at hSyPos
        rcases cRealSgn_trichotomy vr.2 with h | h | h
        · rw [h] at hSyPos; exact absurd hSyPos (by decide)
        · rw [h] at hSyPos; exact absurd hSyPos (by decide)
        · exact cRealSgn_pos_iff.mp h
      have hne : vr ≠ ((0 : CReal), (0 : CReal)) := fun h => by
        have hy0 : vr.2 = 0 := congrArg Prod.snd h; grind
      have hhp : halfPlane vr = 0 := halfPlane_upper_iff.mpr (Or.inl hyPos)
      exact hQ 0#64 sy st1 m1 (Or.inl rfl) hwf1 hExt1 (fun _ => ⟨hne, hhp⟩)
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (hRepack st1 sy m1 (by framecalc using hX1))
    · fbranch hSyNeg hSyNNeg
      · have hyNeg : vr.2 < (0 : CReal) := by
          rw [hSyEq] at hSyNeg
          rcases cRealSgn_trichotomy vr.2 with h | h | h
          · exact cRealSgn_neg_iff.mp h
          · rw [h] at hSyNeg; exact absurd hSyNeg (by decide)
          · rw [h] at hSyNeg; exact absurd hSyNeg (by decide)
        have hne : vr ≠ ((0 : CReal), (0 : CReal)) := fun h => by
          have hy0 : vr.2 = 0 := congrArg Prod.snd h; grind
        have hhp : halfPlane vr = 1 := (halfPlane_lower_iff hne).mpr (Or.inl hyNeg)
        exact hQ 1#64 sy st1 m1 (Or.inr (Or.inl rfl)) hwf1 hExt1
          (fun h => absurd h (by decide)) (fun _ => ⟨hne, hhp⟩)
          (fun h => absurd h (by decide)) (hRepack st1 sy m1 (by framecalc using hX1))
      · have hyZero : vr.2 = (0 : CReal) := by
          rw [hSyEq] at hSyNPos hSyNNeg
          rcases cRealSgn_trichotomy vr.2 with h | h | h
          · rw [h] at hSyNNeg; exact absurd hSyNNeg (by decide)
          · exact cRealSgn_zero_iff.mp h
          · rw [h] at hSyNPos; exact absurd hSyNPos (by decide)
        refine wp_call_spec hSgn ?_; dsimp only [vals, Arg.val]
        refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st1, ar, sy, vr.1, dX, _, hwf1, hwfAr,
          by rw [qg_qqbarCtx_eq]; framecalc using hX1,
          fun rc2 sx st2 m2 _ hwf2 hExt12 hSx hm2 => ?_⟩
        dsimp only; rw [qg_qqbarCtx_eq] at hm2
        have hExt02 := PoolState.Extends.trans hExt1 hExt12
        have hY2 := qg_withDom_qqbarReal_mono_sep hExt12
          (by framecalc using hm2 : (WithDom (QqbarRealAt st1 (rPtr + 104#64) vr.2) dY ⋆ _) m2)
        fbranch hrc2Ne hrc2Eq
        · exact hQ 3#64 sx st2 m2 (Or.inr (Or.inr (Or.inr rfl))) hwf2 hExt02
            (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
            (fun h => absurd h (by decide)) (hRepack st2 sx m2 (by framecalc using hY2))
        · have hSxEq : sx = BitVec.ofInt 64 (cRealSgn vr.1) := hSx hrc2Eq
          have hldX : loadVal m2 i64 tmpPtr = some sx := loadVal_cell64 (by framecalc using hY2)
          refine ⟨sx, hldX, ?_⟩
          fbranch hSxPos hSxNPos
          · have hxPos : (0 : CReal) < vr.1 := by
              rw [hSxEq] at hSxPos
              rcases cRealSgn_trichotomy vr.1 with h | h | h
              · rw [h] at hSxPos; exact absurd hSxPos (by decide)
              · rw [h] at hSxPos; exact absurd hSxPos (by decide)
              · exact cRealSgn_pos_iff.mp h
            have hne : vr ≠ ((0 : CReal), (0 : CReal)) := fun h => by
              have hx0 : vr.1 = 0 := congrArg Prod.fst h; grind
            have hhp : halfPlane vr = 0 := halfPlane_upper_iff.mpr (Or.inr ⟨hyZero, hxPos⟩)
            exact hQ 0#64 sx st2 m2 (Or.inl rfl) hwf2 hExt02 (fun _ => ⟨hne, hhp⟩)
              (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
              (hRepack st2 sx m2 (by framecalc using hY2))
          · fbranch hSxNeg hSxNNeg
            · have hxNeg : vr.1 < (0 : CReal) := by
                rw [hSxEq] at hSxNeg
                rcases cRealSgn_trichotomy vr.1 with h | h | h
                · exact cRealSgn_neg_iff.mp h
                · rw [h] at hSxNeg; exact absurd hSxNeg (by decide)
                · rw [h] at hSxNeg; exact absurd hSxNeg (by decide)
              have hne : vr ≠ ((0 : CReal), (0 : CReal)) := fun h => by
                have hx0 : vr.1 = 0 := congrArg Prod.fst h; grind
              have hhp : halfPlane vr = 1 := (halfPlane_lower_iff hne).mpr (Or.inr ⟨hyZero, hxNeg⟩)
              exact hQ 1#64 sx st2 m2 (Or.inr (Or.inl rfl)) hwf2 hExt02
                (fun h => absurd h (by decide)) (fun _ => ⟨hne, hhp⟩)
                (fun h => absurd h (by decide)) (hRepack st2 sx m2 (by framecalc using hY2))
            · have hxZero : vr.1 = (0 : CReal) := by
                rw [hSxEq] at hSxNPos hSxNNeg
                rcases cRealSgn_trichotomy vr.1 with h | h | h
                · rw [h] at hSxNNeg; exact absurd hSxNNeg (by decide)
                · exact cRealSgn_zero_iff.mp h
                · rw [h] at hSxNPos; exact absurd hSxNPos (by decide)
              exact hQ 2#64 sx st2 m2 (Or.inr (Or.inr (Or.inl rfl))) hwf2 hExt02
                (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                (fun _ => Prod.ext hxZero hyZero) (hRepack st2 sx m2 (by framecalc using hY2))

/-- `22`: `brep_qqbar_radial_cmp` WP proof. -/
public theorem brep_qqbar_radial_cmp_wp (Γ : Env)
    (hHalf : Γ.Has "brep_qqbar_halfplane" brepQqbarHalfplaneSpec)
    (hCross : Γ.Has "brep_qqbar_cross2d_sgn" brepQqbarCross2dSgnSpec) :
    ∀ xs m Q X, brepQqbarRadialCmpSpec xs m Q X →
      Func.wp Γ brep_qqbar_radial_cmp.body xs m Q X := by
  rintro ⟨ctxPtr, sgnPtr, r1Ptr, r2Ptr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, oldSgn, vr1, vr2, d1, d2, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, brep_qqbar_radial_cmp, brep_qqbar_radial_cmp_body]
  refine wp_call_spec hHalf ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, oldSgn, vr1, d1, _, hwfSt, hwfAr,
    by framecalc using hm, fun h1 sgn1 st1 m1 h1Quad hwf1 hExt1 h1U h1L h1D hm1 => ?_⟩
  dsimp only
  have hR2_1 := qg_withDom_qqbarVec2_mono_sep hExt1
    (by framecalc using hm1 : (WithDom (QqbarVec2At st r2Ptr vr2) d2 ⋆ _) m1)
  fbranch hh1Deg hh1NDeg
  · exact hQ 3#64 sgn1 st1 m1 (Or.inr (Or.inr (Or.inr rfl))) hwf1 hExt1
      (fun h => absurd h (by decide)) (fun _ => Or.inl (h1D hh1Deg)) (by framecalc using hR2_1)
  · fbranch hh1Err hh1NErr
    · exact hQ 2#64 sgn1 st1 m1 (Or.inr (Or.inr (Or.inl rfl))) hwf1 hExt1
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (by framecalc using hR2_1)
    · have hh1_01 : h1 = 0#64 ∨ h1 = 1#64 := by
        rcases h1Quad with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hh1NDeg
        · exact absurd h hh1NErr
      have hne1 : vr1 ≠ ((0 : CReal), (0 : CReal)) :=
        hh1_01.elim (fun h => (h1U h).1) (fun h => (h1L h).1)
      refine wp_call_spec hHalf ?_; dsimp only [vals, Arg.val]
      refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st1, ar, sgn1, vr2, d2, _, hwf1, hwfAr,
        by framecalc using hR2_1, fun h2 sgn2 st2 m2 h2Quad hwf2 hExt12 h2U h2L h2D hm2 => ?_⟩
      dsimp only
      have hExt02 := PoolState.Extends.trans hExt1 hExt12
      have hR1_2 := qg_withDom_qqbarVec2_mono_sep hExt12
        (by framecalc using hm2 : (WithDom (QqbarVec2At st1 r1Ptr vr1) d1 ⋆ _) m2)
      fbranch hh2Deg hh2NDeg
      · exact hQ 3#64 sgn2 st2 m2 (Or.inr (Or.inr (Or.inr rfl))) hwf2 hExt02
          (fun h => absurd h (by decide)) (fun _ => Or.inr (h2D hh2Deg)) (by framecalc using hR1_2)
      · fbranch hh2Err hh2NErr
        · exact hQ 2#64 sgn2 st2 m2 (Or.inr (Or.inr (Or.inl rfl))) hwf2 hExt02
            (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
            (by framecalc using hR1_2)
        · have hh2_01 : h2 = 0#64 ∨ h2 = 1#64 := by
            rcases h2Quad with h | h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd h hh2NDeg
            · exact absurd h hh2NErr
          have hne2 : vr2 ≠ ((0 : CReal), (0 : CReal)) :=
            hh2_01.elim (fun h => (h2U h).1) (fun h => (h2L h).1)
          fbranch hhLt hhNLt
          · have hCase : h1 = 0#64 ∧ h2 = 1#64 := by
              rcases hh1_01 with rfl | rfl <;> rcases hh2_01 with rfl | rfl
              · exact absurd hhLt (by decide)
              · exact ⟨rfl, rfl⟩
              · exact absurd hhLt (by decide)
              · exact absurd hhLt (by decide)
            have hRad : radialCmp vr1 vr2 = -1 := by
              unfold radialCmp; dsimp only
              rw [(h1U hCase.1).2, (h2L hCase.2).2]; simp
            obtain ⟨hstOk, hstMem⟩ := store_cell64 (BitVec.ofInt 64 (-1))
              (by framecalc using hR1_2 : (cell64 sgnPtr sgn2 ⋆ _) m2)
            refine ⟨hstOk, ?_⟩
            dsimp only [Arg.val, lift1]
            rw [show BitVec.signExtend 64 (-(1 : BitVec 32)) = BitVec.ofInt 64 (-1) by decide]
            exact hQ 1#64 (BitVec.ofInt 64 (-1)) st2 _ (Or.inr (Or.inl rfl)) hwf2 hExt02
              (fun _ => ⟨hne1, hne2, by rw [hRad]⟩) (fun h => absurd h (by decide))
              (by framecalc using hstMem)
          · fbranch hhGt hhNGt
            · have hCase : h1 = 1#64 ∧ h2 = 0#64 := by
                rcases hh1_01 with rfl | rfl <;> rcases hh2_01 with rfl | rfl
                · exact absurd hhGt (by decide)
                · exact absurd hhGt (by decide)
                · exact ⟨rfl, rfl⟩
                · exact absurd hhGt (by decide)
              have hRad : radialCmp vr1 vr2 = 1 := by
                unfold radialCmp; dsimp only
                rw [(h1L hCase.1).2, (h2U hCase.2).2]; simp
              obtain ⟨hstOk, hstMem⟩ := store_cell64 1#64
                (by framecalc using hR1_2 : (cell64 sgnPtr sgn2 ⋆ _) m2)
              refine ⟨hstOk, ?_⟩
              exact hQ 1#64 1#64 st2 _ (Or.inr (Or.inl rfl)) hwf2 hExt02
                (fun _ => ⟨hne1, hne2, by rw [hRad]; decide⟩) (fun h => absurd h (by decide))
                (by framecalc using hstMem)
            · have hEqHP : halfPlane vr1 = halfPlane vr2 := by
                rcases hh1_01 with rfl | rfl <;> rcases hh2_01 with rfl | rfl
                · rw [(h1U rfl).2, (h2U rfl).2]
                · simp at hhNLt
                · simp at hhNGt
                · rw [(h1L rfl).2, (h2L rfl).2]
              refine wp_call_spec hCross ?_; dsimp only [vals, Arg.val]
              refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st2, ar, sgn2, vr1, vr2, d1, d2,
                R, hwf2, hwfAr, by framecalc using hR1_2,
                fun rc sgn3 st3 m3 hTri hwf3 hExt23 hCert hm3 => ?_⟩
              dsimp only
              have hExt03 := PoolState.Extends.trans hExt02 hExt23
              fbranch hrcNe hrcEq
              · have hQuad : rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64 ∨ rc = 3#64 := by
                  rcases hTri with h | h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inl h))
                have hNe3 : rc ≠ 3#64 := by
                  rcases hTri with rfl | rfl | rfl <;> decide
                exact hQ rc sgn3 st3 m3 hQuad hwf3 hExt03
                  (fun h => absurd h hrcNe) (fun h => absurd h hNe3) (by framecalc using hm3)
              · have hSgn3 : sgn3 = BitVec.ofInt 64 (cross2dSgn vr1 vr2) := hCert hrcEq
                have hld : loadVal m3 i64 sgnPtr = some sgn3 :=
                  loadVal_cell64 (by framecalc using hm3)
                obtain ⟨hstOk, hstMem⟩ := store_cell64 (-sgn3)
                  (by framecalc using hm3 : (cell64 sgnPtr sgn3 ⋆ _) m3)
                have hNegEq : -sgn3 = BitVec.ofInt 64 (radialCmp vr1 vr2) := by
                  have hRad : radialCmp vr1 vr2 = -(cross2dSgn vr1 vr2) := by
                    unfold radialCmp; dsimp only; rw [hEqHP]; simp
                  rw [hRad, hSgn3]
                  unfold cross2dSgn; exact cRealSgn_bv_neg (cross2dVal vr1 vr2)
                refine ⟨sgn3, hld, hstOk, ?_⟩
                dsimp only [Arg.val, lift1]
                exact hQ 1#64 (-sgn3) st3 _ (Or.inr (Or.inl rfl)) hwf3 hExt03
                  (fun _ => ⟨hne1, hne2, hNegEq⟩) (fun h => absurd h (by decide))
                  (by framecalc using hstMem)

/-- `23`: `brep_qqbar_sector_jet_cmp` WP proof. -/
public theorem brep_qqbar_sector_jet_cmp_wp (Γ : Env)
    (hRad : Γ.Has "brep_qqbar_radial_cmp" brepQqbarRadialCmpSpec)
    (hCmp : Γ.Has "brep_qqbar_cmp_re_cert" brepQqbarCmpReCertSpec) :
    ∀ xs m Q X, brepQqbarSectorJetCmpSpec xs m Q X →
      Func.wp Γ brep_qqbar_sector_jet_cmp.body xs m Q X := by
  rintro ⟨ctxPtr, sgnPtr, j1Ptr, j2Ptr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, oldSgn, vj1, vj2, d1, d2, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, brep_qqbar_sector_jet_cmp, brep_qqbar_sector_jet_cmp_body]
  obtain ⟨dN1, dK1, hd1, hm1⟩ := qg_withDom_sectorJet_unpack
    (by framecalc using hm : (WithDom (QqbarSectorJetAt st j1Ptr vj1) d1 ⋆ _) m)
  obtain ⟨dN2, dK2, hd2, hm2⟩ := qg_withDom_sectorJet_unpack
    (by framecalc using hm1 : (WithDom (QqbarSectorJetAt st j2Ptr vj2) d2 ⋆ _) m)
  have hRepack : ∀ (st' : PoolState) (sgnV : BitVec 64) (m' : Mem 64),
      (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
       cell64 sgnPtr sgnV ⋆ WithDom (QqbarVec2At st' j1Ptr vj1.normal) dN1 ⋆
       WithDom (QqbarRealAt st' (j1Ptr + 208#64) vj1.kappa) dK1 ⋆
       WithDom (QqbarVec2At st' j2Ptr vj2.normal) dN2 ⋆
       WithDom (QqbarRealAt st' (j2Ptr + 208#64) vj2.kappa) dK2 ⋆ R) m' →
      (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
       cell64 sgnPtr sgnV ⋆ WithDom (QqbarSectorJetAt st' j1Ptr vj1) d1 ⋆
       WithDom (QqbarSectorJetAt st' j2Ptr vj2) d2 ⋆ R) m' := by
    intro st' sgnV m' hIn
    have hJ1 := qg_withDom_sectorJet_pack (p := j1Ptr) (j := vj1) (m :=
      m') (by framecalc using hIn :
      (WithDom (QqbarVec2At st' j1Ptr vj1.normal) dN1 ⋆
       WithDom (QqbarRealAt st' (j1Ptr + 208#64) vj1.kappa) dK1 ⋆ _) m')
    rw [withDom_congr (fun k => (hd1 k).symm)] at hJ1
    have hJ2 := qg_withDom_sectorJet_pack (p := j2Ptr) (j := vj2) (m :=
      m') (by framecalc using hJ1 :
      (WithDom (QqbarVec2At st' j2Ptr vj2.normal) dN2 ⋆
       WithDom (QqbarRealAt st' (j2Ptr + 208#64) vj2.kappa) dK2 ⋆ _) m')
    rw [withDom_congr (fun k => (hd2 k).symm)] at hJ2
    framecalc using hJ2
  refine wp_call_spec hRad ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, oldSgn, vj1.normal, vj2.normal,
    dN1, dN2, _, hwfSt, hwfAr, by framecalc using hm2,
    fun rc1 sgn1 st1 m1 hQuad1 hwf1 hExt1 hCert1 hDeg1 hm3 => ?_⟩
  dsimp only
  have hK1 := qg_withDom_qqbarReal_mono_sep hExt1
    (by framecalc using hm3 : (WithDom (QqbarRealAt st (j1Ptr + 208#64) vj1.kappa) dK1 ⋆ _) m1)
  have hK2 := qg_withDom_qqbarReal_mono_sep hExt1
    (by framecalc using hK1 : (WithDom (QqbarRealAt st (j2Ptr + 208#64) vj2.kappa) dK2 ⋆ _) m1)
  fbranch hrc1Ne hrc1Eq
  · exact hQ rc1 sgn1 st1 m1 hQuad1 hwf1 hExt1 (fun h => absurd h hrc1Ne) hDeg1
      (hRepack st1 sgn1 m1 (by framecalc using hK2))
  · obtain ⟨hne1, hne2, hSgn1⟩ := hCert1 hrc1Eq
    have hld : loadVal m1 i64 sgnPtr = some sgn1 := loadVal_cell64 (by framecalc using hK2)
    refine ⟨sgn1, hld, ?_⟩
    fbranch hsgnNz hsgnZ
    · have hRadNz : radialCmp vj1.normal vj2.normal ≠ 0 := fun h0 => by
        rw [h0] at hSgn1; exact hsgnNz hSgn1
      have hJet : sectorJetCmp vj1 vj2 = radialCmp vj1.normal vj2.normal := by
        unfold sectorJetCmp; simp [hRadNz]
      exact hQ 1#64 sgn1 st1 m1 (Or.inr (Or.inl rfl)) hwf1 hExt1
        (fun _ => ⟨hne1, hne2, by rw [hJet, hSgn1]⟩) (fun h => absurd h (by decide))
        (hRepack st1 sgn1 m1 (by framecalc using hK2))
    · have hRadZ : radialCmp vj1.normal vj2.normal = 0 := by
        rw [hSgn1] at hsgnZ
        rcases radialCmp_trichotomy vj1.normal vj2.normal with h | h | h
        · rw [h] at hsgnZ; exact absurd hsgnZ (by decide)
        · exact h
        · rw [h] at hsgnZ; exact absurd hsgnZ (by decide)
      obtain ⟨hkNe, hPair⟩ := qg_cmpPairDom_pack_disj (by framecalc using hK2 :
        (WithDom (QqbarRealAt st1 (j1Ptr + 208#64) vj1.kappa) dK1 ⋆
         WithDom (QqbarRealAt st1 (j2Ptr + 208#64) vj2.kappa) dK2 ⋆ _) m1)
      refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val, lift2]
      refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st1, ar, sgn1, vj1.kappa, vj2.kappa,
        dK1, dK2, _, hwf1, hwfAr, by framecalc using hPair,
        fun rc2 sgn2 st2 m2 hTri2 hwf2 hExt12 hCert2 hm4 => ?_⟩
      dsimp only; wp_unfold
      have hDisj2 := qg_cmpPairDom_to_disj hkNe (by framecalc using hm4 :
        (QqbarRealCmpPairDom st2 (j1Ptr + 208#64) (j2Ptr + 208#64) vj1.kappa vj2.kappa dK1 dK2 ⋆
          _) m2)
      have hN1' := qg_withDom_qqbarVec2_mono_sep hExt12
        (by framecalc using hDisj2 : (WithDom (QqbarVec2At st1 j1Ptr vj1.normal) dN1 ⋆ _) m2)
      have hN2' := qg_withDom_qqbarVec2_mono_sep hExt12
        (by framecalc using hN1' : (WithDom (QqbarVec2At st1 j2Ptr vj2.normal) dN2 ⋆ _) m2)
      have hQuad2 : rc2 = 0#64 ∨ rc2 = 1#64 ∨ rc2 = 2#64 ∨ rc2 = 3#64 := by
        rcases hTri2 with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      have hNe3 : rc2 ≠ 3#64 := by rcases hTri2 with rfl | rfl | rfl <;> decide
      exact hQ rc2 sgn2 st2 m2 hQuad2 hwf2 (PoolState.Extends.trans hExt1 hExt12)
        (fun h1' => ⟨hne1, hne2, by rw [sectorJetCmp_tangent_tiebreak hRadZ, hCert2 h1']⟩)
        (fun h3 => absurd h3 hNe3) (hRepack st2 sgn2 m2 (by framecalc using hN2'))

/-! ## 3. `<= std3` Compile-Time Axiom Guards (`100%` of Public Theorems) -/

#assert_std3 brep_qqbar_det3_sgn_wp
#assert_std3 brep_qqbar_orient3d_wp
#assert_std3 brep_qqbar_halfplane_wp
#assert_std3 brep_qqbar_radial_cmp_wp
#assert_std3 brep_qqbar_sector_jet_cmp_wp

end LeanQbe.T.Examples.BRep.Proofs
