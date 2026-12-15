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
# FrameCalc V2.10 WP Proofs — Algebraic Vector Equality, Dot, Det, Cross, & Sub (`Fns 10–16`)
  (`BRep/Proofs/QqbarGeomOpsWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`set_option framecalc.check true`,
`set_option framecalc.foldPk true`, `<= std3`, `0` `sorry`, `100%` `#assert_std3`) WP proofs for
Functions `10`–`16` of `BRep/Src/QqbarGeom.lean`:
* `10`: `brep_qqbar_vec2_eq_wp`
* `11`: `brep_qqbar_vec3_eq_wp`
* `12`: `brep_qqbar_dot2d_wp`
* `13`: `brep_qqbar_dot3d_wp`
* `14`: `brep_qqbar_det2_wp`
* `15`: `brep_qqbar_cross3d_wp`
* `16`: `brep_qqbar_vec3_sub_wp`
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

/-! ## 1. Reusable Frame-Noop & Arena-Top Load Helpers -/

public theorem qg_arena_load_top {arenaPtr : BitVec 64} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FlintArenaAt arenaPtr ar ⋆ R) m) :
    loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
  unfold FlintArenaAt at hm
  exact loadVal_cell64 (by framecalc using hm :
    (cell64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top) ⋆ _) m)

public theorem qg_exit_frame_noop {ctx poly arb pool arena s0 : BitVec 64} {st : PoolState}
    {ar : ArenaState} {c0 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st ar.clearRetired s0 c0 ⋆
      MemDom ar.retired ⋆ R) m) :
    (QqbarCtxPtrs ctx poly arb pool arena st ar s0 c0 ⋆ R) m := by
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
    (QqbarCtxPtrs ctx poly arb pool arena st ar.clearRetired s0 c0 ⋆ _) m)
  have h0 : (MemDom (fun _ => False) ⋆
      (cell64 ctx poly ⋆ cell64 (ctx + 8#64) arb ⋆ cell64 poly pool ⋆ cell64 (poly + 8#64) arena ⋆
       cell64 arb pool ⋆ cell64 (arb + 8#64) s0 ⋆ cell64 (arb + 16#64) (BitVec.ofNat 64 c0) ⋆
       BiPool.At pool st ⋆ cell64 arena ar.bufPtr ⋆ cell64 (arena + 8#64) (BitVec.ofNat 64 ar.top) ⋆
       cell64 (arena + 16#64) (BitVec.ofNat 64 ar.cap) ⋆
       region (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar.cap - ar.top) ⋆
       MemDom ar.retired ⋆ region s0 c0 ⋆ R)) m := by
    unfold FlintArenaAt at hu; dsimp only [ArenaState.clearRetired] at hu
    framecalc using hu
  obtain ⟨mE, mRest, hU, _, hEmp, hRest⟩ := sep_iff.mp h0
  have hmE : mE = ∅ := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    by_cases hk : k ∈ mE
    · exact absurd ((hEmp k).mp hk) id
    · simp [Std.ExtHashMap.getElem?_eq_none hk]
  subst hmE
  have hEqM : mRest = m := by
    rw [← hU]; apply Std.ExtHashMap.ext_getElem?; intro k
    rw [union_eq, Std.ExtHashMap.getElem?_union]; simp
  subst hEqM
  have hPack : (cell64 ctx poly ⋆ cell64 (ctx + 8#64) arb ⋆ cell64 poly pool ⋆
      cell64 (poly + 8#64) arena ⋆ cell64 arb pool ⋆ cell64 (arb + 8#64) s0 ⋆
      cell64 (arb + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena ar ⋆ region s0 c0 ⋆ R) mRest := by
    unfold FlintArenaAt; framecalc using hRest
  exact qqbarCtxPtrs_pack h1 h2 h3 hPack

public theorem qg_region_split_qqbarHdr5 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 520 ⋆ R) m) :
    (QqbarHdrSlot p ⋆ QqbarHdrSlot (p + 104#64) ⋆ QqbarHdrSlot (p + 208#64) ⋆
     QqbarHdrSlot (p + 312#64) ⋆ QqbarHdrSlot (p + 416#64) ⋆ R) m := by
  have hm' : (region p (312 + 208) ⋆ R) m := hm
  rw [region_split (by decide)] at hm'
  have h1 := qg_region_split_qqbarHdr3 (by framecalc using hm' : (region p 312 ⋆ _) m)
  have h2 := qg_region_split_qqbarHdr2 (by framecalc using h1 : (region (p + 312#64) 208 ⋆ _) m)
  have h416 : p + 312#64 + 104#64 = p + 416#64 := by rw [BitVec.add_assoc]; rfl
  rw [h416] at h2
  unfold QqbarVec3HdrSlot at h2; framecalc using h2

/-! ## 2. Vector Equality WP Proofs (`10`–`11`) -/

/-- `10`: `brep_qqbar_vec2_eq` WP proof. -/
public theorem brep_qqbar_vec2_eq_wp (Γ : Env)
    (hOv : Γ.Has "arb_overlaps" arbOverlapsFullSpec)
    (hEqRe : Γ.Has "brep_qqbar_eq_re" brepQqbarEqReSpec) :
    ∀ xs m Q X, brepQqbarVec2EqSpec xs m Q X →
      Func.wp Γ brep_qqbar_vec2_eq.body xs m Q X := by
  rintro ⟨ctxPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, va, vb, dA, dB, R, hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, brep_qqbar_vec2_eq, brep_qqbar_vec2_eq_body]
  rw [qg_qqbarCtx_eq] at hm
  wp_unfold; fbranch habEq habNe
  · have hab : va = vb := by
      subst habEq
      have h0 : (QqbarVec2CmpPairDom st aPtr aPtr va vb dA dB ⋆
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ R)) m := by
        framecalc using hm
      unfold QqbarVec2CmpPairDom at h0; simp only [↓reduceIte] at h0
      obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp h0; exact h1.1
    exact hQ 1#64 st m (Or.inr (Or.inl rfl)) hwfSt (PoolState.Extends.refl st)
      (fun h => absurd h (by decide)) (fun _ => hab) (by rw [qg_qqbarCtx_eq]; framecalc using hm)
  · obtain ⟨_, _, _, hu0⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
    have hldArb : loadVal m i64 (ctxPtr + 8#64) = some arbPtr :=
      loadVal_cell64 (by framecalc using hu0)
    refine ⟨arbPtr, hldArb, ?_⟩
    have hmD : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
        WithDom (QqbarVec2At st aPtr va) dA ⋆ WithDom (QqbarVec2At st bPtr vb) dB ⋆ R) m := by
      unfold QqbarVec2CmpPairDom at hm; simp only [habNe, ↓reduceIte] at hm; framecalc using hm
    obtain ⟨dA0, dA1, hdA, hmA⟩ := qg_withDom_vec2At_unpack
      (by framecalc using hmD : (WithDom (QqbarVec2At st aPtr va) dA ⋆ _) m)
    obtain ⟨dB0, dB1, hdB, hmB⟩ := qg_withDom_vec2At_unpack
      (by framecalc using hmA : (WithDom (QqbarVec2At st bPtr vb) dB ⋆ _) m)
    have hRepack : ∀ (st' : PoolState) (m' : Mem 64),
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
         WithDom (QqbarRealAt st' aPtr va.1) dA0 ⋆
         WithDom (QqbarRealAt st' (aPtr + 104#64) va.2) dA1 ⋆
         WithDom (QqbarRealAt st' bPtr vb.1) dB0 ⋆
         WithDom (QqbarRealAt st' (bPtr + 104#64) vb.2) dB1 ⋆ R) m' →
        (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
         QqbarVec2CmpPairDom st' aPtr bPtr va vb dA dB ⋆ R) m' := by
      intro st' m' hm'
      have hVA := qg_withDom_vec2At_pack (p := aPtr) (v := va) (m := m') (by framecalc using hm' :
        (WithDom (QqbarRealAt st' aPtr va.1) dA0 ⋆
         WithDom (QqbarRealAt st' (aPtr + 104#64) va.2) dA1 ⋆ _) m')
      rw [withDom_congr (fun k => (hdA k).symm)] at hVA
      have hVB := qg_withDom_vec2At_pack (p := bPtr) (v := vb) (m := m') (by framecalc using hVA :
        (WithDom (QqbarRealAt st' bPtr vb.1) dB0 ⋆
         WithDom (QqbarRealAt st' (bPtr + 104#64) vb.2) dB1 ⋆ _) m')
      rw [withDom_congr (fun k => (hdB k).symm)] at hVB
      rw [qg_qqbarCtx_eq]; unfold QqbarVec2CmpPairDom; simp only [habNe, ↓reduceIte]
      framecalc using hVB
    refine qg_arb_overlaps_re_step hOv hwfSt (by framecalc using hmB)
      (fun rc1 st1 m1 _ hwf1 hExt1 hDisjX hm1 => ?_)
    dsimp only; fbranch h1Z h1Nz
    · have hA1 := qg_withDom_qqbarReal_mono_sep hExt1
        (by framecalc using hm1 : (WithDom (QqbarRealAt st (aPtr + 104#64) va.2) dA1 ⋆ _) m1)
      have hB1 := qg_withDom_qqbarReal_mono_sep hExt1
        (by framecalc using hA1 : (WithDom (QqbarRealAt st (bPtr + 104#64) vb.2) dB1 ⋆ _) m1)
      exact hQ 0#64 st1 m1 (Or.inl rfl) hwf1 hExt1
        (fun _ heq => hDisjX h1Z (congrArg Prod.fst heq)) (fun h => absurd h (by decide))
        (hRepack st1 m1 (by framecalc using hB1))
    · have hA1 := qg_withDom_qqbarReal_mono_sep hExt1
        (by framecalc using hm1 : (WithDom (QqbarRealAt st (aPtr + 104#64) va.2) dA1 ⋆ _) m1)
      have hB1 := qg_withDom_qqbarReal_mono_sep hExt1
        (by framecalc using hA1 : (WithDom (QqbarRealAt st (bPtr + 104#64) vb.2) dB1 ⋆ _) m1)
      have hOffA : aPtr + 104#64 + 24#64 = aPtr + (128 : BitVec 64) := by rw [BitVec.add_assoc]; rfl
      have hOffB : bPtr + 104#64 + 24#64 = bPtr + (128 : BitVec 64) := by rw [BitVec.add_assoc]; rfl
      wp_unfold; rw [← hOffA, ← hOffB]
      refine qg_arb_overlaps_re_step hOv hwf1 (by framecalc using hB1)
        (fun rc2 st2 m2 _ hwf2 hExt12 hDisjY hm2 => ?_)
      dsimp only; have hExt02 := PoolState.Extends.trans hExt1 hExt12
      have hA02 := qg_withDom_qqbarReal_mono_sep hExt12
        (by framecalc using hm2 : (WithDom (QqbarRealAt st1 aPtr va.1) dA0 ⋆ _) m2)
      have hB02 := qg_withDom_qqbarReal_mono_sep hExt12
        (by framecalc using hA02 : (WithDom (QqbarRealAt st1 bPtr vb.1) dB0 ⋆ _) m2)
      fbranch h2Z h2Nz
      · exact hQ 0#64 st2 m2 (Or.inl rfl) hwf2 hExt02
          (fun _ heq => hDisjY h2Z (congrArg Prod.snd heq)) (fun h => absurd h (by decide))
          (hRepack st2 m2 (by framecalc using hB02))
      · obtain ⟨hNeX, hPx⟩ := qg_cmpPairDom_pack_disj (by framecalc using hB02 :
          (WithDom (QqbarRealAt st2 aPtr va.1) dA0 ⋆
           WithDom (QqbarRealAt st2 bPtr vb.1) dB0 ⋆ _) m2)
        refine wp_call_spec hEqRe ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st2, ar, va.1, vb.1, dA0, dB0, _,
          hwf2, hwfAr, by rw [qg_qqbarCtx_eq]; framecalc using hPx,
          fun rx st3 m3 hrxTri hwf3 hExt23 hrxNe hrxEq hm3 => ?_⟩
        dsimp only; rw [qg_qqbarCtx_eq] at hm3
        have hExt03 := PoolState.Extends.trans hExt02 hExt23
        have hX3 := qg_cmpPairDom_to_disj hNeX (by framecalc using hm3 :
          (QqbarRealCmpPairDom st3 aPtr bPtr va.1 vb.1 dA0 dB0 ⋆ _) m3)
        have hA13 := qg_withDom_qqbarReal_mono_sep hExt23
          (by framecalc using hX3 : (WithDom (QqbarRealAt st2 (aPtr + 104#64) va.2) dA1 ⋆ _) m3)
        have hB13 := qg_withDom_qqbarReal_mono_sep hExt23
          (by framecalc using hA13 : (WithDom (QqbarRealAt st2 (bPtr + 104#64) vb.2) dB1 ⋆ _) m3)
        fbranch hrxNe1 hrxEq1
        · exact hQ rx st3 m3 hrxTri hwf3 hExt03
            (fun h0 heq => hrxNe h0 (congrArg Prod.fst heq)) (fun h1 => absurd h1 hrxNe1)
            (hRepack st3 m3 (by framecalc using hB13))
        · have hxEq : va.1 = vb.1 := hrxEq hrxEq1
          obtain ⟨hNeY, hPy⟩ := qg_cmpPairDom_pack_disj (by framecalc using hB13 :
            (WithDom (QqbarRealAt st3 (aPtr + 104#64) va.2) dA1 ⋆
             WithDom (QqbarRealAt st3 (bPtr + 104#64) vb.2) dB1 ⋆ _) m3)
          refine wp_call_spec hEqRe ?_; dsimp only [vals, Arg.val, lift2]
          refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st3, ar, va.2, vb.2, dA1, dB1, _,
            hwf3, hwfAr, by rw [qg_qqbarCtx_eq]; framecalc using hPy,
            fun ry st4 m4 hryTri hwf4 hExt34 hryNe hryEq hm4 => ?_⟩
          dsimp only; wp_unfold; rw [qg_qqbarCtx_eq] at hm4
          have hY4 := qg_cmpPairDom_to_disj hNeY (by framecalc using hm4 :
            (QqbarRealCmpPairDom st4 (aPtr + 104#64) (bPtr + 104#64) va.2 vb.2 dA1 dB1 ⋆ _) m4)
          have hA04 := qg_withDom_qqbarReal_mono_sep hExt34
            (by framecalc using hY4 : (WithDom (QqbarRealAt st3 aPtr va.1) dA0 ⋆ _) m4)
          have hB04 := qg_withDom_qqbarReal_mono_sep hExt34
            (by framecalc using hA04 : (WithDom (QqbarRealAt st3 bPtr vb.1) dB0 ⋆ _) m4)
          exact hQ ry st4 m4 hryTri hwf4 (PoolState.Extends.trans hExt03 hExt34)
            (fun h0 heq => hryNe h0 (congrArg Prod.snd heq))
            (fun h1 => Prod.ext hxEq (hryEq h1))
            (hRepack st4 m4 (by framecalc using hB04))

/-- `11`: `brep_qqbar_vec3_eq` WP proof. -/
public theorem brep_qqbar_vec3_eq_wp (Γ : Env)
    (hOv : Γ.Has "arb_overlaps" arbOverlapsFullSpec)
    (hEqRe : Γ.Has "brep_qqbar_eq_re" brepQqbarEqReSpec) :
    ∀ xs m Q X, brepQqbarVec3EqSpec xs m Q X →
      Func.wp Γ brep_qqbar_vec3_eq.body xs m Q X := by
  rintro ⟨ctxPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, va, vb, dA, dB, R, hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, brep_qqbar_vec3_eq, brep_qqbar_vec3_eq_body]
  rw [qg_qqbarCtx_eq] at hm
  wp_unfold; fbranch habEq habNe
  · have hab : va = vb := by
      subst habEq
      have h0 : (QqbarVec3CmpPairDom st aPtr aPtr va vb dA dB ⋆
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ R)) m := by
        framecalc using hm
      unfold QqbarVec3CmpPairDom at h0; simp only [↓reduceIte] at h0
      obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp h0; exact h1.1
    exact hQ 1#64 st m (Or.inr (Or.inl rfl)) hwfSt (PoolState.Extends.refl st)
      (fun h => absurd h (by decide)) (fun _ => hab) (by rw [qg_qqbarCtx_eq]; framecalc using hm)
  · obtain ⟨_, _, _, hu0⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
    have hldArb : loadVal m i64 (ctxPtr + 8#64) = some arbPtr :=
      loadVal_cell64 (by framecalc using hu0)
    refine ⟨arbPtr, hldArb, ?_⟩
    have hmD : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
        WithDom (QqbarVec3At st aPtr va) dA ⋆ WithDom (QqbarVec3At st bPtr vb) dB ⋆ R) m := by
      unfold QqbarVec3CmpPairDom at hm; simp only [habNe, ↓reduceIte] at hm; framecalc using hm
    obtain ⟨dA0, dA1, dA2, hdA, hmA⟩ := qg_withDom_vec3At_unpack
      (by framecalc using hmD : (WithDom (QqbarVec3At st aPtr va) dA ⋆ _) m)
    obtain ⟨dB0, dB1, dB2, hdB, hmB⟩ := qg_withDom_vec3At_unpack
      (by framecalc using hmA : (WithDom (QqbarVec3At st bPtr vb) dB ⋆ _) m)
    have hRepack : ∀ (st' : PoolState) (m' : Mem 64),
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
         WithDom (QqbarRealAt st' aPtr va.1) dA0 ⋆
         WithDom (QqbarRealAt st' (aPtr + 104#64) va.2.1) dA1 ⋆
         WithDom (QqbarRealAt st' (aPtr + 208#64) va.2.2) dA2 ⋆
         WithDom (QqbarRealAt st' bPtr vb.1) dB0 ⋆
         WithDom (QqbarRealAt st' (bPtr + 104#64) vb.2.1) dB1 ⋆
         WithDom (QqbarRealAt st' (bPtr + 208#64) vb.2.2) dB2 ⋆ R) m' →
        (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
         QqbarVec3CmpPairDom st' aPtr bPtr va vb dA dB ⋆ R) m' := by
      intro st' m' hm'
      have hVA := qg_withDom_vec3At_pack (p := aPtr) (v := va) (m := m') (by framecalc using hm' :
        (WithDom (QqbarRealAt st' aPtr va.1) dA0 ⋆
         WithDom (QqbarRealAt st' (aPtr + 104#64) va.2.1) dA1 ⋆
         WithDom (QqbarRealAt st' (aPtr + 208#64) va.2.2) dA2 ⋆ _) m')
      rw [withDom_congr (fun k => (hdA k).symm)] at hVA
      have hVB := qg_withDom_vec3At_pack (p := bPtr) (v := vb) (m := m') (by framecalc using hVA :
        (WithDom (QqbarRealAt st' bPtr vb.1) dB0 ⋆
         WithDom (QqbarRealAt st' (bPtr + 104#64) vb.2.1) dB1 ⋆
         WithDom (QqbarRealAt st' (bPtr + 208#64) vb.2.2) dB2 ⋆ _) m')
      rw [withDom_congr (fun k => (hdB k).symm)] at hVB
      rw [qg_qqbarCtx_eq]; unfold QqbarVec3CmpPairDom; simp only [habNe, ↓reduceIte]
      framecalc using hVB
    refine qg_arb_overlaps_re_step hOv hwfSt (by framecalc using hmB)
      (fun rc1 st1 m1 _ hwf1 hExt1 hDisjX hm1 => ?_)
    dsimp only
    have hA11 := qg_withDom_qqbarReal_mono_sep hExt1
      (by framecalc using hm1 : (WithDom (QqbarRealAt st (aPtr + 104#64) va.2.1) dA1 ⋆ _) m1)
    have hA21 := qg_withDom_qqbarReal_mono_sep hExt1
      (by framecalc using hA11 : (WithDom (QqbarRealAt st (aPtr + 208#64) va.2.2) dA2 ⋆ _) m1)
    have hB11 := qg_withDom_qqbarReal_mono_sep hExt1
      (by framecalc using hA21 : (WithDom (QqbarRealAt st (bPtr + 104#64) vb.2.1) dB1 ⋆ _) m1)
    have hB21 := qg_withDom_qqbarReal_mono_sep hExt1
      (by framecalc using hB11 : (WithDom (QqbarRealAt st (bPtr + 208#64) vb.2.2) dB2 ⋆ _) m1)
    fbranch h1Z h1Nz
    · exact hQ 0#64 st1 m1 (Or.inl rfl) hwf1 hExt1
        (fun _ heq => hDisjX h1Z (congrArg Prod.fst heq)) (fun h => absurd h (by decide))
        (hRepack st1 m1 (by framecalc using hB21))
    · have hOffA1 : aPtr + 104#64 + 24#64 = aPtr + (128 : BitVec 64) := by
        rw [BitVec.add_assoc]; rfl
      have hOffB1 : bPtr + 104#64 + 24#64 = bPtr + (128 : BitVec 64) := by
        rw [BitVec.add_assoc]; rfl
      wp_unfold; rw [← hOffA1, ← hOffB1]
      refine qg_arb_overlaps_re_step hOv hwf1 (by framecalc using hB21)
        (fun rc2 st2 m2 _ hwf2 hExt12 hDisjY hm2 => ?_)
      dsimp only; have hExt02 := PoolState.Extends.trans hExt1 hExt12
      have hA02 := qg_withDom_qqbarReal_mono_sep hExt12
        (by framecalc using hm2 : (WithDom (QqbarRealAt st1 aPtr va.1) dA0 ⋆ _) m2)
      have hA22 := qg_withDom_qqbarReal_mono_sep hExt12
        (by framecalc using hA02 : (WithDom (QqbarRealAt st1 (aPtr + 208#64) va.2.2) dA2 ⋆ _) m2)
      have hB02 := qg_withDom_qqbarReal_mono_sep hExt12
        (by framecalc using hA22 : (WithDom (QqbarRealAt st1 bPtr vb.1) dB0 ⋆ _) m2)
      have hB22 := qg_withDom_qqbarReal_mono_sep hExt12
        (by framecalc using hB02 : (WithDom (QqbarRealAt st1 (bPtr + 208#64) vb.2.2) dB2 ⋆ _) m2)
      fbranch h2Z h2Nz
      · exact hQ 0#64 st2 m2 (Or.inl rfl) hwf2 hExt02
          (fun _ heq => hDisjY h2Z (congrArg (fun p : Pt3 => p.2.1) heq))
          (fun h => absurd h (by decide)) (hRepack st2 m2 (by framecalc using hB22))
      · have hOffA2 : aPtr + 208#64 + 24#64 = aPtr + (232 : BitVec 64) := by
          rw [BitVec.add_assoc]; rfl
        have hOffB2 : bPtr + 208#64 + 24#64 = bPtr + (232 : BitVec 64) := by
          rw [BitVec.add_assoc]; rfl
        wp_unfold; rw [← hOffA2, ← hOffB2]
        refine qg_arb_overlaps_re_step hOv hwf2 (by framecalc using hB22)
          (fun rc3 st3 m3 _ hwf3 hExt23 hDisjZ hm3 => ?_)
        dsimp only; have hExt03 := PoolState.Extends.trans hExt02 hExt23
        have hA03 := qg_withDom_qqbarReal_mono_sep hExt23
          (by framecalc using hm3 : (WithDom (QqbarRealAt st2 aPtr va.1) dA0 ⋆ _) m3)
        have hA13 := qg_withDom_qqbarReal_mono_sep hExt23
          (by framecalc using hA03 : (WithDom (QqbarRealAt st2 (aPtr + 104#64) va.2.1) dA1 ⋆ _) m3)
        have hB03 := qg_withDom_qqbarReal_mono_sep hExt23
          (by framecalc using hA13 : (WithDom (QqbarRealAt st2 bPtr vb.1) dB0 ⋆ _) m3)
        have hB13 := qg_withDom_qqbarReal_mono_sep hExt23
          (by framecalc using hB03 : (WithDom (QqbarRealAt st2 (bPtr + 104#64) vb.2.1) dB1 ⋆ _) m3)
        fbranch h3Z h3Nz
        · exact hQ 0#64 st3 m3 (Or.inl rfl) hwf3 hExt03
            (fun _ heq => hDisjZ h3Z (congrArg (fun p : Pt3 => p.2.2) heq))
            (fun h => absurd h (by decide)) (hRepack st3 m3 (by framecalc using hB13))
        · obtain ⟨hNeX, hPx⟩ := qg_cmpPairDom_pack_disj (by framecalc using hB13 :
            (WithDom (QqbarRealAt st3 aPtr va.1) dA0 ⋆
             WithDom (QqbarRealAt st3 bPtr vb.1) dB0 ⋆ _) m3)
          refine wp_call_spec hEqRe ?_; dsimp only [vals, Arg.val, lift2]
          refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st3, ar, va.1, vb.1, dA0, dB0, _,
            hwf3, hwfAr, by rw [qg_qqbarCtx_eq]; framecalc using hPx,
            fun rx st4 m4 hrxTri hwf4 hExt34 hrxNe hrxEq hm4 => ?_⟩
          dsimp only; rw [qg_qqbarCtx_eq] at hm4
          have hExt04 := PoolState.Extends.trans hExt03 hExt34
          have hX4 := qg_cmpPairDom_to_disj hNeX (by framecalc using hm4 :
            (QqbarRealCmpPairDom st4 aPtr bPtr va.1 vb.1 dA0 dB0 ⋆ _) m4)
          have hA14 := qg_withDom_qqbarReal_mono_sep hExt34
            (by framecalc using hX4 : (WithDom (QqbarRealAt st3 (aPtr + 104#64) va.2.1) dA1 ⋆ _) m4)
          have hA24 := qg_withDom_qqbarReal_mono_sep hExt34
            (by framecalc using hA14 : (WithDom (QqbarRealAt st3 (aPtr + 208#64) va.2.2) dA2 ⋆
              _) m4)
          have hB14 := qg_withDom_qqbarReal_mono_sep hExt34
            (by framecalc using hA24 : (WithDom (QqbarRealAt st3 (bPtr + 104#64) vb.2.1) dB1 ⋆
              _) m4)
          have hB24 := qg_withDom_qqbarReal_mono_sep hExt34
            (by framecalc using hB14 : (WithDom (QqbarRealAt st3 (bPtr + 208#64) vb.2.2) dB2 ⋆
              _) m4)
          fbranch hrxNe1 hrxEq1
          · exact hQ rx st4 m4 hrxTri hwf4 hExt04
              (fun h0 heq => hrxNe h0 (congrArg Prod.fst heq)) (fun h1 => absurd h1 hrxNe1)
              (hRepack st4 m4 (by framecalc using hB24))
          · have hxEq : va.1 = vb.1 := hrxEq hrxEq1
            obtain ⟨hNeY, hPy⟩ := qg_cmpPairDom_pack_disj (by framecalc using hB24 :
              (WithDom (QqbarRealAt st4 (aPtr + 104#64) va.2.1) dA1 ⋆
               WithDom (QqbarRealAt st4 (bPtr + 104#64) vb.2.1) dB1 ⋆ _) m4)
            refine wp_call_spec hEqRe ?_; dsimp only [vals, Arg.val, lift2]
            refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st4, ar, va.2.1, vb.2.1, dA1, dB1,
              _,
              hwf4, hwfAr, by rw [qg_qqbarCtx_eq]; framecalc using hPy,
              fun ry st5 m5 hryTri hwf5 hExt45 hryNe hryEq hm5 => ?_⟩
            dsimp only; rw [qg_qqbarCtx_eq] at hm5
            have hExt05 := PoolState.Extends.trans hExt04 hExt45
            have hY5 := qg_cmpPairDom_to_disj hNeY (by framecalc using hm5 :
              (QqbarRealCmpPairDom st5 (aPtr + 104#64) (bPtr + 104#64) va.2.1 vb.2.1 dA1 dB1 ⋆
                _) m5)
            have hA05 := qg_withDom_qqbarReal_mono_sep hExt45
              (by framecalc using hY5 : (WithDom (QqbarRealAt st4 aPtr va.1) dA0 ⋆ _) m5)
            have hA25 := qg_withDom_qqbarReal_mono_sep hExt45
              (by framecalc using hA05 : (WithDom (QqbarRealAt st4 (aPtr + 208#64) va.2.2) dA2 ⋆
                _) m5)
            have hB05 := qg_withDom_qqbarReal_mono_sep hExt45
              (by framecalc using hA25 : (WithDom (QqbarRealAt st4 bPtr vb.1) dB0 ⋆ _) m5)
            have hB25 := qg_withDom_qqbarReal_mono_sep hExt45
              (by framecalc using hB05 : (WithDom (QqbarRealAt st4 (bPtr + 208#64) vb.2.2) dB2 ⋆
                _) m5)
            fbranch hryNe1 hryEq1
            · exact hQ ry st5 m5 hryTri hwf5 hExt05
                (fun h0 heq => hryNe h0 (congrArg (fun p : Pt3 => p.2.1) heq))
                (fun h1 => absurd h1 hryNe1) (hRepack st5 m5 (by framecalc using hB25))
            · have hyEq : va.2.1 = vb.2.1 := hryEq hryEq1
              obtain ⟨hNeZ, hPz⟩ := qg_cmpPairDom_pack_disj (by framecalc using hB25 :
                (WithDom (QqbarRealAt st5 (aPtr + 208#64) va.2.2) dA2 ⋆
                 WithDom (QqbarRealAt st5 (bPtr + 208#64) vb.2.2) dB2 ⋆ _) m5)
              refine wp_call_spec hEqRe ?_; dsimp only [vals, Arg.val, lift2]
              refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st5, ar, va.2.2, vb.2.2,
                dA2, dB2, _, hwf5, hwfAr, by rw [qg_qqbarCtx_eq]; framecalc using hPz,
                fun rz st6 m6 hrzTri hwf6 hExt56 hrzNe hrzEq hm6 => ?_⟩
              dsimp only; wp_unfold; rw [qg_qqbarCtx_eq] at hm6
              have hZ6 := qg_cmpPairDom_to_disj hNeZ (by framecalc using hm6 :
                (QqbarRealCmpPairDom st6 (aPtr + 208#64) (bPtr + 208#64)
                  va.2.2 vb.2.2 dA2 dB2 ⋆ _) m6)
              have hA06 := qg_withDom_qqbarReal_mono_sep hExt56
                (by framecalc using hZ6 : (WithDom (QqbarRealAt st5 aPtr va.1) dA0 ⋆ _) m6)
              have hA16 := qg_withDom_qqbarReal_mono_sep hExt56
                (by framecalc using hA06 :
                  (WithDom (QqbarRealAt st5 (aPtr + 104#64) va.2.1) dA1 ⋆ _) m6)
              have hB06 := qg_withDom_qqbarReal_mono_sep hExt56
                (by framecalc using hA16 : (WithDom (QqbarRealAt st5 bPtr vb.1) dB0 ⋆ _) m6)
              have hB16 := qg_withDom_qqbarReal_mono_sep hExt56
                (by framecalc using hB06 :
                  (WithDom (QqbarRealAt st5 (bPtr + 104#64) vb.2.1) dB1 ⋆ _) m6)
              exact hQ rz st6 m6 hrzTri hwf6 (PoolState.Extends.trans hExt05 hExt56)
                (fun h0 heq => hrzNe h0 (congrArg (fun p : Pt3 => p.2.2) heq))
                (fun h1 => Prod.ext hxEq (Prod.ext hyEq (hrzEq h1)))
                (hRepack st6 m6 (by framecalc using hB16))

/-! ## 3. Exact Algebraic Dot, Det2, Cross3d, & Vec3Sub WP Proofs (`12`–`16`) -/

/-- `12`: `brep_qqbar_dot2d` WP proof. -/
public theorem brep_qqbar_dot2d_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hMul : Γ.Has "qqbar_mul" qqbarMulFullSpec)
    (hAdd : Γ.Has "qqbar_add" qqbarAddFullSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetDisjSpec)
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec) :
    ∀ xs m Q X, brepQqbarDot2dSpec xs m Q X →
      Func.wp Γ brep_qqbar_dot2d.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, va, vb, dRes, dA, dB, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, brep_qqbar_dot2d, brep_qqbar_dot2d_body]
  rw [qg_qqbarCtx_eq] at hm
  have hmEnt := qqbarCtxPtrs_enter_frame (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  let ar0 : ArenaState := ar.clearRetired
  have hwf0 : ar0.Wf := hwfAr
  have hret0 : ∀ k, ar0.retired k ↔ False := fun _ => Iff.rfl
  obtain ⟨hc0Lt, hsPos, hsFit, hu0⟩ := qqbarCtxPtrs_unpack (by framecalc using hmEnt :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar0 s0 c0 ⋆ _) m)
  have hldPoly : loadVal m i64 ctxPtr = some polyPtr := loadVal_cell64 (by framecalc using hu0)
  have hldArena : loadVal m i64 (polyPtr + 8#64) = some arenaPtr :=
    loadVal_cell64 (by framecalc using hu0)
  have hldTop : loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
    simpa [ar0, ArenaState.clearRetired] using
      qg_arena_load_top (by framecalc using hu0 : (FlintArenaAt arenaPtr ar0 ⋆ _) m)
  obtain ⟨dA0, dA1, hdA, hmA⟩ := qg_withDom_vec2At_unpack
    (by framecalc using hu0 : (WithDom (QqbarVec2At st aPtr va) dA ⋆ _) m)
  obtain ⟨dB0, dB1, hdB, hmB⟩ := qg_withDom_vec2At_unpack
    (by framecalc using hmA : (WithDom (QqbarVec2At st bPtr vb) dB ⋆ _) m)
  have hRepack : ∀ (st' : PoolState) (ar' : ArenaState) (P : Mem 64 → Prop) (m' : Mem 64),
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆ P ⋆
       WithDom (QqbarRealAt st' aPtr va.1) dA0 ⋆ WithDom (QqbarRealAt st' bPtr vb.1) dB0 ⋆
       WithDom (QqbarRealAt st' (aPtr + 104#64) va.2) dA1 ⋆
       WithDom (QqbarRealAt st' (bPtr + 104#64) vb.2) dB1 ⋆ R) m' →
      (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆ P ⋆
       WithDom (QqbarVec2At st' aPtr va) dA ⋆ WithDom (QqbarVec2At st' bPtr vb) dB ⋆ R) m' := by
    intro st' ar' P m' hm'
    have hVA := qg_withDom_vec2At_pack (p := aPtr) (v := va) (m := m') (by framecalc using hm' :
      (WithDom (QqbarRealAt st' aPtr va.1) dA0 ⋆
       WithDom (QqbarRealAt st' (aPtr + 104#64) va.2) dA1 ⋆ _) m')
    rw [withDom_congr (fun k => (hdA k).symm)] at hVA
    have hVB := qg_withDom_vec2At_pack (p := bPtr) (v := vb) (m := m') (by framecalc using hVA :
      (WithDom (QqbarRealAt st' bPtr vb.1) dB0 ⋆
       WithDom (QqbarRealAt st' (bPtr + 104#64) vb.2) dB1 ⋆ _) m')
    rw [withDom_congr (fun k => (hdB k).symm)] at hVB
    rw [qg_qqbarCtx_eq]; framecalc using hVB
  wp_unfold; refine ⟨polyPtr, hldPoly, arenaPtr, hldArena, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar0, _, hwf0, by framecalc using hmB, fun t m1 htRes => ?_⟩
  dsimp only; fbranch htZ htNz
  · rcases htRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
    · have hCtx1 := qqbarCtxPtrs_pack hc0Lt hsPos hsFit (m := m1) (by framecalc using hm1 :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st ⋆
         FlintArenaAt arenaPtr ar0 ⋆ region s0 c0 ⋆ _) m1)
      have hBack := qg_exit_frame_noop (by framecalc using hCtx1 :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar0 s0 c0 ⋆
         MemDom ar.retired ⋆ _) m1)
      exact (hQ 0#64 st ar dRes m1 (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
        hwfAr (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)).2 rfl
        (hRepack st ar _ m1 (by framecalc using hBack))
    · exact absurd htZ hne
  · rcases htRes with ⟨h0, _⟩ | ⟨htEq, _, h312Le, hwf1, hExt01, hm1⟩
    · exact absurd h0 htNz
    have hal312 : (((if (3#64 * 104#64 : BitVec 64).toNat = 0 then 8
        else (3#64 * 104#64 : BitVec 64).toNat) + 7) / 8) * 8 = 312 := by decide
    rw [show (3 : BitVec 64) * 104 = 3#64 * 104#64 from rfl, hal312] at h312Le hwf1 hExt01 hm1
    let ar1 : ArenaState := ar0.bump 312
    have hCons01 : ar0.Conserves ar1 (fun _ => False)
        (fun k => inRange t 104 k ∨ inRange (t + 104#64) 104 k ∨ inRange (t + 208#64) 104 k) :=
      qg_conserves_bump hret0 (fun k => by rw [← qg_inRange312_iff, htEq])
    have hHdrs := qg_region_split_qqbarHdr3 (by framecalc using hm1 : (region t 312 ⋆ _) m1)
    unfold QqbarVec3HdrSlot at hHdrs
    refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
    refine ⟨_, by framecalc using hHdrs, fun m2 hm2 => ?_⟩
    dsimp only; have hS0 := qg_emptySlot_to_withDom_slot hm2
    wp_unfold; rw [show BitVec.signExtend 64 (1 : BitVec 32) * (104 : BitVec 64) = 104#64 by decide]
    refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
    refine ⟨_, by framecalc using hS0, fun m3 hm3 => ?_⟩
    dsimp only; have hS1 := qg_emptySlot_to_withDom_slot hm3
    wp_unfold; rw [show BitVec.signExtend 64 (2 : BitVec 32) * (104 : BitVec 64) = 208#64 by decide]
    refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
    refine ⟨_, by framecalc using hS1, fun m4 hm4 => ?_⟩
    dsimp only; have hS2 := qg_emptySlot_to_withDom_slot hm4
    have hCtx4 := qqbarCtxPtrs_pack hc0Lt hsPos hsFit (m := m4) (by framecalc using hS2 :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st ⋆
       FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ _) m4)
    refine wp_join_state0 (α := PoolState × ArenaState × (BitVec 64 → Prop))
      (fun ⟨stJ, arJ, dDead⟩ mJ =>
        stJ.Wf ∧ st.Extends stJ ∧ arJ.Wf ∧ ar0.Extends arJ ∧
        ar0.Conserves arJ (fun _ => False) dDead ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stJ arJ s0 c0 ⋆
         WithDom (QqbarSlot resPtr) dRes ⋆
         WithDom (QqbarRealAt stJ aPtr va.1) dA0 ⋆ WithDom (QqbarRealAt stJ bPtr vb.1) dB0 ⋆
         WithDom (QqbarRealAt stJ (aPtr + 104#64) va.2) dA1 ⋆
         WithDom (QqbarRealAt stJ (bPtr + 104#64) vb.2) dB1 ⋆
         MemDom dDead ⋆ MemDom ar.retired ⋆ R) mJ) ?_ ?_
    · rintro _ ⟨stJ, arJ, dDead⟩ mJ ⟨hwfJ, hExtJ, hwfArJ, hExtArJ, hConsJ, hmJ⟩
      have hcov : ∀ k, (dDead k ∨ arJ.retired k) ↔
          inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arJ.top - ar.top) k := by
        intro k; have hk := hConsJ k
        simp only [ArenaState.Delta, ar0, ArenaState.clearRetired, false_or] at hk; exact hk
      obtain ⟨hokRel, hmRel⟩ := qqbarCtxPtrs_release_frame (ar0 := ar) hwfArJ
        (by simpa [ar0, ArenaState.clearRetired] using hExtArJ.1)
        (by simpa [ar0, ArenaState.clearRetired] using hExtArJ.2.1)
        (by simpa [ar0, ArenaState.clearRetired] using hExtArJ.2.2) hcov
        (by framecalc using hmJ :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stJ arJ s0 c0 ⋆
           MemDom dDead ⋆ MemDom ar.retired ⋆ _) mJ)
      wp_unfold; refine ⟨hokRel, ?_⟩
      exact (hQ 0#64 stJ ar dRes _ (Or.inl rfl) hwfJ hExtJ hwfAr
        (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)).2 rfl
        (hRepack stJ ar _ _ (by framecalc using hmRel))
    · intro J hJ
      refine qg_qqbar_bin_real_dom_step hMul (cComplex_real_mul va.1 vb.1) hwfSt hwf1
        (by framecalc using hCtx4 :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 s0 c0 ⋆
           WithDom (QqbarSlot t) (inRange t 104) ⋆
           WithDom (QqbarRealAt st aPtr va.1) dA0 ⋆ WithDom (QqbarRealAt st bPtr vb.1) dB0 ⋆ _) m4)
        (fun rc1 st2 ar2 d0' m5 _ hwf2 hExt12 hwfAr2 hExtAr12 hCons12 =>
          ⟨fun h1 hm5 => ?_, fun h0 hm5 => ?_⟩)
      · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        rw [show BitVec.signExtend 64 (1 : BitVec 32) * (104 : BitVec 64) = 104#64 by decide]
        have hExtAr02 := ArenaState.Extends.trans hExt01 hExtAr12
        have hCons02 := ArenaState.Conserves.trans hExt01 hExtAr12 hwfAr2 hCons01
          (qg_conserves_or_right hCons12)
        have hA1 := qg_withDom_qqbarReal_mono_sep hExt12
          (by framecalc using hm5 : (WithDom (QqbarRealAt st (aPtr + 104#64) va.2) dA1 ⋆ _) m5)
        have hB1 := qg_withDom_qqbarReal_mono_sep hExt12
          (by framecalc using hA1 : (WithDom (QqbarRealAt st (bPtr + 104#64) vb.2) dB1 ⋆ _) m5)
        refine qg_qqbar_bin_real_dom_step hMul (cComplex_real_mul va.2 vb.2) hwf2 hwfAr2
          (by framecalc using hB1 :
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar2 s0 c0 ⋆
             WithDom (QqbarSlot (t + 104#64)) (inRange (t + 104#64) 104) ⋆
             WithDom (QqbarRealAt st2 (aPtr + 104#64) va.2) dA1 ⋆
             WithDom (QqbarRealAt st2 (bPtr + 104#64) vb.2) dB1 ⋆ _) m5)
          (fun rc2 st3 ar3 d1' m6 _ hwf3 hExt23 hwfAr3 hExtAr23 hCons23 =>
            ⟨fun h1 hm6 => ?_, fun h0 hm6 => ?_⟩)
        · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          rw [show BitVec.signExtend 64 (2 : BitVec 32) * (104 : BitVec 64) = 208#64 by decide,
              show BitVec.signExtend 64 (1 : BitVec 32) * (104 : BitVec 64) = 104#64 by decide]
          have hExt03 := PoolState.Extends.trans hExt12 hExt23
          have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExtAr23
          have hCons03 := ArenaState.Conserves.trans hExtAr02 hExtAr23 hwfAr3 hCons02
            (qg_conserves_or_left (qg_conserves_or_right hCons23))
          have hT0 := qg_withDom_qqbarReal_mono_sep hExt23
            (by framecalc using hm6 : (WithDom (QqbarRealAt st2 t (va.1 * vb.1)) d0' ⋆ _) m6)
          refine qg_qqbar_bin_real_dom_step hAdd (cComplex_real_add (va.1 * vb.1) (va.2 * vb.2))
            hwf3 hwfAr3 (by framecalc using hT0 :
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st3 ar3 s0 c0 ⋆
               WithDom (QqbarSlot (t + 208#64)) (inRange (t + 208#64) 104) ⋆
               WithDom (QqbarRealAt st3 t (va.1 * vb.1)) d0' ⋆
               WithDom (QqbarRealAt st3 (t + 104#64) (va.2 * vb.2)) d1' ⋆ _) m6)
            (fun rc3 st4 ar4 d2' m7 _ hwf4 hExt34 hwfAr4 hExtAr34 hCons34 =>
              ⟨fun h1 hm7 => ?_, fun h0 hm7 => ?_⟩)
          · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            rw [show (2 : BitVec 64) * 104 = 208#64 by decide]
            have hExt04 := PoolState.Extends.trans hExt03 hExt34
            have hExt24 := PoolState.Extends.trans hExt23 hExt34
            have hExtAr04 := ArenaState.Extends.trans hExtAr03 hExtAr34
            have hCons04 := ArenaState.Conserves.trans hExtAr03 hExtAr34 hwfAr4 hCons03
              (qg_conserves_or_left (qg_conserves_or_left hCons34))
            have hA0' := qg_withDom_qqbarReal_mono_sep hExt24
              (by framecalc using hm7 : (WithDom (QqbarRealAt st2 aPtr va.1) dA0 ⋆ _) m7)
            have hB0' := qg_withDom_qqbarReal_mono_sep hExt24
              (by framecalc using hA0' : (WithDom (QqbarRealAt st2 bPtr vb.1) dB0 ⋆ _) m7)
            have hA1' := qg_withDom_qqbarReal_mono_sep hExt34
              (by framecalc using hB0' : (WithDom (QqbarRealAt st3 (aPtr + 104#64) va.2) dA1 ⋆
                _) m7)
            have hB1' := qg_withDom_qqbarReal_mono_sep hExt34
              (by framecalc using hA1' : (WithDom (QqbarRealAt st3 (bPtr + 104#64) vb.2) dB1 ⋆
                _) m7)
            have hFr := qg_memDom_of_2 (by framecalc using hB1' :
              (WithDom (QqbarRealAt st4 t (va.1 * vb.1)) d0' ⋆
               WithDom (QqbarRealAt st4 (t + 104#64) (va.2 * vb.2)) d1' ⋆ _) m7)
            have hConsC : ar.clearRetired.Conserves ar4 (fun _ => False)
                (fun k => d2' k ∨ (d0' k ∨ d1' k)) :=
              qg_conserves_congr hCons04 (fun _ => Iff.rfl) (fun k => by grind)
            refine qg_commit_real_tail hAcbSet hCommit hwf4 hwfAr hwfAr4 hExtAr04 hConsC
              (v := dot2dVal va vb) (by unfold dot2dVal; framecalc using hFr)
              (fun rcC ar' dRes' m8 h01' hwfAr' hExtAr' hCons' =>
                ⟨fun h1 hm8 => (hQ rcC st4 ar' dRes' m8 h01' hwf4 hExt04 hwfAr' hExtAr' hCons').1
                  h1 (hRepack st4 ar' _ m8 (by framecalc using hm8)),
                 fun h0 hm8 => (hQ rcC st4 ar' dRes' m8 h01' hwf4 hExt04 hwfAr' hExtAr' hCons').2
                  h0 (hRepack st4 ar' _ m8 (by framecalc using hm8))⟩)
          · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            have hExt04 := PoolState.Extends.trans hExt03 hExt34
            have hExt24 := PoolState.Extends.trans hExt23 hExt34
            have hExtAr04 := ArenaState.Extends.trans hExtAr03 hExtAr34
            have hCons04 := ArenaState.Conserves.trans hExtAr03 hExtAr34 hwfAr4 hCons03
              (qg_conserves_or_left (qg_conserves_or_left hCons34))
            have hA0' := qg_withDom_qqbarReal_mono_sep hExt24
              (by framecalc using hm7 : (WithDom (QqbarRealAt st2 aPtr va.1) dA0 ⋆ _) m7)
            have hB0' := qg_withDom_qqbarReal_mono_sep hExt24
              (by framecalc using hA0' : (WithDom (QqbarRealAt st2 bPtr vb.1) dB0 ⋆ _) m7)
            have hA1' := qg_withDom_qqbarReal_mono_sep hExt34
              (by framecalc using hB0' : (WithDom (QqbarRealAt st3 (aPtr + 104#64) va.2) dA1 ⋆
                _) m7)
            have hB1' := qg_withDom_qqbarReal_mono_sep hExt34
              (by framecalc using hA1' : (WithDom (QqbarRealAt st3 (bPtr + 104#64) vb.2) dB1 ⋆
                _) m7)
            have hDead := qg_memDom_of_3 (by framecalc using hB1' :
              (WithDom (QqbarRealAt st4 t (va.1 * vb.1)) d0' ⋆
               WithDom (QqbarRealAt st4 (t + 104#64) (va.2 * vb.2)) d1' ⋆
               WithDom (QqbarSlot (t + 208#64)) d2' ⋆ _) m7)
            exact hJ ⟨st4, ar4, _⟩ m7 ⟨hwf4, hExt04, hwfAr4, hExtAr04, hCons04,
              by framecalc using hDead⟩
        · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have hExt03 := PoolState.Extends.trans hExt12 hExt23
          have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExtAr23
          have hCons03 := ArenaState.Conserves.trans hExtAr02 hExtAr23 hwfAr3 hCons02
            (qg_conserves_or_left (qg_conserves_or_right hCons23))
          have hA0' := qg_withDom_qqbarReal_mono_sep hExt23
            (by framecalc using hm6 : (WithDom (QqbarRealAt st2 aPtr va.1) dA0 ⋆ _) m6)
          have hB0' := qg_withDom_qqbarReal_mono_sep hExt23
            (by framecalc using hA0' : (WithDom (QqbarRealAt st2 bPtr vb.1) dB0 ⋆ _) m6)
          have hDead := qg_memDom_of_3 (by framecalc using hB0' :
            (WithDom (QqbarRealAt st2 t (va.1 * vb.1)) d0' ⋆
             WithDom (QqbarSlot (t + 104#64)) d1' ⋆
             WithDom (QqbarSlot (t + 208#64)) (inRange (t + 208#64) 104) ⋆ _) m6)
          exact hJ ⟨st3, ar3, _⟩ m6 ⟨hwf3, hExt03, hwfAr3, hExtAr03, hCons03,
            by framecalc using hDead⟩
      · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        have hExtAr02 := ArenaState.Extends.trans hExt01 hExtAr12
        have hCons02 := ArenaState.Conserves.trans hExt01 hExtAr12 hwfAr2 hCons01
          (qg_conserves_or_right hCons12)
        have hA1' := qg_withDom_qqbarReal_mono_sep hExt12
          (by framecalc using hm5 : (WithDom (QqbarRealAt st (aPtr + 104#64) va.2) dA1 ⋆ _) m5)
        have hB1' := qg_withDom_qqbarReal_mono_sep hExt12
          (by framecalc using hA1' : (WithDom (QqbarRealAt st (bPtr + 104#64) vb.2) dB1 ⋆ _) m5)
        have hDead := qg_memDom_of_3 (by framecalc using hB1' :
          (WithDom (QqbarSlot t) d0' ⋆
           WithDom (QqbarSlot (t + 104#64)) (inRange (t + 104#64) 104) ⋆
           WithDom (QqbarSlot (t + 208#64)) (inRange (t + 208#64) 104) ⋆ _) m5)
        exact hJ ⟨st2, ar2, _⟩ m5 ⟨hwf2, hExt12, hwfAr2, hExtAr02, hCons02,
          by framecalc using hDead⟩

/-- `13`: `brep_qqbar_dot3d` WP proof. -/
public theorem brep_qqbar_dot3d_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hMul : Γ.Has "qqbar_mul" qqbarMulFullSpec)
    (hAdd : Γ.Has "qqbar_add" qqbarAddFullSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetDisjSpec)
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec) :
    ∀ xs m Q X, brepQqbarDot3dSpec xs m Q X →
      Func.wp Γ brep_qqbar_dot3d.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, va, vb, dRes, dA, dB, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, brep_qqbar_dot3d, brep_qqbar_dot3d_body]
  rw [qg_qqbarCtx_eq] at hm
  have hmEnt := qqbarCtxPtrs_enter_frame (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  let ar0 : ArenaState := ar.clearRetired
  have hwf0 : ar0.Wf := hwfAr
  have hret0 : ∀ k, ar0.retired k ↔ False := fun _ => Iff.rfl
  obtain ⟨hc0Lt, hsPos, hsFit, hu0⟩ := qqbarCtxPtrs_unpack (by framecalc using hmEnt :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar0 s0 c0 ⋆ _) m)
  have hldPoly : loadVal m i64 ctxPtr = some polyPtr := loadVal_cell64 (by framecalc using hu0)
  have hldArena : loadVal m i64 (polyPtr + 8#64) = some arenaPtr :=
    loadVal_cell64 (by framecalc using hu0)
  have hldTop : loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
    simpa [ar0, ArenaState.clearRetired] using
      qg_arena_load_top (by framecalc using hu0 : (FlintArenaAt arenaPtr ar0 ⋆ _) m)
  obtain ⟨dA0, dA1, dA2, hdA, hmA⟩ := qg_withDom_vec3At_unpack
    (by framecalc using hu0 : (WithDom (QqbarVec3At st aPtr va) dA ⋆ _) m)
  obtain ⟨dB0, dB1, dB2, hdB, hmB⟩ := qg_withDom_vec3At_unpack
    (by framecalc using hmA : (WithDom (QqbarVec3At st bPtr vb) dB ⋆ _) m)
  have hRepack : ∀ (st' : PoolState) (ar' : ArenaState) (P : Mem 64 → Prop) (m' : Mem 64),
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆ P ⋆
       WithDom (QqbarRealAt st' aPtr va.1) dA0 ⋆ WithDom (QqbarRealAt st' bPtr vb.1) dB0 ⋆
       WithDom (QqbarRealAt st' (aPtr + 104#64) va.2.1) dA1 ⋆
       WithDom (QqbarRealAt st' (bPtr + 104#64) vb.2.1) dB1 ⋆
       WithDom (QqbarRealAt st' (aPtr + 208#64) va.2.2) dA2 ⋆
       WithDom (QqbarRealAt st' (bPtr + 208#64) vb.2.2) dB2 ⋆ R) m' →
      (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆ P ⋆
       WithDom (QqbarVec3At st' aPtr va) dA ⋆ WithDom (QqbarVec3At st' bPtr vb) dB ⋆ R) m' := by
    intro st' ar' P m' hm'
    have hVA := qg_withDom_vec3At_pack (p := aPtr) (v := va) (m := m') (by framecalc using hm' :
      (WithDom (QqbarRealAt st' aPtr va.1) dA0 ⋆
       WithDom (QqbarRealAt st' (aPtr + 104#64) va.2.1) dA1 ⋆
       WithDom (QqbarRealAt st' (aPtr + 208#64) va.2.2) dA2 ⋆ _) m')
    rw [withDom_congr (fun k => (hdA k).symm)] at hVA
    have hVB := qg_withDom_vec3At_pack (p := bPtr) (v := vb) (m := m') (by framecalc using hVA :
      (WithDom (QqbarRealAt st' bPtr vb.1) dB0 ⋆
       WithDom (QqbarRealAt st' (bPtr + 104#64) vb.2.1) dB1 ⋆
       WithDom (QqbarRealAt st' (bPtr + 208#64) vb.2.2) dB2 ⋆ _) m')
    rw [withDom_congr (fun k => (hdB k).symm)] at hVB
    rw [qg_qqbarCtx_eq]; framecalc using hVB
  wp_unfold; refine ⟨polyPtr, hldPoly, arenaPtr, hldArena, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar0, _, hwf0, by framecalc using hmB, fun t m1 htRes => ?_⟩
  dsimp only; fbranch htZ htNz
  · rcases htRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
    · have hCtx1 := qqbarCtxPtrs_pack hc0Lt hsPos hsFit (m := m1) (by framecalc using hm1 :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st ⋆
         FlintArenaAt arenaPtr ar0 ⋆ region s0 c0 ⋆ _) m1)
      have hBack := qg_exit_frame_noop (by framecalc using hCtx1 :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar0 s0 c0 ⋆
         MemDom ar.retired ⋆ _) m1)
      exact (hQ 0#64 st ar dRes m1 (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
        hwfAr (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)).2 rfl
        (hRepack st ar _ m1 (by framecalc using hBack))
    · exact absurd htZ hne
  · rcases htRes with ⟨h0, _⟩ | ⟨htEq, _, h520Le, hwf1, hExt01, hm1⟩
    · exact absurd h0 htNz
    have hal520 : (((if (5#64 * 104#64 : BitVec 64).toNat = 0 then 8
        else (5#64 * 104#64 : BitVec 64).toNat) + 7) / 8) * 8 = 520 := by decide
    rw [show (5 : BitVec 64) * 104 = 5#64 * 104#64 from rfl, hal520] at h520Le hwf1 hExt01 hm1
    let ar1 : ArenaState := ar0.bump 520
    have hCons01 : ar0.Conserves ar1 (fun _ => False)
        (fun k => inRange t 104 k ∨ inRange (t + 104#64) 104 k ∨ inRange (t + 208#64) 104 k ∨
          inRange (t + 312#64) 104 k ∨ inRange (t + 416#64) 104 k) :=
      qg_conserves_bump hret0 (fun k => by rw [← qg_inRange520_iff, htEq])
    have hHdrs := qg_region_split_qqbarHdr5 (by framecalc using hm1 : (region t 520 ⋆ _) m1)
    refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
    refine ⟨_, by framecalc using hHdrs, fun m2 hm2 => ?_⟩
    dsimp only; have hS0 := qg_emptySlot_to_withDom_slot hm2
    wp_unfold; rw [show BitVec.signExtend 64 (1 : BitVec 32) * (104 : BitVec 64) = 104#64 by decide]
    refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
    refine ⟨_, by framecalc using hS0, fun m3 hm3 => ?_⟩
    dsimp only; have hS1 := qg_emptySlot_to_withDom_slot hm3
    wp_unfold; rw [show BitVec.signExtend 64 (2 : BitVec 32) * (104 : BitVec 64) = 208#64 by decide]
    refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
    refine ⟨_, by framecalc using hS1, fun m4 hm4 => ?_⟩
    dsimp only; have hS2 := qg_emptySlot_to_withDom_slot hm4
    wp_unfold; rw [show BitVec.signExtend 64 (3 : BitVec 32) * (104 : BitVec 64) = 312#64 by decide]
    refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
    refine ⟨_, by framecalc using hS2, fun m5 hm5 => ?_⟩
    dsimp only; have hS3 := qg_emptySlot_to_withDom_slot hm5
    wp_unfold; rw [show BitVec.signExtend 64 (4 : BitVec 32) * (104 : BitVec 64) = 416#64 by decide]
    refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
    refine ⟨_, by framecalc using hS3, fun m6 hm6 => ?_⟩
    dsimp only; have hS4 := qg_emptySlot_to_withDom_slot hm6
    have hCtx6 := qqbarCtxPtrs_pack hc0Lt hsPos hsFit (m := m6) (by framecalc using hS4 :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st ⋆
       FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ _) m6)
    refine wp_join_state0 (α := PoolState × ArenaState × (BitVec 64 → Prop))
      (fun ⟨stJ, arJ, dDead⟩ mJ =>
        stJ.Wf ∧ st.Extends stJ ∧ arJ.Wf ∧ ar0.Extends arJ ∧
        ar0.Conserves arJ (fun _ => False) dDead ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stJ arJ s0 c0 ⋆
         WithDom (QqbarSlot resPtr) dRes ⋆
         WithDom (QqbarRealAt stJ aPtr va.1) dA0 ⋆ WithDom (QqbarRealAt stJ bPtr vb.1) dB0 ⋆
         WithDom (QqbarRealAt stJ (aPtr + 104#64) va.2.1) dA1 ⋆
         WithDom (QqbarRealAt stJ (bPtr + 104#64) vb.2.1) dB1 ⋆
         WithDom (QqbarRealAt stJ (aPtr + 208#64) va.2.2) dA2 ⋆
         WithDom (QqbarRealAt stJ (bPtr + 208#64) vb.2.2) dB2 ⋆
         MemDom dDead ⋆ MemDom ar.retired ⋆ R) mJ) ?_ ?_
    · rintro _ ⟨stJ, arJ, dDead⟩ mJ ⟨hwfJ, hExtJ, hwfArJ, hExtArJ, hConsJ, hmJ⟩
      have hcov : ∀ k, (dDead k ∨ arJ.retired k) ↔
          inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arJ.top - ar.top) k := by
        intro k; have hk := hConsJ k
        simp only [ArenaState.Delta, ar0, ArenaState.clearRetired, false_or] at hk; exact hk
      obtain ⟨hokRel, hmRel⟩ := qqbarCtxPtrs_release_frame (ar0 := ar) hwfArJ
        (by simpa [ar0, ArenaState.clearRetired] using hExtArJ.1)
        (by simpa [ar0, ArenaState.clearRetired] using hExtArJ.2.1)
        (by simpa [ar0, ArenaState.clearRetired] using hExtArJ.2.2) hcov
        (by framecalc using hmJ :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stJ arJ s0 c0 ⋆
           MemDom dDead ⋆ MemDom ar.retired ⋆ _) mJ)
      wp_unfold; refine ⟨hokRel, ?_⟩
      exact (hQ 0#64 stJ ar dRes _ (Or.inl rfl) hwfJ hExtJ hwfAr
        (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)).2 rfl
        (hRepack stJ ar _ _ (by framecalc using hmRel))
    · intro J hJ
      refine qg_qqbar_bin_real_dom_step hMul (cComplex_real_mul va.1 vb.1) hwfSt hwf1
        (by framecalc using hCtx6 :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 s0 c0 ⋆
           WithDom (QqbarSlot t) (inRange t 104) ⋆
           WithDom (QqbarRealAt st aPtr va.1) dA0 ⋆ WithDom (QqbarRealAt st bPtr vb.1) dB0 ⋆ _) m6)
        (fun rc1 st2 ar2 d0' m7 _ hwf2 hExt12 hwfAr2 hExtAr12 hCons12 =>
          ⟨fun h1 hm7 => ?_, fun h0 hm7 => ?_⟩)
      · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        rw [show BitVec.signExtend 64 (1 : BitVec 32) * (104 : BitVec 64) = 104#64 by decide]
        have hExtAr02 := ArenaState.Extends.trans hExt01 hExtAr12
        have hCons02 := ArenaState.Conserves.trans hExt01 hExtAr12 hwfAr2 hCons01
          (qg_conserves_or_right hCons12)
        have hA1 := qg_withDom_qqbarReal_mono_sep hExt12
          (by framecalc using hm7 : (WithDom (QqbarRealAt st (aPtr + 104#64) va.2.1) dA1 ⋆ _) m7)
        have hB1 := qg_withDom_qqbarReal_mono_sep hExt12
          (by framecalc using hA1 : (WithDom (QqbarRealAt st (bPtr + 104#64) vb.2.1) dB1 ⋆ _) m7)
        refine qg_qqbar_bin_real_dom_step hMul (cComplex_real_mul va.2.1 vb.2.1) hwf2 hwfAr2
          (by framecalc using hB1 :
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar2 s0 c0 ⋆
             WithDom (QqbarSlot (t + 104#64)) (inRange (t + 104#64) 104) ⋆
             WithDom (QqbarRealAt st2 (aPtr + 104#64) va.2.1) dA1 ⋆
             WithDom (QqbarRealAt st2 (bPtr + 104#64) vb.2.1) dB1 ⋆ _) m7)
          (fun rc2 st3 ar3 d1' m8 _ hwf3 hExt23 hwfAr3 hExtAr23 hCons23 =>
            ⟨fun h1 hm8 => ?_, fun h0 hm8 => ?_⟩)
        · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          rw [show BitVec.signExtend 64 (2 : BitVec 32) * (104 : BitVec 64) = 208#64 by decide,
              show BitVec.signExtend 64 (1 : BitVec 32) * (104 : BitVec 64) = 104#64 by decide]
          have hExt03 := PoolState.Extends.trans hExt12 hExt23
          have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExtAr23
          have hCons03 := ArenaState.Conserves.trans hExtAr02 hExtAr23 hwfAr3 hCons02
            (qg_conserves_or_left (qg_conserves_or_right hCons23))
          have hT0 := qg_withDom_qqbarReal_mono_sep hExt23
            (by framecalc using hm8 : (WithDom (QqbarRealAt st2 t (va.1 * vb.1)) d0' ⋆ _) m8)
          refine qg_qqbar_bin_real_dom_step hAdd (cComplex_real_add (va.1 * vb.1) (va.2.1 * vb.2.1))
            hwf3 hwfAr3 (by framecalc using hT0 :
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st3 ar3 s0 c0 ⋆
               WithDom (QqbarSlot (t + 208#64)) (inRange (t + 208#64) 104) ⋆
               WithDom (QqbarRealAt st3 t (va.1 * vb.1)) d0' ⋆
               WithDom (QqbarRealAt st3 (t + 104#64) (va.2.1 * vb.2.1)) d1' ⋆ _) m8)
            (fun rc3 st4 ar4 d2' m9 _ hwf4 hExt34 hwfAr4 hExtAr34 hCons34 =>
              ⟨fun h1 hm9 => ?_, fun h0 hm9 => ?_⟩)
          · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            rw [show BitVec.signExtend 64 (3 : BitVec 32) * (104 : BitVec 64) = 312#64 by decide]
            have hExt04 := PoolState.Extends.trans hExt03 hExt34
            have hExtAr04 := ArenaState.Extends.trans hExtAr03 hExtAr34
            have hCons04 := ArenaState.Conserves.trans hExtAr03 hExtAr34 hwfAr4 hCons03
              (qg_conserves_or_left (qg_conserves_or_left (qg_conserves_or_right hCons34)))
            have hA2 := qg_withDom_qqbarReal_mono_sep hExt04
              (by framecalc using hm9 : (WithDom (QqbarRealAt st (aPtr + 208#64) va.2.2) dA2 ⋆
                _) m9)
            have hB2 := qg_withDom_qqbarReal_mono_sep hExt04
              (by framecalc using hA2 : (WithDom (QqbarRealAt st (bPtr + 208#64) vb.2.2) dB2 ⋆
                _) m9)
            refine qg_qqbar_bin_real_dom_step hMul (cComplex_real_mul va.2.2 vb.2.2) hwf4 hwfAr4
              (by framecalc using hB2 :
                (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st4 ar4 s0 c0 ⋆
                 WithDom (QqbarSlot (t + 312#64)) (inRange (t + 312#64) 104) ⋆
                 WithDom (QqbarRealAt st4 (aPtr + 208#64) va.2.2) dA2 ⋆
                 WithDom (QqbarRealAt st4 (bPtr + 208#64) vb.2.2) dB2 ⋆ _) m9)
              (fun rc4 st5 ar5 d3' m10 _ hwf5 hExt45 hwfAr5 hExtAr45 hCons45 =>
                ⟨fun h1 hm10 => ?_, fun h0 hm10 => ?_⟩)
            · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              rw [show BitVec.signExtend 64 (4 : BitVec 32) * (104 : BitVec 64) = 416#64 by decide,
                  show BitVec.signExtend 64 (2 : BitVec 32) * (104 : BitVec 64) = 208#64 by decide,
                  show BitVec.signExtend 64 (3 : BitVec 32) * (104 : BitVec 64) = 312#64 by decide]
              have hExt05 := PoolState.Extends.trans hExt04 hExt45
              have hExtAr05 := ArenaState.Extends.trans hExtAr04 hExtAr45
              have hCons05 := ArenaState.Conserves.trans hExtAr04 hExtAr45 hwfAr5 hCons04
                (qg_conserves_or_left (qg_conserves_or_left (qg_conserves_or_left
                  (qg_conserves_or_right hCons45))))
              have hT2 := qg_withDom_qqbarReal_mono_sep hExt45 (by framecalc using hm10 :
                (WithDom (QqbarRealAt st4 (t + 208#64) (va.1 * vb.1 + va.2.1 * vb.2.1)) d2' ⋆
                  _) m10)
              refine qg_qqbar_bin_real_dom_step hAdd
                (cComplex_real_add (va.1 * vb.1 + va.2.1 * vb.2.1) (va.2.2 * vb.2.2)) hwf5 hwfAr5
                (by framecalc using hT2 :
                  (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st5 ar5 s0 c0 ⋆
                   WithDom (QqbarSlot (t + 416#64)) (inRange (t + 416#64) 104) ⋆
                   WithDom (QqbarRealAt st5 (t + 208#64) (va.1 * vb.1 + va.2.1 * vb.2.1)) d2' ⋆
                   WithDom (QqbarRealAt st5 (t + 312#64) (va.2.2 * vb.2.2)) d3' ⋆ _) m10)
                (fun rc5 st6 ar6 d4' m11 _ hwf6 hExt56 hwfAr6 hExtAr56 hCons56 =>
                  ⟨fun h1 hm11 => ?_, fun h0 hm11 => ?_⟩)
              · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                rw [show (4 : BitVec 64) * 104 = 416#64 by decide]
                have hExt06 := PoolState.Extends.trans hExt05 hExt56
                have hExt26 := PoolState.Extends.trans hExt23
                  (PoolState.Extends.trans hExt34 (PoolState.Extends.trans hExt45 hExt56))
                have hExt36 := PoolState.Extends.trans hExt34
                  (PoolState.Extends.trans hExt45 hExt56)
                have hExtAr06 := ArenaState.Extends.trans hExtAr05 hExtAr56
                have hCons06 := ArenaState.Conserves.trans hExtAr05 hExtAr56 hwfAr6 hCons05
                  (qg_conserves_or_left (qg_conserves_or_left (qg_conserves_or_left
                    (qg_conserves_or_left hCons56))))
                have hA0' := qg_withDom_qqbarReal_mono_sep hExt26
                  (by framecalc using hm11 : (WithDom (QqbarRealAt st2 aPtr va.1) dA0 ⋆ _) m11)
                have hB0' := qg_withDom_qqbarReal_mono_sep hExt26
                  (by framecalc using hA0' : (WithDom (QqbarRealAt st2 bPtr vb.1) dB0 ⋆ _) m11)
                have hA1' := qg_withDom_qqbarReal_mono_sep hExt36
                  (by framecalc using hB0' :
                    (WithDom (QqbarRealAt st3 (aPtr + 104#64) va.2.1) dA1 ⋆ _) m11)
                have hB1' := qg_withDom_qqbarReal_mono_sep hExt36
                  (by framecalc using hA1' :
                    (WithDom (QqbarRealAt st3 (bPtr + 104#64) vb.2.1) dB1 ⋆ _) m11)
                have hA2' := qg_withDom_qqbarReal_mono_sep hExt56
                  (by framecalc using hB1' :
                    (WithDom (QqbarRealAt st5 (aPtr + 208#64) va.2.2) dA2 ⋆ _) m11)
                have hB2' := qg_withDom_qqbarReal_mono_sep hExt56
                  (by framecalc using hA2' :
                    (WithDom (QqbarRealAt st5 (bPtr + 208#64) vb.2.2) dB2 ⋆ _) m11)
                have hFr := qg_memDom_of_4 (by framecalc using hB2' :
                  (WithDom (QqbarRealAt st4 t (va.1 * vb.1)) d0' ⋆
                   WithDom (QqbarRealAt st4 (t + 104#64) (va.2.1 * vb.2.1)) d1' ⋆
                   WithDom (QqbarRealAt st6 (t + 208#64) (va.1 * vb.1 + va.2.1 * vb.2.1)) d2' ⋆
                   WithDom (QqbarRealAt st6 (t + 312#64) (va.2.2 * vb.2.2)) d3' ⋆ _) m11)
                have hConsC : ar.clearRetired.Conserves ar6 (fun _ => False)
                    (fun k => d4' k ∨ (d0' k ∨ d1' k ∨ d2' k ∨ d3' k)) :=
                  qg_conserves_congr hCons06 (fun _ => Iff.rfl) (fun k => by grind)
                refine qg_commit_real_tail hAcbSet hCommit hwf6 hwfAr hwfAr6 hExtAr06 hConsC
                  (v := dot3dVal va vb) (by unfold dot3dVal; framecalc using hFr)
                  (fun rcC ar' dRes' mF h01' hwfAr' hExtAr' hCons' =>
                    ⟨fun h1 hmF =>
                      (hQ rcC st6 ar' dRes' mF h01' hwf6 hExt06 hwfAr' hExtAr' hCons').1
                        h1 (hRepack st6 ar' _ mF (by framecalc using hmF)),
                     fun h0 hmF =>
                      (hQ rcC st6 ar' dRes' mF h01' hwf6 hExt06 hwfAr' hExtAr' hCons').2
                        h0 (hRepack st6 ar' _ mF (by framecalc using hmF))⟩)
              · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                have hExt06 := PoolState.Extends.trans hExt05 hExt56
                have hExt26 := PoolState.Extends.trans hExt23
                  (PoolState.Extends.trans hExt34 (PoolState.Extends.trans hExt45 hExt56))
                have hExt36 := PoolState.Extends.trans hExt34
                  (PoolState.Extends.trans hExt45 hExt56)
                have hExtAr06 := ArenaState.Extends.trans hExtAr05 hExtAr56
                have hCons06 := ArenaState.Conserves.trans hExtAr05 hExtAr56 hwfAr6 hCons05
                  (qg_conserves_or_left (qg_conserves_or_left (qg_conserves_or_left
                    (qg_conserves_or_left hCons56))))
                have hA0' := qg_withDom_qqbarReal_mono_sep hExt26
                  (by framecalc using hm11 : (WithDom (QqbarRealAt st2 aPtr va.1) dA0 ⋆ _) m11)
                have hB0' := qg_withDom_qqbarReal_mono_sep hExt26
                  (by framecalc using hA0' : (WithDom (QqbarRealAt st2 bPtr vb.1) dB0 ⋆ _) m11)
                have hA1' := qg_withDom_qqbarReal_mono_sep hExt36
                  (by framecalc using hB0' :
                    (WithDom (QqbarRealAt st3 (aPtr + 104#64) va.2.1) dA1 ⋆ _) m11)
                have hB1' := qg_withDom_qqbarReal_mono_sep hExt36
                  (by framecalc using hA1' :
                    (WithDom (QqbarRealAt st3 (bPtr + 104#64) vb.2.1) dB1 ⋆ _) m11)
                have hA2' := qg_withDom_qqbarReal_mono_sep hExt56
                  (by framecalc using hB1' :
                    (WithDom (QqbarRealAt st5 (aPtr + 208#64) va.2.2) dA2 ⋆ _) m11)
                have hB2' := qg_withDom_qqbarReal_mono_sep hExt56
                  (by framecalc using hA2' :
                    (WithDom (QqbarRealAt st5 (bPtr + 208#64) vb.2.2) dB2 ⋆ _) m11)
                have hDead := qg_memDom_of_5 (by framecalc using hB2' :
                  (WithDom (QqbarRealAt st4 t (va.1 * vb.1)) d0' ⋆
                   WithDom (QqbarRealAt st4 (t + 104#64) (va.2.1 * vb.2.1)) d1' ⋆
                   WithDom (QqbarRealAt st6 (t + 208#64) (va.1 * vb.1 + va.2.1 * vb.2.1)) d2' ⋆
                   WithDom (QqbarRealAt st6 (t + 312#64) (va.2.2 * vb.2.2)) d3' ⋆
                   WithDom (QqbarSlot (t + 416#64)) d4' ⋆ _) m11)
                exact hJ ⟨st6, ar6, _⟩ m11 ⟨hwf6, hExt06, hwfAr6, hExtAr06, hCons06,
                  by framecalc using hDead⟩
            · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
              have hExt05 := PoolState.Extends.trans hExt04 hExt45
              have hExt25 := PoolState.Extends.trans hExt23 (PoolState.Extends.trans hExt34 hExt45)
              have hExt35 := PoolState.Extends.trans hExt34 hExt45
              have hExtAr05 := ArenaState.Extends.trans hExtAr04 hExtAr45
              have hCons05 := ArenaState.Conserves.trans hExtAr04 hExtAr45 hwfAr5 hCons04
                (qg_conserves_or_left (qg_conserves_or_left (qg_conserves_or_left
                  (qg_conserves_or_right hCons45))))
              have hA0' := qg_withDom_qqbarReal_mono_sep hExt25
                (by framecalc using hm10 : (WithDom (QqbarRealAt st2 aPtr va.1) dA0 ⋆ _) m10)
              have hB0' := qg_withDom_qqbarReal_mono_sep hExt25
                (by framecalc using hA0' : (WithDom (QqbarRealAt st2 bPtr vb.1) dB0 ⋆ _) m10)
              have hA1' := qg_withDom_qqbarReal_mono_sep hExt35
                (by framecalc using hB0' :
                  (WithDom (QqbarRealAt st3 (aPtr + 104#64) va.2.1) dA1 ⋆ _) m10)
              have hB1' := qg_withDom_qqbarReal_mono_sep hExt35
                (by framecalc using hA1' :
                  (WithDom (QqbarRealAt st3 (bPtr + 104#64) vb.2.1) dB1 ⋆ _) m10)
              have hDead := qg_memDom_of_5 (by framecalc using hB1' :
                (WithDom (QqbarRealAt st4 t (va.1 * vb.1)) d0' ⋆
                 WithDom (QqbarRealAt st4 (t + 104#64) (va.2.1 * vb.2.1)) d1' ⋆
                 WithDom (QqbarRealAt st4 (t + 208#64) (va.1 * vb.1 + va.2.1 * vb.2.1)) d2' ⋆
                 WithDom (QqbarSlot (t + 312#64)) d3' ⋆
                 WithDom (QqbarSlot (t + 416#64)) (inRange (t + 416#64) 104) ⋆ _) m10)
              exact hJ ⟨st5, ar5, _⟩ m10 ⟨hwf5, hExt05, hwfAr5, hExtAr05, hCons05,
                by framecalc using hDead⟩
          · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            have hExt04 := PoolState.Extends.trans hExt03 hExt34
            have hExt24 := PoolState.Extends.trans hExt23 hExt34
            have hExtAr04 := ArenaState.Extends.trans hExtAr03 hExtAr34
            have hCons04 := ArenaState.Conserves.trans hExtAr03 hExtAr34 hwfAr4 hCons03
              (qg_conserves_or_left (qg_conserves_or_left (qg_conserves_or_right hCons34)))
            have hA0' := qg_withDom_qqbarReal_mono_sep hExt24
              (by framecalc using hm9 : (WithDom (QqbarRealAt st2 aPtr va.1) dA0 ⋆ _) m9)
            have hB0' := qg_withDom_qqbarReal_mono_sep hExt24
              (by framecalc using hA0' : (WithDom (QqbarRealAt st2 bPtr vb.1) dB0 ⋆ _) m9)
            have hA1' := qg_withDom_qqbarReal_mono_sep hExt34
              (by framecalc using hB0' :
                (WithDom (QqbarRealAt st3 (aPtr + 104#64) va.2.1) dA1 ⋆ _) m9)
            have hB1' := qg_withDom_qqbarReal_mono_sep hExt34
              (by framecalc using hA1' :
                (WithDom (QqbarRealAt st3 (bPtr + 104#64) vb.2.1) dB1 ⋆ _) m9)
            have hA2' := qg_withDom_qqbarReal_mono_sep hExt04
              (by framecalc using hB1' :
                (WithDom (QqbarRealAt st (aPtr + 208#64) va.2.2) dA2 ⋆ _) m9)
            have hB2' := qg_withDom_qqbarReal_mono_sep hExt04
              (by framecalc using hA2' :
                (WithDom (QqbarRealAt st (bPtr + 208#64) vb.2.2) dB2 ⋆ _) m9)
            have hDead := qg_memDom_of_5 (by framecalc using hB2' :
              (WithDom (QqbarRealAt st4 t (va.1 * vb.1)) d0' ⋆
               WithDom (QqbarRealAt st4 (t + 104#64) (va.2.1 * vb.2.1)) d1' ⋆
               WithDom (QqbarSlot (t + 208#64)) d2' ⋆
               WithDom (QqbarSlot (t + 312#64)) (inRange (t + 312#64) 104) ⋆
               WithDom (QqbarSlot (t + 416#64)) (inRange (t + 416#64) 104) ⋆ _) m9)
            exact hJ ⟨st4, ar4, _⟩ m9 ⟨hwf4, hExt04, hwfAr4, hExtAr04, hCons04,
              by framecalc using hDead⟩
        · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have hExt03 := PoolState.Extends.trans hExt12 hExt23
          have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExtAr23
          have hCons03 := ArenaState.Conserves.trans hExtAr02 hExtAr23 hwfAr3 hCons02
            (qg_conserves_or_left (qg_conserves_or_right hCons23))
          have hA0' := qg_withDom_qqbarReal_mono_sep hExt23
            (by framecalc using hm8 : (WithDom (QqbarRealAt st2 aPtr va.1) dA0 ⋆ _) m8)
          have hB0' := qg_withDom_qqbarReal_mono_sep hExt23
            (by framecalc using hA0' : (WithDom (QqbarRealAt st2 bPtr vb.1) dB0 ⋆ _) m8)
          have hA2' := qg_withDom_qqbarReal_mono_sep hExt03
            (by framecalc using hB0' :
              (WithDom (QqbarRealAt st (aPtr + 208#64) va.2.2) dA2 ⋆ _) m8)
          have hB2' := qg_withDom_qqbarReal_mono_sep hExt03
            (by framecalc using hA2' :
              (WithDom (QqbarRealAt st (bPtr + 208#64) vb.2.2) dB2 ⋆ _) m8)
          have hDead := qg_memDom_of_5 (by framecalc using hB2' :
            (WithDom (QqbarRealAt st2 t (va.1 * vb.1)) d0' ⋆
             WithDom (QqbarSlot (t + 104#64)) d1' ⋆
             WithDom (QqbarSlot (t + 208#64)) (inRange (t + 208#64) 104) ⋆
             WithDom (QqbarSlot (t + 312#64)) (inRange (t + 312#64) 104) ⋆
             WithDom (QqbarSlot (t + 416#64)) (inRange (t + 416#64) 104) ⋆ _) m8)
          exact hJ ⟨st3, ar3, _⟩ m8 ⟨hwf3, hExt03, hwfAr3, hExtAr03, hCons03,
            by framecalc using hDead⟩
      · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        have hExtAr02 := ArenaState.Extends.trans hExt01 hExtAr12
        have hCons02 := ArenaState.Conserves.trans hExt01 hExtAr12 hwfAr2 hCons01
          (qg_conserves_or_right hCons12)
        have hA1' := qg_withDom_qqbarReal_mono_sep hExt12
          (by framecalc using hm7 : (WithDom (QqbarRealAt st (aPtr + 104#64) va.2.1) dA1 ⋆ _) m7)
        have hB1' := qg_withDom_qqbarReal_mono_sep hExt12
          (by framecalc using hA1' : (WithDom (QqbarRealAt st (bPtr + 104#64) vb.2.1) dB1 ⋆ _) m7)
        have hA2' := qg_withDom_qqbarReal_mono_sep hExt12
          (by framecalc using hB1' : (WithDom (QqbarRealAt st (aPtr + 208#64) va.2.2) dA2 ⋆ _) m7)
        have hB2' := qg_withDom_qqbarReal_mono_sep hExt12
          (by framecalc using hA2' : (WithDom (QqbarRealAt st (bPtr + 208#64) vb.2.2) dB2 ⋆ _) m7)
        have hDead := qg_memDom_of_5 (by framecalc using hB2' :
          (WithDom (QqbarSlot t) d0' ⋆
           WithDom (QqbarSlot (t + 104#64)) (inRange (t + 104#64) 104) ⋆
           WithDom (QqbarSlot (t + 208#64)) (inRange (t + 208#64) 104) ⋆
           WithDom (QqbarSlot (t + 312#64)) (inRange (t + 312#64) 104) ⋆
           WithDom (QqbarSlot (t + 416#64)) (inRange (t + 416#64) 104) ⋆ _) m7)
        exact hJ ⟨st2, ar2, _⟩ m7 ⟨hwf2, hExt12, hwfAr2, hExtAr02, hCons02,
          by framecalc using hDead⟩

/-- `14`: `brep_qqbar_det2` WP proof. -/
public theorem brep_qqbar_det2_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hMul : Γ.Has "qqbar_mul" qqbarMulFullSpec)
    (hSub : Γ.Has "qqbar_sub" qqbarSubFullSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetDisjSpec)
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec) :
    ∀ xs m Q X, brepQqbarDet2Spec xs m Q X →
      Func.wp Γ brep_qqbar_det2.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, aPtr, bPtr, cPtr, dPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, va, vb, vc, vd,
     dRes, dA, dB, dC, dD, R, hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, brep_qqbar_det2, brep_qqbar_det2_body]
  rw [qg_qqbarCtx_eq] at hm
  have hmEnt := qqbarCtxPtrs_enter_frame (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  let ar0 : ArenaState := ar.clearRetired
  have hwf0 : ar0.Wf := hwfAr
  have hret0 : ∀ k, ar0.retired k ↔ False := fun _ => Iff.rfl
  obtain ⟨hc0Lt, hsPos, hsFit, hu0⟩ := qqbarCtxPtrs_unpack (by framecalc using hmEnt :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar0 s0 c0 ⋆ _) m)
  have hldPoly : loadVal m i64 ctxPtr = some polyPtr := loadVal_cell64 (by framecalc using hu0)
  have hldArena : loadVal m i64 (polyPtr + 8#64) = some arenaPtr :=
    loadVal_cell64 (by framecalc using hu0)
  have hldTop : loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
    simpa [ar0, ArenaState.clearRetired] using
      qg_arena_load_top (by framecalc using hu0 : (FlintArenaAt arenaPtr ar0 ⋆ _) m)
  wp_unfold; refine ⟨polyPtr, hldPoly, arenaPtr, hldArena, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar0, _, hwf0, by framecalc using hu0, fun t m1 htRes => ?_⟩
  dsimp only; fbranch htZ htNz
  · rcases htRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
    · have hCtx1 := qqbarCtxPtrs_pack hc0Lt hsPos hsFit (m := m1) (by framecalc using hm1 :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st ⋆
         FlintArenaAt arenaPtr ar0 ⋆ region s0 c0 ⋆ _) m1)
      have hBack := qg_exit_frame_noop (by framecalc using hCtx1 :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar0 s0 c0 ⋆
         MemDom ar.retired ⋆ _) m1)
      exact (hQ 0#64 st ar dRes m1 (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
        hwfAr (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)).2 rfl
        (by rw [qg_qqbarCtx_eq]; framecalc using hBack)
    · exact absurd htZ hne
  · rcases htRes with ⟨h0, _⟩ | ⟨htEq, _, h312Le, hwf1, hExt01, hm1⟩
    · exact absurd h0 htNz
    have hal312 : (((if (3#64 * 104#64 : BitVec 64).toNat = 0 then 8
        else (3#64 * 104#64 : BitVec 64).toNat) + 7) / 8) * 8 = 312 := by decide
    rw [show (3 : BitVec 64) * 104 = 3#64 * 104#64 from rfl, hal312] at h312Le hwf1 hExt01 hm1
    let ar1 : ArenaState := ar0.bump 312
    have hCons01 : ar0.Conserves ar1 (fun _ => False)
        (fun k => inRange t 104 k ∨ inRange (t + 104#64) 104 k ∨ inRange (t + 208#64) 104 k) :=
      qg_conserves_bump hret0 (fun k => by rw [← qg_inRange312_iff, htEq])
    have hHdrs := qg_region_split_qqbarHdr3 (by framecalc using hm1 : (region t 312 ⋆ _) m1)
    unfold QqbarVec3HdrSlot at hHdrs
    refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
    refine ⟨_, by framecalc using hHdrs, fun m2 hm2 => ?_⟩
    dsimp only; have hS0 := qg_emptySlot_to_withDom_slot hm2
    wp_unfold; rw [show BitVec.signExtend 64 (1 : BitVec 32) * (104 : BitVec 64) = 104#64 by decide]
    refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
    refine ⟨_, by framecalc using hS0, fun m3 hm3 => ?_⟩
    dsimp only; have hS1 := qg_emptySlot_to_withDom_slot hm3
    wp_unfold; rw [show BitVec.signExtend 64 (2 : BitVec 32) * (104 : BitVec 64) = 208#64 by decide]
    refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
    refine ⟨_, by framecalc using hS1, fun m4 hm4 => ?_⟩
    dsimp only; have hS2 := qg_emptySlot_to_withDom_slot hm4
    have hCtx4 := qqbarCtxPtrs_pack hc0Lt hsPos hsFit (m := m4) (by framecalc using hS2 :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st ⋆
       FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ _) m4)
    refine wp_join_state0 (α := PoolState × ArenaState × (BitVec 64 → Prop))
      (fun ⟨stJ, arJ, dDead⟩ mJ =>
        stJ.Wf ∧ st.Extends stJ ∧ arJ.Wf ∧ ar0.Extends arJ ∧
        ar0.Conserves arJ (fun _ => False) dDead ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stJ arJ s0 c0 ⋆
         WithDom (QqbarSlot resPtr) dRes ⋆
         WithDom (QqbarRealAt stJ aPtr va) dA ⋆ WithDom (QqbarRealAt stJ bPtr vb) dB ⋆
         WithDom (QqbarRealAt stJ cPtr vc) dC ⋆ WithDom (QqbarRealAt stJ dPtr vd) dD ⋆
         MemDom dDead ⋆ MemDom ar.retired ⋆ R) mJ) ?_ ?_
    · rintro _ ⟨stJ, arJ, dDead⟩ mJ ⟨hwfJ, hExtJ, hwfArJ, hExtArJ, hConsJ, hmJ⟩
      have hcov : ∀ k, (dDead k ∨ arJ.retired k) ↔
          inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arJ.top - ar.top) k := by
        intro k; have hk := hConsJ k
        simp only [ArenaState.Delta, ar0, ArenaState.clearRetired, false_or] at hk; exact hk
      obtain ⟨hokRel, hmRel⟩ := qqbarCtxPtrs_release_frame (ar0 := ar) hwfArJ
        (by simpa [ar0, ArenaState.clearRetired] using hExtArJ.1)
        (by simpa [ar0, ArenaState.clearRetired] using hExtArJ.2.1)
        (by simpa [ar0, ArenaState.clearRetired] using hExtArJ.2.2) hcov
        (by framecalc using hmJ :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stJ arJ s0 c0 ⋆
           MemDom dDead ⋆ MemDom ar.retired ⋆ _) mJ)
      wp_unfold; refine ⟨hokRel, ?_⟩
      exact (hQ 0#64 stJ ar dRes _ (Or.inl rfl) hwfJ hExtJ hwfAr
        (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)).2 rfl
        (by rw [qg_qqbarCtx_eq]; framecalc using hmRel)
    · intro J hJ
      refine qg_qqbar_bin_real_dom_step hMul (cComplex_real_mul va vd) hwfSt hwf1
        (by framecalc using hCtx4 :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 s0 c0 ⋆
           WithDom (QqbarSlot t) (inRange t 104) ⋆
           WithDom (QqbarRealAt st aPtr va) dA ⋆ WithDom (QqbarRealAt st dPtr vd) dD ⋆ _) m4)
        (fun rc1 st2 ar2 d0' m5 _ hwf2 hExt12 hwfAr2 hExtAr12 hCons12 =>
          ⟨fun h1 hm5 => ?_, fun h0 hm5 => ?_⟩)
      · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        rw [show BitVec.signExtend 64 (1 : BitVec 32) * (104 : BitVec 64) = 104#64 by decide]
        have hExtAr02 := ArenaState.Extends.trans hExt01 hExtAr12
        have hCons02 := ArenaState.Conserves.trans hExt01 hExtAr12 hwfAr2 hCons01
          (qg_conserves_or_right hCons12)
        have hB1 := qg_withDom_qqbarReal_mono_sep hExt12
          (by framecalc using hm5 : (WithDom (QqbarRealAt st bPtr vb) dB ⋆ _) m5)
        have hC1 := qg_withDom_qqbarReal_mono_sep hExt12
          (by framecalc using hB1 : (WithDom (QqbarRealAt st cPtr vc) dC ⋆ _) m5)
        refine qg_qqbar_bin_real_dom_step hMul (cComplex_real_mul vb vc) hwf2 hwfAr2
          (by framecalc using hC1 :
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar2 s0 c0 ⋆
             WithDom (QqbarSlot (t + 104#64)) (inRange (t + 104#64) 104) ⋆
             WithDom (QqbarRealAt st2 bPtr vb) dB ⋆ WithDom (QqbarRealAt st2 cPtr vc) dC ⋆ _) m5)
          (fun rc2 st3 ar3 d1' m6 _ hwf3 hExt23 hwfAr3 hExtAr23 hCons23 =>
            ⟨fun h1 hm6 => ?_, fun h0 hm6 => ?_⟩)
        · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          rw [show BitVec.signExtend 64 (2 : BitVec 32) * (104 : BitVec 64) = 208#64 by decide,
              show BitVec.signExtend 64 (1 : BitVec 32) * (104 : BitVec 64) = 104#64 by decide]
          have hExt03 := PoolState.Extends.trans hExt12 hExt23
          have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExtAr23
          have hCons03 := ArenaState.Conserves.trans hExtAr02 hExtAr23 hwfAr3 hCons02
            (qg_conserves_or_left (qg_conserves_or_right hCons23))
          have hT0 := qg_withDom_qqbarReal_mono_sep hExt23
            (by framecalc using hm6 : (WithDom (QqbarRealAt st2 t (va * vd)) d0' ⋆ _) m6)
          refine qg_qqbar_bin_real_dom_step hSub (cComplex_real_sub (va * vd) (vb * vc))
            hwf3 hwfAr3 (by framecalc using hT0 :
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st3 ar3 s0 c0 ⋆
               WithDom (QqbarSlot (t + 208#64)) (inRange (t + 208#64) 104) ⋆
               WithDom (QqbarRealAt st3 t (va * vd)) d0' ⋆
               WithDom (QqbarRealAt st3 (t + 104#64) (vb * vc)) d1' ⋆ _) m6)
            (fun rc3 st4 ar4 d2' m7 _ hwf4 hExt34 hwfAr4 hExtAr34 hCons34 =>
              ⟨fun h1 hm7 => ?_, fun h0 hm7 => ?_⟩)
          · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            rw [show (2 : BitVec 64) * 104 = 208#64 by decide]
            have hExt04 := PoolState.Extends.trans hExt03 hExt34
            have hExt24 := PoolState.Extends.trans hExt23 hExt34
            have hExtAr04 := ArenaState.Extends.trans hExtAr03 hExtAr34
            have hCons04 := ArenaState.Conserves.trans hExtAr03 hExtAr34 hwfAr4 hCons03
              (qg_conserves_or_left (qg_conserves_or_left hCons34))
            have hA' := qg_withDom_qqbarReal_mono_sep hExt24
              (by framecalc using hm7 : (WithDom (QqbarRealAt st2 aPtr va) dA ⋆ _) m7)
            have hD' := qg_withDom_qqbarReal_mono_sep hExt24
              (by framecalc using hA' : (WithDom (QqbarRealAt st2 dPtr vd) dD ⋆ _) m7)
            have hB' := qg_withDom_qqbarReal_mono_sep hExt34
              (by framecalc using hD' : (WithDom (QqbarRealAt st3 bPtr vb) dB ⋆ _) m7)
            have hC' := qg_withDom_qqbarReal_mono_sep hExt34
              (by framecalc using hB' : (WithDom (QqbarRealAt st3 cPtr vc) dC ⋆ _) m7)
            have hFr := qg_memDom_of_2 (by framecalc using hC' :
              (WithDom (QqbarRealAt st4 t (va * vd)) d0' ⋆
               WithDom (QqbarRealAt st4 (t + 104#64) (vb * vc)) d1' ⋆ _) m7)
            have hConsC : ar.clearRetired.Conserves ar4 (fun _ => False)
                (fun k => d2' k ∨ (d0' k ∨ d1' k)) :=
              qg_conserves_congr hCons04 (fun _ => Iff.rfl) (fun k => by grind)
            refine qg_commit_real_tail hAcbSet hCommit hwf4 hwfAr hwfAr4 hExtAr04 hConsC
              (by framecalc using hFr)
              (fun rcC ar' dRes' m8 h01' hwfAr' hExtAr' hCons' =>
                ⟨fun h1 hm8 => (hQ rcC st4 ar' dRes' m8 h01' hwf4 hExt04 hwfAr' hExtAr' hCons').1
                  h1 (by rw [qg_qqbarCtx_eq]; framecalc using hm8),
                 fun h0 hm8 => (hQ rcC st4 ar' dRes' m8 h01' hwf4 hExt04 hwfAr' hExtAr' hCons').2
                  h0 (by rw [qg_qqbarCtx_eq]; framecalc using hm8)⟩)
          · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            have hExt04 := PoolState.Extends.trans hExt03 hExt34
            have hExt24 := PoolState.Extends.trans hExt23 hExt34
            have hExtAr04 := ArenaState.Extends.trans hExtAr03 hExtAr34
            have hCons04 := ArenaState.Conserves.trans hExtAr03 hExtAr34 hwfAr4 hCons03
              (qg_conserves_or_left (qg_conserves_or_left hCons34))
            have hA' := qg_withDom_qqbarReal_mono_sep hExt24
              (by framecalc using hm7 : (WithDom (QqbarRealAt st2 aPtr va) dA ⋆ _) m7)
            have hD' := qg_withDom_qqbarReal_mono_sep hExt24
              (by framecalc using hA' : (WithDom (QqbarRealAt st2 dPtr vd) dD ⋆ _) m7)
            have hB' := qg_withDom_qqbarReal_mono_sep hExt34
              (by framecalc using hD' : (WithDom (QqbarRealAt st3 bPtr vb) dB ⋆ _) m7)
            have hC' := qg_withDom_qqbarReal_mono_sep hExt34
              (by framecalc using hB' : (WithDom (QqbarRealAt st3 cPtr vc) dC ⋆ _) m7)
            have hDead := qg_memDom_of_3 (by framecalc using hC' :
              (WithDom (QqbarRealAt st4 t (va * vd)) d0' ⋆
               WithDom (QqbarRealAt st4 (t + 104#64) (vb * vc)) d1' ⋆
               WithDom (QqbarSlot (t + 208#64)) d2' ⋆ _) m7)
            exact hJ ⟨st4, ar4, _⟩ m7 ⟨hwf4, hExt04, hwfAr4, hExtAr04, hCons04,
              by framecalc using hDead⟩
        · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have hExt03 := PoolState.Extends.trans hExt12 hExt23
          have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExtAr23
          have hCons03 := ArenaState.Conserves.trans hExtAr02 hExtAr23 hwfAr3 hCons02
            (qg_conserves_or_left (qg_conserves_or_right hCons23))
          have hA' := qg_withDom_qqbarReal_mono_sep hExt23
            (by framecalc using hm6 : (WithDom (QqbarRealAt st2 aPtr va) dA ⋆ _) m6)
          have hD' := qg_withDom_qqbarReal_mono_sep hExt23
            (by framecalc using hA' : (WithDom (QqbarRealAt st2 dPtr vd) dD ⋆ _) m6)
          have hDead := qg_memDom_of_3 (by framecalc using hD' :
            (WithDom (QqbarRealAt st2 t (va * vd)) d0' ⋆
             WithDom (QqbarSlot (t + 104#64)) d1' ⋆
             WithDom (QqbarSlot (t + 208#64)) (inRange (t + 208#64) 104) ⋆ _) m6)
          exact hJ ⟨st3, ar3, _⟩ m6 ⟨hwf3, hExt03, hwfAr3, hExtAr03, hCons03,
            by framecalc using hDead⟩
      · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        have hExtAr02 := ArenaState.Extends.trans hExt01 hExtAr12
        have hCons02 := ArenaState.Conserves.trans hExt01 hExtAr12 hwfAr2 hCons01
          (qg_conserves_or_right hCons12)
        have hB' := qg_withDom_qqbarReal_mono_sep hExt12
          (by framecalc using hm5 : (WithDom (QqbarRealAt st bPtr vb) dB ⋆ _) m5)
        have hC' := qg_withDom_qqbarReal_mono_sep hExt12
          (by framecalc using hB' : (WithDom (QqbarRealAt st cPtr vc) dC ⋆ _) m5)
        have hDead := qg_memDom_of_3 (by framecalc using hC' :
          (WithDom (QqbarSlot t) d0' ⋆
           WithDom (QqbarSlot (t + 104#64)) (inRange (t + 104#64) 104) ⋆
           WithDom (QqbarSlot (t + 208#64)) (inRange (t + 208#64) 104) ⋆ _) m5)
        exact hJ ⟨st2, ar2, _⟩ m5 ⟨hwf2, hExt12, hwfAr2, hExtAr02, hCons02,
          by framecalc using hDead⟩

/-- `15`: `brep_qqbar_cross3d` WP proof. -/
public theorem brep_qqbar_cross3d_wp (Γ : Env)
    (hDet2 : Γ.Has "brep_qqbar_det2" brepQqbarDet2Spec) :
    ∀ xs m Q X, brepQqbarCross3dSpec xs m Q X →
      Func.wp Γ brep_qqbar_cross3d.body xs m Q X := by
  rintro ⟨ctxPtr, outPtr, vPtr, wPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, vv, vw, dOut, dV, dW, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, brep_qqbar_cross3d, brep_qqbar_cross3d_body]
  rw [qg_qqbarCtx_eq] at hm
  obtain ⟨dO0, dO1, dO2, hdOut, hmO⟩ := qg_withDom_vec3Slot_unpack
    (by framecalc using hm : (WithDom (QqbarVec3Slot outPtr) dOut ⋆ _) m)
  obtain ⟨dV0, dV1, dV2, hdV, hmV⟩ := qg_withDom_vec3At_unpack
    (by framecalc using hmO : (WithDom (QqbarVec3At st vPtr vv) dV ⋆ _) m)
  obtain ⟨dW0, dW1, dW2, hdW, hmW⟩ := qg_withDom_vec3At_unpack
    (by framecalc using hmV : (WithDom (QqbarVec3At st wPtr vw) dW ⋆ _) m)
  have hRepackVW : ∀ (st' : PoolState) (ar' : ArenaState) (P : Mem 64 → Prop) (m' : Mem 64),
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆ P ⋆
       WithDom (QqbarRealAt st' vPtr vv.1) dV0 ⋆
       WithDom (QqbarRealAt st' (vPtr + 104#64) vv.2.1) dV1 ⋆
       WithDom (QqbarRealAt st' (vPtr + 208#64) vv.2.2) dV2 ⋆
       WithDom (QqbarRealAt st' wPtr vw.1) dW0 ⋆
       WithDom (QqbarRealAt st' (wPtr + 104#64) vw.2.1) dW1 ⋆
       WithDom (QqbarRealAt st' (wPtr + 208#64) vw.2.2) dW2 ⋆ R) m' →
      (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆ P ⋆
       WithDom (QqbarVec3At st' vPtr vv) dV ⋆ WithDom (QqbarVec3At st' wPtr vw) dW ⋆ R) m' := by
    intro st' ar' P m' hm'
    have hV := qg_withDom_vec3At_pack (p := vPtr) (v := vv) (m := m') (by framecalc using hm' :
      (WithDom (QqbarRealAt st' vPtr vv.1) dV0 ⋆
       WithDom (QqbarRealAt st' (vPtr + 104#64) vv.2.1) dV1 ⋆
       WithDom (QqbarRealAt st' (vPtr + 208#64) vv.2.2) dV2 ⋆ _) m')
    rw [withDom_congr (fun k => (hdV k).symm)] at hV
    have hW := qg_withDom_vec3At_pack (p := wPtr) (v := vw) (m := m') (by framecalc using hV :
      (WithDom (QqbarRealAt st' wPtr vw.1) dW0 ⋆
       WithDom (QqbarRealAt st' (wPtr + 104#64) vw.2.1) dW1 ⋆
       WithDom (QqbarRealAt st' (wPtr + 208#64) vw.2.2) dW2 ⋆ _) m')
    rw [withDom_congr (fun k => (hdW k).symm)] at hW
    rw [qg_qqbarCtx_eq]; framecalc using hW
  wp_unfold; refine wp_call_spec hDet2 ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, vv.2.1, vv.2.2, vw.2.1, vw.2.2,
    dO0, dV1, dV2, dW1, dW2, _, hwfSt, hwfAr, by rw [qg_qqbarCtx_eq]; framecalc using hmW,
    fun rc1 st1 ar1 dO0' m1 _ hwf1 hExt1 hwfAr1 hExtAr1 hCons1 =>
      ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩
  · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    rw [qg_qqbarCtx_eq] at hm1
    have hV0 := qg_withDom_qqbarReal_mono_sep hExt1
      (by framecalc using hm1 : (WithDom (QqbarRealAt st vPtr vv.1) dV0 ⋆ _) m1)
    have hW0 := qg_withDom_qqbarReal_mono_sep hExt1
      (by framecalc using hV0 : (WithDom (QqbarRealAt st wPtr vw.1) dW0 ⋆ _) m1)
    refine wp_call_spec hDet2 ?_; dsimp only [vals, Arg.val]
    refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st1, ar1, vv.2.2, vv.1, vw.2.2, vw.1,
      dO1, dV2, dV0, dW2, dW0, _, hwf1, hwfAr1, by rw [qg_qqbarCtx_eq]; framecalc using hW0,
      fun rc2 st2 ar2 dO1' m2 _ hwf2 hExt12 hwfAr2 hExtAr12 hCons12 =>
        ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩⟩
    · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      rw [qg_qqbarCtx_eq] at hm2
      have hExt02 := PoolState.Extends.trans hExt1 hExt12
      have hExtAr02 := ArenaState.Extends.trans hExtAr1 hExtAr12
      have hCons02 : ar.Conserves ar2 (fun k => dO0 k ∨ dO1 k ∨ dO2 k)
          (fun k => dO0' k ∨ dO1' k ∨ dO2 k) :=
        ArenaState.Conserves.trans hExtAr1 hExtAr12 hwfAr2
          (qg_conserves_or_right hCons1) (qg_conserves_or_left (qg_conserves_or_right hCons12))
      have hV1 := qg_withDom_qqbarReal_mono_sep hExt12
        (by framecalc using hm2 : (WithDom (QqbarRealAt st1 (vPtr + 104#64) vv.2.1) dV1 ⋆ _) m2)
      have hW1 := qg_withDom_qqbarReal_mono_sep hExt12
        (by framecalc using hV1 : (WithDom (QqbarRealAt st1 (wPtr + 104#64) vw.2.1) dW1 ⋆ _) m2)
      refine wp_call_spec hDet2 ?_; dsimp only [vals, Arg.val]
      refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st2, ar2, vv.1, vv.2.1, vw.1, vw.2.1,
        dO2, dV0, dV1, dW0, dW1, _, hwf2, hwfAr2, by rw [qg_qqbarCtx_eq]; framecalc using hW1,
        fun rc3 st3 ar3 dO2' m3 _ hwf3 hExt23 hwfAr3 hExtAr23 hCons23 =>
          ⟨fun h1 hm3 => ?_, fun h0 hm3 => ?_⟩⟩
      · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        rw [qg_qqbarCtx_eq] at hm3
        have hExt03 := PoolState.Extends.trans hExt02 hExt23
        have hExt13 := PoolState.Extends.trans hExt12 hExt23
        have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExtAr23
        have hCons03 := qg_conserves_congr (ArenaState.Conserves.trans hExtAr02 hExtAr23 hwfAr3
          hCons02 (qg_conserves_or_left (qg_conserves_or_left hCons23)))
          (fun k => (hdOut k).symm) (fun _ => Iff.rfl)
        have hV2 := qg_withDom_qqbarReal_mono_sep hExt23
          (by framecalc using hm3 : (WithDom (QqbarRealAt st2 (vPtr + 208#64) vv.2.2) dV2 ⋆ _) m3)
        have hW2 := qg_withDom_qqbarReal_mono_sep hExt23
          (by framecalc using hV2 : (WithDom (QqbarRealAt st2 (wPtr + 208#64) vw.2.2) dW2 ⋆ _) m3)
        have hO0 := qg_withDom_qqbarReal_mono_sep hExt13
          (by framecalc using hW2 : (WithDom (QqbarRealAt st1 outPtr _) dO0' ⋆ _) m3)
        have hO1 := qg_withDom_qqbarReal_mono_sep hExt23 (by framecalc using hO0 :
          (WithDom (QqbarRealAt st2 (outPtr + 104#64) (vv.2.2 * vw.1 - vv.1 * vw.2.2)) dO1' ⋆ _) m3)
        have hOut := qg_withDom_vec3At_pack (p := outPtr) (v := cross3dVal vv vw) (m := m3)
          (by framecalc using hO1 :
            (WithDom (QqbarRealAt st3 outPtr (vv.2.1 * vw.2.2 - vv.2.2 * vw.2.1)) dO0' ⋆
             WithDom (QqbarRealAt st3 (outPtr + 104#64) (vv.2.2 * vw.1 - vv.1 * vw.2.2)) dO1' ⋆
             WithDom (QqbarRealAt st3 (outPtr + 208#64) (vv.1 * vw.2.1 - vv.2.1 * vw.1)) dO2' ⋆
               _) m3)
        exact (hQ 1#64 st3 ar3 _ m3 (Or.inr rfl) hwf3 hExt03 hwfAr3 hExtAr03 hCons03).1 rfl
          (hRepackVW st3 ar3 _ m3 (by framecalc using hOut))
      · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        rw [qg_qqbarCtx_eq] at hm3
        have hExt03 := PoolState.Extends.trans hExt02 hExt23
        have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExtAr23
        have hCons03 := qg_conserves_congr (ArenaState.Conserves.trans hExtAr02 hExtAr23 hwfAr3
          hCons02 (qg_conserves_or_left (qg_conserves_or_left hCons23)))
          (fun k => (hdOut k).symm) (fun _ => Iff.rfl)
        have hV2 := qg_withDom_qqbarReal_mono_sep hExt23
          (by framecalc using hm3 : (WithDom (QqbarRealAt st2 (vPtr + 208#64) vv.2.2) dV2 ⋆ _) m3)
        have hW2 := qg_withDom_qqbarReal_mono_sep hExt23
          (by framecalc using hV2 : (WithDom (QqbarRealAt st2 (wPtr + 208#64) vw.2.2) dW2 ⋆ _) m3)
        have hS0 := qg_withDom_qqbarReal_to_slot
          (by framecalc using hW2 : (WithDom (QqbarRealAt st1 outPtr _) dO0' ⋆ _) m3)
        have hS1 := qg_withDom_qqbarReal_to_slot (by framecalc using hS0 :
          (WithDom (QqbarRealAt st2 (outPtr + 104#64) (vv.2.2 * vw.1 - vv.1 * vw.2.2)) dO1' ⋆ _) m3)
        have hOut := qg_withDom_vec3Slot_pack (p := outPtr) (m := m3) (by framecalc using hS1 :
          (WithDom (QqbarSlot outPtr) dO0' ⋆ WithDom (QqbarSlot (outPtr + 104#64)) dO1' ⋆
           WithDom (QqbarSlot (outPtr + 208#64)) dO2' ⋆ _) m3)
        exact (hQ 0#64 st3 ar3 _ m3 (Or.inl rfl) hwf3 hExt03 hwfAr3 hExtAr03 hCons03).2 rfl
          (hRepackVW st3 ar3 _ m3 (by framecalc using hOut))
    · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      rw [qg_qqbarCtx_eq] at hm2
      have hExt02 := PoolState.Extends.trans hExt1 hExt12
      have hExtAr02 := ArenaState.Extends.trans hExtAr1 hExtAr12
      have hCons02 : ar.Conserves ar2 (fun k => dO0 k ∨ dO1 k ∨ dO2 k)
          (fun k => dO0' k ∨ dO1' k ∨ dO2 k) :=
        ArenaState.Conserves.trans hExtAr1 hExtAr12 hwfAr2
          (qg_conserves_or_right hCons1) (qg_conserves_or_left (qg_conserves_or_right hCons12))
      have hCons02' := qg_conserves_congr hCons02 (fun k => (hdOut k).symm) (fun _ => Iff.rfl)
      have hV1 := qg_withDom_qqbarReal_mono_sep hExt12
        (by framecalc using hm2 : (WithDom (QqbarRealAt st1 (vPtr + 104#64) vv.2.1) dV1 ⋆ _) m2)
      have hW1 := qg_withDom_qqbarReal_mono_sep hExt12
        (by framecalc using hV1 : (WithDom (QqbarRealAt st1 (wPtr + 104#64) vw.2.1) dW1 ⋆ _) m2)
      have hS0 := qg_withDom_qqbarReal_to_slot
        (by framecalc using hW1 : (WithDom (QqbarRealAt st1 outPtr _) dO0' ⋆ _) m2)
      have hOut := qg_withDom_vec3Slot_pack (p := outPtr) (m := m2) (by framecalc using hS0 :
        (WithDom (QqbarSlot outPtr) dO0' ⋆ WithDom (QqbarSlot (outPtr + 104#64)) dO1' ⋆
         WithDom (QqbarSlot (outPtr + 208#64)) dO2 ⋆ _) m2)
      exact (hQ 0#64 st2 ar2 _ m2 (Or.inl rfl) hwf2 hExt02 hwfAr2 hExtAr02 hCons02').2 rfl
        (hRepackVW st2 ar2 _ m2 (by framecalc using hOut))
  · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    rw [qg_qqbarCtx_eq] at hm1
    have hCons01 := qg_conserves_congr (qg_conserves_or_right hCons1)
      (fun k => (hdOut k).symm) (fun _ => Iff.rfl)
    have hV0 := qg_withDom_qqbarReal_mono_sep hExt1
      (by framecalc using hm1 : (WithDom (QqbarRealAt st vPtr vv.1) dV0 ⋆ _) m1)
    have hW0 := qg_withDom_qqbarReal_mono_sep hExt1
      (by framecalc using hV0 : (WithDom (QqbarRealAt st wPtr vw.1) dW0 ⋆ _) m1)
    have hOut := qg_withDom_vec3Slot_pack (p := outPtr) (m := m1) (by framecalc using hW0 :
      (WithDom (QqbarSlot outPtr) dO0' ⋆ WithDom (QqbarSlot (outPtr + 104#64)) dO1 ⋆
       WithDom (QqbarSlot (outPtr + 208#64)) dO2 ⋆ _) m1)
    exact (hQ 0#64 st1 ar1 _ m1 (Or.inl rfl) hwf1 hExt1 hwfAr1 hExtAr1 hCons01).2 rfl
      (hRepackVW st1 ar1 _ m1 (by framecalc using hOut))

/-- `16`: `brep_qqbar_vec3_sub` WP proof. -/
public theorem brep_qqbar_vec3_sub_wp (Γ : Env)
    (hSub : Γ.Has "qqbar_sub" qqbarSubFullSpec) :
    ∀ xs m Q X, brepQqbarVec3SubSpec xs m Q X →
      Func.wp Γ brep_qqbar_vec3_sub.body xs m Q X := by
  rintro ⟨ctxPtr, outPtr, pPtr, qPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, vp, vq, dOut, dP, dQ, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, brep_qqbar_vec3_sub, brep_qqbar_vec3_sub_body]
  rw [qg_qqbarCtx_eq] at hm
  obtain ⟨dO0, dO1, dO2, hdOut, hmO⟩ := qg_withDom_vec3Slot_unpack
    (by framecalc using hm : (WithDom (QqbarVec3Slot outPtr) dOut ⋆ _) m)
  obtain ⟨dP0, dP1, dP2, hdP, hmP⟩ := qg_withDom_vec3At_unpack
    (by framecalc using hmO : (WithDom (QqbarVec3At st pPtr vp) dP ⋆ _) m)
  obtain ⟨dQ0, dQ1, dQ2, hdQ, hmQ⟩ := qg_withDom_vec3At_unpack
    (by framecalc using hmP : (WithDom (QqbarVec3At st qPtr vq) dQ ⋆ _) m)
  have hRepackPQ : ∀ (st' : PoolState) (ar' : ArenaState) (P : Mem 64 → Prop) (m' : Mem 64),
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆ P ⋆
       WithDom (QqbarRealAt st' pPtr vp.1) dP0 ⋆
       WithDom (QqbarRealAt st' (pPtr + 104#64) vp.2.1) dP1 ⋆
       WithDom (QqbarRealAt st' (pPtr + 208#64) vp.2.2) dP2 ⋆
       WithDom (QqbarRealAt st' qPtr vq.1) dQ0 ⋆
       WithDom (QqbarRealAt st' (qPtr + 104#64) vq.2.1) dQ1 ⋆
       WithDom (QqbarRealAt st' (qPtr + 208#64) vq.2.2) dQ2 ⋆ R) m' →
      (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆ P ⋆
       WithDom (QqbarVec3At st' pPtr vp) dP ⋆ WithDom (QqbarVec3At st' qPtr vq) dQ ⋆ R) m' := by
    intro st' ar' P m' hm'
    have hP := qg_withDom_vec3At_pack (p := pPtr) (v := vp) (m := m') (by framecalc using hm' :
      (WithDom (QqbarRealAt st' pPtr vp.1) dP0 ⋆
       WithDom (QqbarRealAt st' (pPtr + 104#64) vp.2.1) dP1 ⋆
       WithDom (QqbarRealAt st' (pPtr + 208#64) vp.2.2) dP2 ⋆ _) m')
    rw [withDom_congr (fun k => (hdP k).symm)] at hP
    have hQ' := qg_withDom_vec3At_pack (p := qPtr) (v := vq) (m := m') (by framecalc using hP :
      (WithDom (QqbarRealAt st' qPtr vq.1) dQ0 ⋆
       WithDom (QqbarRealAt st' (qPtr + 104#64) vq.2.1) dQ1 ⋆
       WithDom (QqbarRealAt st' (qPtr + 208#64) vq.2.2) dQ2 ⋆ _) m')
    rw [withDom_congr (fun k => (hdQ k).symm)] at hQ'
    rw [qg_qqbarCtx_eq]; framecalc using hQ'
  refine qg_qqbar_bin_real_dom_step hSub (cComplex_real_sub vp.1 vq.1) hwfSt hwfAr
    (by framecalc using hmQ :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
       WithDom (QqbarSlot outPtr) dO0 ⋆
       WithDom (QqbarRealAt st pPtr vp.1) dP0 ⋆ WithDom (QqbarRealAt st qPtr vq.1) dQ0 ⋆ _) m)
    (fun rc1 st1 ar1 dO0' m1 _ hwf1 hExt1 hwfAr1 hExtAr1 hCons1 =>
      ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩)
  · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have hP1 := qg_withDom_qqbarReal_mono_sep hExt1
      (by framecalc using hm1 : (WithDom (QqbarRealAt st (pPtr + 104#64) vp.2.1) dP1 ⋆ _) m1)
    have hQ1 := qg_withDom_qqbarReal_mono_sep hExt1
      (by framecalc using hP1 : (WithDom (QqbarRealAt st (qPtr + 104#64) vq.2.1) dQ1 ⋆ _) m1)
    refine qg_qqbar_bin_real_dom_step hSub (cComplex_real_sub vp.2.1 vq.2.1) hwf1 hwfAr1
      (by framecalc using hQ1 :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar1 s0 c0 ⋆
         WithDom (QqbarSlot (outPtr + 104#64)) dO1 ⋆
         WithDom (QqbarRealAt st1 (pPtr + 104#64) vp.2.1) dP1 ⋆
         WithDom (QqbarRealAt st1 (qPtr + 104#64) vq.2.1) dQ1 ⋆ _) m1)
      (fun rc2 st2 ar2 dO1' m2 _ hwf2 hExt12 hwfAr2 hExtAr12 hCons12 =>
        ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩)
    · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hExt02 := PoolState.Extends.trans hExt1 hExt12
      have hExtAr02 := ArenaState.Extends.trans hExtAr1 hExtAr12
      have hCons02 : ar.Conserves ar2 (fun k => dO0 k ∨ dO1 k ∨ dO2 k)
          (fun k => dO0' k ∨ dO1' k ∨ dO2 k) :=
        ArenaState.Conserves.trans hExtAr1 hExtAr12 hwfAr2
          (qg_conserves_or_right hCons1) (qg_conserves_or_left (qg_conserves_or_right hCons12))
      have hP2 := qg_withDom_qqbarReal_mono_sep hExt02
        (by framecalc using hm2 : (WithDom (QqbarRealAt st (pPtr + 208#64) vp.2.2) dP2 ⋆ _) m2)
      have hQ2 := qg_withDom_qqbarReal_mono_sep hExt02
        (by framecalc using hP2 : (WithDom (QqbarRealAt st (qPtr + 208#64) vq.2.2) dQ2 ⋆ _) m2)
      refine qg_qqbar_bin_real_dom_step hSub (cComplex_real_sub vp.2.2 vq.2.2) hwf2 hwfAr2
        (by framecalc using hQ2 :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar2 s0 c0 ⋆
           WithDom (QqbarSlot (outPtr + 208#64)) dO2 ⋆
           WithDom (QqbarRealAt st2 (pPtr + 208#64) vp.2.2) dP2 ⋆
           WithDom (QqbarRealAt st2 (qPtr + 208#64) vq.2.2) dQ2 ⋆ _) m2)
        (fun rc3 st3 ar3 dO2' m3 _ hwf3 hExt23 hwfAr3 hExtAr23 hCons23 =>
          ⟨fun h1 hm3 => ?_, fun h0 hm3 => ?_⟩)
      · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        have hExt03 := PoolState.Extends.trans hExt02 hExt23
        have hExt13 := PoolState.Extends.trans hExt12 hExt23
        have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExtAr23
        have hCons03 := qg_conserves_congr (ArenaState.Conserves.trans hExtAr02 hExtAr23 hwfAr3
          hCons02 (qg_conserves_or_left (qg_conserves_or_left hCons23)))
          (fun k => (hdOut k).symm) (fun _ => Iff.rfl)
        have hP0' := qg_withDom_qqbarReal_mono_sep hExt13
          (by framecalc using hm3 : (WithDom (QqbarRealAt st1 pPtr vp.1) dP0 ⋆ _) m3)
        have hQ0' := qg_withDom_qqbarReal_mono_sep hExt13
          (by framecalc using hP0' : (WithDom (QqbarRealAt st1 qPtr vq.1) dQ0 ⋆ _) m3)
        have hP1' := qg_withDom_qqbarReal_mono_sep hExt23
          (by framecalc using hQ0' : (WithDom (QqbarRealAt st2 (pPtr + 104#64) vp.2.1) dP1 ⋆ _) m3)
        have hQ1' := qg_withDom_qqbarReal_mono_sep hExt23
          (by framecalc using hP1' : (WithDom (QqbarRealAt st2 (qPtr + 104#64) vq.2.1) dQ1 ⋆ _) m3)
        have hO0 := qg_withDom_qqbarReal_mono_sep hExt13
          (by framecalc using hQ1' : (WithDom (QqbarRealAt st1 outPtr (vp.1 - vq.1)) dO0' ⋆ _) m3)
        have hO1 := qg_withDom_qqbarReal_mono_sep hExt23 (by framecalc using hO0 :
          (WithDom (QqbarRealAt st2 (outPtr + 104#64) (vp.2.1 - vq.2.1)) dO1' ⋆ _) m3)
        have hOut := qg_withDom_vec3At_pack (p := outPtr) (v := vec3Sub vp vq) (m := m3)
          (by framecalc using hO1 :
            (WithDom (QqbarRealAt st3 outPtr (vp.1 - vq.1)) dO0' ⋆
             WithDom (QqbarRealAt st3 (outPtr + 104#64) (vp.2.1 - vq.2.1)) dO1' ⋆
             WithDom (QqbarRealAt st3 (outPtr + 208#64) (vp.2.2 - vq.2.2)) dO2' ⋆ _) m3)
        exact (hQ 1#64 st3 ar3 _ m3 (Or.inr rfl) hwf3 hExt03 hwfAr3 hExtAr03 hCons03).1 rfl
          (hRepackPQ st3 ar3 _ m3 (by framecalc using hOut))
      · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        have hExt03 := PoolState.Extends.trans hExt02 hExt23
        have hExt13 := PoolState.Extends.trans hExt12 hExt23
        have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExtAr23
        have hCons03 := qg_conserves_congr (ArenaState.Conserves.trans hExtAr02 hExtAr23 hwfAr3
          hCons02 (qg_conserves_or_left (qg_conserves_or_left hCons23)))
          (fun k => (hdOut k).symm) (fun _ => Iff.rfl)
        have hP0' := qg_withDom_qqbarReal_mono_sep hExt13
          (by framecalc using hm3 : (WithDom (QqbarRealAt st1 pPtr vp.1) dP0 ⋆ _) m3)
        have hQ0' := qg_withDom_qqbarReal_mono_sep hExt13
          (by framecalc using hP0' : (WithDom (QqbarRealAt st1 qPtr vq.1) dQ0 ⋆ _) m3)
        have hP1' := qg_withDom_qqbarReal_mono_sep hExt23
          (by framecalc using hQ0' : (WithDom (QqbarRealAt st2 (pPtr + 104#64) vp.2.1) dP1 ⋆ _) m3)
        have hQ1' := qg_withDom_qqbarReal_mono_sep hExt23
          (by framecalc using hP1' : (WithDom (QqbarRealAt st2 (qPtr + 104#64) vq.2.1) dQ1 ⋆ _) m3)
        have hS0 := qg_withDom_qqbarReal_to_slot
          (by framecalc using hQ1' : (WithDom (QqbarRealAt st1 outPtr _) dO0' ⋆ _) m3)
        have hS1 := qg_withDom_qqbarReal_to_slot (by framecalc using hS0 :
          (WithDom (QqbarRealAt st2 (outPtr + 104#64) (vp.2.1 - vq.2.1)) dO1' ⋆ _) m3)
        have hOut := qg_withDom_vec3Slot_pack (p := outPtr) (m := m3) (by framecalc using hS1 :
          (WithDom (QqbarSlot outPtr) dO0' ⋆ WithDom (QqbarSlot (outPtr + 104#64)) dO1' ⋆
           WithDom (QqbarSlot (outPtr + 208#64)) dO2' ⋆ _) m3)
        exact (hQ 0#64 st3 ar3 _ m3 (Or.inl rfl) hwf3 hExt03 hwfAr3 hExtAr03 hCons03).2 rfl
          (hRepackPQ st3 ar3 _ m3 (by framecalc using hOut))
    · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      have hExt02 := PoolState.Extends.trans hExt1 hExt12
      have hExtAr02 := ArenaState.Extends.trans hExtAr1 hExtAr12
      have hCons02 : ar.Conserves ar2 (fun k => dO0 k ∨ dO1 k ∨ dO2 k)
          (fun k => dO0' k ∨ dO1' k ∨ dO2 k) :=
        ArenaState.Conserves.trans hExtAr1 hExtAr12 hwfAr2
          (qg_conserves_or_right hCons1) (qg_conserves_or_left (qg_conserves_or_right hCons12))
      have hCons02' := qg_conserves_congr hCons02 (fun k => (hdOut k).symm) (fun _ => Iff.rfl)
      have hP0' := qg_withDom_qqbarReal_mono_sep hExt12
        (by framecalc using hm2 : (WithDom (QqbarRealAt st1 pPtr vp.1) dP0 ⋆ _) m2)
      have hQ0' := qg_withDom_qqbarReal_mono_sep hExt12
        (by framecalc using hP0' : (WithDom (QqbarRealAt st1 qPtr vq.1) dQ0 ⋆ _) m2)
      have hP2' := qg_withDom_qqbarReal_mono_sep hExt02
        (by framecalc using hQ0' : (WithDom (QqbarRealAt st (pPtr + 208#64) vp.2.2) dP2 ⋆ _) m2)
      have hQ2' := qg_withDom_qqbarReal_mono_sep hExt02
        (by framecalc using hP2' : (WithDom (QqbarRealAt st (qPtr + 208#64) vq.2.2) dQ2 ⋆ _) m2)
      have hS0 := qg_withDom_qqbarReal_to_slot
        (by framecalc using hQ2' : (WithDom (QqbarRealAt st1 outPtr _) dO0' ⋆ _) m2)
      have hOut := qg_withDom_vec3Slot_pack (p := outPtr) (m := m2) (by framecalc using hS0 :
        (WithDom (QqbarSlot outPtr) dO0' ⋆ WithDom (QqbarSlot (outPtr + 104#64)) dO1' ⋆
         WithDom (QqbarSlot (outPtr + 208#64)) dO2 ⋆ _) m2)
      exact (hQ 0#64 st2 ar2 _ m2 (Or.inl rfl) hwf2 hExt02 hwfAr2 hExtAr02 hCons02').2 rfl
        (hRepackPQ st2 ar2 _ m2 (by framecalc using hOut))
  · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hCons01 := qg_conserves_congr (qg_conserves_or_right hCons1)
      (fun k => (hdOut k).symm) (fun _ => Iff.rfl)
    have hP1' := qg_withDom_qqbarReal_mono_sep hExt1
      (by framecalc using hm1 : (WithDom (QqbarRealAt st (pPtr + 104#64) vp.2.1) dP1 ⋆ _) m1)
    have hQ1' := qg_withDom_qqbarReal_mono_sep hExt1
      (by framecalc using hP1' : (WithDom (QqbarRealAt st (qPtr + 104#64) vq.2.1) dQ1 ⋆ _) m1)
    have hP2' := qg_withDom_qqbarReal_mono_sep hExt1
      (by framecalc using hQ1' : (WithDom (QqbarRealAt st (pPtr + 208#64) vp.2.2) dP2 ⋆ _) m1)
    have hQ2' := qg_withDom_qqbarReal_mono_sep hExt1
      (by framecalc using hP2' : (WithDom (QqbarRealAt st (qPtr + 208#64) vq.2.2) dQ2 ⋆ _) m1)
    have hOut := qg_withDom_vec3Slot_pack (p := outPtr) (m := m1) (by framecalc using hQ2' :
      (WithDom (QqbarSlot outPtr) dO0' ⋆ WithDom (QqbarSlot (outPtr + 104#64)) dO1 ⋆
       WithDom (QqbarSlot (outPtr + 208#64)) dO2 ⋆ _) m1)
    exact (hQ 0#64 st1 ar1 _ m1 (Or.inl rfl) hwf1 hExt1 hwfAr1 hExtAr1 hCons01).2 rfl
      (hRepackPQ st1 ar1 _ m1 (by framecalc using hOut))

/-! ## 4. `<= std3` Compile-Time Axiom Guards (`100%` of Public Theorems) -/

#assert_std3 qg_arena_load_top
#assert_std3 qg_exit_frame_noop
#assert_std3 qg_region_split_qqbarHdr5
#assert_std3 brep_qqbar_vec2_eq_wp
#assert_std3 brep_qqbar_vec3_eq_wp
#assert_std3 brep_qqbar_dot2d_wp
#assert_std3 brep_qqbar_dot3d_wp
#assert_std3 brep_qqbar_det2_wp
#assert_std3 brep_qqbar_cross3d_wp
#assert_std3 brep_qqbar_vec3_sub_wp

end LeanQbe.T.Examples.BRep.Proofs
