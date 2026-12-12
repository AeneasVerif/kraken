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
# FrameCalc WP Proofs for FLINT `qqbar` Layer 3 Constructors & Predicates (`22`–`40`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `22`–`40` of `Flint/Src/Qqbar.lean`:
* Initialization & constants: `qqbar_init`, `qqbar_set_lin_poly`, `qqbar_zero`, `qqbar_one`,
  `qqbar_i`, `qqbar_set`, `qqbar_set_si`, `qqbar_set_fmpz`, `qqbar_set_fmpq`
* Predicates & getters: `qqbar_degree`, `qqbar_is_rational`, `qqbar_is_zero`, `qqbar_is_one`,
  `qqbar_get_fmpq`, `qqbar_get_acb`, `qqbar_get_arb_re`, `qqbar_get_arb_im`
* Realness certification: `qqbar_poly_cert_real`, `qqbar_is_real`.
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
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

private theorem q_withDom_acbSlot_to_at' {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {dE : BitVec 64 → Prop} {R R' : Mem 64 → Prop} {m m' : Mem 64}
    (h1 : (WithDom (AcbSlot p) dE ⋆ R) m) (h2 : (AcbAt st p v ⋆ R') m') :
    (WithDom (AcbAt st p v) dE ⋆ R') m' := by
  obtain ⟨ma, _, _, _, ⟨ha, hda⟩, _⟩ := sep_iff.mp h1
  have hdomS : ∀ k, dE k ↔ inRange p 80 k := fun k =>
    (hda k).symm.trans (region_to_memDom (by decide) (q_acbSlot_to_region80 ha) k)
  obtain ⟨ma', mb', hu', hd', ha', hb'⟩ := sep_iff.mp h2
  have hdomA : MemDom dE ma' := fun k =>
    (region_to_memDom (by decide) (q_acbSlot_to_region80 (q_acbAt_to_slot ha')) k).trans
      (hdomS k).symm
  exact sep_iff.mpr ⟨ma', mb', hu', hd', ⟨ha', hdomA⟩, hb'⟩

private theorem q_withDom_acbSlot_of_slot {p : BitVec 64} {dE : BitVec 64 → Prop}
    {R R' : Mem 64 → Prop} {m m' : Mem 64}
    (h1 : (WithDom (AcbSlot p) dE ⋆ R) m) (h2 : (AcbSlot p ⋆ R') m') :
    (WithDom (AcbSlot p) dE ⋆ R') m' := by
  obtain ⟨ma, _, _, _, ⟨ha, hda⟩, _⟩ := sep_iff.mp h1
  have hdomS : ∀ k, dE k ↔ inRange p 80 k := fun k =>
    (hda k).symm.trans (region_to_memDom (by decide) (q_acbSlot_to_region80 ha) k)
  obtain ⟨ma', mb', hu', hd', ha', hb'⟩ := sep_iff.mp h2
  have hdomA : MemDom dE ma' := fun k =>
    (region_to_memDom (by decide) (q_acbSlot_to_region80 ha') k).trans (hdomS k).symm
  exact sep_iff.mpr ⟨ma', mb', hu', hd', ⟨ha', hdomA⟩, hb'⟩

private theorem q_bigRatAt_unpack {st : PoolState} {p : BitVec 64} {q : BigRat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.At st p q ⋆ R) m) :
    ∃ (hn hd : BitVec 64),
      BigInt.Denotes st hn q.num ∧ BigInt.Denotes st hd (q.den : Int) ∧
      (cell64 p hn ⋆ cell64 (p + 8#64) hd ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨hn, hdh, hc, hdn, hdd⟩, hm2⟩ := sep_iff.mp hm
  have hflat : ((cell64 p hn ⋆ cell64 (p + 8#64) hdh) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hc, hm2⟩
  exact ⟨hn, hdh, hdn, hdd, by framecalc using hflat⟩

private theorem q_bigRatAtRat_unpack {st : PoolState} {p : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.AtRat st p q ⋆ R) m) :
    ∃ (hn hd : BitVec 64),
      BigInt.Denotes st hn q.num ∧ BigInt.Denotes st hd (q.den : Int) ∧
      (cell64 p hn ⋆ cell64 (p + 8#64) hd ⋆ R) m :=
  q_bigRatAt_unpack hm

private theorem q_bigRat_eq_of_toRat {a b : BigRat} (h : a.toRat = b.toRat) : a = b := by
  cases a; cases b; simp only [BigRat.toRat, Rat.mk'.injEq] at h
  rcases h with ⟨rfl, rfl⟩; rfl

private theorem q_qqbarCtx_of_arbCtx {ctx poly arb pool arena scr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbCtxPtrs arb pool st scr cap ⋆ cell64 ctx poly ⋆ cell64 (ctx + 8#64) arb ⋆
      cell64 poly pool ⋆ cell64 (poly + 8#64) arena ⋆ FlintArenaAt arena ar ⋆ R) m) :
    (QqbarCtxPtrs ctx poly arb pool arena st ar scr cap ⋆ R) m :=
  qqbarCtxPtrs_of_arbCtx (by framecalc using hm)

private theorem q_qqbarCtx_restore_region {ctx poly arb pool arena s0 : BitVec 64} {st : PoolState}
    {ar : ArenaState} {c0 used : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hcap : c0 < 2 ^ 58) (hpos : 0 < s0.toNat) (hfit : s0.toNat + c0 < 2 ^ 64)
    (hle : used ≤ c0)
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st ar (s0 + BitVec.ofNat 64 used) (c0 - used) ⋆
      region s0 used ⋆ R) m) :
    storeOk m i64 (arb + 8#64) ∧
    storeOk (storeMem m i64 (arb + 8#64) s0) i64 (arb + 16#64) ∧
    (QqbarCtxPtrs ctx poly arb pool arena st ar s0 c0 ⋆ R)
      (storeMem (storeMem m i64 (arb + 8#64) s0) i64 (arb + 16#64) (BitVec.ofNat 64 c0)) := by
  have ha := qqbarCtxPtrs_to_arbCtx (m := m) (by framecalc using hm :
    (QqbarCtxPtrs ctx poly arb pool arena st ar _ _ ⋆ _) m)
  obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region (pool := pool) (st := st) (m := m)
    hcap hpos hfit hle (by framecalc using ha)
  exact ⟨hok1, hok2, q_qqbarCtx_of_arbCtx (by framecalc using hmR)⟩

private theorem q_arb_pack_zero_mag {st : PoolState} {p : BitVec 64} {imVal : Option Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hImNn : ∀ r : Rat, imVal = some r → 0 ≤ r)
    (hm : (ArfAt st p (.finite 0) ⋆ MagAt (p + 24#64) imVal ⋆ R) m) :
    ∃ vSymIm : ArbVal,
      ((imVal = none → vSymIm = .indet) ∧
       (∀ r : Rat, imVal = some r → ∃ h0 : 0 ≤ r, vSymIm = .ball ⟨0, r, h0⟩)) ∧
      (ArbAt st p vSymIm ⋆ R) m := by
  cases imVal with
  | none =>
    exact ⟨.indet, ⟨fun _ => rfl, fun _ h => by cases h⟩,
      q_arbAt_pack (v := .indet) (Or.inr rfl) hm⟩
  | some r =>
    have h0 := hImNn r rfl
    exact ⟨.ball ⟨0, r, h0⟩, ⟨(fun h => by cases h), (fun _ hr => by cases hr; exact ⟨h0, rfl⟩)⟩,
      q_arbAt_pack (v := .ball ⟨0, r, h0⟩) ⟨rfl, rfl⟩ hm⟩

private theorem q_denotes_inline_eq {st : PoolState} {z k : Int}
    (hk : isInlineInt k) (hd : BigInt.Denotes st (encodeInline k) z) : z = k := by
  rcases hd with ⟨hz, heq⟩ | ⟨_, _, heven, _⟩
  · have h1 := congrArg BitVec.toNat heq
    rw [encodeInline_toNat hk, encodeInline_toNat hz] at h1
    unfold isInlineInt at hk hz; split at h1 <;> split at h1 <;> omega
  · have := encodeInline_and1 k; rw [this] at heven; exact absurd heven (by decide)

/-! ## 22–26. `qqbar_init`, `qqbar_set_lin_poly`, `qqbar_zero`, `qqbar_one`, `qqbar_i` -/

theorem qqbar_init_wp (Γ : Env)
    (hAcbZero : Γ.Has "acb_zero" acbZeroFullSpec) :
    ∀ xs m Q X, qqbarInitSpec xs m Q X → Func.wp Γ qqbar_init.body xs m Q X := by
  rintro ⟨xPtr, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wp, qqbar_init, qqbar_init_body]
  unfold QqbarHdrSlot at hm
  obtain ⟨m1, m2, hu, hd, ⟨w0, w1, w2, hhdr⟩, hrest⟩ := sep_iff.mp
    (by framecalc using hm : (FmpzPolyHdrSlot xPtr ⋆ (AcbSlot (xPtr + 24#64) ⋆ R)) m)
  have hflat : (cell64 xPtr w0 ⋆ cell64 (xPtr + 8#64) w1 ⋆ cell64 (xPtr + 16#64) w2 ⋆
      AcbSlot (xPtr + 24#64) ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hhdr, hrest⟩; framecalc using h0
  obtain ⟨hok0, ms0⟩ := store_cell64 0#64 (by framecalc using hflat : (cell64 xPtr w0 ⋆ _) m)
  obtain ⟨hok1, ms1⟩ := store_cell64 0#64
    (by framecalc using ms0 : (cell64 (xPtr + 8#64) w1 ⋆ _) (storeMem m i64 xPtr 0#64))
  obtain ⟨hok2, ms2⟩ := store_cell64 0#64
    (by framecalc using ms1 : (cell64 (xPtr + 16#64) w2 ⋆ _)
      (storeMem (storeMem m i64 xPtr 0#64) i64 (xPtr + 8#64) 0#64))
  wp_unfold; refine ⟨hok0, hok1, hok2, ?_⟩
  let stEmpty : PoolState := ⟨0#64, 0, [], 0#64, []⟩
  have hwfEmpty : stEmpty.Wf := ⟨Nat.le_refl 0, by decide, by decide⟩
  refine wp_call_spec hAcbZero ?_; dsimp only [vals, Arg.val]
  refine ⟨stEmpty, cell64 xPtr 0#64 ⋆ cell64 (xPtr + 8#64) 0#64 ⋆ cell64 (xPtr + 16#64) 0#64 ⋆ R,
    hwfEmpty, by framecalc using ms2, fun m1 hm1 => ?_⟩
  wp_unfold
  have hEmpty : (QqbarEmptySlot xPtr ⋆ R) m1 := by
    have hslot :=
      q_acbAt_to_slot_sep (by framecalc using hm1 : (AcbAt stEmpty (xPtr + 24#64) _ ⋆ _) m1)
    have hpe : ((cell64 xPtr 0#64 ⋆ cell64 (xPtr + 8#64) 0#64 ⋆ cell64 (xPtr + 16#64) 0#64) ⋆
        (AcbSlot (xPtr + 24#64) ⋆ R)) m1 := by framecalc using hslot
    obtain ⟨ma, mb, hua, hda, ha, hb⟩ := sep_iff.mp hpe
    have hq : (FmpzPolyEmptySlot xPtr ⋆ (AcbSlot (xPtr + 24#64) ⋆ R)) m1 :=
      sep_iff.mpr ⟨ma, mb, hua, hda, ⟨0#64, ha⟩, hb⟩
    unfold QqbarEmptySlot; framecalc using hq
  exact hQ m1 hEmpty

theorem qqbar_set_lin_poly_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec) :
    ∀ xs m Q X, qqbarSetLinPolySpec xs m Q X → Func.wp Γ qqbar_set_lin_poly.body xs m Q X := by
  rintro ⟨arena, pPtr, c0, c1, ⟨⟩⟩ m Q X
    ⟨st, ar, z0, z1, alloc, dP, R, hwfSt, hwfAr, hden0, hden1, hz1, hm, hQ⟩
  dsimp only [Func.wp, qqbar_set_lin_poly, qqbar_set_lin_poly_body]
  obtain ⟨n0, ws0, hws0Len, hmBuf⟩ := q_fmpzPolySlotCap_to_bufAt_withDom
    (by framecalc using hm : (WithDom (FmpzPolySlotCap pPtr alloc) dP ⋆ _) m)
  refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, n0, ws0, dP, R, hwfAr, by framecalc using hmBuf,
    fun rc ar' ws' dP' m1 h01 hwfAr' hExtAr hCons hNoRealloc =>
      ⟨fun h1 hwsGe h2Le _ hm1 => ?_, fun h0 harEq hdEq hm1 => ?_⟩⟩
  · subst h1; dsimp only; fbranch hbad hok
    · exact absurd hbad (by decide)
    · obtain ⟨cPtr, _, hwsLt, hdEq, hflat⟩ := q_fmpzPolyBufAt_withDom_unpack
        (by framecalc using hm1 : (WithDom (FmpzPolyBufAt pPtr n0 ws') dP' ⋆ _) m1)
      have h2LeN : 2 ≤ ws'.length := by
        simpa only [show (2 : BitVec 64).toNat = 2 from rfl] using h2Le
      have hldC : loadVal m1 i64 pPtr = some cPtr := loadVal_cell64 (by framecalc using hflat)
      obtain ⟨hok0, ms0⟩ := store_array64 (i := 0) c0 (by omega)
        (by framecalc using hflat : (array64 cPtr ws' ⋆ _) m1)
      obtain ⟨hok1, ms1⟩ := store_array64 (i := 1) c1 (by simp; omega)
        (by framecalc using ms0 :
          (array64 cPtr (ws'.set 0 c0) ⋆ _) (storeMem m1 i64 (cPtr + 0#64) c0))
      obtain ⟨hokL, ms2⟩ := store_cell64 2#64
        (by framecalc using ms1 : (cell64 (pPtr + 8#64) (BitVec.ofNat 64 n0) ⋆ _)
          (storeMem (storeMem m1 i64 (cPtr + 0#64) c0) i64 (cPtr + 8#64) c1))
      have h0e : (0 : BitVec 64) * 8 = 0#64 := by decide
      have h1e : (1 : BitVec 64) * 8 = 8#64 := by decide
      wp_unfold; rw [h0e, h1e]
      refine ⟨cPtr, hldC, hok0, cPtr,
        loadVal_cell64 (by framecalc using ms0 :
          (cell64 pPtr cPtr ⋆ _) (storeMem m1 i64 (cPtr + 0#64) c0)),
        hok1, hokL, ?_⟩
      have hws2 : [c0, c1] ++ ws'.drop 2 = (ws'.set 0 c0).set 1 c1 := by
        rcases ws' with _ | ⟨a0, _ | ⟨a1, rest⟩⟩ <;> simp at h2LeN ⊢
      have hnorm : zPolyIsNormal [z0, z1] := by
        unfold zPolyIsNormal; simp only [zPolyNormalise, hz1, ↓reduceIte]
      have hden : BigIntListDenotes st [c0, c1] [z0, z1] := ⟨hden0, hden1, trivial⟩
      have hpack :=
        q_fmpzPolyAtCap_withDom_pack (m := storeMem (storeMem (storeMem m1 i64 (cPtr + 0#64) c0)
        i64 (cPtr + 8#64) c1) i64 (pPtr + 8#64) 2#64) (tail :=
          ws'.drop 2) hnorm rfl (by simp; omega)
        hwsLt hden hdEq (by rw [hws2]; framecalc using ms2)
      exact (hQ 1#64 ar' ws'.length dP' _ (Or.inr rfl) hwfAr' hExtAr hCons
        (fun h => by
          have hle : (2 : BitVec 64).toNat ≤ ws0.length := by rw [hws0Len]; exact h
          obtain ⟨ha, hb, hc⟩ := hNoRealloc hle; exact ⟨ha, hb, by rw [hc, hws0Len]⟩)).1
        rfl (by framecalc using hpack)
  · subst h0; dsimp only; fbranch hok hbad
    · wp_unfold
      have hslot := withDom_mono_pred (P' := FmpzPolySlotCap pPtr alloc)
        (fun _ hb => ⟨n0, ws0, hws0Len, hb⟩)
        (by framecalc using hm1 : (WithDom (FmpzPolyBufAt pPtr n0 ws0) dP ⋆ _) m1)
      exact (hQ 0#64 ar alloc dP m1 (Or.inl rfl) hwfAr (ArenaState.Extends.refl ar)
        (ArenaState.Conserves.refl ar dP) (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl
        (by framecalc using hslot)
    · exact absurd hbad (by decide)

theorem qqbar_zero_wp (Γ : Env)
    (hSetLin : Γ.Has "qqbar_set_lin_poly" qqbarSetLinPolySpec)
    (hAcbZero : Γ.Has "acb_zero" acbZeroFullSpec) :
    ∀ xs m Q X, qqbarZeroFullSpec xs m Q X → Func.wp Γ qqbar_zero.body xs m Q X := by
  rintro ⟨ctx, resPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, dRes, R, hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_zero, qqbar_zero_body]
  obtain ⟨hcap58, hscrPos, hscrFit, hu⟩ := qqbarCtxPtrs_unpack
    (by framecalc using hm :
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  obtain ⟨alloc, dP, dE, hdEq, hslotU⟩ := qqbarSlot_withDom_unpack
    (by framecalc using hu : (WithDom (QqbarSlot resPtr) dRes ⋆ _) m)
  wp_unfold; refine ⟨polyPtr, loadVal_cell64 (by framecalc using hslotU),
    arenaPtr, loadVal_cell64 (by framecalc using hslotU), ?_⟩
  refine wp_call_spec hSetLin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ar, 0, 1, alloc, dP, _, hwfSt, hwfAr, BigInt.Denotes.zero st, BigInt.Denotes.one st,
    by decide, by framecalc using hslotU,
    fun rc ar' alloc' dP' m1 h01 hwfAr' hExtAr hCons _ =>
      ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩
  · subst h1; dsimp only; fbranch hbad hok
    · exact absurd hbad (by decide)
    · wp_unfold; refine wp_call_spec hAcbZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st, _, hwfSt, withDom_elim (by framecalc using hm1 :
        (WithDom (AcbSlot (resPtr + 24#64)) dE ⋆ _) m1), fun m2 hm2 => ?_⟩
      dsimp only; wp_unfold
      have hAcbDom := q_withDom_acbSlot_to_at'
        (by framecalc using hm1 : (WithDom (AcbSlot (resPtr + 24#64)) dE ⋆ _) m1)
        (by framecalc using hm2 : (AcbAt st (resPtr + 24#64) _ ⋆ _) m2)
      have hIso := qqbarIsoAt_withDom_pack (m := m2) (P := [0, 1]) (z := (0, 0))
        (enc := (.ball (RatBall.point 0), .ball (RatBall.point 0)))
        (by simp)
        (by
          rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_linear_iff (by decide)]
          rw [show -((0 : Int) : Rat) / ((1 : Int) : Rat) = 0 by grind]; rfl)
        (AcbVal.contains_point 0)
        (fun w _ hpw => by
          rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_linear_iff (by decide)] at hpw
          rw [hpw, show -((0 : Int) : Rat) / ((1 : Int) : Rat) = 0 by grind]; rfl)
        (by framecalc using hAcbDom)
      have hctx' := qqbarCtxPtrs_pack (m := m2) hcap58 hscrPos hscrFit (by framecalc using hIso)
      have hConsFull := ArenaState.Conserves.congr (fun k => (hdEq k).symm) (fun _ => Iff.rfl)
        (ArenaState.Conserves.or_right (dE := dE) hCons)
      exact (hQ 1#64 st ar' (fun k =>
        dP' k ∨ dE k) m2 (Or.inr rfl) hwfSt (PoolState.Extends.refl st)
        hwfAr' hExtAr hConsFull).1 rfl [0, 1] (by framecalc using hctx')
  · subst h0; dsimp only; fbranch hok hbad
    · wp_unfold
      have hSlot' := qqbarSlot_withDom_pack (m := m1) (by framecalc using hm1)
      have hctx' := qqbarCtxPtrs_pack (m := m1) hcap58 hscrPos hscrFit (by framecalc using hSlot')
      have hConsFull := ArenaState.Conserves.congr (fun k => (hdEq k).symm) (fun _ => Iff.rfl)
        (ArenaState.Conserves.or_right (dE := dE) hCons)
      exact (hQ 0#64 st ar' (fun k =>
        dP' k ∨ dE k) m1 (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
        hwfAr' hExtAr hConsFull).2 rfl (by framecalc using hctx')
    · exact absurd rfl hbad

theorem qqbar_one_wp (Γ : Env)
    (hSetLin : Γ.Has "qqbar_set_lin_poly" qqbarSetLinPolySpec)
    (hAcbOne : Γ.Has "acb_one" acbOneFullSpec) :
    ∀ xs m Q X, qqbarOneFullSpec xs m Q X → Func.wp Γ qqbar_one.body xs m Q X := by
  rintro ⟨ctx, resPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, dRes, R, hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_one, qqbar_one_body]
  obtain ⟨hcap58, hscrPos, hscrFit, hu⟩ := qqbarCtxPtrs_unpack
    (by framecalc using hm :
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  obtain ⟨alloc, dP, dE, hdEq, hslotU⟩ := qqbarSlot_withDom_unpack
    (by framecalc using hu : (WithDom (QqbarSlot resPtr) dRes ⋆ _) m)
  wp_unfold; refine ⟨polyPtr, loadVal_cell64 (by framecalc using hslotU),
    arenaPtr, loadVal_cell64 (by framecalc using hslotU), ?_⟩
  refine wp_call_spec hSetLin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ar, -1, 1, alloc, dP, _, hwfSt, hwfAr,
    Or.inl ⟨by unfold isInlineInt; omega, by decide⟩, BigInt.Denotes.one st,
    by decide, by framecalc using hslotU,
    fun rc ar' alloc' dP' m1 h01 hwfAr' hExtAr hCons _ =>
      ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩
  · subst h1; dsimp only; fbranch hbad hok
    · exact absurd hbad (by decide)
    · wp_unfold; refine wp_call_spec hAcbOne ?_; dsimp only [vals, Arg.val]
      refine ⟨st, _, hwfSt, withDom_elim (by framecalc using hm1 :
        (WithDom (AcbSlot (resPtr + 24#64)) dE ⋆ _) m1), fun m2 hm2 => ?_⟩
      dsimp only; wp_unfold
      have hAcbDom := q_withDom_acbSlot_to_at'
        (by framecalc using hm1 : (WithDom (AcbSlot (resPtr + 24#64)) dE ⋆ _) m1)
        (by framecalc using hm2 : (AcbAt st (resPtr + 24#64) _ ⋆ _) m2)
      have hIso := qqbarIsoAt_withDom_pack (m := m2) (P := [-1, 1]) (z := (1, 0))
        (enc := (.ball (RatBall.point 1), .ball (RatBall.point 0)))
        (by simp)
        (by
          rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_linear_iff (by decide)]
          rw [show -((-1 : Int) : Rat) / ((1 : Int) : Rat) = 1 by grind]; rfl)
        (AcbVal.contains_point 1)
        (fun w _ hpw => by
          rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_linear_iff (by decide)] at hpw
          rw [hpw, show -((-1 : Int) : Rat) / ((1 : Int) : Rat) = 1 by grind]; rfl)
        (by framecalc using hAcbDom)
      have hctx' := qqbarCtxPtrs_pack (m := m2) hcap58 hscrPos hscrFit (by framecalc using hIso)
      have hConsFull := ArenaState.Conserves.congr (fun k => (hdEq k).symm) (fun _ => Iff.rfl)
        (ArenaState.Conserves.or_right (dE := dE) hCons)
      exact (hQ 1#64 st ar' (fun k =>
        dP' k ∨ dE k) m2 (Or.inr rfl) hwfSt (PoolState.Extends.refl st)
        hwfAr' hExtAr hConsFull).1 rfl [-1, 1] (by framecalc using hctx')
  · subst h0; dsimp only; fbranch hok hbad
    · wp_unfold
      have hSlot' := qqbarSlot_withDom_pack (m := m1) (by framecalc using hm1)
      have hctx' := qqbarCtxPtrs_pack (m := m1) hcap58 hscrPos hscrFit (by framecalc using hSlot')
      have hConsFull := ArenaState.Conserves.congr (fun k => (hdEq k).symm) (fun _ => Iff.rfl)
        (ArenaState.Conserves.or_right (dE := dE) hCons)
      exact (hQ 0#64 st ar' (fun k =>
        dP' k ∨ dE k) m1 (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
        hwfAr' hExtAr hConsFull).2 rfl (by framecalc using hctx')
    · exact absurd rfl hbad

theorem qqbar_i_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hAcbOnei : Γ.Has "acb_onei" acbOneiFullSpec) :
    ∀ xs m Q X, qqbarIFullSpec xs m Q X → Func.wp Γ qqbar_i.body xs m Q X := by
  rintro ⟨ctx, resPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, dRes, R, hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_i, qqbar_i_body]
  obtain ⟨hcap58, hscrPos, hscrFit, hu⟩ := qqbarCtxPtrs_unpack
    (by framecalc using hm :
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  obtain ⟨alloc, dP, dE, hdEq, hslotU⟩ := qqbarSlot_withDom_unpack
    (by framecalc using hu : (WithDom (QqbarSlot resPtr) dRes ⋆ _) m)
  obtain ⟨n0, ws0, hws0Len, hmBuf⟩ := q_fmpzPolySlotCap_to_bufAt_withDom
    (by framecalc using hslotU : (WithDom (FmpzPolySlotCap resPtr alloc) dP ⋆ _) m)
  wp_unfold; refine ⟨polyPtr, loadVal_cell64 (by framecalc using hmBuf),
    arenaPtr, loadVal_cell64 (by framecalc using hmBuf), ?_⟩
  refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, n0, ws0, dP, _, hwfAr, by framecalc using hmBuf,
    fun rc ar' ws' dP' m1 _ hwfAr' hExtAr hCons _ =>
      ⟨fun h1 hwsGe h3Le _ hm1 => ?_, fun h0 _ _ hm1 => ?_⟩⟩
  · subst h1; dsimp only; fbranch hbad hok
    · exact absurd hbad (by decide)
    · have h3LeN : 3 ≤ ws'.length := by simpa using h3Le
      obtain ⟨cPtr, _, hwsLt, hdP', hflat⟩ := q_fmpzPolyBufAt_withDom_unpack
        (by framecalc using hm1 : (WithDom (FmpzPolyBufAt resPtr n0 ws') dP' ⋆ _) m1)
      obtain ⟨hok0, ms0⟩ := store_array64 (i := 0) 3#64 (by omega)
        (by framecalc using hflat : (array64 cPtr ws' ⋆ _) m1)
      obtain ⟨hok1, ms1⟩ := store_array64 (i := 1) 1#64 (by rw [List.length_set]; omega)
        (by framecalc using ms0 :
          (array64 cPtr (ws'.set 0 3#64) ⋆ _) (storeMem m1 i64 (cPtr + 0#64) 3#64))
      obtain ⟨hok2, ms2⟩ :=
        store_array64 (i := 2) 3#64 (by rw [List.length_set, List.length_set]; omega)
        (by framecalc using ms1 : (array64 cPtr ((ws'.set 0 3#64).set 1 1#64) ⋆ _)
          (storeMem (storeMem m1 i64 (cPtr + 0#64) 3#64) i64 (cPtr + 8#64) 1#64))
      obtain ⟨hokL, ms3⟩ := store_cell64 3#64
        (by framecalc using ms2 : (cell64 (resPtr + 8#64) (BitVec.ofNat 64 n0) ⋆ _)
          (storeMem (storeMem (storeMem m1 i64 (cPtr + 0#64) 3#64) i64 (cPtr + 8#64) 1#64) i64
            (cPtr + 16#64) 3#64))
      have h0e : (0 : BitVec 64) * 8 = 0#64 := by decide
      have h1e : (1 : BitVec 64) * 8 = 8#64 := by decide
      have h2e : (2 : BitVec 64) * 8 = 16#64 := by decide
      wp_unfold; rw [h0e, h1e, h2e]
      refine ⟨cPtr, loadVal_cell64 (by framecalc using hflat), hok0,
        cPtr, loadVal_cell64 (by framecalc using ms0), hok1,
        cPtr, loadVal_cell64 (by framecalc using ms1), hok2, hokL, ?_⟩
      refine wp_call_spec hAcbOnei ?_; dsimp only [vals, Arg.val]
      refine ⟨st, _, hwfSt, withDom_elim (by framecalc using ms3 :
        (WithDom (AcbSlot (resPtr + 24#64)) dE ⋆ _)
          (storeMem
            (storeMem (storeMem (storeMem m1 i64 (cPtr + 0#64) 3#64) i64 (cPtr + 8#64) 1#64) i64
              (cPtr + 16#64) 3#64) i64 (resPtr + 8#64) 3#64)), fun m2 hm2 => ?_⟩
      dsimp only; wp_unfold
      have hws3 : ((ws'.set 0 3#64).set 1 1#64).set 2 3#64 = [3#64, 1#64, 3#64] ++ ws'.drop 3 := by
        rcases ws' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp at h3LeN ⊢
      have hPpack :=
        q_fmpzPolyAtCap_withDom_pack (m := m2) (hs := [3#64, 1#64, 3#64]) (P := [1, 0, 1]) (tail :=
          ws'.drop 3)
        (by unfold zPolyIsNormal zPolyNormalise; decide) rfl
        (by simp; omega) hwsLt ⟨BigInt.Denotes.one st, BigInt.Denotes.zero st,
          BigInt.Denotes.one st, trivial⟩ hdP' (by rw [← hws3]; framecalc using hm2)
      have hAcbDom := q_withDom_acbSlot_to_at'
        (by framecalc using ms3 : (WithDom (AcbSlot (resPtr + 24#64)) dE ⋆ _)
          (storeMem
            (storeMem (storeMem (storeMem m1 i64 (cPtr + 0#64) 3#64) i64 (cPtr + 8#64) 1#64) i64
              (cPtr + 16#64) 3#64) i64 (resPtr + 8#64) 3#64))
        (by framecalc using hPpack :
          (AcbAt st (resPtr + 24#64) (.ball (RatBall.point 0), .ball (RatBall.point 1)) ⋆ _) m2)
      have hcomb : (WithDom (FmpzPolyAt st resPtr [1, 0, 1] ⋆
          AcbAt st (resPtr + 24#64) (.ball (RatBall.point 0), .ball (RatBall.point 1)))
          (fun k => dP' k ∨ dE k) ⋆
          (cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
           cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
           cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
           BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar' ⋆ region scrPtr scrCap ⋆ R)) m2 := by
        have h1' := withDom_mono_pred (P' := FmpzPolyAt st resPtr [1, 0, 1])
          (fun _ h => fmpzPolyAtCap_to_at h)
          (by framecalc using hAcbDom : (WithDom (FmpzPolyAtCap st resPtr [1, 0, 1] _) dP' ⋆ _) m2)
        have h2' : ((WithDom (FmpzPolyAt st resPtr [1, 0, 1]) dP' ⋆
            WithDom (AcbAt st (resPtr + 24#64) (.ball (RatBall.point 0),
              .ball (RatBall.point 1))) dE) ⋆
            (cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
             cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
             cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
             BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar' ⋆ region scrPtr scrCap ⋆ R)) m2 := by
          framecalc using h1'
        exact sep_mono (P' := WithDom (FmpzPolyAt st resPtr [1, 0, 1] ⋆
            AcbAt st (resPtr + 24#64) (.ball (RatBall.point 0), .ball (RatBall.point 1)))
            (fun k => dP' k ∨ dE k)) (fun _ h => withDom_sep_intro h) h2'
      have hctx' := qqbarCtxPtrs_pack (m := m2) hcap58 hscrPos hscrFit (by framecalc using hcomb)
      have hConsFull := ArenaState.Conserves.congr (fun k => (hdEq k).symm) (fun _ => Iff.rfl)
        (ArenaState.Conserves.or_right (dE := dE) hCons)
      exact (hQ 1#64 st ar' (fun k =>
        dP' k ∨ dE k) m2 (Or.inr rfl) hwfSt (PoolState.Extends.refl st)
        hwfAr' hExtAr hConsFull).1 rfl (by framecalc using hctx')
  · subst h0; dsimp only; fbranch hok hbad
    · wp_unfold
      have hslot := withDom_mono_pred (P' := FmpzPolySlotCap resPtr alloc)
        (fun _ hb => ⟨n0, ws0, hws0Len, hb⟩)
        (by framecalc using hm1 : (WithDom (FmpzPolyBufAt resPtr n0 ws0) dP ⋆ _) m1)
      have hSlot' := qqbarSlot_withDom_pack (m := m1) (by framecalc using hslot)
      have hctx' := qqbarCtxPtrs_pack (m := m1) hcap58 hscrPos hscrFit (by framecalc using hSlot')
      exact (hQ 0#64 st ar (fun k => dP k ∨ dE k) m1 (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
        hwfAr (ArenaState.Extends.refl ar) (ArenaState.Conserves.congr (fun k => (hdEq k).symm)
          (fun _ => Iff.rfl) (ArenaState.Conserves.refl ar _))).2 rfl (by framecalc using hctx')
    · exact absurd hbad (by decide)

/-! ## 27–30. `qqbar_set`, `qqbar_set_si`, `qqbar_set_fmpz`, `qqbar_set_fmpq` -/

theorem qqbar_set_wp (Γ : Env)
    (hPolySet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec) :
    ∀ xs m Q X, qqbarSetFullSpec xs m Q X → Func.wp Γ qqbar_set.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, zx, dRes, dX, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_set, qqbar_set_body]
  fbranch heq hne
  · subst heq
    unfold QqbarUnaryDomPre at hm; simp only [↓reduceIte] at hm
    exact (hQ 1#64 st ar dRes m (Or.inr rfl) hwfSt (PoolState.Extends.refl st) hwfAr
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)).1 rfl
      (by unfold QqbarUnaryDomPost QqbarUnaryDomRest; simp only [↓reduceIte]; framecalc using hm)
  · unfold QqbarUnaryDomPre at hm; simp only [hne, ↓reduceIte] at hm
    obtain ⟨hcap58, hscrPos, hscrFit, hu⟩ := qqbarCtxPtrs_unpack
      (by framecalc using hm :
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
    obtain ⟨allocR, dPR, dER, hdResEq, h1⟩ := qqbarSlot_withDom_unpack
      (by framecalc using hu : (WithDom (QqbarSlot resPtr) dRes ⋆ _) m)
    obtain ⟨enc, allocX, dPX, dEX, hPxNe, hPxRoot, hPxCon, hPxUniq, hdXEq, h2⟩ :=
      qqbarIsoAt_withDom_unpack (by framecalc using h1 :
        (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m)
    wp_unfold; refine ⟨polyPtr, loadVal_cell64 (by framecalc using h2),
      arenaPtr, loadVal_cell64 (by framecalc using h2), ?_⟩
    refine wp_call_spec hPolySet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ar, Px, allocR, allocX, dPR, dPX, _, hwfSt, hwfAr,
      by unfold FmpzPolyUnaryCapPre; simp only [hne, ↓reduceIte]; framecalc using h2,
      fun rc ar' allocR' dPR' m1 _ hwfAr' hExtAr hCons _ =>
        ⟨fun h1' hm1 => ?_, fun h0 hm1 => ?_⟩⟩
    · subst h1'; unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm1
      simp only [hne, ↓reduceIte] at hm1
      dsimp only; fbranch hbad hok
      · exact absurd hbad (by decide)
      · wp_unfold
        have h1a :=
          withDom_elim (by framecalc using hm1 : (WithDom (AcbSlot (resPtr + 24#64)) dER ⋆ _) m1)
        have h1b :=
          withDom_elim (by framecalc using h1a : (WithDom (AcbAt st (xPtr + 24#64) enc) dEX ⋆ _) m1)
        refine wp_call_spec (hAcbSet.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
        refine ⟨st, enc, _, hwfSt, by framecalc using h1b, fun m2 hm2 => ?_⟩
        dsimp only; wp_unfold
        have hResE := q_withDom_acbSlot_to_at'
          (by framecalc using hm1 : (WithDom (AcbSlot (resPtr + 24#64)) dER ⋆ _) m1)
          (by framecalc using hm2 : (AcbAt st (resPtr + 24#64) enc ⋆ _) m2)
        have hXE := q_withDom_acbSlot_to_at'
          (q_withDom_acbSlot_of_at (by framecalc using hm1 :
            (WithDom (AcbAt st (xPtr + 24#64) enc) dEX ⋆ _) m1))
          (by framecalc using hResE : (AcbAt st (xPtr + 24#64) enc ⋆ _) m2)
        have hResIso := qqbarIsoAt_withDom_pack (m := m2) hPxNe hPxRoot hPxCon hPxUniq
          (by framecalc using hXE)
        have hXIso := qqbarIsoAt_withDom_pack (m := m2) hPxNe hPxRoot hPxCon hPxUniq
          (by framecalc using hResIso)
        rw [withDom_congr (fun k => (hdXEq k).symm)] at hXIso
        have hctx' := qqbarCtxPtrs_pack (m := m2) hcap58 hscrPos hscrFit (by framecalc using hXIso)
        have hConsFull := ArenaState.Conserves.congr (fun k => (hdResEq k).symm) (fun _ => Iff.rfl)
          (ArenaState.Conserves.or_right (dE := dER) hCons)
        exact (hQ 1#64 st ar' (fun k => dPR' k ∨ dER k) m2 (Or.inr rfl) hwfSt
          (PoolState.Extends.refl st) hwfAr' hExtAr hConsFull).1 rfl
          (by unfold QqbarUnaryDomPost QqbarUnaryDomRest; simp only [hne,
            ↓reduceIte]; framecalc using hctx')
    · subst h0; unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm1
      simp only [hne, ↓reduceIte] at hm1
      dsimp only; fbranch hok hbad
      · wp_unfold
        have hResSlot := qqbarSlot_withDom_pack (m := m1) (by framecalc using hm1)
        have hXIso := qqbarIsoAt_withDom_pack (m := m1) hPxNe hPxRoot hPxCon hPxUniq
          (by framecalc using hResSlot)
        rw [withDom_congr (fun k => (hdXEq k).symm)] at hXIso
        have hctx' := qqbarCtxPtrs_pack (m := m1) hcap58 hscrPos hscrFit (by framecalc using hXIso)
        have hConsFull := ArenaState.Conserves.congr (fun k => (hdResEq k).symm) (fun _ => Iff.rfl)
          (ArenaState.Conserves.or_right (dE := dER) hCons)
        exact (hQ 0#64 st ar' (fun k => dPR' k ∨ dER k) m1 (Or.inl rfl) hwfSt
          (PoolState.Extends.refl st) hwfAr' hExtAr hConsFull).2 rfl
          (by unfold QqbarUnaryDomFail QqbarUnaryDomRest; simp only [hne,
            ↓reduceIte]; framecalc using hctx')
      · exact absurd rfl hbad

theorem qqbar_set_si_wp (Γ : Env)
    (hBiFromI64 : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hSetLin : Γ.Has "qqbar_set_lin_poly" qqbarSetLinPolySpec)
    (hAcbSetSi : Γ.Has "acb_set_si" acbSetSiFullSpec) :
    ∀ xs m Q X, qqbarSetSiFullSpec xs m Q X → Func.wp Γ qqbar_set_si.body xs m Q X := by
  rintro ⟨ctx, resPtr, v, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, dRes, R, hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_set_si, qqbar_set_si_body]
  obtain ⟨hcap58, hscrPos, hscrFit, hu⟩ := qqbarCtxPtrs_unpack
    (by framecalc using hm :
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  obtain ⟨alloc, dP, dE, hdEq, hslotU⟩ := qqbarSlot_withDom_unpack
    (by framecalc using hu : (WithDom (QqbarSlot resPtr) dRes ⋆ _) m)
  wp_unfold; refine ⟨polyPtr, loadVal_cell64 (by framecalc using hslotU),
    poolPtr, loadVal_cell64 (by framecalc using hslotU), ?_⟩
  refine wp_call_spec hBiFromI64 ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hwfSt, by framecalc using hslotU, fun h st1 m1 hwf1 hExt1 hRes hm1 => ?_⟩
  dsimp only
  fjoin_vars (inv := fun nh mN =>
    ∃ stN : PoolState, stN.Wf ∧ st.Extends stN ∧
      (nh ≠ 0#64 → BigInt.Denotes stN nh (-v.toInt)) ∧
      (cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr stN ⋆
       FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆
       WithDom (FmpzPolySlotCap resPtr alloc) dP ⋆ WithDom (AcbSlot (resPtr + 24#64)) dE ⋆ R) mN)
  · rintro ⟨st2, hwf2, hExt12, hDenNegF, hm2⟩
    fbranch hoomN hokN
    · have hSlot' := qqbarSlot_withDom_pack (m := mN) (by framecalc using hm2)
      rw [withDom_congr (fun k => (hdEq k).symm)] at hSlot'
      have hctx' := qqbarCtxPtrs_pack (m := mN) hcap58 hscrPos hscrFit (by framecalc using hSlot')
      exact (hQ 0#64 st2 ar dRes mN (Or.inl rfl) hwf2 hExt12 hwfAr
        (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)).2 rfl
          (by framecalc using hctx')
    · have hDenNeg := hDenNegF hokN
      wp_unfold; refine ⟨polyPtr, loadVal_cell64 (by framecalc using hm2),
        arenaPtr, loadVal_cell64 (by framecalc using hm2), ?_⟩
      refine wp_call_spec hSetLin ?_; dsimp only [vals, Arg.val]
      refine ⟨st2, ar, -v.toInt, 1, alloc, dP, _, hwf2, hwfAr, hDenNeg, BigInt.Denotes.one st2,
        by decide, by framecalc using hm2,
        fun rcL ar' alloc' dP' m3 _ hwfAr' hExtAr hCons _ =>
          ⟨fun h1 hm3 => ?_, fun h0 hm3 => ?_⟩⟩
      · subst h1; dsimp only; fbranch hbad hokA
        · exact absurd hbad (by decide)
        · wp_unfold; refine ⟨arbPtr, loadVal_cell64 (by framecalc using hm3),
            poolPtr, loadVal_cell64 (by framecalc using hm3), ?_⟩
          have h3a :=
            withDom_elim (by framecalc using hm3 : (WithDom (AcbSlot (resPtr + 24#64)) dE ⋆ _) m3)
          refine wp_call_spec hAcbSetSi ?_; dsimp only [vals, Arg.val]
          refine ⟨st2, _, hwf2, by framecalc using h3a,
            fun rcA st3 m4 _ hwf3 hExt3 => ⟨fun h1' hm4 => ?_, fun h0' hm4 => ?_⟩⟩
          · subst h1'; dsimp only; wp_unfold
            have hExt13 := PoolState.Extends.trans hExt12 hExt3
            have hAcbDom := q_withDom_acbSlot_to_at'
              (by framecalc using hm3 : (WithDom (AcbSlot (resPtr + 24#64)) dE ⋆ _) m3)
              (by framecalc using hm4 : (AcbAt st3 (resPtr + 24#64) _ ⋆ _) m4)
            have hAcbDom' :=
              sep_mono (P' := WithDom (FmpzPolyAtCap st3 resPtr [-v.toInt, 1] alloc') dP')
              (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt3 h)
              (by framecalc using hAcbDom :
                (WithDom (FmpzPolyAtCap st2 resPtr [-v.toInt, 1] alloc') dP' ⋆ _) m4)
            have hIso := qqbarIsoAt_withDom_pack (m := m4) (P := [-v.toInt, 1])
              (z := (CReal.ofRat (v.toInt : Rat), 0))
              (enc := (.ball (RatBall.point (v.toInt : Rat)), .ball (RatBall.point 0))) (by simp)
              (by rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_linear_iff (by decide)]
                  rw [show -((-v.toInt : Int) : Rat) / ((1 : Int) : Rat) = (v.toInt : Rat) by
                    rw [Rat.intCast_neg]; grind])
              (AcbVal.contains_point (v.toInt : Rat))
              (fun w _ hpw => by
                rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_linear_iff (by decide)] at hpw
                rw [hpw, show -((-v.toInt : Int) : Rat) / ((1 : Int) : Rat) = (v.toInt : Rat) by
                  rw [Rat.intCast_neg]; grind])
              (by framecalc using hAcbDom')
            have hctx' :=
              qqbarCtxPtrs_pack (m := m4) hcap58 hscrPos hscrFit (by framecalc using hIso)
            have hConsFull := ArenaState.Conserves.congr (fun k => (hdEq k).symm)
              (fun _ => Iff.rfl) (ArenaState.Conserves.or_right (dE := dE) hCons)
            exact (hQ 1#64 st3 ar' (fun k => dP' k ∨ dE k) m4 (Or.inr rfl) hwf3 hExt13 hwfAr'
              hExtAr hConsFull).1 rfl [-v.toInt, 1] (by framecalc using hctx')
          · subst h0'; dsimp only; wp_unfold
            have hExt13 := PoolState.Extends.trans hExt12 hExt3
            have hSlot' := qqbarSlot_withDom_pack (m := m4)
              (by have hP := withDom_mono_pred (P' := FmpzPolySlotCap resPtr alloc')
                    (fun _ h => fmpzPolyAtCap_to_slotCap h)
                    (by framecalc using hm4 : (WithDom (FmpzPolyAtCap st2 resPtr _ _) dP' ⋆ _) m4)
                  have hE := q_withDom_acbSlot_of_slot
                    (by framecalc using hm3 : (WithDom (AcbSlot (resPtr + 24#64)) dE ⋆ _) m3)
                    (by framecalc using hP : (AcbSlot (resPtr + 24#64) ⋆ _) m4)
                  framecalc using hE)
            have hctx' :=
              qqbarCtxPtrs_pack (m := m4) hcap58 hscrPos hscrFit (by framecalc using hSlot')
            have hConsFull := ArenaState.Conserves.congr (fun k => (hdEq k).symm)
              (fun _ => Iff.rfl) (ArenaState.Conserves.or_right (dE := dE) hCons)
            exact (hQ 0#64 st3 ar' (fun k => dP' k ∨ dE k) m4 (Or.inl rfl) hwf3 hExt13 hwfAr'
              hExtAr hConsFull).2 rfl (by framecalc using hctx')
      · subst h0; dsimp only; fbranch hokA hbad
        · have hSlot' := qqbarSlot_withDom_pack (m := m3) (by framecalc using hm3)
          have hctx' :=
            qqbarCtxPtrs_pack (m := m3) hcap58 hscrPos hscrFit (by framecalc using hSlot')
          have hConsFull := ArenaState.Conserves.congr (fun k => (hdEq k).symm)
            (fun _ => Iff.rfl) (ArenaState.Conserves.or_right (dE := dE) hCons)
          exact (hQ 0#64 st2 ar' (fun k => dP' k ∨ dE k) m3 (Or.inl rfl) hwf2
            hExt12 hwfAr' hExtAr hConsFull).2 rfl (by framecalc using hctx')
        · exact absurd rfl hbad
  · fbranch hoom hokH
    · exact hJ 0#64 m1 ⟨st1, hwf1, hExt1, fun h => absurd rfl h, by framecalc using hm1⟩
    · rcases hRes with h0 | hDenV
      · exact absurd h0 hokH
      · wp_unfold; refine ⟨polyPtr, loadVal_cell64 (by framecalc using hm1),
          poolPtr, loadVal_cell64 (by framecalc using hm1), ?_⟩
        refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, v.toInt, _, hwf1, hDenV, by framecalc using hm1,
          fun nh st2 m2 hwf2 hExt2 hNegRes hm2 => ?_⟩
        dsimp only; wp_unfold
        exact hJ nh m2 ⟨st2, hwf2, PoolState.Extends.trans hExt1 hExt2, fun hne => by
          rcases hNegRes with h0 | hD; exact absurd h0 hne; exact hD, by framecalc using hm2⟩

theorem qqbar_set_fmpz_wp (Γ : Env)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hSetLin : Γ.Has "qqbar_set_lin_poly" qqbarSetLinPolySpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hArbSetFmpz : Γ.Has "arb_set_fmpz" arbSetFmpzFullSpec) :
    ∀ xs m Q X, qqbarSetFmpzFullSpec xs m Q X → Func.wp Γ qqbar_set_fmpz.body xs m Q X := by
  rintro ⟨ctx, resPtr, zH, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, n, dRes, R,
     hwfSt, hwfAr, hDenN, hm, hQ⟩
  dsimp only [Func.wp, qqbar_set_fmpz, qqbar_set_fmpz_body]
  have hzNe : zH ≠ 0#64 := BigInt.Denotes.ne_zero hDenN
  obtain ⟨hcap58, hscrPos, hscrFit, hu⟩ := qqbarCtxPtrs_unpack
    (by framecalc using hm :
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  obtain ⟨alloc, dP, dE, hdEq, hslotU⟩ := qqbarSlot_withDom_unpack
    (by framecalc using hu : (WithDom (QqbarSlot resPtr) dRes ⋆ _) m)
  fjoin_vars (inv := fun nz mN =>
    ∃ stN : PoolState, stN.Wf ∧ st.Extends stN ∧
      (nz ≠ 0#64 → BigInt.Denotes stN nz (-n)) ∧
      (cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr stN ⋆
       FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆
       WithDom (FmpzPolySlotCap resPtr alloc) dP ⋆ WithDom (AcbSlot (resPtr + 24#64)) dE ⋆ R) mN)
  · rintro ⟨st1, hwf1, hExt1, hDenNegF, hm1⟩
    fbranch hoom hokN
    · have hSlot' := qqbarSlot_withDom_pack (m := mN) (by framecalc using hm1)
      rw [withDom_congr (fun k => (hdEq k).symm)] at hSlot'
      have hctx' := qqbarCtxPtrs_pack (m := mN) hcap58 hscrPos hscrFit (by framecalc using hSlot')
      exact (hQ 0#64 st1 ar dRes mN (Or.inl rfl) hwf1 hExt1 hwfAr (ArenaState.Extends.refl ar)
        (ArenaState.Conserves.refl ar dRes)).2 rfl (by framecalc using hctx')
    · have hDenNeg := hDenNegF hokN
      wp_unfold; refine ⟨polyPtr, loadVal_cell64 (by framecalc using hm1),
        arenaPtr, loadVal_cell64 (by framecalc using hm1), ?_⟩
      refine wp_call_spec hSetLin ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, ar, -n, 1, alloc, dP, _, hwf1, hwfAr, hDenNeg, BigInt.Denotes.one st1,
        by decide, by framecalc using hm1,
        fun rcL ar' alloc' dP' m2 _ hwfAr' hExtAr hCons _ =>
          ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩⟩
      · subst h1; dsimp only; fbranch hbad hokA
        · exact absurd hbad (by decide)
        · have hAcbS := q_acbSlot_unpack (withDom_elim (by framecalc using hm2 :
            (WithDom (AcbSlot (resPtr + 24#64)) dE ⋆ _) m2))
          wp_unfold; refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
          refine ⟨st1, _, hwf1, by
            rw [show resPtr + (64 : BitVec 64) = resPtr + 24#64 + 40#64 by
              rw [BitVec.add_assoc]; rfl]; framecalc using hAcbS,
            fun m3 hm3 => ?_⟩
          wp_unfold
          refine wp_call_spec hArbSetFmpz ?_; dsimp only [vals, Arg.val]
          refine ⟨st1, n, _, hwf1, BigInt.Denotes.mono hExt1 hDenN, by framecalc using hm3,
            fun m4 hm4 => ?_⟩
          dsimp only; wp_unfold
          rw [show resPtr + (64 : BitVec 64) = resPtr + 24#64 + 40#64 by
            rw [BitVec.add_assoc]; rfl] at hm4
          have hAcbA :=
            q_acbAt_pack (by framecalc using hm4 :
              (ArbAt st1 (resPtr + 24#64) _ ⋆ ArbAt st1 (resPtr + 24#64 + 40#64) _ ⋆ _) m4)
          have hAcbDom := q_withDom_acbSlot_to_at'
            (by framecalc using hm2 : (WithDom (AcbSlot (resPtr + 24#64)) dE ⋆ _) m2)
            (by framecalc using hAcbA : (AcbAt st1 (resPtr + 24#64) _ ⋆ _) m4)
          have hIso :=
            qqbarIsoAt_withDom_pack (m := m4) (P := [-n, 1]) (z := (CReal.ofRat (n : Rat), 0))
            (enc := (.ball (RatBall.point (n : Rat)), .ball (RatBall.point 0)))
            (by simp)
            (by rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_linear_iff (by decide)]
                rw [show -((-n : Int) : Rat) / ((1 : Int) : Rat) = (n : Rat) by
                  rw [Rat.intCast_neg]; grind])
            (AcbVal.contains_point (n : Rat))
            (fun w _ hpw => by
              rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_linear_iff (by decide)] at hpw
              rw [hpw, show -((-n : Int) : Rat) / ((1 : Int) : Rat) = (n : Rat) by
                rw [Rat.intCast_neg]; grind])
            (by framecalc using hAcbDom)
          have hctx' := qqbarCtxPtrs_pack (m := m4) hcap58 hscrPos hscrFit (by framecalc using hIso)
          have hConsFull := ArenaState.Conserves.congr (fun k => (hdEq k).symm) (fun _ => Iff.rfl)
            (ArenaState.Conserves.or_right (dE := dE) hCons)
          exact (hQ 1#64 st1 ar' (fun k => dP' k ∨ dE k) m4 (Or.inr rfl) hwf1 hExt1 hwfAr' hExtAr
            hConsFull).1 rfl [-n, 1] (by framecalc using hctx')
      · subst h0; dsimp only; fbranch hokA hbad
        · have hSlot' := qqbarSlot_withDom_pack (m := m2) (by framecalc using hm2)
          have hctx' :=
            qqbarCtxPtrs_pack (m := m2) hcap58 hscrPos hscrFit (by framecalc using hSlot')
          have hConsFull := ArenaState.Conserves.congr (fun k => (hdEq k).symm) (fun _ => Iff.rfl)
            (ArenaState.Conserves.or_right (dE := dE) hCons)
          exact (hQ 0#64 st1 ar' (fun k => dP' k ∨ dE k) m2 (Or.inl rfl) hwf1 hExt1 hwfAr' hExtAr
            hConsFull).2 rfl (by framecalc using hctx')
        · exact absurd rfl hbad
  · fbranch hz0 hzNz
    · exact absurd hz0 hzNe
    · wp_unfold; refine ⟨polyPtr, loadVal_cell64 (by framecalc using hslotU),
        poolPtr, loadVal_cell64 (by framecalc using hslotU), ?_⟩
      refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨st, n, _, hwfSt, hDenN, by framecalc using hslotU,
        fun nz st1 m1 hwf1 hExt1 hNegRes hm1 => ?_⟩
      dsimp only; wp_unfold
      exact hJ nz m1 ⟨st1, hwf1, hExt1, fun hne => by
        rcases hNegRes with h0 | hD; exact absurd h0 hne; exact hD, by framecalc using hm1⟩

theorem qqbar_set_fmpq_wp (Γ : Env)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hSetLin : Γ.Has "qqbar_set_lin_poly" qqbarSetLinPolySpec)
    (hAcbSetFmpq : Γ.Has "acb_set_fmpq" acbSetFmpqFullSpec) :
    ∀ xs m Q X, qqbarSetFmpqFullSpec xs m Q X → Func.wp Γ qqbar_set_fmpq.body xs m Q X := by
  rintro ⟨ctx, resPtr, qPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, q, dRes, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_set_fmpq, qqbar_set_fmpq_body]
  obtain ⟨hcap58, hscrPos, hscrFit, hu⟩ := qqbarCtxPtrs_unpack
    (by framecalc using hm :
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  obtain ⟨alloc, dP, dE, hdEq, hslotU⟩ := qqbarSlot_withDom_unpack
    (by framecalc using hu : (WithDom (QqbarSlot resPtr) dRes ⋆ _) m)
  wp_unfold; refine ⟨arbPtr, loadVal_cell64 (by framecalc using hslotU),
    scrPtr, loadVal_cell64 (by framecalc using hslotU),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hslotU), ?_⟩
  refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit, by framecalc using hslotU,
    fun qn m1 hqnRes => ?_⟩
  dsimp only
  let JoinFmpq : BitVec 64 → Mem 64 → Prop := fun okJ mJ =>
    ∃ (stJ : PoolState) (arJ : ArenaState) (used : Nat) (dResJ : BitVec 64 → Prop),
      (okJ = 0#64 ∨ okJ = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧ arJ.Wf ∧ ar.Extends arJ ∧
      ar.Conserves arJ dRes dResJ ∧ used ≤ scrCap ∧
      (okJ = 1#64 → ∃ P : FmpzPoly,
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ arJ (scrPtr + BitVec.ofNat 64 used)
          (scrCap - used) ⋆
         region scrPtr used ⋆ WithDom (QqbarIsoAt stJ resPtr P (CReal.ofRat q, 0)) dResJ ⋆
         BigRat.AtRat stJ qPtr q ⋆ R) mJ) ∧
      (okJ = 0#64 →
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ arJ (scrPtr + BitVec.ofNat 64 used)
          (scrCap - used) ⋆
         region scrPtr used ⋆ WithDom (QqbarSlot resPtr) dResJ ⋆
         BigRat.AtRat stJ qPtr q ⋆ R) mJ)
  fjoin_vars (inv := fun okJ mJ => JoinFmpq okJ mJ)
  · rintro ⟨stJ, arJ, used, dResJ, h01, hwfJ, hExtJ, hwfArJ, hExtArJ, hConsJ, hleU, h1, h0⟩
    wp_unfold
    rcases h01 with rfl | rfl
    · have hm0 := h0 rfl
      obtain ⟨hok1, hok2, hmR⟩ :=
        q_qqbarCtx_restore_region (m := mJ) hcap58 hscrPos hscrFit hleU (by framecalc using hm0)
      exact ⟨hok1, hok2,
        (hQ 0#64 stJ arJ dResJ _ (Or.inl rfl) hwfJ hExtJ hwfArJ hExtArJ hConsJ).2 rfl
        (by framecalc using hmR)⟩
    · obtain ⟨P, hm1⟩ := h1 rfl
      obtain ⟨hok1, hok2, hmR⟩ :=
        q_qqbarCtx_restore_region (m := mJ) hcap58 hscrPos hscrFit hleU (by framecalc using hm1)
      exact ⟨hok1, hok2,
        (hQ 1#64 stJ arJ dResJ _ (Or.inr rfl) hwfJ hExtJ hwfArJ hExtArJ hConsJ).1 rfl P
        (by framecalc using hmR)⟩
  · fbranch hqnNz hqnZ
    · rcases hqnRes with ⟨h0, _⟩ | ⟨hqnEq, _, h16Le, hm1⟩
      · exact absurd h0 hqnNz
      · have h16Al :
          (((if (16 : BitVec 64).toNat = 0 then 8 else (16 : BitVec 64).toNat) + 7) / 8) * 8 = 16 :=
            by decide
        rw [h16Al] at h16Le hm1
        have hsub1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h16Le
        have hqnSlot := sep_mono (P' := BigRat.Slot scrPtr) (fun _ h => q_region16_to_bigRatSlot h)
          (by framecalc using hm1 : (region scrPtr 16 ⋆ _) m1)
        obtain ⟨hn, hd, hdn, hdd, hqCells⟩ :=
          q_bigRatAtRat_unpack (by framecalc using hqnSlot : (BigRat.AtRat st qPtr q ⋆ _) m1)
        wp_unfold; refine ⟨polyPtr, loadVal_cell64 (by framecalc using hqCells),
          poolPtr, loadVal_cell64 (by framecalc using hqCells),
          hn, loadVal_cell64 (by framecalc using hqCells),
          hd, loadVal_cell64 (by framecalc using hqCells), ?_⟩
        refine wp_call_spec hBrNorm ?_; dsimp only [vals, Arg.val]
        refine ⟨st, q.num, (q.den : Int), _, hwfSt, hdn, hdd, by
          rw [hqnEq]; framecalc using hqnSlot,
          fun rcN st1 m2 _ hwf1 hExt1 => ⟨fun h1 hNorm hm2 => ?_, fun h0 hm2 => ?_⟩⟩
        · subst h1; rw [hqnEq] at hm2; dsimp only; fbranch hnormOk hnormBad
          · let brN := BigRat.mkNorm q.num (q.den : Int) hNorm
            have hbrDenPos : (brN.den : Int) ≠ 0 := by have := brN.den_pos; omega
            have hqnRat : brN.toRat = q := by
              rw [BigRat.toRat_mkNorm, Rat.divInt_eq_div, Rat.intCast_natCast,
                ← Rat.mkRat_eq_div, Rat.mkRat_self]
            have hqEq : brN = BigRat.ofRat q :=
              q_bigRat_eq_of_toRat (by rw [BigRat.toRat_ofRat]; exact hqnRat)
            obtain ⟨qnH, qdH, hqnDen, hqdDen, hqnCells⟩ :=
              q_bigRatAt_unpack (by framecalc using hm2 : (BigRat.At st1 scrPtr brN ⋆ _) m2)
            wp_unfold; refine ⟨polyPtr, loadVal_cell64 (by framecalc using hqnCells),
              poolPtr, loadVal_cell64 (by framecalc using hqnCells),
              qnH, by rw [hqnEq]; exact loadVal_cell64 (by framecalc using hqnCells), ?_⟩
            refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
            refine ⟨st1, brN.num, _, hwf1, hqnDen, by framecalc using hm2,
              fun nnum st2 m3 hwf2 hExt2 hNeg hm3 => ?_⟩
            dsimp only
            refine wp_join_group (fun xs mJ => JoinFmpq xs.1 mJ)
              (fun _ xs mJ hI => by wp_unfold; exact hJ xs.1 mJ hI) (fun Jf2 hJf2 => ?_)
            fbranch hokN hoom
            · rcases hNeg with h0' | hDenNeg
              · exact absurd h0' hokN
              · have hqn3 :=
                  sep_mono (P' := BigRat.At st2 scrPtr brN) (fun _ h => BigRat.At.mono hExt2 h)
                  (by framecalc using hm3 : (BigRat.At st1 scrPtr brN ⋆ _) m3)
                obtain ⟨_, qdH3, _, hqdDen3, hqnC3⟩ :=
                  q_bigRatAt_unpack (by framecalc using hqn3 : (BigRat.At st2 scrPtr brN ⋆ _) m3)
                wp_unfold; refine ⟨polyPtr, loadVal_cell64 (by framecalc using hqnC3),
                  arenaPtr, loadVal_cell64 (by framecalc using hqnC3),
                  qdH3, by rw [hqnEq]; exact loadVal_cell64 (by framecalc using hqnC3), ?_⟩
                refine wp_call_spec hSetLin ?_; dsimp only [vals, Arg.val]
                refine ⟨st2, ar, -brN.num, (brN.den : Int), alloc, dP, _, hwf2, hwfAr, hDenNeg,
                  hqdDen3, hbrDenPos, by framecalc using hqn3,
                  fun rcL ar' alloc' dP' m4 _ hwfAr' hExtAr hCons _ =>
                    ⟨fun h1' hm4 => ?_, fun h0' hm4 => ?_⟩⟩
                · subst h1'; dsimp only; fbranch hlinOk hlinBad
                  · have hqnRat4 := sep_mono (P' := BigRat.AtRat st2 scrPtr q)
                      (fun _ h => by unfold BigRat.AtRat; rwa [← hqEq])
                      (by framecalc using hm4 : (BigRat.At st2 scrPtr brN ⋆ _) m4)
                    wp_unfold; refine wp_call_spec hAcbSetFmpq ?_; dsimp only [vals, Arg.val]
                    refine ⟨poolPtr, scrPtr + 16#64, scrCap - 16, st2, q, _, hwf2, hsub1.1,
                      hsub1.2.1,
                      hsub1.2.2, by
                        rw [hqnEq]
                        have h := withDom_elim (by framecalc using hqnRat4 :
                          (WithDom (AcbSlot (resPtr + 24#64)) dE ⋆ _) m4)
                        unfold AcbCtxPtrs; framecalc using h,
                      fun rcF st3 vres m5 _ hwf3 hExt3 =>
                        ⟨fun h1'' hcon _ hm5 => ?_, fun h0'' hm5 => ?_⟩⟩
                    · subst h1''; rw [hqnEq] at hm5; dsimp only; wp_unfold
                      have hreg16 :=
                        q_bigRatAtRat_to_region16_sep (by framecalc using hm5 :
                          (BigRat.AtRat st3 scrPtr q ⋆ _) m5)
                      have hqDiv : -((-brN.num : Int) : Rat) / ((brN.den : Int) : Rat) = q := by
                        rw [Rat.intCast_neg, Rat.neg_neg, Rat.intCast_natCast, ← hqnRat]
                        change (brN.toRat.num : Rat) / (brN.toRat.den : Rat) = brN.toRat
                        rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
                      have hAcbDom := q_withDom_acbSlot_to_at'
                        (by framecalc using hm4 : (WithDom (AcbSlot (resPtr + 24#64)) dE ⋆ _) m4)
                        (by framecalc using hreg16 : (AcbAt st3 (resPtr + 24#64) vres ⋆ _) m5)
                      have hAcbDom' :=
                        sep_mono (P' :=
                          WithDom (FmpzPolyAtCap st3 resPtr [-brN.num, (brN.den : Int)] alloc') dP')
                        (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt3 h)
                        (by framecalc using hAcbDom :
                          (WithDom (FmpzPolyAtCap st2 resPtr [-brN.num,
                            (brN.den : Int)] alloc') dP' ⋆ _) m5)
                      have hIso :=
                        qqbarIsoAt_withDom_pack (m := m5) (P := [-brN.num, (brN.den : Int)])
                        (z := (CReal.ofRat q, 0)) (by simp)
                        (by rw [evalZPolyC_eq_evalZPolyComplex,
                          evalZPolyComplex_linear_iff hbrDenPos, hqDiv])
                        hcon (fun w _ hpw => by
                          rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_linear_iff hbrDenPos,
                            hqDiv] at hpw; exact hpw)
                        (by framecalc using hAcbDom')
                      have hExt13 :=
                        PoolState.Extends.trans hExt1 (PoolState.Extends.trans hExt2 hExt3)
                      have hqAt :=
                        sep_mono (P' := BigRat.AtRat st3 qPtr q) (fun _ h =>
                          BigRat.AtRat.mono hExt13 h)
                        (by framecalc using hIso : (BigRat.AtRat st qPtr q ⋆ _) m5)
                      have hctx := qqbarCtxPtrs_pack (m := m5) hsub1.1 hsub1.2.1 hsub1.2.2
                        (by unfold AcbCtxPtrs at hqAt; framecalc using hqAt)
                      exact hJf2 (1#64, ()) m5 ⟨st3, ar', 16, fun k =>
                        dP' k ∨ dE k, Or.inr rfl, hwf3, hExt13,
                        hwfAr', hExtAr, ArenaState.Conserves.congr (fun k =>
                          (hdEq k).symm) (fun _ =>
                            Iff.rfl) (ArenaState.Conserves.or_right (dE := dE) hCons),
                        h16Le, fun _ =>
                          ⟨[-brN.num, (brN.den : Int)], by framecalc using hctx⟩, fun h =>
                            absurd h (by decide)⟩
                    · subst h0''; rw [hqnEq] at hm5; dsimp only; wp_unfold
                      have hreg16 :=
                        q_bigRatAtRat_to_region16_sep (by framecalc using hm5 :
                          (BigRat.AtRat st3 scrPtr q ⋆ _) m5)
                      have hP :=
                        withDom_mono_pred (P' := FmpzPolySlotCap resPtr alloc') (fun _ h =>
                          fmpzPolyAtCap_to_slotCap h)
                        (by framecalc using hreg16 :
                          (WithDom (FmpzPolyAtCap st2 resPtr _ _) dP' ⋆ _) m5)
                      have hExt13 :=
                        PoolState.Extends.trans hExt1 (PoolState.Extends.trans hExt2 hExt3)
                      have hqAt :=
                        sep_mono (P' := BigRat.AtRat st3 qPtr q) (fun _ h =>
                          BigRat.AtRat.mono hExt13 h)
                        (by framecalc using hP : (BigRat.AtRat st qPtr q ⋆ _) m5)
                      have hSlot' := qqbarSlot_withDom_pack (m := m5) (by
                        have hE :=
                          q_withDom_acbSlot_of_slot (by framecalc using hm4 :
                            (WithDom (AcbSlot (resPtr + 24#64)) dE ⋆ _) m4)
                          (by framecalc using hqAt : (AcbSlot (resPtr + 24#64) ⋆ _) m5)
                        framecalc using hE)
                      have hctx := qqbarCtxPtrs_pack (m := m5) hsub1.1 hsub1.2.1 hsub1.2.2
                        (by unfold AcbCtxPtrs at hSlot'; framecalc using hSlot')
                      exact hJf2 (0#64, ()) m5 ⟨st3, ar', 16, fun k =>
                        dP' k ∨ dE k, Or.inl rfl, hwf3, hExt13,
                        hwfAr', hExtAr, ArenaState.Conserves.congr (fun k =>
                          (hdEq k).symm) (fun _ =>
                            Iff.rfl) (ArenaState.Conserves.or_right (dE := dE) hCons),
                        h16Le, fun h => absurd h (by decide), fun _ => by framecalc using hctx⟩
                  · exact absurd hlinBad (by decide)
                · subst h0'; dsimp only; fbranch hlinOk hlinBad
                  · exact absurd hlinOk (by decide)
                  · have hreg16 :=
                      q_bigRatAtRat_to_region16_sep (sep_mono (P' := BigRat.AtRat st2 scrPtr q)
                      (fun _ h => by unfold BigRat.AtRat; rwa [← hqEq])
                      (by framecalc using hm4 : (BigRat.At st2 scrPtr brN ⋆ _) m4))
                    have hqAt := sep_mono (P' := BigRat.AtRat st2 qPtr q)
                      (fun _ h => BigRat.AtRat.mono (PoolState.Extends.trans hExt1 hExt2) h)
                      (by framecalc using hreg16 : (BigRat.AtRat st qPtr q ⋆ _) m4)
                    have hSlot' := qqbarSlot_withDom_pack (m := m4) (by framecalc using hqAt)
                    have hctx :=
                      qqbarCtxPtrs_pack (m :=
                        m4) hsub1.1 hsub1.2.1 hsub1.2.2 (by framecalc using hSlot')
                    exact hJf2 (0#64, ()) m4 ⟨st2, ar', 16, fun k => dP' k ∨ dE k, Or.inl rfl, hwf2,
                      PoolState.Extends.trans hExt1 hExt2, hwfAr', hExtAr,
                      ArenaState.Conserves.congr (fun k => (hdEq k).symm) (fun _ =>
                        Iff.rfl) (ArenaState.Conserves.or_right (dE := dE) hCons),
                      h16Le, fun h => absurd h (by decide), fun _ => by framecalc using hctx⟩
            · have hreg16 :=
                q_bigRatAtRat_to_region16_sep (sep_mono (P' := BigRat.AtRat st2 scrPtr q)
                (fun _ h => by unfold BigRat.AtRat; rw [← hqEq]; exact BigRat.At.mono hExt2 h)
                (by framecalc using hm3 : (BigRat.At st1 scrPtr brN ⋆ _) m3))
              have hqAt := sep_mono (P' := BigRat.AtRat st2 qPtr q)
                (fun _ h => BigRat.AtRat.mono (PoolState.Extends.trans hExt1 hExt2) h)
                (by framecalc using hreg16 : (BigRat.AtRat st qPtr q ⋆ _) m3)
              have hSlot' := qqbarSlot_withDom_pack (m := m3) (by framecalc using hqAt)
              rw [withDom_congr (fun k => (hdEq k).symm)] at hSlot'
              have hctx :=
                qqbarCtxPtrs_pack (m := m3) hsub1.1 hsub1.2.1 hsub1.2.2 (by framecalc using hSlot')
              exact hJf2 (0#64, ()) m3 ⟨st2, ar, 16, dRes, Or.inl rfl, hwf2,
                PoolState.Extends.trans hExt1 hExt2,
                hwfAr, ArenaState.Extends.refl ar, ArenaState.Conserves.refl ar dRes, h16Le,
                fun h => absurd h (by decide), fun _ => by framecalc using hctx⟩
          · exact absurd hnormBad (by decide)
        · subst h0; rw [hqnEq] at hm2; dsimp only; fbranch hnormOk hnormBad
          · exact absurd hnormOk (by decide)
          · have hreg16 := sep_mono (P' := region scrPtr 16) (fun _ h => q_bigRatSlot_to_region16 h)
              (by framecalc using hm2 : (BigRat.Slot scrPtr ⋆ _) m2)
            have hqAt :=
              sep_mono (P' := BigRat.AtRat st1 qPtr q) (fun _ h => BigRat.AtRat.mono hExt1 h)
              (by framecalc using hreg16 : (BigRat.AtRat st qPtr q ⋆ _) m2)
            have hSlot' := qqbarSlot_withDom_pack (m := m2) (by framecalc using hqAt)
            rw [withDom_congr (fun k => (hdEq k).symm)] at hSlot'
            have hctx :=
              qqbarCtxPtrs_pack (m := m2) hsub1.1 hsub1.2.1 hsub1.2.2 (by framecalc using hSlot')
            exact hJ 0#64 m2 ⟨st1, ar, 16, dRes, Or.inl rfl, hwf1, hExt1, hwfAr,
              ArenaState.Extends.refl ar, ArenaState.Conserves.refl ar dRes, h16Le,
              fun h => absurd h (by decide), fun _ => by framecalc using hctx⟩
    · rcases hqnRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
      · have hSlot' := qqbarSlot_withDom_pack (m := m1) (by framecalc using hm1)
        rw [withDom_congr (fun k => (hdEq k).symm)] at hSlot'
        have hctx := qqbarCtxPtrs_pack (m := m1) hcap58 hscrPos hscrFit (by framecalc using hSlot')
        exact hJ 0#64 m1 ⟨st, ar, 0, dRes, Or.inl rfl, hwfSt, PoolState.Extends.refl st, hwfAr,
          ArenaState.Extends.refl ar, ArenaState.Conserves.refl ar dRes, Nat.zero_le _,
          fun h => absurd h (by decide), fun _ => by
            rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero, region_zero]
            framecalc using hctx⟩
      · exact absurd hqnZ hne

/-! ## 31–40. Predicates, Getters, `qqbar_poly_cert_real`, & `qqbar_is_real` -/

theorem qqbar_degree_wp (Γ : Env) :
    ∀ xs m Q X, qqbarDegreeSpec xs m Q X → Func.wp Γ qqbar_degree.body xs m Q X := by
  rintro ⟨xPtr, ⟨⟩⟩ m Q X ⟨st, Px, zx, R, hm, hQ⟩
  obtain ⟨_, hne, _, _, _, hu⟩ :=
    qqbarIsoAt_unpack (by framecalc using hm : (QqbarIsoAt st xPtr Px zx ⋆ _) m)
  obtain ⟨_, _, _, _, _, _, hlt, _, _, hldLen, _, _⟩ :=
    fmpzPolyAt_reads (m := m) (by framecalc using hu : (FmpzPolyAt st xPtr Px ⋆ _) m)
  have hpos : 0 < Px.length := by cases Px with | nil => exact absurd rfl hne | cons _ _ => simp
  dsimp only [Func.wp, qqbar_degree, qqbar_degree_body]
  fjoin_vars (inv := fun rc mJ => m = mJ ∧ rc = BitVec.ofNat 64 (Px.length - 1))
  · rintro ⟨rfl, rfl⟩; wp_unfold; exact hQ
  · wp_unfold; refine ⟨BitVec.ofNat 64 Px.length, hldLen, ?_⟩
    fbranch hgt hle
    · have hsub : BitVec.ofNat 64 Px.length - 1#64 = BitVec.ofNat 64 (Px.length - 1) := by
        apply BitVec.eq_of_toNat_eq
        have h1Le : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 Px.length := by
          rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        have hlt1 : Px.length < 2 ^ 64 := by omega
        have hlt2 : Px.length - 1 < 2 ^ 64 := by omega
        rw [BitVec.toNat_sub_of_le h1Le]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
      refine ⟨BitVec.ofNat 64 Px.length, hldLen,
        hJ (BitVec.ofNat 64 Px.length - 1#64) m ⟨rfl, hsub⟩⟩
    · have h0 : Px.length = 0 := by
        have hle' := hle
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hle'
        exact Nat.eq_zero_of_le_zero hle'
      omega

theorem qqbar_is_rational_wp (Γ : Env) :
    ∀ xs m Q X, qqbarIsRationalSpec xs m Q X → Func.wp Γ qqbar_is_rational.body xs m Q X := by
  rintro ⟨xPtr, ⟨⟩⟩ m Q X ⟨st, Px, zx, R, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hu⟩ :=
    qqbarIsoAt_unpack (by framecalc using hm : (QqbarIsoAt st xPtr Px zx ⋆ _) m)
  obtain ⟨_, _, _, _, _, _, hlt, _, _, hldLen, _, _⟩ :=
    fmpzPolyAt_reads (m := m) (by framecalc using hu : (FmpzPolyAt st xPtr Px ⋆ _) m)
  dsimp only [Func.wp, qqbar_is_rational, qqbar_is_rational_body]
  fjoin_vars (inv := fun rc mJ => m = mJ ∧ rc = if Px.length = 2 then 1#64 else 0#64)
  · rintro ⟨rfl, rfl⟩; wp_unfold; exact hQ
  · wp_unfold; refine ⟨BitVec.ofNat 64 Px.length, hldLen, ?_⟩
    fbranch heq hne
    · have h2 : Px.length = 2 := by
        have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
      exact hJ 1#64 m ⟨rfl, by simp [h2]⟩
    · have hne2 : Px.length ≠ 2 := fun h => hne (by simp [h])
      exact hJ 0#64 m ⟨rfl, by simp [hne2]⟩

theorem qqbar_is_zero_wp (Γ : Env) :
    ∀ xs m Q X, qqbarIsZeroSpec xs m Q X → Func.wp Γ qqbar_is_zero.body xs m Q X := by
  rintro ⟨xPtr, ⟨⟩⟩ m Q X ⟨st, Px, zx, R, hm, hQ⟩
  obtain ⟨_, _, hroot, _, _, hu⟩ :=
    qqbarIsoAt_unpack (by framecalc using hm : (QqbarIsoAt st xPtr Px zx ⋆ _) m)
  obtain ⟨cPtr, hs, _, hnorm, hhsLen, _, hlt, hden, hldC, hldLen, _, hldE⟩ :=
    fmpzPolyAt_reads (m := m) (by framecalc using hu : (FmpzPolyAt st xPtr Px ⋆ _) m)
  dsimp only [Func.wp, qqbar_is_zero, qqbar_is_zero_body]
  fjoin_vars (inv := fun rc mJ => m = mJ ∧ (rc = 0#64 ∨ rc = 1#64) ∧ (rc = 1#64 → zx = (0, 0)))
  · rintro ⟨rfl, h01, h1⟩; wp_unfold; exact hQ _ h01 h1
  · wp_unfold; refine ⟨BitVec.ofNat 64 Px.length, hldLen, ?_⟩
    fbranch h2 hne2
    · have hlen2 : Px.length = 2 := by
        have := congrArg BitVec.toNat h2
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
      have hhs2 : hs.length = 2 := hhsLen.trans hlen2
      rcases Px with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;> simp at hlen2
      have h0 := hldE 0 (by omega)
      rw [show (0 : BitVec 64) * 8 = BitVec.ofNat 64 (8 * 0) by decide]
      refine ⟨cPtr, hldC, hs[0]'(by omega), h0, ?_⟩
      fbranch hc0z hc0nz
      · refine hJ 1#64 m ⟨rfl, Or.inr rfl, fun _ => ?_⟩
        have hc1Nz : c1 ≠ 0 := by have :=
          zPolyIsNormal_last_ne_zero hnorm (by simp); simpa using this
        have hc0Val : c0 = 0 := by
          have hd0 := BigIntListDenotes.getElem hden 0 (by omega) (by omega)
          rw [hc0z] at hd0
          exact q_denotes_inline_eq (k := 0) (by unfold isInlineInt; omega)
            (by rw [encodeInline_zero]; exact hd0)
        rw [evalZPolyC_eq_evalZPolyComplex, hc0Val, evalZPolyComplex_linear_iff hc1Nz] at hroot
        rw [hroot, show -((0 : Int) : Rat) / (c1 : Rat) = 0 by grind]; rfl
      · exact hJ 0#64 m ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩
    · exact hJ 0#64 m ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩

theorem qqbar_is_one_wp (Γ : Env) :
    ∀ xs m Q X, qqbarIsOneSpec xs m Q X → Func.wp Γ qqbar_is_one.body xs m Q X := by
  rintro ⟨xPtr, ⟨⟩⟩ m Q X ⟨st, Px, zx, R, hm, hQ⟩
  obtain ⟨_, _, hroot, _, _, hu⟩ :=
    qqbarIsoAt_unpack (by framecalc using hm : (QqbarIsoAt st xPtr Px zx ⋆ _) m)
  obtain ⟨cPtr, hs, _, hnorm, hhsLen, _, hlt, hden, hldC, hldLen, _, hldE⟩ :=
    fmpzPolyAt_reads (m := m) (by framecalc using hu : (FmpzPolyAt st xPtr Px ⋆ _) m)
  dsimp only [Func.wp, qqbar_is_one, qqbar_is_one_body]
  fjoin_vars (inv := fun rc mJ => m = mJ ∧ (rc = 0#64 ∨ rc = 1#64) ∧ (rc = 1#64 → zx = (1, 0)))
  · rintro ⟨rfl, h01, h1⟩; wp_unfold; exact hQ _ h01 h1
  · wp_unfold; refine ⟨BitVec.ofNat 64 Px.length, hldLen, ?_⟩
    fbranch h2 hne2
    · have hlen2 : Px.length = 2 := by
        have := congrArg BitVec.toNat h2
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
      have hhs2 : hs.length = 2 := hhsLen.trans hlen2
      rcases Px with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;> simp at hlen2
      rw [show (0 : BitVec 64) * 8 = BitVec.ofNat 64 (8 * 0) by decide]
      refine ⟨cPtr, hldC, hs[0]'(by omega), hldE 0 (by omega), ?_⟩
      fbranch hc0 hc0ne
      · rw [show (1 : BitVec 64) * 8 = BitVec.ofNat 64 (8 * 1) by decide]
        refine ⟨cPtr, hldC, hs[1]'(by omega), hldE 1 (by omega), ?_⟩
        fbranch hc1 hc1ne
        · refine hJ 1#64 m ⟨rfl, Or.inr rfl, fun _ => ?_⟩
          have h0 := BigIntListDenotes.getElem hden 0 (by omega) (by omega)
          have h1 := BigIntListDenotes.getElem hden 1 (by omega) (by omega)
          rw [hc0] at h0; rw [hc1] at h1
          have hEncNeg1 : encodeInline (-1) = 0xffffffffffffffff#64 := by decide
          have hc0V : c0 = -1 := q_denotes_inline_eq (k := -1) (by unfold isInlineInt; omega)
            (by rw [hEncNeg1]; exact h0)
          have hc1V : c1 = 1 := q_denotes_inline_eq (k := 1) (by unfold isInlineInt; omega)
            (by rw [encodeInline_one]; exact h1)
          rw [evalZPolyC_eq_evalZPolyComplex, hc0V, hc1V,
            evalZPolyComplex_linear_iff (by decide)] at hroot
          rw [hroot, show -((-1 : Int) : Rat) / ((1 : Int) : Rat) = 1 by grind]; rfl
        · exact hJ 0#64 m ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩
      · exact hJ 0#64 m ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩
    · exact hJ 0#64 m ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩

theorem qqbar_get_fmpq_wp (Γ : Env)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec) :
    ∀ xs m Q X, qqbarGetFmpqFullSpec xs m Q X → Func.wp Γ qqbar_get_fmpq.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, zx, dX, R,
     hwfSt, hwfAr, hm, hQ⟩
  obtain ⟨enc, allocX, dPX, dEX, _, hroot, hcon, huniq, hdXEq, hu⟩ :=
    qqbarIsoAt_withDom_unpack (by framecalc using hm :
      (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m)
  obtain ⟨cPtr, hs, _, hnorm, hhsLen, _, hlt, hden, hldC, hldLen, _, hldE⟩ :=
    fmpzPolyAtCap_reads (m := m) (by
      have h1 :=
        withDom_elim (by framecalc using hu : (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆ _) m)
      framecalc using h1 : (FmpzPolyAtCap st xPtr Px allocX ⋆ _) m)
  dsimp only [Func.wp, qqbar_get_fmpq, qqbar_get_fmpq_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 Px.length, hldLen, ?_⟩
  fbranch hne2 h2
  · exact (hQ 0#64 st m (Or.inl rfl) hwfSt (PoolState.Extends.refl st)).2 rfl hm
  · have hlen2 : Px.length = 2 := by
      have := congrArg BitVec.toNat h2
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
    have hhs2 : hs.length = 2 := hhsLen.trans hlen2
    rcases Px with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;> simp at hlen2
    have hc1Nz : c1 ≠ 0 := by have := zPolyIsNormal_last_ne_zero hnorm (by simp); simpa using this
    obtain ⟨hcap58, hscrPos, hscrFit, hctxU⟩ := qqbarCtxPtrs_unpack
      (by framecalc using hm :
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
    rw [show (0 : BitVec 64) * 8 = BitVec.ofNat 64 (8 * 0) by decide]
    refine ⟨polyPtr, loadVal_cell64 (by framecalc using hctxU),
      poolPtr, loadVal_cell64 (by framecalc using hctxU),
      cPtr, hldC, hs[0]'(by omega), hldE 0 (by omega), ?_⟩
    refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨st, c0, _, hwfSt, BigIntListDenotes.getElem hden 0 (by omega) (by omega),
      by framecalc using hctxU, fun numH st1 m1 hwf1 hExt1 hNum hm1 => ?_⟩
    dsimp only
    fjoin_vars (inv := fun rc mJ =>
      ∃ stJ : PoolState, (rc = 0#64 ∨ rc = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
        (rc = 1#64 → ∃ q : Rat, zx = (CReal.ofRat q, 0) ∧
          (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ ar scrPtr scrCap ⋆
           BigRat.AtRat stJ resPtr q ⋆ WithDom (QqbarIsoAt stJ xPtr [c0, c1] zx) dX ⋆ R) mJ) ∧
        (rc = 0#64 →
          (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ ar scrPtr scrCap ⋆
           BigRat.Slot resPtr ⋆ WithDom (QqbarIsoAt stJ xPtr [c0, c1] zx) dX ⋆ R) mJ))
    · rintro ⟨stJ, h01, hwfJ, hExtJ, h1, h0⟩; wp_unfold
      rcases h01 with rfl | rfl
      · exact (hQ 0#64 stJ mJ (Or.inl rfl) hwfJ hExtJ).2 rfl (h0 rfl)
      · obtain ⟨q, hq, hmJ⟩ := h1 rfl
        exact (hQ 1#64 stJ mJ (Or.inr rfl) hwfJ hExtJ).1 rfl q hq hmJ
    · fbranch hoom hokN
      · have hctx1 := qqbarCtxPtrs_pack (m := m1) hcap58 hscrPos hscrFit (by framecalc using hm1)
        have hctx1' := sep_mono (P' := WithDom (QqbarIsoAt st1 xPtr [c0, c1] zx) dX)
          (fun _ h => q_qqbarIsoAt_withDom_mono hExt1 h)
          (by framecalc using hctx1 : (WithDom (QqbarIsoAt st xPtr [c0, c1] zx) dX ⋆ _) m1)
        exact hJ 0#64 m1 ⟨st1, Or.inl rfl, hwf1, hExt1, fun h => absurd h (by decide), fun _ => by
          framecalc using hctx1'⟩
      · rcases hNum with h0 | hDenNeg
        · exact absurd h0 hokN
        · have hctx1m := sep_mono (P' := WithDom (QqbarIsoAt st1 xPtr [c0, c1] zx) dX)
            (fun _ h => q_qqbarIsoAt_withDom_mono hExt1 h)
            (by framecalc using hm1 : (WithDom (QqbarIsoAt st xPtr [c0, c1] zx) dX ⋆ _) m1)
          obtain ⟨_, _, _, _, _, _, _, _, _, hu1⟩ :=
            qqbarIsoAt_withDom_unpack (by framecalc using hctx1m :
              (WithDom (QqbarIsoAt st1 xPtr [c0, c1] zx) dX ⋆ _) m1)
          obtain ⟨cPtr1, hs1, _, _, hhs1L, _, _, hden1, hldC1, _, _, hldE1⟩ :=
            fmpzPolyAtCap_reads (m := m1) (by
              have h1 :=
                withDom_elim (by framecalc using hu1 :
                  (WithDom (FmpzPolyAtCap st1 xPtr [c0, c1] _) _ ⋆ _) m1)
              framecalc using h1 : (FmpzPolyAtCap st1 xPtr [c0, c1] _ ⋆ _) m1)
          wp_unfold; rw [show (1 : BitVec 64) * 8 = BitVec.ofNat 64 (8 * 1) by decide]
          refine ⟨polyPtr, loadVal_cell64 (by framecalc using hm1),
            poolPtr, loadVal_cell64 (by framecalc using hm1),
            cPtr1, hldC1, hs1[1]'(by omega), hldE1 1 (by omega), ?_⟩
          refine wp_call_spec hBrNorm ?_; dsimp only [vals, Arg.val]
          refine ⟨st1, -c0, c1, _, hwf1, hDenNeg,
            BigIntListDenotes.getElem hden1 1 (by omega) (by omega),
            by framecalc using hm1, fun rc st2 m2 _ hwf2 hExt2 =>
              ⟨fun h1 hRat hm2 => ?_, fun h0 hm2 => ?_⟩⟩
          · subst h1; dsimp only; wp_unfold
            have hqEq : (BigRat.mkNorm (-c0) c1 hRat).toRat = -(c0 : Rat) / (c1 : Rat) := by
              rw [BigRat.toRat_mkNorm, Rat.divInt_eq_div, Rat.intCast_neg]
            have hzxEq : zx = (CReal.ofRat (-(c0 : Rat) / (c1 : Rat)), 0) := by
              rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_linear_iff hc1Nz] at hroot;
              exact hroot
            have hctx2 :=
              qqbarCtxPtrs_pack (m := m2) hcap58 hscrPos hscrFit (by framecalc using hm2)
            have hctx2' := sep_mono (P' := WithDom (QqbarIsoAt st2 xPtr [c0, c1] zx) dX)
              (fun _ h => q_qqbarIsoAt_withDom_mono (PoolState.Extends.trans hExt1 hExt2) h)
              (by framecalc using hctx2 : (WithDom (QqbarIsoAt st xPtr [c0, c1] zx) dX ⋆ _) m2)
            have hbrEq : BigRat.mkNorm (-c0) c1 hRat = BigRat.ofRat (-(c0 : Rat) / (c1 : Rat)) :=
              q_bigRat_eq_of_toRat (by rw [BigRat.toRat_ofRat]; exact hqEq)
            exact hJ 1#64 m2 ⟨st2, Or.inr rfl, hwf2, PoolState.Extends.trans hExt1 hExt2,
              fun _ =>
                ⟨-(c0 : Rat) / (c1 : Rat), hzxEq, by
                  unfold BigRat.AtRat; rw [← hbrEq]; framecalc using hctx2'⟩,
              fun h => absurd h (by decide)⟩
          · subst h0; dsimp only; wp_unfold
            have hctx2 :=
              qqbarCtxPtrs_pack (m := m2) hcap58 hscrPos hscrFit (by framecalc using hm2)
            have hctx2' := sep_mono (P' := WithDom (QqbarIsoAt st2 xPtr [c0, c1] zx) dX)
              (fun _ h => q_qqbarIsoAt_withDom_mono (PoolState.Extends.trans hExt1 hExt2) h)
              (by framecalc using hctx2 : (WithDom (QqbarIsoAt st xPtr [c0, c1] zx) dX ⋆ _) m2)
            exact hJ 0#64 m2 ⟨st2, Or.inl rfl, hwf2, PoolState.Extends.trans hExt1 hExt2,
              fun h => absurd h (by decide), fun _ => by framecalc using hctx2'⟩

theorem qqbar_get_acb_wp (Γ : Env)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    (hRound : Γ.Has "acb_set_round" acbSetRoundFullSpec) :
    ∀ xs m Q X, qqbarGetAcbSpec xs m Q X → Func.wp Γ qqbar_get_acb.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, prec, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, zx, dX, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_get_acb, qqbar_get_acb_body]
  obtain ⟨enc, allocX, dPX, dEX, hne, hroot, hcon, huniq, hdXEq, hu⟩ :=
    qqbarIsoAt_withDom_unpack (by framecalc using hm :
      (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m)
  have huE :=
    withDom_elim (by framecalc using hu : (WithDom (AcbAt st (xPtr + 24#64) enc) dEX ⋆ _) m)
  wp_unfold
  refine wp_call_spec (hAcbSet.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
  refine ⟨st, enc, _, hwfSt, by framecalc using huE, fun m1 hm1 => ?_⟩
  wp_unfold
  have hArb :=
    qqbarCtxPtrs_to_arbCtx (m :=
      m1) (by framecalc using hm1 :
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m1)
  refine ⟨arbPtr, loadVal_cell64 (by framecalc using hArb), ?_⟩
  refine wp_call_spec hRefine ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, st, Px, allocX, dPX, enc, zx, _, hwfSt, hne, hroot, hcon, huniq,
    by framecalc using hArb, fun rc st1 vz1 m2 _ hwf1 hExt1 =>
      ⟨fun h1 hcon1 _ hm2 => ?_, fun h0 hm2 => ?_⟩⟩
  · subst h1; dsimp only; fbranch hbad hokA
    · exact absurd hbad (by decide)
    · obtain ⟨hcap58, hscrPos, hscrFit, hm2a⟩ := arbCtxPtrs_to_acbCtx
        (by framecalc using hm2 : (ArbCtxPtrs arbPtr poolPtr st1 scrPtr scrCap ⋆ _) m2)
      wp_unfold; refine ⟨arbPtr, loadVal_cell64 (by framecalc using hm2a), ?_⟩
      refine wp_call_spec (hRound.of_le Spec.le_or_right) ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr, scrCap, st1, vz1, _, rfl, hwf1, hcap58, hscrPos, hscrFit,
        by framecalc using hm2a, fun rcR st2 vres m3 _ hwf2 hExt2 =>
          ⟨fun h1' hRnd hm3 => ?_, fun h0' hm3 => ?_⟩⟩
      · subst h1'; dsimp only; wp_unfold
        have hExt12 := PoolState.Extends.trans hExt1 hExt2
        have hctx2 := q_qqbarCtx_of_arbCtx (m := m3) (by
          have ha :=
            acbCtxPtrs_to_arbCtx hcap58 hscrPos hscrFit (by framecalc using hm3 :
              (AcbCtxPtrs arbPtr poolPtr st2 scrPtr scrCap ⋆ _) m3)
          framecalc using ha)
        have hctx2a :=
          sep_mono (P' := AcbAt st2 (xPtr + 24#64) enc) (fun _ h => q_acbAt_mono hExt12 h)
          (by framecalc using hctx2 : (AcbAt st (xPtr + 24#64) enc ⋆ _) m3)
        have hctx2b := sep_mono (P' := WithDom (FmpzPolyAtCap st2 xPtr Px allocX) dPX)
          (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt2 h)
          (by framecalc using hctx2a : (WithDom (FmpzPolyAtCap st1 xPtr Px allocX) dPX ⋆ _) m3)
        have hXE := q_withDom_acbSlot_to_at'
          (q_withDom_acbSlot_of_at (by framecalc using hu :
            (WithDom (AcbAt st (xPtr + 24#64) enc) dEX ⋆ _) m))
          (by framecalc using hctx2b : (AcbAt st2 (xPtr + 24#64) enc ⋆ _) m3)
        have hXIso :=
          qqbarIsoAt_withDom_pack (m := m3) hne hroot hcon huniq (by framecalc using hXE)
        rw [withDom_congr (fun k => (hdXEq k).symm)] at hXIso
        exact (hQ 1#64 st2 vres m3 (Or.inr rfl) hwf2 hExt12).1 rfl
          (hRnd zx hcon1 trivial) (by framecalc using hXIso)
      · subst h0'; dsimp only; wp_unfold
        have hExt12 := PoolState.Extends.trans hExt1 hExt2
        have hctx2 := q_qqbarCtx_of_arbCtx (m := m3) (by
          have ha :=
            acbCtxPtrs_to_arbCtx hcap58 hscrPos hscrFit (by framecalc using hm3 :
              (AcbCtxPtrs arbPtr poolPtr st2 scrPtr scrCap ⋆ _) m3)
          framecalc using ha)
        have hctx2a :=
          sep_mono (P' := AcbAt st2 (xPtr + 24#64) enc) (fun _ h => q_acbAt_mono hExt12 h)
          (by framecalc using hctx2 : (AcbAt st (xPtr + 24#64) enc ⋆ _) m3)
        have hctx2b := sep_mono (P' := WithDom (FmpzPolyAtCap st2 xPtr Px allocX) dPX)
          (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt2 h)
          (by framecalc using hctx2a : (WithDom (FmpzPolyAtCap st1 xPtr Px allocX) dPX ⋆ _) m3)
        have hXE := q_withDom_acbSlot_to_at'
          (q_withDom_acbSlot_of_at (by framecalc using hu :
            (WithDom (AcbAt st (xPtr + 24#64) enc) dEX ⋆ _) m))
          (by framecalc using hctx2b : (AcbAt st2 (xPtr + 24#64) enc ⋆ _) m3)
        have hXIso :=
          qqbarIsoAt_withDom_pack (m := m3) hne hroot hcon huniq (by framecalc using hXE)
        rw [withDom_congr (fun k => (hdXEq k).symm)] at hXIso
        exact (hQ 0#64 st2 (.indet, .indet) m3 (Or.inl rfl) hwf2 hExt12).2 rfl
          (by framecalc using hXIso)
  · subst h0; dsimp only; fbranch hokA hbad
    · wp_unfold
      have hctx1 := q_qqbarCtx_of_arbCtx (by framecalc using hm2 :
        (ArbCtxPtrs arbPtr poolPtr st1 scrPtr scrCap ⋆ cell64 ctx polyPtr ⋆
          cell64 (ctx + 8#64) arbPtr ⋆
         cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
           _) m2)
      have hctx1a := sep_mono (P' := AcbAt st1 (xPtr + 24#64) enc) (fun _ h => q_acbAt_mono hExt1 h)
        (by framecalc using hctx1 : (AcbAt st (xPtr + 24#64) enc ⋆ _) m2)
      have hXE := q_withDom_acbSlot_to_at'
        (q_withDom_acbSlot_of_at (by framecalc using hu :
          (WithDom (AcbAt st (xPtr + 24#64) enc) dEX ⋆ _) m))
        (by framecalc using hctx1a : (AcbAt st1 (xPtr + 24#64) enc ⋆ _) m2)
      have hXIso := qqbarIsoAt_withDom_pack (m := m2) hne hroot hcon huniq (by framecalc using hXE)
      rw [withDom_congr (fun k => (hdXEq k).symm)] at hXIso
      exact (hQ 0#64 st1 (.indet, .indet) m2 (Or.inl rfl) hwf1 hExt1).2 rfl
        (by framecalc using hXIso)
    · exact absurd hbad (by decide)

theorem qqbar_get_arb_re_wp (Γ : Env)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hGetAcb : Γ.Has "qqbar_get_acb" qqbarGetAcbSpec)
    (hArbSet : Γ.Has "arb_set" arbSetFullSpec) :
    ∀ xs m Q X, qqbarGetArbReSpec xs m Q X → Func.wp Γ qqbar_get_arb_re.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, prec, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, zx, dX, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_get_arb_re, qqbar_get_arb_re_body]
  obtain ⟨hcap58, hscrPos, hscrFit, hu⟩ := qqbarCtxPtrs_unpack
    (by framecalc using hm :
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  wp_unfold; refine ⟨arbPtr, loadVal_cell64 (by framecalc using hu),
    scrPtr, loadVal_cell64 (by framecalc using hu),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hu), ?_⟩
  refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit, by framecalc using hu,
    fun z m1 hzRes => ?_⟩
  dsimp only
  let JoinRe : BitVec 64 → Mem 64 → Prop := fun okJ mJ =>
    ∃ (stJ : PoolState) (used : Nat) (vJ : AcbVal),
      (okJ = 0#64 ∨ okJ = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧ used ≤ scrCap ∧
      (okJ = 1#64 → z = scrPtr ∧ used = 80 ∧ vJ.contains zx ∧
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ ar (scrPtr + 80#64) (scrCap - 80) ⋆
         AcbAt stJ scrPtr vJ ⋆ ArbSlot resPtr ⋆ WithDom (QqbarIsoAt stJ xPtr Px zx) dX ⋆ R) mJ) ∧
      (okJ = 0#64 →
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ ar (scrPtr + BitVec.ofNat 64 used)
          (scrCap - used) ⋆
         region scrPtr used ⋆ ArbSlot resPtr ⋆ WithDom (QqbarIsoAt stJ xPtr Px zx) dX ⋆ R) mJ)
  fjoin_vars (inv := fun okJ mJ => JoinRe okJ mJ)
  · rintro ⟨stJ, used, vJ, h01, hwfJ, hExtJ, hleU, h1, h0⟩
    refine wp_join_group
      (fun _ mF => ∃ (vOut : ArbVal),
        (okJ = 1#64 → vOut.contains zx.1 ∧
          (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ ar (scrPtr + BitVec.ofNat 64 used)
            (scrCap - used) ⋆
           region scrPtr used ⋆ ArbAt stJ resPtr vOut ⋆ WithDom (QqbarIsoAt stJ xPtr Px zx) dX ⋆
             R) mF) ∧
        (okJ = 0#64 →
          (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ ar (scrPtr + BitVec.ofNat 64 used)
            (scrCap - used) ⋆
           region scrPtr used ⋆ ArbSlot resPtr ⋆ WithDom (QqbarIsoAt stJ xPtr Px zx) dX ⋆ R) mF))
      (fun _ _ mF ⟨vOut, hF1, hF0⟩ => by
        wp_unfold
        rcases h01 with rfl | rfl
        · have hm0 := hF0 rfl
          obtain ⟨hok1, hok2, hmR⟩ :=
            q_qqbarCtx_restore_region (m := mF) hcap58 hscrPos hscrFit hleU (by framecalc using hm0)
          exact ⟨hok1, hok2,
            (hQ 0#64 stJ .indet _ (Or.inl rfl) hwfJ hExtJ).2 rfl (by framecalc using hmR)⟩
        · obtain ⟨hcon1, hm1⟩ := hF1 rfl
          obtain ⟨hok1, hok2, hmR⟩ :=
            q_qqbarCtx_restore_region (m := mF) hcap58 hscrPos hscrFit hleU (by framecalc using hm1)
          exact ⟨hok1, hok2,
            (hQ 1#64 stJ vOut _ (Or.inr rfl) hwfJ hExtJ).1 rfl hcon1 (by framecalc using hmR)⟩)
      (fun Jf hJf => ?_)
    rcases h01 with rfl | rfl
    · fbranch hnz hz
      · exact absurd rfl hnz
      · exact hJf () mJ ⟨.indet, fun h => absurd h (by decide), h0⟩
    · fbranch hnz hz
      · obtain ⟨hzEq0, rfl, hconJ, hmJ⟩ := h1 rfl
        have hzu := q_acbAt_unpack (by framecalc using hmJ : (AcbAt stJ scrPtr vJ ⋆ _) mJ)
        obtain ⟨hneRZ, hpreRZ⟩ :=
          q_arbUnaryPre_of_disj (by framecalc using hzu :
            (ArbSlot resPtr ⋆ ArbAt stJ scrPtr vJ.1 ⋆ _) mJ)
        refine wp_call_spec hArbSet ?_; dsimp only [vals, Arg.val]
        refine ⟨stJ, vJ.1, _, hwfJ, by rw [hzEq0]; framecalc using hpreRZ, fun m3 hm3 => ?_⟩
        wp_unfold
        have hr :=
          q_arbUnaryRest_of_disj hneRZ (by rw [hzEq0] at hm3; framecalc using hm3 :
            (ArbUnaryRest stJ resPtr scrPtr vJ.1 ⋆ _) m3)
        have hzp :=
          q_acbAt_pack (by framecalc using hr :
            (ArbAt stJ scrPtr vJ.1 ⋆ ArbAt stJ (scrPtr + 40#64) vJ.2 ⋆ _) m3)
        have hreg80 :=
          q_acbAt_to_region80_sep (by framecalc using hzp : (AcbAt stJ scrPtr vJ ⋆ _) m3)
        exact hJf () m3 ⟨vJ.1, fun _ => ⟨hconJ.1, by framecalc using hreg80⟩, fun h =>
          absurd h (by decide)⟩
      · exact absurd hz (by decide)
  · fbranch hzNz hzZ
    · rcases hzRes with ⟨h0, _⟩ | ⟨hzEq, _, h80Le, hm1⟩
      · exact absurd h0 hzNz
      · have h80Al :
          (((if (80 : BitVec 64).toNat = 0 then 8 else (80 : BitVec 64).toNat) + 7) / 8) * 8 = 80 :=
            by decide
        rw [h80Al] at h80Le hm1
        have hsub1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h80Le
        have hzSlot := sep_mono (P' := AcbSlot scrPtr) (fun _ h => q_region80_to_acbSlot h)
          (by framecalc using hm1 : (region scrPtr 80 ⋆ _) m1)
        have hctx1 :=
          qqbarCtxPtrs_pack (m := m1) hsub1.1 hsub1.2.1 hsub1.2.2 (by framecalc using hzSlot)
        refine wp_call_spec hGetAcb ?_; dsimp only [vals, Arg.val]
        refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr + 80#64, scrCap - 80, st, ar, Px, zx, dX,
          _,
          hwfSt, hwfAr, by rw [hzEq]; framecalc using hctx1,
          fun rc st1 vres m2 _ hwf1 hExt1 => ⟨fun h1 hcon hm2 => ?_, fun h0 hm2 => ?_⟩⟩
        · subst h1; rw [hzEq] at hm2; dsimp only; wp_unfold
          exact hJ 1#64 m2 ⟨st1, 80, vres, Or.inr rfl, hwf1, hExt1, h80Le,
            fun _ => ⟨hzEq, rfl, hcon, by framecalc using hm2⟩, fun h => absurd h (by decide)⟩
        · subst h0; rw [hzEq] at hm2; dsimp only; wp_unfold
          have hreg80 := sep_mono (P' := region scrPtr 80) (fun _ h => q_acbSlot_to_region80 h)
            (by framecalc using hm2 : (AcbSlot scrPtr ⋆ _) m2)
          exact hJ 0#64 m2 ⟨st1, 80, (.indet, .indet), Or.inl rfl, hwf1, hExt1, h80Le,
            fun h => absurd h (by decide), fun _ => by framecalc using hreg80⟩
    · rcases hzRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
      · have hctx0 := qqbarCtxPtrs_pack (m := m1) hcap58 hscrPos hscrFit (by framecalc using hm1)
        exact hJ 0#64 m1 ⟨st, 0, (.indet, .indet), Or.inl rfl, hwfSt, PoolState.Extends.refl st,
          Nat.zero_le _,
          fun h => absurd h (by decide), fun _ => by
            rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero, region_zero]
            framecalc using hctx0⟩
      · exact absurd hzZ hne

theorem qqbar_get_arb_im_wp (Γ : Env)
    (hAcbReal : Γ.Has "acb_is_real" acbIsRealFullSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hGetAcb : Γ.Has "qqbar_get_acb" qqbarGetAcbSpec)
    (hArbSet : Γ.Has "arb_set" arbSetFullSpec) :
    ∀ xs m Q X, qqbarGetArbImSpec xs m Q X → Func.wp Γ qqbar_get_arb_im.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, prec, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, zx, dX, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_get_arb_im, qqbar_get_arb_im_body]
  obtain ⟨enc, allocX, dPX, dEX, hne, hroot, hcon, huniq, hdXEq, hu⟩ :=
    qqbarIsoAt_withDom_unpack (by framecalc using hm :
      (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m)
  refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
  refine ⟨st, enc, _, hwfSt, withDom_elim (by framecalc using hu :
    (WithDom (AcbAt st (xPtr + 24#64) enc) dEX ⋆ _) m), ?_⟩
  dsimp only; fbranch hreal hcmplx
  · -- `enc.isReal = true` -> `enc.2 = [0 ± 0]` -> `zx.2 = 0` -> `arb_zero(res)`!
    have hzx2 : zx.2 = 0 := by
      have hre : enc.2.isExactZero = true := by
        cases h : enc.2.isExactZero <;> simp [AcbVal.isReal, h] at hreal ⊢
      cases h2 : enc.2 with
      | indet => simp [h2, ArbVal.isExactZero] at hre
      | ball b =>
        have hc2 := hcon.2; rw [h2] at hre hc2
        simp only [ArbVal.isExactZero, decide_eq_true_eq] at hre
        have hl := hc2.1; have hu' := hc2.2; rw [hre.1, hre.2] at hl hu'
        exact CReal.le_antisymm (by grind) (by grind)
    refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, _, hwfSt, by framecalc using hm, fun m1 hm1 => ?_⟩
    dsimp only; wp_unfold
    exact (hQ 1#64 st (.ball (RatBall.point 0)) m1 (Or.inr rfl) hwfSt (PoolState.Extends.refl st)).1
      rfl (by rw [hzx2]; exact ArbVal.contains_point 0) (by framecalc using hm1)
  · obtain ⟨hcap58, hscrPos, hscrFit, hctxU⟩ := qqbarCtxPtrs_unpack
      (by framecalc using hm :
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
    wp_unfold; refine ⟨arbPtr, loadVal_cell64 (by framecalc using hctxU),
      scrPtr, loadVal_cell64 (by framecalc using hctxU),
      BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hctxU), ?_⟩
    refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit, by framecalc using hctxU,
      fun z m1 hzRes => ?_⟩
    dsimp only
    let JoinIm : BitVec 64 → Mem 64 → Prop := fun okJ mJ =>
      ∃ (stJ : PoolState) (used : Nat) (vJ : AcbVal),
        (okJ = 0#64 ∨ okJ = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧ used ≤ scrCap ∧
        (okJ = 1#64 → z = scrPtr ∧ used = 80 ∧ vJ.contains zx ∧
          (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ ar (scrPtr + 80#64) (scrCap - 80) ⋆
           AcbAt stJ scrPtr vJ ⋆ ArbSlot resPtr ⋆ WithDom (QqbarIsoAt stJ xPtr Px zx) dX ⋆ R) mJ) ∧
        (okJ = 0#64 →
          (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ ar (scrPtr + BitVec.ofNat 64 used)
            (scrCap - used) ⋆
           region scrPtr used ⋆ ArbSlot resPtr ⋆ WithDom (QqbarIsoAt stJ xPtr Px zx) dX ⋆ R) mJ)
    fjoin_vars (inv := fun okJ mJ => JoinIm okJ mJ)
    · rintro ⟨stJ, used, vJ, h01, hwfJ, hExtJ, hleU, h1, h0⟩
      refine wp_join_group
        (fun _ mF => ∃ (vOut : ArbVal),
          (okJ = 1#64 → vOut.contains zx.2 ∧
            (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ ar (scrPtr + BitVec.ofNat 64 used)
              (scrCap - used) ⋆
             region scrPtr used ⋆ ArbAt stJ resPtr vOut ⋆ WithDom (QqbarIsoAt stJ xPtr Px zx) dX ⋆
               R) mF) ∧
          (okJ = 0#64 →
            (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ ar (scrPtr + BitVec.ofNat 64 used)
              (scrCap - used) ⋆
             region scrPtr used ⋆ ArbSlot resPtr ⋆ WithDom (QqbarIsoAt stJ xPtr Px zx) dX ⋆ R) mF))
        (fun _ _ mF ⟨vOut, hF1, hF0⟩ => by
          wp_unfold
          rcases h01 with rfl | rfl
          · have hm0 := hF0 rfl
            obtain ⟨hok1, hok2, hmR⟩ :=
              q_qqbarCtx_restore_region (m :=
                mF) hcap58 hscrPos hscrFit hleU (by framecalc using hm0)
            exact ⟨hok1, hok2,
              (hQ 0#64 stJ .indet _ (Or.inl rfl) hwfJ hExtJ).2 rfl (by framecalc using hmR)⟩
          · obtain ⟨hcon2, hm1⟩ := hF1 rfl
            obtain ⟨hok1, hok2, hmR⟩ :=
              q_qqbarCtx_restore_region (m :=
                mF) hcap58 hscrPos hscrFit hleU (by framecalc using hm1)
            exact ⟨hok1, hok2,
              (hQ 1#64 stJ vOut _ (Or.inr rfl) hwfJ hExtJ).1 rfl hcon2 (by framecalc using hmR)⟩)
        (fun Jf hJf => ?_)
      rcases h01 with rfl | rfl
      · fbranch hnz hz
        · exact absurd rfl hnz
        · exact hJf () mJ ⟨.indet, fun h => absurd h (by decide), h0⟩
      · fbranch hnz hz
        · obtain ⟨hzEq0, rfl, hconJ, hmJ⟩ := h1 rfl
          have hzu := q_acbAt_unpack (by framecalc using hmJ : (AcbAt stJ scrPtr vJ ⋆ _) mJ)
          obtain ⟨hneRZ, hpreRZ⟩ :=
            q_arbUnaryPre_of_disj (by framecalc using hzu :
              (ArbSlot resPtr ⋆ ArbAt stJ (scrPtr + 40#64) vJ.2 ⋆ _) mJ)
          wp_unfold; refine wp_call_spec hArbSet ?_; dsimp only [vals, Arg.val]
          refine ⟨stJ, vJ.2, _, hwfJ, by rw [hzEq0]; framecalc using hpreRZ, fun m3 hm3 => ?_⟩
          wp_unfold
          have hr :=
            q_arbUnaryRest_of_disj hneRZ (by rw [hzEq0] at hm3; framecalc using hm3 :
              (ArbUnaryRest stJ resPtr (scrPtr + 40#64) vJ.2 ⋆ _) m3)
          have hzp :=
            q_acbAt_pack (by framecalc using hr :
              (ArbAt stJ scrPtr vJ.1 ⋆ ArbAt stJ (scrPtr + 40#64) vJ.2 ⋆ _) m3)
          have hreg80 :=
            q_acbAt_to_region80_sep (by framecalc using hzp : (AcbAt stJ scrPtr vJ ⋆ _) m3)
          exact hJf () m3 ⟨vJ.2, fun _ => ⟨hconJ.2, by framecalc using hreg80⟩, fun h =>
            absurd h (by decide)⟩
        · exact absurd hz (by decide)
    · fbranch hzNz hzZ
      · rcases hzRes with ⟨h0, _⟩ | ⟨hzEq, _, h80Le, hm1⟩
        · exact absurd h0 hzNz
        · have h80Al :
            (((if (80 : BitVec 64).toNat = 0 then 8 else (80 : BitVec 64).toNat) + 7) / 8) * 8 =
              80 := by decide
          rw [h80Al] at h80Le hm1
          have hsub1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h80Le
          have hzSlot := sep_mono (P' := AcbSlot scrPtr) (fun _ h => q_region80_to_acbSlot h)
            (by framecalc using hm1 : (region scrPtr 80 ⋆ _) m1)
          have hctx1 :=
            qqbarCtxPtrs_pack (m := m1) hsub1.1 hsub1.2.1 hsub1.2.2 (by framecalc using hzSlot)
          refine wp_call_spec hGetAcb ?_; dsimp only [vals, Arg.val]
          refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr + 80#64, scrCap - 80, st, ar, Px, zx,
            dX, _,
            hwfSt, hwfAr, by rw [hzEq]; framecalc using hctx1,
            fun rc st1 vres m2 _ hwf1 hExt1 => ⟨fun h1 hcon hm2 => ?_, fun h0 hm2 => ?_⟩⟩
          · subst h1; rw [hzEq] at hm2; dsimp only; wp_unfold
            exact hJ 1#64 m2 ⟨st1, 80, vres, Or.inr rfl, hwf1, hExt1, h80Le,
              fun _ => ⟨hzEq, rfl, hcon, by framecalc using hm2⟩, fun h => absurd h (by decide)⟩
          · subst h0; rw [hzEq] at hm2; dsimp only; wp_unfold
            have hreg80 := sep_mono (P' := region scrPtr 80) (fun _ h => q_acbSlot_to_region80 h)
              (by framecalc using hm2 : (AcbSlot scrPtr ⋆ _) m2)
            exact hJ 0#64 m2 ⟨st1, 80, (.indet, .indet), Or.inl rfl, hwf1, hExt1, h80Le,
              fun h => absurd h (by decide), fun _ => by framecalc using hreg80⟩
      · rcases hzRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
        · have hctx0 := qqbarCtxPtrs_pack (m := m1) hcap58 hscrPos hscrFit (by framecalc using hm1)
          exact hJ 0#64 m1 ⟨st, 0, (.indet, .indet), Or.inl rfl, hwfSt, PoolState.Extends.refl st,
            Nat.zero_le _,
            fun h => absurd h (by decide), fun _ => by
              rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero,
                region_zero]
              framecalc using hctx0⟩
        · exact absurd hzZ hne

private theorem cert_real_sym_contains {vIm vSym : ArbVal} {mIm : ArfVal} {rIm v0 imHi : Option Rat}
    {z0 : CComplex}
    (hrel : match vIm with
      | .ball b => mIm = .finite b.mid ∧ rIm = some b.rad
      | .indet => (∀ q, mIm ≠ .finite q) ∨ rIm = none)
    (hz : vIm.contains z0.2)
    (hmid : magLe mIm.absMagOpt v0) (hadd : magLe (magAddOpt v0 rIm) imHi)
    (hSym : (imHi = none → vSym = .indet) ∧
      (∀ r : Rat, imHi = some r → ∃ h0 : 0 ≤ r, vSym = .ball ⟨0, r, h0⟩)) :
    vSym.contains z0.2 ∧ vSym.contains (-z0.2) := by
  cases imHi with
  | none => rw [hSym.1 rfl]; exact ⟨trivial, trivial⟩
  | some r =>
    obtain ⟨h0, rfl⟩ := hSym.2 r rfl
    obtain ⟨v0v, r0, hv0Eq, hrImEq, hle⟩ := magAddOpt_some_le hadd
    rw [hv0Eq] at hmid
    have hmFin : ∃ q : Rat, mIm = .finite q ∧ q.abs ≤ v0v := by
      cases mIm with
      | finite q => exact ⟨q, rfl, by simpa [ArfVal.absMagOpt, magLe] using hmid⟩
      | posInf | negInf | nan => simp [ArfVal.absMagOpt, magLe] at hmid
    obtain ⟨q, hmEq, hqLe⟩ := hmFin
    cases vIm with
    | indet =>
      rcases hrel with h | h
      · exact absurd hmEq (h q)
      · rw [hrImEq] at h; cases h
    | ball b =>
      obtain ⟨hbm, hbr⟩ := hrel
      rw [hmEq] at hbm; cases hbm
      rw [hrImEq] at hbr; cases hbr
      have h1 : -r ≤ b.mid - b.rad := by unfold Rat.abs at hqLe; split at hqLe <;> grind
      have h2 : b.mid + b.rad ≤ r := by unfold Rat.abs at hqLe; split at hqLe <;> grind
      have hlo : CReal.ofRat (0 - r) ≤ z0.2 :=
        CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (by grind)) hz.1
      have hhi : z0.2 ≤ CReal.ofRat (0 + r) :=
        CReal.le_trans hz.2 ((CReal.ofRat_le_iff _ _).mpr (by grind))
      exact ⟨⟨hlo, hhi⟩, ⟨by change CReal.ofRat (0 - r) ≤ -z0.2; rw [CReal.ofRat_sub]; grind,
        by change -z0.2 ≤ CReal.ofRat (0 + r); rw [CReal.ofRat_add]; grind⟩⟩

private theorem cert_real_region256_carve {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 240 ⋆ region (p + 240#64) 16 ⋆ R) m) :
    (AcbSlot p ⋆ AcbSlot (p + 80#64) ⋆ AcbSlot (p + 160#64) ⋆ MagSlot (p + 240#64) ⋆ R) m := by
  have h' : (region p (80 + 160) ⋆ region (p + 240#64) 16 ⋆ R) m := h
  rw [region_split (by decide)] at h'
  have h0 := sep_mono (P' := AcbSlot p) (fun _ x => q_region80_to_acbSlot x)
    (by framecalc using h' : (region p 80 ⋆ _) m)
  have h1 : (region (p + 80#64) (80 + 80) ⋆ (AcbSlot p ⋆ region (p + 240#64) 16 ⋆ R)) m := by
    framecalc using h0
  rw [region_split (by decide)] at h1
  have h2 := sep_mono (P' := AcbSlot (p + 80#64)) (fun _ x => q_region80_to_acbSlot x)
    (by framecalc using h1 : (region (p + 80#64) 80 ⋆ _) m)
  have h3 := sep_mono (P' := AcbSlot (p + 160#64)) (fun _ x => q_region80_to_acbSlot x)
    (by rw [show p + 80#64 + 80#64 = p + 160#64 by rw [BitVec.add_assoc]; rfl] at h2
        framecalc using h2 : (region (p + 160#64) 80 ⋆ _) m)
  have h4 := sep_mono (P' := MagSlot (p + 240#64)) (fun _ x => region16_to_magSlot x)
    (by framecalc using h3 : (region (p + 240#64) 16 ⋆ _) m)
  framecalc using h4

private theorem cert_real_region256_collapse {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (AcbSlot p ⋆ AcbSlot (p + 80#64) ⋆ AcbSlot (p + 160#64) ⋆ MagSlot (p + 240#64) ⋆ R) m) :
    (region p 256 ⋆ R) m := by
  have r0 := sep_mono (P' := region p 80) (fun _ x => q_acbSlot_to_region80 x)
    (by framecalc using h : (AcbSlot p ⋆ _) m)
  have r1 := sep_mono (P' := region (p + 80#64) 80) (fun _ x => q_acbSlot_to_region80 x)
    (by framecalc using r0 : (AcbSlot (p + 80#64) ⋆ _) m)
  have r2 := sep_mono (P' := region (p + 160#64) 80) (fun _ x => q_acbSlot_to_region80 x)
    (by framecalc using r1 : (AcbSlot (p + 160#64) ⋆ _) m)
  have r3 := sep_mono (P' := region (p + 240#64) 16) (fun _ x => magSlot_to_region16 x)
    (by framecalc using r2 : (MagSlot (p + 240#64) ⋆ _) m)
  have m1 := region_merge_step (m := m) (a := 80) (b := 80) (by decide)
    (by framecalc using r3 : (region p 80 ⋆ region (p + 80#64) 80 ⋆ _) m)
  have m2 := region_merge_step (m := m) (a := 160) (b := 80) (by decide)
    (by framecalc using m1 : (region p 160 ⋆ region (p + 160#64) 80 ⋆ _) m)
  have m3 := region_merge_step (m := m) (a := 240) (b := 16) (by decide)
    (by framecalc using m2 : (region p 240 ⋆ region (p + 240#64) 16 ⋆ _) m)
  framecalc using m3

private def CertRealJoinInv (ctx pool scrPtr zPtr pPtr : BitVec 64) (scrCap allocP : Nat)
    (st : PoolState) (P : FmpzPoly) (dP : BitVec 64 → Prop) (z0 : CComplex) (R : Mem 64 → Prop) :
    BitVec 64 → Mem 64 → Prop := fun isR mJ =>
  ∃ (stJ : PoolState) (used : Nat) (vzJ : AcbVal),
    (isR = 0#64 ∨ isR = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧ used ≤ scrCap ∧ vzJ.contains z0 ∧
    (∀ u : CComplex, vzJ.contains u → evalZPolyC P u = (0, 0) → u = z0) ∧
    (isR = 1#64 → z0.2 = 0 ∧ vzJ.isReal = true) ∧
    (ArbCtxPtrs ctx pool stJ (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆ region scrPtr used ⋆
     AcbAt stJ zPtr vzJ ⋆ WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆ R) mJ

private theorem cert_real_join_body {ctx pool scrPtr zPtr pPtr : BitVec 64} {scrCap allocP : Nat}
    {st : PoolState} {P : FmpzPoly} {dP : BitVec 64 → Prop} {z0 : CComplex} {R : Mem 64 → Prop}
    {Q : Post [i64]}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hQ : ∀ rc st' vz' m', (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      vz'.contains z0 → (∀ w : CComplex, vz'.contains w → evalZPolyC P w = (0, 0) → w = z0) →
      (rc = 1#64 → z0.2 = 0 ∧ vz'.isReal = true) →
      (ArbCtxPtrs ctx pool st' scrPtr scrCap ⋆ AcbAt st' zPtr vz' ⋆
        WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R) m' → Q (rc, ()) m')
    (isR : BitVec 64) (mJ : Mem 64)
    (hInv : CertRealJoinInv ctx pool scrPtr zPtr pPtr scrCap allocP st P dP z0 R isR mJ) :
    storeOk mJ i64 (ctx + 8#64) ∧
    storeOk (storeMem mJ i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    Q (isR, ()) (storeMem (storeMem mJ i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
      (BitVec.ofNat 64 scrCap)) := by
  rcases hInv with ⟨stJ, used, vzJ, h01, hwfJ, hExtJ, hleU, hconJ, huniqJ, hrealJ, hmJ⟩
  obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region (pool := pool) (st := stJ) (m := mJ)
    hcap58 hscrPos hscrFit hleU (by framecalc using hmJ)
  exact ⟨hok1, hok2, hQ isR stJ vzJ _ h01 hwfJ hExtJ hconJ huniqJ hrealJ (by framecalc using hmR)⟩

private theorem cert_real_exit256 {ctx pool scrPtr zPtr pPtr : BitVec 64} {scrCap allocP : Nat}
    {st stL : PoolState} {P : FmpzPoly} {dP : BitVec 64 → Prop} {vzL vw0 : AcbVal}
    {z0 : CComplex} {R : Mem 64 → Prop} {isR : BitVec 64} {mL : Mem 64}
    (h256Le : 256 ≤ scrCap) (h01 : isR = 0#64 ∨ isR = 1#64) (hwfL : stL.Wf)
    (hExtL : st.Extends stL) (hczL : vzL.contains z0)
    (huzL : ∀ u : CComplex, vzL.contains u → evalZPolyC P u = (0, 0) → u = z0)
    (hrzL : isR = 1#64 → z0.2 = 0 ∧ vzL.isReal = true)
    (hmL : (ArbCtxPtrs ctx pool stL (scrPtr + 256#64) (scrCap - 256) ⋆ AcbAt stL zPtr vzL ⋆
      AcbAt stL scrPtr vw0 ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
      MagSlot (scrPtr + 240#64) ⋆ WithDom (FmpzPolyAtCap stL pPtr P allocP) dP ⋆ R) mL) :
    CertRealJoinInv ctx pool scrPtr zPtr pPtr scrCap allocP st P dP z0 R isR mL :=
  ⟨stL, 256, vzL, h01, hwfL, hExtL, h256Le, hczL, huzL, hrzL, by
    have hs := q_acbAt_to_slot_sep (by framecalc using hmL : (AcbAt stL scrPtr vw0 ⋆ _) mL)
    have hr := cert_real_region256_collapse (m := mL) (by framecalc using hs)
    framecalc using hr⟩

private theorem cert_real_im_nonneg {imM imE : BitVec 64} {imVal : Option Rat}
    (hvim : MagWord.val imM imE = imVal) : ∀ r : Rat, imVal = some r → 0 ≤ r := fun r hr => by
  have hEq := hvim.trans hr
  unfold MagWord.val at hEq; split at hEq
  · simp at hEq
  · split at hEq
    · cases hEq; decide
    · cases hEq; unfold dyadicVal
      have hmR : (0 : Rat) ≤ ((imM.toNat : Int) : Rat) := by
        rw [Rat.intCast_natCast]; exact @Rat.natCast_nonneg imM.toNat
      split
      · exact Rat.mul_nonneg hmR (@Rat.pow_nonneg 2 (imE.toInt - 30).toNat (by decide))
      · rw [Rat.div_def]
        exact Rat.mul_nonneg hmR (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (by decide))))

private theorem cert_real_branch_ok_z0_imag {P : FmpzPoly} {vw0 : AcbVal} {mIm : ArfVal}
    {rIm : Option Rat} {v0 rSym : Option Rat} {vSymIm : ArbVal} {vD : AcbVal} {z0 : CComplex}
    (hrelIm : match vw0.2 with
      | .ball b => mIm = .finite b.mid ∧ rIm = some b.rad
      | .indet => (∀ q, mIm ≠ .finite q) ∨ rIm = none)
    (hconW2 : ArbVal.contains z0.2 vw0.2)
    (hv0 : magLe mIm.absMagOpt v0) (himAdd : magLe (magAddOpt v0 rIm) rSym)
    (hvSymEq : (rSym = none → vSymIm = .indet) ∧
      (∀ r : Rat, rSym = some r → ∃ h0 : 0 ≤ r, vSymIm = .ball ⟨0, r, h0⟩))
    (hroot : evalZPolyC P z0 = (0, 0))
    (hD : ∀ u : CComplex, AcbVal.contains u (vw0.1, vSymIm) →
      AcbVal.contains (evalZPolyC (zPolyDeriv P) u) vD)
    (hNoZ : ¬vD.contains (0, 0)) (hconW1 : ArbVal.contains z0.1 vw0.1) : z0.2 = 0 := by
  have hsym := cert_real_sym_contains hrelIm hconW2 hv0 himAdd hvSymEq
  let vSymBox : AcbVal := (vw0.1, vSymIm)
  have hz_sym : AcbVal.contains z0 vSymBox := ⟨hconW1, hsym.1⟩
  have hconj_sym : AcbVal.contains (CComplex.cConj z0) vSymBox := ⟨hconW1, hsym.2⟩
  have hD' : ∀ u : CComplex, AcbVal.contains u vSymBox →
      vD.contains (evalZPolyComplex (zPolyDeriv P) u) := fun u hu => by
    have h := hD u hu; rwa [evalZPolyC_eq_evalZPolyComplex] at h
  have hrootC : evalZPolyComplex P z0 = (0, 0) := by rwa [evalZPolyC_eq_evalZPolyComplex] at hroot
  have heqConj := qqbar_unique_root_of_any_deriv_encl hD' hNoZ z0 (CComplex.cConj z0)
    hz_sym hconj_sym hrootC (qqbar_conj_poly hrootC)
  have himEq : z0.2 = -z0.2 := congrArg Prod.snd heqConj
  grind

private theorem cert_real_branch_ok_pack {ctx pool scrPtr zPtr pPtr : BitVec 64}
    {scrCap allocP : Nat} {st stD : PoolState} {P : FmpzPoly} {dP : BitVec 64 → Prop}
    {vw0 vD : AcbVal} {v80 : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {m11 : Mem 64}
    (h256Le : 256 ≤ scrCap) (hwfD : stD.Wf) (hExtLD : st.Extends stD)
    (hconW1 : ArbVal.contains z0.1 vw0.1) (hconW2 : ArbVal.contains z0.2 vw0.2) (hz02 : z0.2 = 0)
    (huniqW : ∀ u : CComplex, vw0.contains u → evalZPolyC P u = (0, 0) → u = z0)
    (hm11 : (ArbCtxPtrs ctx pool stD (scrPtr + 256#64) (scrCap - 256) ⋆
      AcbAt stD zPtr (vw0.1, ArbVal.ball (RatBall.point 0)) ⋆
      AcbAt stD scrPtr (vw0.1, ArbVal.ball (RatBall.point 0)) ⋆
      AcbAt stD (scrPtr + 80#64) v80 ⋆ AcbAt stD (scrPtr + 160#64) vD ⋆
      MagSlot (scrPtr + 240#64) ⋆ WithDom (FmpzPolyAtCap stD pPtr P allocP) dP ⋆ R) m11) :
    CertRealJoinInv ctx pool scrPtr zPtr pPtr scrCap allocP st P dP z0 R 1#64 m11 := by
  have hs1 :=
    q_acbAt_to_slot_sep (by framecalc using hm11 : (AcbAt stD (scrPtr + 80#64) _ ⋆ _) m11)
  have hs2 :=
    q_acbAt_to_slot_sep (by framecalc using hs1 : (AcbAt stD (scrPtr + 160#64) vD ⋆ _) m11)
  exact cert_real_exit256 (vzL := (vw0.1, .ball (RatBall.point 0)))
    (vw0 := (vw0.1, .ball (RatBall.point 0))) h256Le (Or.inr rfl) hwfD hExtLD
    ⟨hconW1, by rw [hz02]; exact ArbVal.contains_point 0⟩
    (fun u hu hpu => huniqW u ⟨hu.1, by
      have hub : u.2.inBall (RatBall.point 0) := hu.2
      have h1 : u.2 ≤ 0 := by
        have := hub.2; change u.2 ≤ CReal.ofRat (0 + 0) at this
        rwa [show (0 : Rat) + 0 = 0 by grind] at this
      have h2 : 0 ≤ u.2 := by
        have := hub.1; change CReal.ofRat (0 - 0) ≤ u.2 at this
        rwa [show (0 : Rat) - 0 = 0 by grind] at this
      have hu2 : u.2 = 0 := CReal.le_antisymm h1 h2
      rw [hu2, ← hz02]; exact hconW2⟩ hpu)
    (fun _ => ⟨hz02, by simp [AcbVal.isReal, ArbVal.isExactZero, RatBall.point]⟩)
    (by framecalc using hs2)

private theorem cert_real_refine_prep {ctx pool scrPtr zPtr pPtr : BitVec 64} {scrCap allocP : Nat}
    {stL stD : PoolState} {P : FmpzPoly} {dP : BitVec 64 → Prop} {vw0 vD vz : AcbVal}
    {v80 : AcbVal} {R : Mem 64 → Prop} {m9 : Mem 64} (hExtD : stL.Extends stD)
    (hm9 : (ArbCtxPtrs ctx pool stD (scrPtr + 256#64) (scrCap - 256) ⋆ AcbAt stL zPtr vz ⋆
      AcbAt stL scrPtr vw0 ⋆ AcbAt stD (scrPtr + 80#64) v80 ⋆
      AcbAt stD (scrPtr + 160#64) vD ⋆ MagSlot (scrPtr + 240#64) ⋆
      WithDom (FmpzPolyAtCap stD pPtr P allocP) dP ⋆ R) m9) :
    (ArbCtxPtrs ctx pool stD (scrPtr + 256#64) (scrCap - 256) ⋆ AcbAt stD zPtr vz ⋆
      AcbAt stD scrPtr vw0 ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
      MagSlot (scrPtr + 240#64) ⋆ WithDom (FmpzPolyAtCap stD pPtr P allocP) dP ⋆ R) m9 := by
  have hm9w0 := sep_mono (P' := AcbAt stD scrPtr vw0) (fun _ h => q_acbAt_mono hExtD h)
    (by framecalc using hm9 : (AcbAt stL scrPtr vw0 ⋆ _) m9)
  have hm9z := sep_mono (P' := AcbAt stD zPtr vz) (fun _ h => q_acbAt_mono hExtD h)
    (by framecalc using hm9w0 : (AcbAt stL zPtr vz ⋆ _) m9)
  have hs1 := q_acbAt_to_slot_sep
    (by framecalc using hm9z : (AcbAt stD (scrPtr + 80#64) _ ⋆ _) m9)
  have hs2 := q_acbAt_to_slot_sep
    (by framecalc using hs1 : (AcbAt stD (scrPtr + 160#64) vD ⋆ _) m9)
  framecalc using hs2

private theorem cert_real_deriv_fail_prep {ctx pool scrPtr zPtr pPtr : BitVec 64}
    {scrCap allocP : Nat} {stL stD : PoolState} {P : FmpzPoly} {dP : BitVec 64 → Prop}
    {vw0 vz : AcbVal} {v80 : AcbVal} {R : Mem 64 → Prop} {m9 : Mem 64} (hExtD : stL.Extends stD)
    (hm9 : (ArbCtxPtrs ctx pool stD (scrPtr + 256#64) (scrCap - 256) ⋆ AcbAt stL zPtr vz ⋆
      AcbAt stL scrPtr vw0 ⋆ AcbAt stD (scrPtr + 80#64) v80 ⋆
      AcbSlot (scrPtr + 160#64) ⋆ MagSlot (scrPtr + 240#64) ⋆
      WithDom (FmpzPolyAtCap stD pPtr P allocP) dP ⋆ R) m9) :
    (ArbCtxPtrs ctx pool stD (scrPtr + 256#64) (scrCap - 256) ⋆ AcbAt stD zPtr vz ⋆
      AcbAt stD scrPtr vw0 ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
      MagSlot (scrPtr + 240#64) ⋆ WithDom (FmpzPolyAtCap stD pPtr P allocP) dP ⋆ R) m9 := by
  have hm9w0 := sep_mono (P' := AcbAt stD scrPtr vw0) (fun _ h => q_acbAt_mono hExtD h)
    (by framecalc using hm9 : (AcbAt stL scrPtr vw0 ⋆ _) m9)
  have hm9z := sep_mono (P' := AcbAt stD zPtr vz) (fun _ h => q_acbAt_mono hExtD h)
    (by framecalc using hm9w0 : (AcbAt stL zPtr vz ⋆ _) m9)
  have hs1 := q_acbAt_to_slot_sep
    (by framecalc using hm9z : (AcbAt stD (scrPtr + 80#64) _ ⋆ _) m9)
  framecalc using hs1

theorem qqbar_poly_cert_real_wp (Γ : Env)
    (hAcbReal : Γ.Has "acb_is_real" acbIsRealFullSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hArbCon0 : Γ.Has "arb_contains_zero" arbContainsZeroFullSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec)
    (hArbSet : Γ.Has "arb_set" arbSetFullSpec)
    (hArfGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hArfZero : Γ.Has "arf_zero" arfZeroSpec)
    (hMagSet : Γ.Has "mag_set" magSetSpec)
    (hClamp : Γ.Has "qqbar_clamp_prec" qqbarClampPrecSpec)
    (hDeriv : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    (hAcbCon0 : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec) :
    ∀ xs m Q X, qqbarPolyCertRealSpec xs m Q X → Func.wp Γ qqbar_poly_cert_real.body xs m Q X := by
  rintro ⟨ctx, zPtr, pPtr, ⟨⟩⟩ m Q X
    ⟨pool, scrPtr, scrCap, st, P, allocP, dP, vz, z0, R, hwf, hPne, hroot, hcon, huniq, hm, hQ⟩
  dsimp only [Func.wp, qqbar_poly_cert_real, qqbar_poly_cert_real_body]
  have hReadsP := fmpzPolyAtCap_reads (m := m) (by
    have h1 :=
      withDom_elim (by framecalc using hm : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m)
    framecalc using h1 : (FmpzPolyAtCap st pPtr P allocP ⋆ _) m)
  obtain ⟨_, _, _, hPnorm, _, _, hlt, _, _, hldLen, _, _⟩ := hReadsP
  refine wp_join_group
    (fun _ mF => m = mF ∧ z0.2 = 0 ∧
      ∀ w : CComplex, AcbVal.contains w (vz.1, ArbVal.ball (RatBall.point 0)) →
        evalZPolyC P w = (0, 0) → w = z0)
    (fun _ _ mF hFast => ?_) (fun Jfast hJfast => ?_)
  · rcases hFast with ⟨rfl, hz02, huniqR⟩
    have hzu := q_acbAt_unpack (by framecalc using hm : (AcbAt st zPtr vz ⋆ _) m)
    wp_unfold
    refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, _, hwf, q_arbAt_to_slot_sep (by framecalc using hzu :
      (ArbAt st (zPtr + 40#64) vz.2 ⋆ _) m), fun m1 hm1 => ?_⟩
    wp_unfold
    have hzp :=
      q_acbAt_pack (by framecalc using hm1 :
        (ArbAt st zPtr vz.1 ⋆ ArbAt st (zPtr + 40#64) _ ⋆ _) m1)
    exact hQ 1#64 st (vz.1, .ball (RatBall.point 0)) m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)
      ⟨hcon.1, hz02 ▸ ArbVal.contains_point 0⟩ huniqR
      (fun _ =>
        ⟨hz02, by simp [AcbVal.isReal, ArbVal.isExactZero, RatBall.point]⟩) (by framecalc using hzp)
  · wp_unfold; refine ⟨BitVec.ofNat 64 P.length, hldLen, ?_⟩
    fbranch hlin hnonlin
    · have hlen2 : P.length = 2 := by
        have := congrArg BitVec.toNat hlin
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
      rcases P with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;> simp at hlen2
      have hc1Nz : c1 ≠ 0 := by have :=
        zPolyIsNormal_last_ne_zero hPnorm (by simp); simpa using this
      have hz02 : z0.2 = 0 := by
        rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_linear_iff hc1Nz] at hroot; rw [hroot]
      exact hJfast () m ⟨rfl, hz02, fun w _ hpw => by
        rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_linear_iff hc1Nz] at hpw hroot
        exact hpw.trans hroot.symm⟩
    · refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
      refine ⟨st, vz, _, hwf, by framecalc using hm, ?_⟩
      dsimp only; fbranch hreal hcmplx
      · have hzx2 : z0.2 = 0 := by
          have hre : vz.2.isExactZero = true := by
            cases h : vz.2.isExactZero <;> simp [AcbVal.isReal, h] at hreal ⊢
          cases h2 : vz.2 with
          | indet => simp [h2, ArbVal.isExactZero] at hre
          | ball b =>
            have hc2 :=
              hcon.2; rw [h2] at hre hc2; simp only [ArbVal.isExactZero, decide_eq_true_eq] at hre
            have hl := hc2.1; have hu := hc2.2; rw [hre.1, hre.2] at hl hu
            exact CReal.le_antisymm (by grind) (by grind)
        exact hJfast () m ⟨rfl, hzx2, fun w hw hpw => huniq w ⟨hw.1, by
          have h1 : w.2 ≤ 0 := by
            have := hw.2.2; change w.2 ≤ CReal.ofRat (0 + 0) at this
            rwa [show (0 : Rat) + 0 = 0 by grind] at this
          have h2 : 0 ≤ w.2 := by
            have := hw.2.1; change CReal.ofRat (0 - 0) ≤ w.2 at this
            rwa [show (0 : Rat) - 0 = 0 by grind] at this
          have hw2 : w.2 = 0 := CReal.le_antisymm h1 h2
          rw [hw2, ← hzx2]; exact hcon.2⟩ hpw⟩
      · obtain ⟨hcap58, hscrPos, hscrFit, hctxA⟩ := arbCtxPtrs_to_acbCtx
          (by framecalc using hm : (ArbCtxPtrs ctx pool st scrPtr scrCap ⋆ _) m)
        have hldP :=
          arbCtxPtrs_load_pool (by framecalc using hm :
            (ArbCtxPtrs ctx pool st scrPtr scrCap ⋆ _) m)
        wp_unfold; refine ⟨pool, hldP, ?_⟩
        refine wp_call_spec hArbCon0 ?_; dsimp only [vals, Arg.val]
        refine ⟨st, vz.2, _, hwf, q_arbReads_of_arbAt
          (by have h :=
            q_acbAt_unpack (by framecalc using hm : (AcbAt st zPtr vz ⋆ _) m); framecalc using h),
          by unfold AcbCtxPtrs at hctxA; framecalc using hctxA, fun rc0 _ _ => ?_⟩
        dsimp only; fbranch hno0 hhas0
        · wp_unfold
          exact hQ 0#64 st vz m (Or.inl rfl) hwf (PoolState.Extends.refl st) hcon huniq
            (fun h => absurd h (by decide)) hm
        · have hldScr :=
            arbCtxPtrs_load_scr (by framecalc using hm :
              (ArbCtxPtrs ctx pool st scrPtr scrCap ⋆ _) m)
          have hldCap :=
            arbCtxPtrs_load_cap (by framecalc using hm :
              (ArbCtxPtrs ctx pool st scrPtr scrCap ⋆ _) m)
          wp_unfold; refine ⟨scrPtr, hldScr, BitVec.ofNat 64 scrCap, hldCap, ?_⟩
          let JoinInv : BitVec 64 → Mem 64 → Prop :=
            CertRealJoinInv ctx pool scrPtr zPtr pPtr scrCap allocP st P dP z0 R
          have h16Al :
            (((if (16 : BitVec 64).toNat = 0 then 8 else (16 : BitVec 64).toNat) + 7) / 8) * 8 =
              16 := by decide
          have h240Al :
            (((if (3 * 80 : BitVec 64).toNat = 0 then 8 else (3 * 80 : BitVec 64).toNat) +
              7) / 8) * 8 = 240 := by decide
          refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, scrPtr, scrCap,
            BiPool.At pool st ⋆ AcbAt st zPtr vz ⋆ WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R,
            hcap58, hscrPos, hscrFit, by unfold AcbCtxPtrs at hctxA; framecalc using hctxA,
            fun w m1 hwRes => ?_⟩
          dsimp only
          rcases hwRes with ⟨rfl, hm1⟩ | ⟨hwEq, hwNe, h240Le, hm1⟩
          · refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit, by framecalc using hm1,
              fun imHi m2 himRes => ?_⟩
            dsimp only
            fjoin_vars (inv := JoinInv)
            · intro hInv; wp_unfold
              exact cert_real_join_body hcap58 hscrPos hscrFit hQ _ _ hInv
            · fbranch h0 hnz
              · exact absurd rfl h0
              · wp_unfold
                rcases himRes with ⟨_, hm2⟩ | ⟨_, _, h16Le, hm2⟩
                · exact hJ 0#64 m2 ⟨st, 0, vz, Or.inl rfl, hwf, PoolState.Extends.refl st,
                    Nat.zero_le _, hcon, huniq, fun h => absurd h (by decide), by
                      have ha := acbCtxPtrs_to_arbCtx (m := m2) hcap58 hscrPos hscrFit
                        (by unfold AcbCtxPtrs; framecalc using hm2 :
                          (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ _) m2)
                      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero,
                        region_zero]
                      framecalc using ha⟩
                · rw [h16Al] at h16Le hm2
                  have hb := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h16Le
                  exact hJ 0#64 m2 ⟨st, 16, vz, Or.inl rfl, hwf, PoolState.Extends.refl st,
                    h16Le, hcon, huniq, fun h => absurd h (by decide), by
                      have ha := acbCtxPtrs_to_arbCtx (m := m2) hb.1 hb.2.1 hb.2.2
                        (by unfold AcbCtxPtrs; framecalc using hm2 :
                          (AcbCtxPtrs ctx pool st (scrPtr + 16#64) (scrCap - 16) ⋆ _) m2)
                      framecalc using ha⟩
          · rw [h240Al] at h240Le hm1
            have hs1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h240Le
            refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, scrPtr + 240#64, scrCap - 240, _, hs1.1, hs1.2.1, hs1.2.2,
              by framecalc using hm1, fun imHi m2 himRes => ?_⟩
            dsimp only
            fjoin_vars (inv := JoinInv)
            · intro hInv; wp_unfold
              exact cert_real_join_body hcap58 hscrPos hscrFit hQ _ _ hInv
            · fbranch hwNz hwZ
              · fbranch himNz himZ
                · rcases himRes with ⟨him0, _⟩ | ⟨himEq, _, h16Le, hm2⟩
                  · exact absurd him0 himNz
                  · rw [h16Al] at h16Le hm2
                    have h256Le : 256 ≤ scrCap := by omega
                    have hs2 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h256Le
                    rw [show scrPtr + 240#64 + 16#64 = scrPtr + 256#64 by
                      rw [BitVec.add_assoc]; rfl,
                        show scrCap - 240 - 16 = scrCap - 256 by omega] at hm2
                    have hcarved := cert_real_region256_carve
                      (by framecalc using hm2 :
                        (region scrPtr 240 ⋆ region (scrPtr + 240#64) 16 ⋆ _) m2)
                    refine wp_call_spec (hAcbSet.of_le Spec.le_or_left) ?_;
                    dsimp only [vals, Arg.val]
                    refine ⟨st, vz, _, hwf, by rw [hwEq]; framecalc using hcarved, fun m3 hm3 => ?_⟩
                    rw [hwEq] at hm3
                    refine wp_call_spec hMaxBits ?_; dsimp only [vals, Arg.val]
                    refine ⟨st, P, allocP, dP, _, hwf, by framecalc using hm3, fun _ => ?_⟩
                    dsimp only; wp_unfold
                    have hldLen3 : loadVal m3 i64 (pPtr + 8#64) = some (BitVec.ofNat 64 P.length) :=
                      by
                      have hR3 := fmpzPolyAtCap_reads (m := m3) (by
                        have h1 :=
                          withDom_elim (by framecalc using hm3 :
                            (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m3)
                        framecalc using h1 : (FmpzPolyAtCap st pPtr P allocP ⋆ _) m3)
                      obtain ⟨_, _, _, _, _, _, _, _, _, hL, _, _⟩ := hR3; exact hL
                    refine ⟨BitVec.ofNat 64 P.length, hldLen3, ?_⟩
                    -- Precision-doubling loop (`prec = 64, 128, ..., 16384`) with `break`
                    refine wp_join_group (fun xs mB => JoinInv xs.1 mB)
                      (fun _ xs mB hI => by wp_unfold; exact hJ xs.1 mB hI) (fun Jbrk hJbrk => ?_)
                    fwhile_vars (μ := fun pr => 4097 - pr.toNat)
                      (inv := fun pr mL =>
                        ∃ (stL : PoolState) (vw0 : AcbVal),
                          stL.Wf ∧ st.Extends stL ∧ 128 ≤ pr.toNat ∧ pr.toNat ≤ 8192 ∧
                          vw0.contains z0 ∧
                          (∀ u : CComplex, vw0.contains u → evalZPolyC P u = (0, 0) → u = z0) ∧
                          (ArbCtxPtrs ctx pool stL (scrPtr + 256#64) (scrCap - 256) ⋆
                           AcbAt stL zPtr vz ⋆ AcbAt stL scrPtr vw0 ⋆
                           AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
                           MagSlot (scrPtr + 240#64) ⋆
                           WithDom (FmpzPolyAtCap stL pPtr P allocP) dP ⋆ R) mL)
                    · rintro ⟨stL, vw0, hwfL, hExtL, hprLo, hprHi, hconW, huniqW, hmL⟩
                      fbranch hleMax hgtMax
                      · have hprLe : pr.toNat ≤ 4096 := hleMax
                        obtain ⟨_, _, _, hmLa⟩ :=
                          arbCtxPtrs_to_acbCtx (by framecalc using hmL :
                            (ArbCtxPtrs ctx pool stL _ _ ⋆ _) mL)
                        have hw0U :=
                          q_acbAt_unpack (by unfold AcbCtxPtrs at hmLa; framecalc using hmLa :
                            (AcbAt stL scrPtr vw0 ⋆ _) mL)
                        wp_unfold
                        refine wp_call_spec hArbCon0 ?_; dsimp only [vals, Arg.val]
                        refine ⟨stL, vw0.2, _, hwfL,
                          q_arbReads_of_arbAt (by
                            rw [hwEq, show (0 : BitVec 64) * 80 = 0#64 by decide, BitVec.add_zero]
                            framecalc using hw0U : (ArbAt stL (w + 0 * 80 + 40) vw0.2 ⋆ _) mL),
                          by framecalc using hw0U, fun rc0 _ _ => ?_⟩
                        dsimp only; fbranch hno0L hhas0L
                        · wp_unfold
                          exact hJbrk (0#64, pr, ()) mL (cert_real_exit256 h256Le (Or.inl rfl) hwfL
                            hExtL hcon huniq (fun h => by cases h) hmL)
                        · have hw1U :=
                            q_acbSlot_unpack (by framecalc using hw0U :
                              (AcbSlot (scrPtr + 80#64) ⋆ _) mL)
                          have hne10 :=
                            q_arbUnaryPre_of_disj (by framecalc using hw1U :
                              (ArbSlot (scrPtr + 80#64) ⋆ ArbAt stL scrPtr vw0.1 ⋆ _) mL)
                          have hpre10 := hne10.2
                          have hw00 : w + (0 : BitVec 64) * 80 = scrPtr := by
                            rw [hwEq, show (0 : BitVec 64) * 80 = 0#64 by decide, BitVec.add_zero]
                          have hw10 : w + (1 : BitVec 64) * 80 = scrPtr + 80#64 := by
                            rw [hwEq, show (1 : BitVec 64) * 80 = 80#64 by decide]
                          wp_unfold
                          refine wp_call_spec hArbSet ?_; dsimp only [vals, Arg.val]
                          refine ⟨stL, vw0.1, _, hwfL, by
                            rw [hw10, hw00]; framecalc using hpre10, fun m4 hm4 => ?_⟩
                          have hm4r := q_arbUnaryRest_of_disj hne10.1
                            (by rw [hw10, hw00] at hm4; framecalc using hm4 :
                              (ArbUnaryRest stL (scrPtr + 80#64) scrPtr vw0.1 ⋆ _) m4)
                          obtain ⟨mIm, rIm, hrelIm, hw0imU⟩ := q_arbAt_unpack
                            (by framecalc using hm4r : (ArbAt stL (scrPtr + 40#64) vw0.2 ⋆ _) m4)
                          wp_unfold
                          refine wp_call_spec hArfGetMag ?_; dsimp only [vals, Arg.val]
                          refine ⟨stL, mIm, _, hwfL,
                            arfReads_of_arfAt (by rw [hw00]; framecalc using hw0imU :
                              (ArfAt stL (w + 0 * 80 + 40) mIm ⋆ _) m4),
                            by rw [himEq]; framecalc using hw0imU, fun v0 m5 hv0 _ hm5 => ?_⟩
                          rw [himEq] at hm5
                          obtain ⟨v0m, v0e, hw0m, hvv0, hl00, hl01⟩ := magAt_load_pair
                            (by framecalc using hm5 : (MagAt (scrPtr + 240#64) v0 ⋆ _) m5)
                          obtain ⟨rim, rie, hwri, hvri, hlri0, hlri1⟩ := magAt_load_pair
                            (by framecalc using hm5 : (MagAt (scrPtr + 40#64 + 24#64) rIm ⋆ _) m5)
                          wp_unfold
                          refine wp_call_spec hMagAdd ?_; dsimp only [vals, Arg.val]
                          refine ⟨v0m, v0e, rim, rie, _, by rw [himEq]; exact hl00, by
                            rw [himEq]; exact hl01,
                            by rw [hw00, show scrPtr + (64 : BitVec 64) = scrPtr + 40#64 + 24#64 by
                              rw [BitVec.add_assoc]; rfl]; exact hlri0,
                            by rw [hw00, show scrPtr + (64 : BitVec 64) = scrPtr + 40#64 + 24#64 by
                              rw [BitVec.add_assoc]; rfl]; exact hlri1, hw0m, hwri,
                            by rw [himEq]; exact magAt_to_slot_sepQ (by framecalc using hm5 :
                              (MagAt (scrPtr + 240#64) v0 ⋆ _) m5),
                            fun imVal m6 himAdd hm6 => ?_⟩
                          rw [himEq] at hm6
                          have hw1imU :=
                            q_arbSlot_unpack (by framecalc using hm6 :
                              (ArbSlot (scrPtr + 80#64 + 40#64) ⋆ _) m6)
                          wp_unfold
                          refine wp_call_spec hArfZero ?_; dsimp only [vals, Arg.val]
                          refine ⟨stL, _, hwfL, by rw [hw10]; framecalc using hw1imU,
                            fun m7 hm7 => ?_⟩
                          obtain ⟨imM, imE, hwim, hvim, hlim0, hlim1⟩ := magAt_load_pair
                            (by framecalc using hm7 : (MagAt (scrPtr + 240#64) imVal ⋆ _) m7)
                          wp_unfold
                          refine wp_call_spec hMagSet ?_; dsimp only [vals, Arg.val]
                          refine ⟨imM, imE, _, by rw [himEq]; exact hlim0, by
                            rw [himEq]; exact hlim1, hwim,
                            by rw [hw10]; framecalc using hm7, fun m8 hm8 => ?_⟩
                          have hImNn := cert_real_im_nonneg hvim
                          rw [hw10, hvim] at hm8
                          obtain ⟨vSymIm, hvSymEq, hw1imP⟩ := q_arb_pack_zero_mag (m := m8) hImNn
                            (by framecalc using hm8 :
                              (ArfAt stL (scrPtr + 80#64 + 40#64) (.finite 0) ⋆
                                MagAt (scrPtr + 80#64 + 40#64 + 24#64) imVal ⋆ _) m8)
                          have hw1P := q_acbAt_pack (by framecalc using hw1imP :
                            (ArbAt stL (scrPtr + 80#64) vw0.1 ⋆
                              ArbAt stL (scrPtr + 80#64 + 40#64) vSymIm ⋆ _) m8)
                          have hw0imP := q_arbAt_pack hrelIm (by framecalc using hw1P :
                            (ArfAt stL (scrPtr + 40#64) mIm ⋆ MagAt (scrPtr + 40#64 + 24#64) rIm ⋆
                              _) m8)
                          have hw0P := q_acbAt_pack (by framecalc using hw0imP :
                            (ArbAt stL scrPtr vw0.1 ⋆ ArbAt stL (scrPtr + 40#64) vw0.2 ⋆ _) m8)
                          have hm8ctx := acbCtxPtrs_to_arbCtx (m := m8) hs2.1 hs2.2.1 hs2.2.2
                            (by unfold AcbCtxPtrs; framecalc using hw0P :
                              (AcbCtxPtrs ctx pool stL (scrPtr + 256#64) (scrCap - 256) ⋆ _) m8)
                          have hm8s :=
                            magAt_to_slot_sepQ (by framecalc using hm8ctx :
                              (MagAt (scrPtr + 240#64) imVal ⋆ _) m8)
                          wp_unfold
                          refine wp_call_spec hClamp ?_; dsimp only [vals, Arg.val]
                          have hw1s : w + BitVec.signExtend 64 (1 : BitVec 32) * 80 = scrPtr +
                            80#64 := by
                            rw [hwEq, show BitVec.signExtend 64 (1 : BitVec 32) * 80 = 80#64 by
                              decide]
                          have hw2s : w + BitVec.signExtend 64 (2 : BitVec 32) * 80 = scrPtr +
                            160#64 := by
                            rw [hwEq, show BitVec.signExtend 64 (2 : BitVec 32) * 80 = 160#64 by
                              decide]
                          -- `if (qqbar_eval_poly_deriv_acb(ctx, w + 2, p, w + 1, wp) != 0 &&
                          -- acb_contains_zero(pool, w + 2) == 0)`
                          refine wp_join_group
                            (fun _ mR => ∃ stR : PoolState, stR.Wf ∧ st.Extends stR ∧
                              (ArbCtxPtrs ctx pool stR (scrPtr + 256#64) (scrCap - 256) ⋆
                               AcbAt stR zPtr vz ⋆ AcbAt stR scrPtr vw0 ⋆
                               AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
                               MagSlot (scrPtr + 240#64) ⋆
                               WithDom (FmpzPolyAtCap stR pPtr P allocP) dP ⋆ R) mR)
                            (fun _ _ mR hRef => ?_) (fun Jref hJref => ?_)
                          · rcases hRef with ⟨stR, hwfR, hExtR, hmR⟩
                            refine wp_call_spec hRefine ?_; dsimp only [vals, Arg.val]
                            refine ⟨pool, scrPtr + 256#64, scrCap - 256, stR, P, allocP, dP, vw0,
                              z0, _,
                              hwfR, hPne, hroot, hconW, huniqW, by rw [hwEq]; framecalc using hmR,
                              fun rcRef stN vwN mN _ hwfN hExtN =>
                                ⟨fun h1 hconN huniqN hmN => ?_, fun h0 hmN => ?_⟩⟩
                            · subst h1; rw [hwEq] at hmN; dsimp only; fbranch hfailN hokN
                              · exact absurd hfailN (by decide)
                              · wp_unfold
                                have h2pr : (pr * 2#64).toNat = 2 * pr.toNat := by
                                  rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
                                    Nat.mod_eq_of_lt (by omega)]; omega
                                have hmNz :=
                                  sep_mono (P' := AcbAt stN zPtr vz) (fun _ h =>
                                    q_acbAt_mono hExtN h)
                                  (by framecalc using hmN : (AcbAt stR zPtr vz ⋆ _) mN)
                                exact hBack (pr * 2#64) mN (by rw [h2pr]; omega)
                                  ⟨stN, vwN, hwfN, PoolState.Extends.trans hExtR hExtN,
                                    by rw [h2pr]; omega, by rw [h2pr]; omega, hconN, huniqN, by
                                      framecalc using hmNz⟩
                            · subst h0; rw [hwEq] at hmN; dsimp only; fbranch hfailN hokN
                              · wp_unfold
                                have hmNz :=
                                  sep_mono (P' := AcbAt stN zPtr vz) (fun _ h =>
                                    q_acbAt_mono hExtN h)
                                  (by framecalc using hmN : (AcbAt stR zPtr vz ⋆ _) mN)
                                have hr256 :=
                                  cert_real_region256_collapse (m := mN) (by framecalc using hmNz)
                                exact hJbrk (0#64, pr, ()) mN ⟨stN, 256, vz, Or.inl rfl, hwfN,
                                  PoolState.Extends.trans hExtR hExtN,
                                  h256Le, hcon, huniq, (fun h => by cases h), by
                                    framecalc using hr256⟩
                              · exact absurd rfl hokN
                          · wp_unfold
                            refine wp_call_spec hDeriv ?_; dsimp only [vals, Arg.val]
                            refine ⟨pool, scrPtr + 256#64, scrCap - 256, stL, P, allocP, dP,
                              (vw0.1, vSymIm), _,
                              hwfL, by rw [hw2s, hw1s]; framecalc using hm8s,
                              fun rcD stD vD m9 _ hwfD hExtD =>
                                ⟨fun h1 hD hm9 => ?_, fun h0 hm9 => ?_⟩⟩
                            · subst h1; rw [hw2s, hw1s] at hm9; dsimp only; fbranch hdOk hdBad
                              · have hExtLD := PoolState.Extends.trans hExtL hExtD
                                obtain ⟨_, _, _, hm9a⟩ :=
                                  arbCtxPtrs_to_acbCtx (by framecalc using hm9 :
                                    (ArbCtxPtrs ctx pool stD _ _ ⋆ _) m9)
                                wp_unfold
                                refine wp_call_spec hAcbCon0 ?_; dsimp only [vals, Arg.val]
                                refine ⟨stD, vD, _, hwfD, by
                                  unfold AcbCtxPtrs at hm9a; rw [hw2s]; framecalc using hm9a,
                                  fun rcZ _ hNoZ => ?_⟩
                                dsimp only; fbranch hCert0 hHasZ
                                -- Certified real! `z0.2 = 0` by `cert_real_sym_contains` +
                                -- `qqbar_unique_root_of_any_deriv_encl`!
                                · have hz02 := cert_real_branch_ok_z0_imag hrelIm hconW.2 hv0
                                    (by rw [hvv0, hvri] at himAdd; exact himAdd) hvSymEq hroot hD
                                    (hNoZ hCert0) hconW.1
                                  have hm9w0 :=
                                    sep_mono (P' := AcbAt stD scrPtr vw0) (fun _ h =>
                                      q_acbAt_mono hExtD h)
                                    (by framecalc using hm9 : (AcbAt stL scrPtr vw0 ⋆ _) m9)
                                  have hm9z :=
                                    sep_mono (P' := AcbAt stD zPtr vz) (fun _ h =>
                                      q_acbAt_mono hExtD h)
                                    (by framecalc using hm9w0 : (AcbAt stL zPtr vz ⋆ _) m9)
                                  have hw0u :=
                                    q_acbAt_unpack (by framecalc using hm9z :
                                      (AcbAt stD scrPtr vw0 ⋆ _) m9)
                                  wp_unfold
                                  refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
                                  refine ⟨stD, _, hwfD,
                                    q_arbAt_to_slot_sep (by rw [hw00]; framecalc using hw0u :
                                    (ArbAt stD (w + 0 * 80 + 40) vw0.2 ⋆ _) m9), fun m10 hm10 => ?_⟩
                                  have hw0r :=
                                    q_acbAt_pack (by rw [hw00] at hm10; framecalc using hm10 :
                                    (ArbAt stD scrPtr vw0.1 ⋆ ArbAt stD (scrPtr + 40#64) _ ⋆ _) m10)
                                  refine wp_call_spec (hAcbSet.of_le Spec.le_or_left) ?_;
                                  dsimp only [vals, Arg.val]
                                  refine ⟨stD, (vw0.1, .ball (RatBall.point 0)), _, hwfD,
                                    by rw [hwEq]; have h10s :=
                                      q_acbAt_to_slot_sep (by framecalc using hw0r :
                                        (AcbAt stD zPtr vz ⋆ _) m10); framecalc using h10s,
                                    fun m11 hm11 => ?_⟩
                                  rw [hwEq] at hm11
                                  wp_unfold
                                  exact hJbrk (1#64, pr, ()) m11
                                    (cert_real_branch_ok_pack h256Le hwfD hExtLD hconW.1 hconW.2
                                      hz02 huniqW (by framecalc using hm11))
                                · wp_unfold
                                  exact hJref () m9
                                    ⟨stD, hwfD, hExtLD, cert_real_refine_prep hExtD
                                      (by framecalc using hm9)⟩
                              · exact absurd hdBad (by decide)
                            · subst h0; rw [hw2s, hw1s] at hm9; dsimp only; fbranch hdBad hdOk
                              · exact absurd hdBad (by decide)
                              · wp_unfold
                                exact hJref () m9 ⟨stD, hwfD, PoolState.Extends.trans hExtL hExtD,
                                  cert_real_deriv_fail_prep hExtD (by framecalc using hm9)⟩
                      · wp_unfold
                        exact hJbrk (0#64, pr, ()) mL (cert_real_exit256 h256Le (Or.inl rfl) hwfL
                          hExtL hcon huniq (fun h => by cases h) hmL)
                    · wp_unfold
                      have hm3ctx := acbCtxPtrs_to_arbCtx (m := m3) hs2.1 hs2.2.1 hs2.2.2
                        (by unfold AcbCtxPtrs; framecalc using hm3 :
                          (AcbCtxPtrs ctx pool st (scrPtr + 256#64) (scrCap - 256) ⋆ _) m3)
                      exact hJ 128#64 m3 ⟨st, vz, hwf, PoolState.Extends.refl st, by decide, by
                        decide, hcon, huniq, by framecalc using hm3ctx⟩
                · rcases himRes with ⟨_, hm2⟩ | ⟨_, hne, _⟩
                  · wp_unfold
                    exact hJ 0#64 m2 ⟨st, 240, vz, Or.inl rfl, hwf, PoolState.Extends.refl st,
                      h240Le, hcon, huniq, fun h => absurd h (by decide), by
                        have ha := acbCtxPtrs_to_arbCtx (m := m2) hs1.1 hs1.2.1 hs1.2.2
                          (by unfold AcbCtxPtrs; framecalc using hm2 :
                            (AcbCtxPtrs ctx pool st (scrPtr + 240#64) (scrCap - 240) ⋆ _) m2)
                        framecalc using ha⟩
                  · exact absurd himZ hne
              · exact absurd hwZ hwNe

theorem qqbar_is_real_wp (Γ : Env)
    (hAcbReal : Γ.Has "acb_is_real" acbIsRealFullSpec)
    (hArbCon0 : Γ.Has "arb_contains_zero" arbContainsZeroFullSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hCertReal : Γ.Has "qqbar_poly_cert_real" qqbarPolyCertRealSpec) :
    ∀ xs m Q X, qqbarIsRealFullSpec xs m Q X → Func.wp Γ qqbar_is_real.body xs m Q X := by
  rintro ⟨ctx, xPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, zx, dX, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_is_real, qqbar_is_real_body]
  obtain ⟨enc, allocX, dPX, dEX, hne, hroot, hcon, huniq, hdXEq, hu⟩ :=
    qqbarIsoAt_withDom_unpack (by framecalc using hm :
      (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m)
  obtain ⟨_, _, _, hPnorm, _, _, hlt, _, _, hldLen, _, _⟩ := fmpzPolyAtCap_reads (m := m) (by
    have h1 :=
      withDom_elim (by framecalc using hu : (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆ _) m)
    framecalc using h1 : (FmpzPolyAtCap st xPtr Px allocX ⋆ _) m)
  wp_unfold; refine ⟨BitVec.ofNat 64 Px.length, hldLen, ?_⟩
  fbranch hlin hnonlin
  · have hlen2 : Px.length = 2 := by
      have := congrArg BitVec.toNat hlin
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
    rcases Px with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;> simp at hlen2
    have hc1Nz : c1 ≠ 0 := by have := zPolyIsNormal_last_ne_zero hPnorm (by simp); simpa using this
    have hz2 : zx.2 = 0 := by
      rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_linear_iff hc1Nz] at hroot; rw [hroot]
    exact hQ 1#64 st m (Or.inr rfl) hwfSt (PoolState.Extends.refl st) (fun _ => hz2) hm
  · refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
    refine ⟨st, enc, _, hwfSt, withDom_elim (by framecalc using hu :
      (WithDom (AcbAt st (xPtr + 24#64) enc) dEX ⋆ _) m), ?_⟩
    dsimp only; fbranch hreal hcmplx
    · have hz2 : zx.2 = 0 := by
        have hre : enc.2.isExactZero = true := by
          cases h : enc.2.isExactZero <;> simp [AcbVal.isReal, h] at hreal ⊢
        cases h2 : enc.2 with
        | indet => simp [h2, ArbVal.isExactZero] at hre
        | ball b =>
          have hc2 :=
            hcon.2; rw [h2] at hre hc2; simp only [ArbVal.isExactZero, decide_eq_true_eq] at hre
          have hl := hc2.1; have hu' := hc2.2; rw [hre.1, hre.2] at hl hu'
          exact CReal.le_antisymm (by grind) (by grind)
      exact hQ 1#64 st m (Or.inr rfl) hwfSt (PoolState.Extends.refl st) (fun _ => hz2) hm
    · obtain ⟨hcap58, hscrPos, hscrFit, hctxU⟩ := qqbarCtxPtrs_unpack
        (by framecalc using hm :
          (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
      wp_unfold; refine ⟨arbPtr, loadVal_cell64 (by framecalc using hctxU),
        poolPtr, loadVal_cell64 (by framecalc using hctxU), ?_⟩
      refine wp_call_spec hArbCon0 ?_; dsimp only [vals, Arg.val]
      refine ⟨st, enc.2, _, hwfSt, q_arbReads_of_arbAt
        (by have h1 := q_acbAt_unpack (withDom_elim (by framecalc using hu :
              (WithDom (AcbAt st (xPtr + 24#64) enc) dEX ⋆ _) m))
            rw [show xPtr + 24#64 + 40#64 = xPtr + 64#64 by rw [BitVec.add_assoc]; rfl] at h1
            framecalc using h1),
        by framecalc using hctxU, fun rc0 _ _ => ?_⟩
      dsimp only; fbranch hno0 hhas0
      · exact hQ 0#64 st m (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
          (fun h => absurd h (by decide)) hm
      · wp_unfold; refine ⟨arbPtr, loadVal_cell64 (by framecalc using hctxU),
          scrPtr, loadVal_cell64 (by framecalc using hctxU),
          BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hctxU), ?_⟩
        refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit, by framecalc using hctxU,
          fun z m1 hzRes => ?_⟩
        dsimp only
        let JoinIsR : BitVec 64 → Mem 64 → Prop := fun rJ mJ =>
          ∃ (stJ : PoolState) (used : Nat),
            (rJ = 0#64 ∨ rJ = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧ used ≤ scrCap ∧
            (rJ = 1#64 → zx.2 = 0) ∧
            (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ ar (scrPtr + BitVec.ofNat 64 used)
              (scrCap - used) ⋆
             region scrPtr used ⋆ WithDom (QqbarIsoAt stJ xPtr Px zx) dX ⋆ R) mJ
        fjoin_vars (inv := fun rJ mJ => JoinIsR rJ mJ)
        · rintro ⟨stJ, used, h01, hwfJ, hExtJ, hleU, hRealJ, hmJ⟩
          wp_unfold
          have ha :=
            qqbarCtxPtrs_to_arbCtx (m :=
              mJ) (by framecalc using hmJ :
                (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ ar _ _ ⋆ _) mJ)
          obtain ⟨hok1, hok2, hmR⟩ :=
            q_qqbarCtx_restore_region (m := mJ) hcap58 hscrPos hscrFit hleU (by framecalc using hmJ)
          exact ⟨hok1, hok2, hQ rJ stJ _ h01 hwfJ hExtJ hRealJ (by framecalc using hmR)⟩
        · fbranch hzNz hzZ
          · rcases hzRes with ⟨h0, _⟩ | ⟨hzEq, _, h80Le, hm1⟩
            · exact absurd h0 hzNz
            · have h80Al :
                (((if (80 : BitVec 64).toNat = 0 then 8 else (80 : BitVec 64).toNat) + 7) / 8) * 8 =
                  80 := by decide
              rw [h80Al] at h80Le hm1
              have hsub1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h80Le
              have hzSlot := sep_mono (P' := AcbSlot scrPtr) (fun _ h => q_region80_to_acbSlot h)
                (by framecalc using hm1 : (region scrPtr 80 ⋆ _) m1)
              obtain ⟨enc1, allocX1, dPX1, dEX1, hne1, hroot1, hcon1, huniq1, hdXEq1, hm1u⟩ :=
                qqbarIsoAt_withDom_unpack (by framecalc using hzSlot :
                  (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m1)
              wp_unfold; refine wp_call_spec (hAcbSet.of_le Spec.le_or_left) ?_;
              dsimp only [vals, Arg.val]
              refine ⟨st, enc1, _, hwfSt, by
                have h1 :=
                  withDom_elim (by framecalc using hm1u :
                    (WithDom (AcbAt st (xPtr + 24#64) enc1) dEX1 ⋆ _) m1)
                rw [hzEq]; framecalc using h1, fun m2 hm2 => ?_⟩
              rw [hzEq] at hm2
              refine wp_call_spec hCertReal ?_; dsimp only [vals, Arg.val]
              refine ⟨poolPtr, scrPtr + 80#64, scrCap - 80, st, Px, allocX1, dPX1, enc1, zx, _,
                hwfSt,
                hne1, hroot1, hcon1, huniq1,
                by rw [hzEq]; have ha := acbCtxPtrs_to_arbCtx (m := m2) hsub1.1 hsub1.2.1 hsub1.2.2
                     (by unfold AcbCtxPtrs; framecalc using hm2 :
                       (AcbCtxPtrs arbPtr poolPtr st (scrPtr + 80#64) (scrCap - 80) ⋆ _) m2)
                   framecalc using ha,
                fun r st1 vz' m3 hr01 hwf1 hExt1 _ _ hCert hm3 => ?_⟩
              rw [hzEq] at hm3; dsimp only; wp_unfold
              have hreg80 :=
                q_acbAt_to_region80_sep (by framecalc using hm3 : (AcbAt st1 scrPtr vz' ⋆ _) m3)
              have hctx' := q_qqbarCtx_of_arbCtx (m := m3) (by framecalc using hreg80)
              have hctx'a :=
                sep_mono (P' := AcbAt st1 (xPtr + 24#64) enc1) (fun _ h => q_acbAt_mono hExt1 h)
                (by framecalc using hctx' : (AcbAt st (xPtr + 24#64) enc1 ⋆ _) m3)
              have hXE := q_withDom_acbSlot_to_at'
                (q_withDom_acbSlot_of_at (by framecalc using hm1u :
                  (WithDom (AcbAt st (xPtr + 24#64) enc1) dEX1 ⋆ _) m1))
                (by framecalc using hctx'a : (AcbAt st1 (xPtr + 24#64) enc1 ⋆ _) m3)
              have hXIso :=
                qqbarIsoAt_withDom_pack (m := m3) hne1 hroot1 hcon1 huniq1 (by framecalc using hXE)
              rw [withDom_congr (fun k => (hdXEq1 k).symm)] at hXIso
              exact hJ r m3 ⟨st1, 80, hr01, hwf1, hExt1, h80Le, fun h1 => (hCert h1).1, by
                framecalc using hXIso⟩
          · rcases hzRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
            · have hctx0 :=
                qqbarCtxPtrs_pack (m := m1) hcap58 hscrPos hscrFit (by framecalc using hm1)
              exact hJ 0#64 m1 ⟨st, 0, Or.inl rfl, hwfSt, PoolState.Extends.refl st, Nat.zero_le _,
                fun h => absurd h (by decide), by
                  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero,
                    region_zero]
                  framecalc using hctx0⟩
            · exact absurd hzZ hne

end

end LeanQbe.T.Examples.Flint.Proofs
