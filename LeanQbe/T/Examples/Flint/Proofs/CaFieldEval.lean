/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaField
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldCore
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldEvalBody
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
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Soundness Proofs for Calcium Evaluation (`Flint/Proofs/CaFieldEval.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `Flint/Src/CaField.lean` (`flintCaField_fns` Fns 24–25, re-exporting Fn 28 from
`CaFieldEvalBody.lean`):
- `ca_eval_fmpz_poly_acb_wp`
- `ca_qqbar_refine_acb_wp`
- `ca_field_eval_ext_acb_wp` (via `public import CaFieldEvalBody`)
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
open LeanQbe.T.Examples.Flint.Src.CaField
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section


private theorem bigIntListDenotes_getElem {st : PoolState} :
    ∀ {hs : List (BitVec 64)} {zs : List Int} (_ : BigIntListDenotes st hs zs)
      (i : Nat) (hi : i < hs.length) (hz : i < zs.length),
      BigInt.Denotes st (hs[i]'hi) (zs[i]'hz)
  | [], _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, [], h, _, _, _ => False.elim h
  | _ :: _, _ :: _, ⟨hd, _⟩, 0, _, _ => hd
  | _ :: _, _ :: _, ⟨_, tl⟩, i + 1, hi, hz =>
    bigIntListDenotes_getElem tl i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hz)

private theorem caCtxSubPtrs_loads {L : CaCtxLayout} {ctx : BitVec 64} {st : PoolState}
    {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxSubPtrs L ctx st ar ⋆ R) m) :
    loadVal m i64 ctx = some L.polyPtr ∧
    loadVal m i64 (ctx + 8#64) = some L.arbPtr ∧
    loadVal m i64 (L.polyPtr + 8#64) = some L.arenaPtr ∧
    loadVal m i64 (L.arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
  unfold CaCtxSubPtrs FlintArenaAt at hm
  refine ⟨loadVal_cell64 (by framecalc using hm),
          loadVal_cell64 (by framecalc using hm),
          loadVal_cell64 (by framecalc using hm),
          loadVal_cell64 (by framecalc using hm)⟩


private def CaSubRest (L : CaCtxLayout) (ctx : BitVec 64) (st : PoolState) : Mem 64 → Prop :=
  cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆
  cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
  CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st

private def CaEvalZPolyFrame (st : PoolState) (pPtr zPtr : BitVec 64) (P : FmpzPoly)
    (vz : AcbVal) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  fun mR => FmpzPolyReads st mR pPtr P ∧ AcbReads st mR zPtr vz ∧ R mR

/-! ## 24. `ca_eval_fmpz_poly_acb_wp` (Fn 24) -/

theorem ca_eval_fmpz_poly_acb_wp (Γ : Env)
    (hAcbZero : Γ.Has "acb_zero" CaDeps.acbZeroSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hArbSetZ : Γ.Has "arb_set_fmpz" CaDeps.arbSetFmpzSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hAcbMul : Γ.Has "acb_mul" CaDeps.acbMulSpec)
    (hAcbAdd : Γ.Has "acb_add" CaDeps.acbAddSpec)
    (hAcbSet : Γ.Has "acb_set" CaDeps.acbSetReadsSpec) :
    ∀ xs m Q X, caEvalFmpzPolyAcbFullSpec xs m Q X →
      Func.wp Γ ca_eval_fmpz_poly_acb.body xs m Q X := by
  rintro ⟨ctx, res, pPtr, zPtr, prec, ⟨⟩⟩ m Q X ⟨L, st, ar, P, vz, R, hst, har, hm0, hQ⟩
  have hm : (CaCtxSubPtrs L ctx st ar ⋆ AcbSlot res ⋆ CaEvalZPolyFrame st pPtr zPtr P vz R) m := hm0
  have hSubR0 : ∀ {st' : PoolState} {F : Mem 64 → Prop} {ml : Mem 64},
      st.Extends st' → (F ⋆ CaEvalZPolyFrame st pPtr zPtr P vz R) ml →
      FmpzPolyReads st' ml pPtr P ∧ AcbReads st' ml zPtr vz := by
    intro st' F ml hExt hml
    obtain ⟨_, mR, rfl, _, _, hPR, hZR, _⟩ := sep_iff.mp hml
    exact ⟨FmpzPolyReads.mono hExt (fmpzPolyReads_mono_mem' memSub_union_right hPR),
           AcbReads.mono hExt (AcbReads.mono_mem memSub_union_right hZR)⟩
  have hPR0 : FmpzPolyReads st m pPtr P := (hSubR0 (PoolState.Extends.refl st)
    (by framecalc using hm :
      ((CaCtxSubPtrs L ctx st ar ⋆ AcbSlot res) ⋆ CaEvalZPolyFrame st pPtr zPtr P vz R) m)).1
  obtain ⟨cPtr, hs, alloc, _hNorm, hLenEq, hAllocLe, hAllocLt, hDenL,
    hldC, hldLen, _hldAlloc, hldCoeff⟩ := hPR0
  have hLenLt64 : P.length < 2 ^ 64 := by omega
  have hLenNat : (BitVec.ofNat 64 P.length).toNat = P.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt64]
  dsimp only [Func.wp, ca_eval_fmpz_poly_acb, ca_eval_fmpz_poly_acb_body]
  wp_unfold
  refine ⟨BitVec.ofNat 64 P.length, hldLen, ?_⟩
  fbranch hPzero hPnz
  · have hPnil : P = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat hPzero; simpa [hLenNat] using this)
    refine wp_call_spec hAcbZero ?_; dsimp only [vals, Arg.val]
    have hPre : (AcbSlot res ⋆ (CaCtxSubPtrs L ctx st ar ⋆ R)) m := by
      have h0 : (CaEvalZPolyFrame st pPtr zPtr P vz R ⋆
          (CaCtxSubPtrs L ctx st ar ⋆ AcbSlot res)) m := by framecalc using hm
      have h1 := sep_mono (P' := R) (fun _ h => h.2.2) h0
      framecalc using h1
    refine ⟨st, CaCtxSubPtrs L ctx st ar ⋆ R, hst, hPre, fun m' hm' => ?_⟩
    wp_unfold
    refine (hQ 1#64 st (.ball (RatBall.point 0), .ball (RatBall.point 0)) m'
      (Or.inr rfl) (CaPoolStep.refl hst)).1 rfl ?_ (by framecalc using hm')
    intro u _; rw [hPnil]; exact acbVal_int_contains 0
  · have hPne : P ≠ [] := fun h => hPnz (by rw [h]; rfl)
    have hPlenPos : 0 < P.length := List.length_pos_iff.mpr hPne
    obtain ⟨hldPoly, hldArb, hldArena, hldTop⟩ :=
      caCtxSubPtrs_loads (by framecalc using hm :
        (CaCtxSubPtrs L ctx st ar ⋆ (AcbSlot res ⋆ CaEvalZPolyFrame st pPtr zPtr P vz R)) m)
    -- Enter arena mark/release frame
    have hmEnter : (FlintArenaAt L.arenaPtr (ar.clearRetired.bump 0) ⋆
        region (ar.bufPtr + BitVec.ofNat 64 ar.top) 0 ⋆ MemDom ar.retired ⋆
        (CaSubRest L ctx st ⋆ AcbSlot res ⋆ CaEvalZPolyFrame st pPtr zPtr P vz R)) m := by
      have h0 : (FlintArenaAt L.arenaPtr ar ⋆
          (CaSubRest L ctx st ⋆ AcbSlot res ⋆ CaEvalZPolyFrame st pPtr zPtr P vz R)) m := by
        unfold CaCtxSubPtrs at hm; unfold CaSubRest; framecalc using hm
      have h1 := arena_enter_frame h0
      have hb0 : ar.clearRetired.bump 0 = ar.clearRetired := by
        simp [ArenaState.bump, ArenaState.clearRetired]
      rw [hb0, region_zero]; framecalc using h1
    refine ⟨L.polyPtr, hldPoly, L.arenaPtr, hldArena, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
    -- Alloc acc (80) and c_ball (80) using arena_alloc_step_used
    refine arena_alloc_step_used (sz := 80) hAlloc har (Nat.zero_le _) rfl (by omega) rfl (by omega)
      hmEnter ?_
    intro acc k1 m1 hk1 hk18 hAcc hm1
    refine arena_alloc_step_used (sz := 80) hAlloc har hk1 hk18 (by omega) rfl (by omega) hm1 ?_
    intro cb k2 m2 hk2 hk28 hCb hm2
    refine wp_join_group
      (fun _ ml => ∃ k : Nat, k ≤ ar.cap - ar.top ∧ k % 8 = 0 ∧
        (FlintArenaAt L.arenaPtr (ar.clearRetired.bump k) ⋆
         region (ar.bufPtr + BitVec.ofNat 64 ar.top) k ⋆ MemDom ar.retired ⋆
         (CaSubRest L ctx st ⋆ AcbSlot res ⋆ CaEvalZPolyFrame st pPtr zPtr P vz R)) ml)
      (fun _ _ ml ⟨k, hk, hk8, hJ⟩ => by
        obtain ⟨hok, hm3⟩ := arena_release_region har hk hk8 hJ
        wp_unfold; refine ⟨hok, ?_⟩
        have hRR : (R ⋆ (FlintArenaAt L.arenaPtr ar ⋆ CaSubRest L ctx st ⋆ AcbSlot res))
            (storeMem ml i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) :=
          sep_mono (P := CaEvalZPolyFrame st pPtr zPtr P vz R) (P' := R)
            (fun _ h => h.2.2) (by framecalc using hm3)
        exact (hQ 0#64 st (.indet, .indet) _ (Or.inl rfl) (CaPoolStep.refl hst)).2 rfl
          (by unfold CaCtxSubPtrs CaSubRest at *; framecalc using hRR))
      (fun J hJ => ?_)
    wp_unfold
    fbranch hAccZ hAccNe
    · exact hJ () m2 ⟨k2, hk2, hk28, hm2⟩
    fbranch hCbZ hCbNe
    · exact hJ () m2 ⟨k2, hk2, hk28, hm2⟩
    rcases hAcc with ⟨h0, _⟩ | ⟨hAccPtr, _, rfl⟩
    · exact absurd h0 hAccNe
    rcases hCb with ⟨h0, _⟩ | ⟨hCbPtr, _, rfl⟩
    · exact absurd h0 hCbNe
    have hAccPtr' : acc = ar.bufPtr + BitVec.ofNat 64 ar.top := by simpa using hAccPtr
    have hCbPtr' : cb = acc + 80#64 := by
      rw [hCbPtr, hAccPtr', BitVec.add_assoc, ← BitVec.ofNat_add]
    have hRelBoth : ∀ (st' : PoolState) (F : Mem 64 → Prop) (ml : Mem 64),
        (FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆ AcbSlot acc ⋆ AcbSlot cb ⋆
         MemDom ar.retired ⋆ CaSubRest L ctx st' ⋆ F) ml →
        storeOk ml i64 (L.arenaPtr + 8#64) ∧
        (CaCtxSubPtrs L ctx st' ar ⋆ F)
          (storeMem ml i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
      intro st' F ml hml
      have ha : (region acc 80 ⋆
          (FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆ AcbSlot cb ⋆ MemDom ar.retired ⋆
           CaSubRest L ctx st' ⋆ F)) ml :=
        sep_mono (P := AcbSlot acc) (P' := region acc 80) (fun _ h => acbSlot_to_region80C h)
          (by framecalc using hml)
      have hb : (region cb 80 ⋆
          (region acc 80 ⋆ FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆ MemDom ar.retired ⋆
           CaSubRest L ctx st' ⋆ F)) ml :=
        sep_mono (P := AcbSlot cb) (P' := region cb 80) (fun _ h => acbSlot_to_region80C h)
          (by framecalc using ha)
      rw [hCbPtr'] at hb
      have hr1 : ((region acc 80 ⋆ region (acc + 80#64) 80) ⋆
          (FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆ MemDom ar.retired ⋆
           CaSubRest L ctx st' ⋆ F)) ml := by framecalc using hb
      have hr160 : (region acc 160 ⋆
          (FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆ MemDom ar.retired ⋆
           CaSubRest L ctx st' ⋆ F)) ml :=
        sep_mono (P := region acc 80 ⋆ region (acc + 80#64) 80) (P' := region acc 160)
          (fun _ h => region_merge (a := acc) (n1 := 80) (n2 := 80) (by omega) h) hr1
      have hr160' : (FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆
          region (ar.bufPtr + BitVec.ofNat 64 ar.top) 160 ⋆ MemDom ar.retired ⋆
          (CaSubRest L ctx st' ⋆ F)) ml := by rw [← hAccPtr']; framecalc using hr160
      obtain ⟨hok, hres⟩ := arena_release_region har (k := 160) (by omega) rfl hr160'
      exact ⟨hok, by unfold CaCtxSubPtrs CaSubRest at *; framecalc using hres⟩
    have hm2sp : (region acc 80 ⋆ region cb 80 ⋆
        FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆ MemDom ar.retired ⋆
        CaSubRest L ctx st ⋆ AcbSlot res ⋆ CaEvalZPolyFrame st pPtr zPtr P vz R) m2 := by
      have hsp := region_split_left (a := acc) (n1 := 80) (n2 := 80) (by omega)
        (by rw [hAccPtr']; framecalc using hm2 : (region acc 160 ⋆ _) m2)
      rw [← hCbPtr'] at hsp; framecalc using hsp
    have hm2s : (FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆ AcbSlot acc ⋆ AcbSlot cb ⋆
        MemDom ar.retired ⋆ CaSubRest L ctx st ⋆ AcbSlot res ⋆
        CaEvalZPolyFrame st pPtr zPtr P vz R) m2 := by
      have ha : (AcbSlot acc ⋆ (region cb 80 ⋆ FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆
          MemDom ar.retired ⋆ CaSubRest L ctx st ⋆ AcbSlot res ⋆
          CaEvalZPolyFrame st pPtr zPtr P vz R)) m2 :=
        sep_mono (P := region acc 80) (P' := AcbSlot acc) (fun _ h => region80_to_acbSlotC h)
          (by framecalc using hm2sp)
      have hb : (AcbSlot cb ⋆ (AcbSlot acc ⋆ FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆
          MemDom ar.retired ⋆ CaSubRest L ctx st ⋆ AcbSlot res ⋆
          CaEvalZPolyFrame st pPtr zPtr P vz R)) m2 :=
        sep_mono (P := region cb 80) (P' := AcbSlot cb) (fun _ h => region80_to_acbSlotC h)
          (by framecalc using ha)
      framecalc using hb
    have hPR2 := (hSubR0 (PoolState.Extends.refl st)
      (by framecalc using hm2s : (_ ⋆ CaEvalZPolyFrame st pPtr zPtr P vz R) m2)).1
    obtain ⟨cPtr2, hs2, alloc2, _, hLenEq2, _, _, hDenL2, hldC2, hldLen2, _, hldCoeff2⟩ := hPR2
    have hi0Lt : P.length - 1 < P.length := Nat.sub_lt hPlenPos Nat.one_pos
    have hi0BV : BitVec.ofNat 64 P.length - 1#64 = BitVec.ofNat 64 (P.length - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hLenLt64]; omega)]
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hLenLt64, Nat.mod_eq_of_lt (by omega)]
      exact (Nat.mod_eq_of_lt (by omega)).symm
    have hldC0 : loadVal m2 i64 (cPtr2 + (BitVec.ofNat 64 P.length - 1#64) * 8#64) =
        some (hs2[P.length - 1]'(by omega)) := by
      rw [hi0BV]; simpa [bv64_mul_nat_ofNat] using hldCoeff2 (P.length - 1) (by omega)
    refine ⟨BitVec.ofNat 64 P.length, hldLen2, cPtr2, hldC2,
      hs2[P.length - 1]'(by omega), hldC0, ?_⟩
    refine wp_call_spec hArbSetZ ?_; dsimp only [vals, Arg.val]
    have hDen0 : BigInt.Denotes st (hs2[P.length - 1]'(by omega)) (P[P.length - 1]'hi0Lt) :=
      bigIntListDenotes_getElem hDenL2 (P.length - 1) (by omega) hi0Lt
    have hm2u := acbSlot_unpackC (by framecalc using hm2s : (AcbSlot acc ⋆ _) m2)
    refine ⟨st, P[P.length - 1]'hi0Lt,
      ArbSlot (acc + 40#64) ⋆ FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆ AcbSlot cb ⋆
      MemDom ar.retired ⋆ CaSubRest L ctx st ⋆ AcbSlot res ⋆
      CaEvalZPolyFrame st pPtr zPtr P vz R, hst, hDen0,
      by framecalc using hm2u, fun m3 hm3 => ?_⟩
    wp_unfold
    refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbAt st acc (.ball (RatBall.point ((P[P.length - 1]'hi0Lt : Int) : Rat))) ⋆
      FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆ AcbSlot cb ⋆
      MemDom ar.retired ⋆ CaSubRest L ctx st ⋆ AcbSlot res ⋆
      CaEvalZPolyFrame st pPtr zPtr P vz R, hst,
      by framecalc using hm3, fun m4 hm4 => ?_⟩
    have hm4a : (AcbAt st acc (.ball (RatBall.point ((P[P.length - 1]'hi0Lt : Int) : Rat)),
          .ball (RatBall.point 0)) ⋆
        FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆ AcbSlot cb ⋆
        MemDom ar.retired ⋆ CaSubRest L ctx st ⋆ AcbSlot res ⋆
        CaEvalZPolyFrame st pPtr zPtr P vz R) m4 := by
      have h := acbAt_packC (st := st) (p := acc)
        (vr := .ball (RatBall.point ((P[P.length - 1]'hi0Lt : Int) : Rat)))
        (vi := .ball (RatBall.point 0)) (m := m4)
        (F := FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆ AcbSlot cb ⋆
              MemDom ar.retired ⋆ CaSubRest L ctx st ⋆ AcbSlot res ⋆
              CaEvalZPolyFrame st pPtr zPtr P vz R)
        (by framecalc using hm4)
      framecalc using h
    wp_unfold
    fwhile_vars (μ := fun iv => iv.toNat)
      (inv := fun iv ml => ∃ (stl : PoolState) (vacc : AcbVal),
        CaPoolStep st stl ∧ iv.toNat < P.length ∧
        (∀ u : CComplex, vz.contains u → vacc.contains (evalZPolyC (P.drop iv.toNat) u)) ∧
        (AcbAt stl acc vacc ⋆ FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆ AcbSlot cb ⋆
         MemDom ar.retired ⋆ CaSubRest L ctx stl ⋆ AcbSlot res ⋆
         CaEvalZPolyFrame st pPtr zPtr P vz R) ml)
    · rintro ⟨stl, vacc, hStepL, hivLt, hContL, hml⟩
      wp_unfold
      fbranch hPos hZero
      · have hivPos : 0 < iv.toNat := by
          have h0 : (0#64 : BitVec 64).toNat = 0 := rfl; omega
        have hiv'Nat : (iv - 1#64).toNat = iv.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ iv.toNat; omega)]
          rfl
        have hiv'Lt : (iv - 1#64).toNat < P.length := by omega
        have hldArbL : loadVal ml i64 (ctx + 8#64) = some L.arbPtr :=
          loadVal_cell64 (by unfold CaSubRest at hml; framecalc using hml)
        refine ⟨L.arbPtr, hldArbL, ?_⟩
        refine wp_call_spec hAcbMul ?_; dsimp only [vals, Arg.val, CaDeps.acbMulSpec,
          CaDeps.acbBinCtxSpec]
        have hPreMul : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap stl ⋆
            AcbAt stl acc vacc ⋆
            (fun mR => (acc ≠ acc → AcbReads stl mR acc vacc) ∧
              AcbReads stl mR zPtr vz ∧
              (FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆ AcbSlot cb ⋆ MemDom ar.retired ⋆
               cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆
               cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
               AcbSlot res ⋆ CaEvalZPolyFrame st pPtr zPtr P vz R) mR)) ml := by
          have hsp : ((CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap stl ⋆
              AcbAt stl acc vacc) ⋆
              (FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆ AcbSlot cb ⋆ MemDom ar.retired ⋆
               cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆
               cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
               AcbSlot res ⋆ CaEvalZPolyFrame st pPtr zPtr P vz R)) ml := by
            unfold CaSubRest at hml; framecalc using hml
          obtain ⟨mA, mB, rfl, hdAB, hA, hB⟩ := sep_iff.mp hsp
          have hZB : AcbReads stl mB zPtr vz := (hSubR0 hStepL.2
            (by framecalc using hB : (_ ⋆ CaEvalZPolyFrame st pPtr zPtr P vz R) mB)).2
          exact sep_iff.mpr ⟨mA, mB, rfl, hdAB, hA,
            ⟨fun h => absurd rfl h, hZB, hB⟩⟩
        refine ⟨L.poolPtr, L.scrPtr, L.scrCap, stl, vacc, vz, _, hStepL.1,
          by simpa using hPreMul, fun rc1 st1 vmul m5 hrc1 hStep1 =>
            ⟨fun _ hMulCont hm5 => ?_, fun _ hm5 => ?_⟩⟩
        · have hStep01 := CaPoolStep.trans hStepL hStep1
          wp_unfold; fbranch hbad _h; · exact absurd hbad (by decide)
          have hPR5 := (hSubR0 hStep01.2
            (by framecalc using hm5 : (_ ⋆ CaEvalZPolyFrame st pPtr zPtr P vz R) m5)).1
          obtain ⟨cPtr5, hs5, _, _, hLenEq5, _, _, hDenL5, hldC5, _, _, hldCoeff5⟩ := hPR5
          have hldCi : loadVal m5 i64 (cPtr5 + (iv - 1#64) * 8#64) =
              some (hs5[(iv - 1#64).toNat]'(by omega)) := by
            have hbv : BitVec.ofNat 64 (8 * (iv - 1#64).toNat) = (iv - 1#64) * 8#64 := by
              rw [Nat.mul_comm, ← bv64_mul_nat_ofNat, bv64_ofNat_toNat_eq, BitVec.mul_comm]
            rw [← hbv]
            exact hldCoeff5 (iv - 1#64).toNat (by omega)
          have hDenI : BigInt.Denotes st1 (hs5[(iv - 1#64).toNat]'(by omega))
              (P[(iv - 1#64).toNat]'hiv'Lt) :=
            bigIntListDenotes_getElem hDenL5 (iv - 1#64).toNat (by omega) hiv'Lt
          refine wp_join_group
            (fun _ mJ => ∃ (stJ : PoolState) (vJ : AcbVal),
              CaPoolStep st stJ ∧
              (∀ u : CComplex, vz.contains u →
                vJ.contains (evalZPolyC (P.drop (iv - 1#64).toNat) u)) ∧
              (AcbAt stJ acc vJ ⋆ FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆ AcbSlot cb ⋆
               MemDom ar.retired ⋆ CaSubRest L ctx stJ ⋆ AcbSlot res ⋆
               CaEvalZPolyFrame st pPtr zPtr P vz R) mJ)
            (fun _ _ mJ ⟨stJ, vJ, hSJ, hCJ, hmJ⟩ =>
              hBack (iv - 1#64) mJ (by omega) ⟨stJ, vJ, hSJ, hiv'Lt, hCJ, hmJ⟩)
            (fun J hJ => ?_)
          wp_unfold
          refine ⟨cPtr5, hldC5, hs5[(iv - 1#64).toNat]'(by omega), hldCi, ?_⟩
          fbranch hCnz hCz
          · refine ⟨cPtr5, hldC5, hs5[(iv - 1#64).toNat]'(by omega), hldCi, ?_⟩
            refine wp_call_spec hArbSetZ ?_; dsimp only [vals, Arg.val]
            have hm5u := acbSlot_unpackC (by framecalc using hm5 : (AcbSlot cb ⋆ _) m5)
            refine ⟨st1, P[(iv - 1#64).toNat]'hiv'Lt, _, hStep1.1, hDenI,
              by framecalc using hm5u, fun m6 hm6 => ?_⟩
            wp_unfold
            refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
            refine ⟨st1, _, hStep1.1, by framecalc using hm6, fun m7 hm7 => ?_⟩
            have hm7cb : (AcbAt st1 cb
                (.ball (RatBall.point ((P[(iv - 1#64).toNat]'hiv'Lt : Int) : Rat)),
                 .ball (RatBall.point 0)) ⋆ AcbAt st1 acc vmul ⋆
                FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆ MemDom ar.retired ⋆
                CaSubRest L ctx st1 ⋆ AcbSlot res ⋆
                CaEvalZPolyFrame st pPtr zPtr P vz R) m7 := by
              have h := acbAt_packC (st := st1) (p := cb)
                (vr := .ball (RatBall.point ((P[(iv - 1#64).toNat]'hiv'Lt : Int) : Rat)))
                (vi := .ball (RatBall.point 0)) (m := m7)
                (F := AcbAt st1 acc vmul ⋆ FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆
                      MemDom ar.retired ⋆ CaSubRest L ctx st1 ⋆ AcbSlot res ⋆
                      CaEvalZPolyFrame st pPtr zPtr P vz R)
                (by unfold CaSubRest; framecalc using hm7)
              framecalc using h
            have hldArb7 : loadVal m7 i64 (ctx + 8#64) = some L.arbPtr :=
              loadVal_cell64 (by unfold CaSubRest at hm7cb; framecalc using hm7cb)
            wp_unfold
            refine ⟨L.arbPtr, hldArb7, ?_⟩
            refine wp_call_spec hAcbAdd ?_; dsimp only [vals, Arg.val, CaDeps.acbAddSpec,
              CaDeps.acbBinCtxSpec]
            have hPreAdd : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st1 ⋆
                AcbAt st1 acc vmul ⋆
                (fun mR => (acc ≠ acc → AcbReads st1 mR acc vmul) ∧
                  AcbReads st1 mR cb
                    (.ball (RatBall.point ((P[(iv - 1#64).toNat]'hiv'Lt : Int) : Rat)),
                     .ball (RatBall.point 0)) ∧
                  (AcbAt st1 cb
                    (.ball (RatBall.point ((P[(iv - 1#64).toNat]'hiv'Lt : Int) : Rat)),
                     .ball (RatBall.point 0)) ⋆ FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆
                   MemDom ar.retired ⋆ cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆
                   cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
                   AcbSlot res ⋆ CaEvalZPolyFrame st pPtr zPtr P vz R) mR)) m7 := by
              have hsp : ((CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st1 ⋆
                  AcbAt st1 acc vmul) ⋆
                  (AcbAt st1 cb
                    (.ball (RatBall.point ((P[(iv - 1#64).toNat]'hiv'Lt : Int) : Rat)),
                     .ball (RatBall.point 0)) ⋆ FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆
                   MemDom ar.retired ⋆ cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆
                   cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
                   AcbSlot res ⋆ CaEvalZPolyFrame st pPtr zPtr P vz R)) m7 := by
                unfold CaSubRest at hm7cb; framecalc using hm7cb
              obtain ⟨mA, mB, rfl, hdAB, hA, hB⟩ := sep_iff.mp hsp
              exact sep_iff.mpr ⟨mA, mB, rfl, hdAB, hA,
                ⟨fun h => absurd rfl h,
                 acbAt_to_acbReads (by framecalc using hB : (AcbAt st1 cb _ ⋆ _) mB), hB⟩⟩
            refine ⟨L.poolPtr, L.scrPtr, L.scrCap, st1, vmul,
              (.ball (RatBall.point ((P[(iv - 1#64).toNat]'hiv'Lt : Int) : Rat)),
               .ball (RatBall.point 0)), _, hStep1.1,
              by simpa using hPreAdd, fun rc2 st2 vadd m8 hrc2 hStep2 =>
                ⟨fun _ hAddCont hm8 => ?_, fun _ hm8 => ?_⟩⟩
            · have hStep02 := CaPoolStep.trans hStep01 hStep2
              wp_unfold; fbranch hbad2 _h2; · exact absurd hbad2 (by decide)
              have hm8cb := sep_mono (P := AcbAt st1 cb
                  (.ball (RatBall.point ((P[(iv - 1#64).toNat]'hiv'Lt : Int) : Rat)),
                   .ball (RatBall.point 0))) (P' := AcbSlot cb)
                (fun _ h => acbAt_to_acbSlot h)
                (by framecalc using hm8 : (AcbAt st1 cb _ ⋆ _) m8)
              refine hJ () m8 ⟨st2, vadd, hStep02, ?_,
                by unfold CaSubRest; framecalc using hm8cb⟩
              intro u hu
              rw [evalZPolyC_horner_step P (iv - 1#64).toNat hiv'Lt u,
                  show (iv - 1#64).toNat + 1 = iv.toNat by omega]
              exact hAddCont _ _ (hMulCont _ _ (hContL u hu) hu trivial)
                (acbVal_int_contains _) trivial
            · wp_unfold; fbranch _h2 hbad2
              · have hm8cb := sep_mono (P := AcbAt st1 cb
                    (.ball (RatBall.point ((P[(iv - 1#64).toNat]'hiv'Lt : Int) : Rat)),
                     .ball (RatBall.point 0))) (P' := AcbSlot cb)
                  (fun _ h => acbAt_to_acbSlot h)
                  (by framecalc using hm8 : (AcbAt st1 cb _ ⋆ _) m8)
                obtain ⟨hok, hm9⟩ := hRelBoth st2
                  (AcbSlot res ⋆ CaEvalZPolyFrame st pPtr zPtr P vz R) m8
                  (by unfold CaSubRest; framecalc using hm8cb)
                refine ⟨hok, ?_⟩
                have hRR : (R ⋆ (CaCtxSubPtrs L ctx st2 ar ⋆ AcbSlot res))
                    (storeMem m8 i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) :=
                  sep_mono (P := CaEvalZPolyFrame st pPtr zPtr P vz R) (P' := R)
                    (fun _ h => h.2.2) (by framecalc using hm9)
                exact (hQ 0#64 st2 (.indet, .indet) _ (Or.inl rfl)
                  (CaPoolStep.trans hStep01 hStep2)).2 rfl (by framecalc using hRR)
              · exact absurd rfl hbad2
          · have hPiz : P[(iv - 1#64).toNat]'hiv'Lt = 0 := by
              rw [hCz] at hDenI
              exact BigInt.Denotes.eq_unique hDenI (BigInt.Denotes.zero st1)
            refine hJ () m5 ⟨st1, vmul, hStep01, ?_,
              by unfold CaSubRest; framecalc using hm5⟩
            intro u hu
            rw [evalZPolyC_horner_step P (iv - 1#64).toNat hiv'Lt u, hPiz,
                show (iv - 1#64).toNat + 1 = iv.toNat by omega]
            have hadd0 : CComplex.cAdd (CComplex.cMul (evalZPolyC (P.drop iv.toNat) u) u)
                (CReal.ofRat ((0 : Int) : Rat), 0) =
                CComplex.cMul (evalZPolyC (P.drop iv.toNat) u) u := by
              rw [show ((0 : Int) : Rat) = 0 from rfl, CReal.ofRat_zero]
              exact cAdd_zero_pair _
            rw [hadd0]
            exact hMulCont _ _ (hContL u hu) hu trivial
        · wp_unfold; fbranch _h0 hbad0
          · obtain ⟨hok, hm6⟩ := hRelBoth st1
              (AcbSlot res ⋆ CaEvalZPolyFrame st pPtr zPtr P vz R) m5
              (by unfold CaSubRest; framecalc using hm5)
            refine ⟨hok, ?_⟩
            have hRR : (R ⋆ (CaCtxSubPtrs L ctx st1 ar ⋆ AcbSlot res))
                (storeMem m5 i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) :=
              sep_mono (P := CaEvalZPolyFrame st pPtr zPtr P vz R) (P' := R)
                (fun _ h => h.2.2) (by framecalc using hm6)
            exact (hQ 0#64 st1 (.indet, .indet) _ (Or.inl rfl)
              (CaPoolStep.trans hStepL hStep1)).2 rfl (by framecalc using hRR)
          · exact absurd rfl hbad0
      · have hiv0 : iv.toNat = 0 := by
          have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega
        refine wp_call_spec hAcbSet ?_; dsimp only [vals, Arg.val]
        have hResNeAcc : res ≠ acc := by
          intro heq; subst heq
          have hsp : (AcbSlot res ⋆ (AcbAt stl res vacc ⋆
              (FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆ AcbSlot cb ⋆ MemDom ar.retired ⋆
               CaSubRest L ctx stl ⋆ CaEvalZPolyFrame st pPtr zPtr P vz R))) ml := by
            framecalc using hml
          obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hsp
          exact acbSlot_ne_acbReads_eval
            (sep_iff.mpr ⟨m1, m2, rfl, hd, h1, ⟨acbAt_to_acbReads h2, h2⟩⟩) rfl
        have hPreSet : (AcbSlot res ⋆
            (fun mR => AcbReads stl mR acc vacc ∧
              (AcbAt stl acc vacc ⋆ FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆
                AcbSlot cb ⋆
               MemDom ar.retired ⋆ CaSubRest L ctx stl ⋆
               CaEvalZPolyFrame st pPtr zPtr P vz R) mR)) ml := by
          have hsp : (AcbSlot res ⋆
              (AcbAt stl acc vacc ⋆
                (FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆ AcbSlot cb ⋆
               MemDom ar.retired ⋆ CaSubRest L ctx stl ⋆
               CaEvalZPolyFrame st pPtr zPtr P vz R))) ml := by framecalc using hml
          obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hsp
          exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1,
            ⟨acbAt_to_acbReads h2, by framecalc using h2⟩⟩
        refine ⟨stl, vacc, _, hStepL.1, by simpa [hResNeAcc] using hPreSet, fun m5 hm5 => ?_⟩
        wp_unfold
        have hm5acc := sep_mono (P := AcbAt stl acc vacc) (P' := AcbSlot acc)
          (fun _ h => acbAt_to_acbSlot h)
          (by framecalc using hm5 : (AcbAt stl acc vacc ⋆ _) m5)
        obtain ⟨hok, hm6⟩ := hRelBoth stl
          (AcbAt stl res vacc ⋆ CaEvalZPolyFrame st pPtr zPtr P vz R) m5
          (by framecalc using hm5acc)
        refine ⟨hok, ?_⟩
        have hRR : (R ⋆ (CaCtxSubPtrs L ctx stl ar ⋆ AcbAt stl res vacc))
            (storeMem m5 i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) :=
          sep_mono (P := CaEvalZPolyFrame st pPtr zPtr P vz R) (P' := R)
            (fun _ h => h.2.2) (by framecalc using hm6)
        refine (hQ 1#64 stl vacc _ (Or.inr rfl) hStepL).1 rfl ?_
          (by framecalc using hRR)
        intro u hu; simpa [hiv0] using hContL u hu
    · refine hJ (BitVec.ofNat 64 P.length - 1#64) m4
        ⟨st, (.ball (RatBall.point ((P[P.length - 1]'hi0Lt : Int) : Rat)),
              .ball (RatBall.point 0)),
         CaPoolStep.refl hst,
         by rw [hi0BV, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hi0Lt,
         ?_, hm4a⟩
      intro u _
      rw [hi0BV, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [evalZPolyC_drop_last P hPne u]
      exact acbVal_int_contains _

#assert_std3 ca_eval_fmpz_poly_acb_wp

/-! ## 25. `ca_qqbar_refine_acb_wp` (Fn 25) -/

private theorem magAt_to_magSlot {p : BitVec 64} {rv : Option Rat} {m : Mem 64}
    (hm : MagAt p rv m) : MagSlot p m := by
  obtain ⟨w1, w2, _, h⟩ := hm
  exact ⟨w1, w2, h.2⟩

private def ArbMatch (v : ArbVal) (mv : ArfVal) (rv : Option Rat) : Prop :=
  match v with
  | .ball b => mv = .finite b.mid ∧ rv = some b.rad
  | .indet => (∀ q, mv ≠ .finite q) ∨ rv = none

private theorem arbAt_split_mag {st : PoolState} {p : BitVec 64} {v : ArbVal}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p v ⋆ F) m) :
    ∃ (mv : ArfVal) (rv : Option Rat),
      ArbMatch v mv rv ∧ (MagSlot (p + 24#64) ⋆ ArfAt st p mv ⋆ F) m := by
  obtain ⟨m1, m2, rfl, hd, ⟨mv, rv, hmatch, hAM⟩, hF⟩ := sep_iff.mp hm
  have hS : (MagSlot (p + 24#64) ⋆ ArfAt st p mv) m1 := by
    have h1 := sep_mono (P := MagAt (p + 24#64) rv) (P' := MagSlot (p + 24#64))
      (fun _ h => magAt_to_magSlot h) (by framecalc using hAM : (MagAt (p + 24#64) rv ⋆ _) m1)
    framecalc using h1
  have hAll : ((MagSlot (p + 24#64) ⋆ ArfAt st p mv) ⋆ F) (m1.union m2) :=
    sep_iff.mpr ⟨m1, m2, rfl, hd, hS, hF⟩
  exact ⟨mv, rv, hmatch, by framecalc using hAll⟩

private theorem arbAt_repack_magZero {st : PoolState} {p : BitVec 64} {v : ArbVal}
    {mv : ArfVal} {rv : Option Rat} {F : Mem 64 → Prop} {m : Mem 64}
    (hmatch : ArbMatch v mv rv)
    (hm : (MagAt (p + 24#64) (some 0) ⋆ ArfAt st p mv ⋆ F) m) :
    ∃ vMid : ArbVal,
      (∀ _fb : CReal, ∃ m0 : CReal, v.contains m0 ∧ vMid.contains m0) ∧
      (caArbIsExactZero v = true → caArbIsExactZero vMid = true) ∧
      (ArbAt st p vMid ⋆ F) m := by
  let vMid : ArbVal := match mv with | .finite q => .ball (RatBall.point q) | _ => .indet
  have hvm : match vMid with
      | .ball b => mv = .finite b.mid ∧ some (0 : Rat) = some b.rad
      | .indet => (∀ q, mv ≠ .finite q) ∨ some (0 : Rat) = none := by
    cases mv with
    | finite q => exact ⟨rfl, rfl⟩
    | posInf => exact Or.inl (fun q h => by cases h)
    | negInf => exact Or.inl (fun q h => by cases h)
    | nan => exact Or.inl (fun q h => by cases h)
  have hAt : (ArbAt st p vMid ⋆ F) m := by
    have h0 : ((ArfAt st p mv ⋆ MagAt (p + 24#64) (some 0)) ⋆ F) m := by framecalc using hm
    obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h0
    exact sep_iff.mpr ⟨m1, m2, rfl, hd, ⟨mv, some 0, hvm, h1⟩, h2⟩
  refine ⟨vMid, fun fb => arbVal_zero_rad_common_point v vMid mv rv hmatch hvm fb, ?_, hAt⟩
  intro hz
  cases v with
  | indet => simp [caArbIsExactZero] at hz
  | ball b =>
    simp only [caArbIsExactZero, decide_eq_true_eq] at hz
    rcases hmatch with ⟨hmv, _⟩
    subst hmv; dsimp only [vMid, caArbIsExactZero, RatBall.point]
    simp [hz.1]

private theorem acbAt_unpack {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (AcbAt st p v ⋆ F) m) :
    (ArbAt st p v.1 ⋆ ArbAt st (p + 40#64) v.2 ⋆ F) m := by
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  have h0 : ((ArbAt st p v.1 ⋆ ArbAt st (p + 40#64) v.2) ⋆ F) (m1.union m2) :=
    sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩
  framecalc using h0

private theorem region24_to_cells3 {p : BitVec 64} {m : Mem 64} (hm : region p 24 m) :
    ∃ w0 w1 w2 : BitVec 64, (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) m := by
  obtain ⟨ws, hlen, harr⟩ := region_to_array64C 3 p (by omega) hm
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> simp at hlen
  dsimp only [array64, array] at harr
  exact ⟨w0, w1, w2, by framecalc using harr⟩

private theorem cells3_zero_to_withDom_empty {p : BitVec 64} {m : Mem 64}
    (hm : (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64) m) :
    WithDom (FmpzPolyEmptySlot p) (inRange p 24) m := by
  have hdom : MemDom (inRange p 24) m := by
    rw [← region_eq_memDom (by omega)]
    have harr : array64 p [0#64, 0#64, 0#64] m := by
      dsimp only [array64, array]; framecalc using hm
    exact array64_to_region (by simp) harr
  exact ⟨⟨0#64, hm⟩, hdom⟩

private theorem inRange_or_iff {a : BitVec 64} {n1 n2 : Nat} (h : n1 + n2 < 2 ^ 64)
    (x : BitVec 64) :
    (inRange a n1 x ∨ inRange (a + BitVec.ofNat 64 n1) n2 x) ↔ inRange a (n1 + n2) x := by
  simp only [inRange]
  have hsub : x - (a + BitVec.ofNat 64 n1) = (x - a) - BitVec.ofNat 64 n1 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
        BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [hsub]
  have hn1 : (BitVec.ofNat 64 n1).toNat = n1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases hlt : (x - a).toNat < n1
  · have hge : ¬ ((x - a) - BitVec.ofNat 64 n1).toNat < n2 := by
      rw [BitVec.toNat_sub, hn1]; omega
    constructor
    · intro _; omega
    · intro _; exact Or.inl hlt
  · have hle : BitVec.ofNat 64 n1 ≤ x - a := by rw [BitVec.le_def, hn1]; omega
    rw [BitVec.toNat_sub_of_le hle, hn1]
    constructor
    · rintro (h1 | h2) <;> omega
    · intro h1; exact Or.inr (by omega)

private theorem conserves_release_424 {L : CaCtxLayout} {ctx : BitVec 64}
    {ar ar1 : ArenaState} {st' : PoolState} {dp mid pm dpz step nxt : BitVec 64}
    {dDp : BitVec 64 → Prop} {F : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (har1 : ar1.Wf) (hExt1 : (ar.clearRetired.bump 424).Extends ar1)
    (_hCap424 : 424 ≤ ar.cap - ar.top)
    (hDpPtr : dp = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hMid : mid = dp + 24#64) (hPm : pm = mid + 80#64) (hDpz : dpz = pm + 80#64)
    (hStep : step = dpz + 80#64) (hNxt : nxt = step + 80#64)
    (hCons : (ar.clearRetired.bump 424).Conserves ar1 (inRange dp 24) dDp)
    (hm : (FlintArenaAt L.arenaPtr ar1 ⋆ MemDom dDp ⋆ AcbSlot mid ⋆ AcbSlot pm ⋆
           AcbSlot dpz ⋆ AcbSlot step ⋆ AcbSlot nxt ⋆ MemDom ar.retired ⋆
           CaSubRest L ctx st' ⋆ F) m) :
    storeOk m i64 (L.arenaPtr + 8#64) ∧
    (CaCtxSubPtrs L ctx st' ar ⋆ F)
      (storeMem m i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have h1 : (region mid 80 ⋆ region pm 80 ⋆ region dpz 80 ⋆ region step 80 ⋆ region nxt 80 ⋆
      (FlintArenaAt L.arenaPtr ar1 ⋆ MemDom dDp ⋆ MemDom ar.retired ⋆
       CaSubRest L ctx st' ⋆ F)) m := by
    have a1 := sep_mono (P := AcbSlot mid) (P' := region mid 80) (fun _ h => acbSlot_to_region80C h)
      (by framecalc using hm : (AcbSlot mid ⋆ _) m)
    have a2 := sep_mono (P := AcbSlot pm) (P' := region pm 80) (fun _ h => acbSlot_to_region80C h)
      (by framecalc using a1 : (AcbSlot pm ⋆ _) m)
    have a3 := sep_mono (P := AcbSlot dpz) (P' := region dpz 80) (fun _ h => acbSlot_to_region80C h)
      (by framecalc using a2 : (AcbSlot dpz ⋆ _) m)
    have a4 :=
      sep_mono (P := AcbSlot step) (P' := region step 80) (fun _ h => acbSlot_to_region80C h)
      (by framecalc using a3 : (AcbSlot step ⋆ _) m)
    have a5 := sep_mono (P := AcbSlot nxt) (P' := region nxt 80) (fun _ h => acbSlot_to_region80C h)
      (by framecalc using a4 : (AcbSlot nxt ⋆ _) m)
    framecalc using a5
  have h400 : (region mid 400 ⋆
      (FlintArenaAt L.arenaPtr ar1 ⋆ MemDom dDp ⋆ MemDom ar.retired ⋆
       CaSubRest L ctx st' ⋆ F)) m := by
    rw [hNxt, hStep, hDpz, hPm] at h1
    have m1 := sep_mono (P := region mid 80 ⋆ region (mid + 80#64) 80) (P' := region mid 160)
      (fun _ h => region_merge (a := mid) (n1 := 80) (n2 := 80) (by omega) h)
      (by framecalc using h1 : ((region mid 80 ⋆ region (mid + 80#64) 80) ⋆ _) m)
    have m2 := sep_mono (P := region mid 160 ⋆ region (mid + 160#64) 80) (P' := region mid 240)
      (fun _ h => region_merge (a := mid) (n1 := 160) (n2 := 80) (by omega) h)
      (by rw [show mid + 80#64 + 80#64 = mid + 160#64 by rw [BitVec.add_assoc]; rfl] at m1
          framecalc using m1 : ((region mid 160 ⋆ region (mid + 160#64) 80) ⋆ _) m)
    have m3 := sep_mono (P := region mid 240 ⋆ region (mid + 240#64) 80) (P' := region mid 320)
      (fun _ h => region_merge (a := mid) (n1 := 240) (n2 := 80) (by omega) h)
      (by rw [show mid + 160#64 + 80#64 = mid + 240#64 by rw [BitVec.add_assoc]; rfl] at m2
          framecalc using m2 : ((region mid 240 ⋆ region (mid + 240#64) 80) ⋆ _) m)
    have m4 := sep_mono (P := region mid 320 ⋆ region (mid + 320#64) 80) (P' := region mid 400)
      (fun _ h => region_merge (a := mid) (n1 := 320) (n2 := 80) (by omega) h)
      (by rw [show mid + 240#64 + 80#64 = mid + 320#64 by rw [BitVec.add_assoc]; rfl] at m3
          framecalc using m3 : ((region mid 320 ⋆ region (mid + 320#64) 80) ⋆ _) m)
    framecalc using m4
  have hDead : (FlintArenaAt L.arenaPtr ar1 ⋆ MemDom (fun x => dDp x ∨ inRange mid 400 x) ⋆
      MemDom ar.retired ⋆ (CaSubRest L ctx st' ⋆ F)) m := by
    rw [region_eq_memDom (by omega)] at h400
    have hmg := memDom_merge (by framecalc using h400 :
      (MemDom dDp ⋆ MemDom (inRange mid 400) ⋆ _) m)
    framecalc using hmg
  obtain ⟨hbuf, hcap, htop1, _⟩ := hExt1
  dsimp only [ArenaState.clearRetired, ArenaState.bump] at hbuf hcap htop1
  have hcovAll : ∀ x, ((dDp x ∨ inRange mid 400 x) ∨ ar1.retired x) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) x := by
    intro x
    have hc := hCons x
    dsimp only [ArenaState.clearRetired, ArenaState.bump, ArenaState.Delta] at hc
    have h424 : ∀ y, (inRange dp 24 y ∨ inRange mid 400 y) ↔ inRange dp 424 y := fun y => by
      rw [hMid]; exact inRange_or_iff (a := dp) (n1 := 24) (n2 := 400) (by omega) y
    have hsplit : ∀ y, (inRange dp 424 y ∨
        inRange (ar.bufPtr + BitVec.ofNat 64 (ar.top + 424)) (ar1.top - (ar.top + 424)) y) ↔
        inRange dp (ar1.top - ar.top) y := fun y => by
      have hp : ar.bufPtr + BitVec.ofNat 64 (ar.top + 424) = dp + BitVec.ofNat 64 424 := by
        rw [hDpPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hp]
      have hsub : 424 + (ar1.top - (ar.top + 424)) = ar1.top - ar.top := by omega
      rw [← hsub]
      exact inRange_or_iff (a := dp) (n1 := 424) (n2 := ar1.top - (ar.top + 424))
        (by have := har.2.1; have := har1.1; omega) y
    rw [← hDpPtr]
    constructor
    · rintro ((hd | hm4) | hr)
      · rcases hc.mp (Or.inl hd) with h24 | hF | hrest
        · exact (hsplit x).mp (Or.inl ((h424 x).mp (Or.inl h24)))
        · exact False.elim hF
        · exact (hsplit x).mp (Or.inr hrest)
      · exact (hsplit x).mp (Or.inl ((h424 x).mp (Or.inr hm4)))
      · rcases hc.mp (Or.inr hr) with h24 | hF | hrest
        · exact (hsplit x).mp (Or.inl ((h424 x).mp (Or.inl h24)))
        · exact False.elim hF
        · exact (hsplit x).mp (Or.inr hrest)
    · intro hx
      rcases (hsplit x).mpr hx with h424x | hrest
      · rcases (h424 x).mpr h424x with h24 | hm4
        · rcases hc.mpr (Or.inl h24) with hd | hr
          · exact Or.inl (Or.inl hd)
          · exact Or.inr hr
        · exact Or.inl (Or.inr hm4)
      · rcases hc.mpr (Or.inr (Or.inr hrest)) with hd | hr
        · exact Or.inl (Or.inl hd)
        · exact Or.inr hr
  obtain ⟨hok, hres⟩ := arena_release_frame har1 hbuf hcap (by omega) hcovAll hDead
  exact ⟨hok, by unfold CaCtxSubPtrs CaSubRest at *; framecalc using hres⟩

private theorem caArbCtxPtrs_unpack {arbPtr poolPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaArbCtxPtrs arbPtr poolPtr scrPtr scrCap st ⋆ F) m) :
    scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
    (cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
     BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆ F) m := by
  obtain ⟨m1, m2, rfl, hd, ⟨h1, h2, h3, hA⟩, hF⟩ := sep_iff.mp hm
  have h0 : ((cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      BiPool.At poolPtr st ⋆ region scrPtr scrCap) ⋆ F) (m1.union m2) :=
    sep_iff.mpr ⟨m1, m2, rfl, hd, hA, hF⟩
  exact ⟨h1, h2, h3, by framecalc using h0⟩

private def CaRefineFrame (st : PoolState) (pPtr : BitVec 64) (P : FmpzPoly)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  fun mR => FmpzPolyReads st mR pPtr P ∧ R mR

private theorem acbSlot_ne_acbAt {st : PoolState} {p q : BitVec 64} {v : AcbVal}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbSlot p ⋆ AcbAt st q v ⋆ F) m) : p ≠ q := by
  have hsp : (AcbSlot p ⋆ (AcbAt st q v ⋆ F)) m := by framecalc using hm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hsp
  exact acbSlot_ne_acbReads_eval
    (sep_iff.mpr ⟨m1, m2, rfl, hd, h1, ⟨acbAt_to_acbReads h2, h2⟩⟩)


private theorem ca_qqbar_refine_ov_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {L : CaCtxLayout} {ctx zPtr pPtr dp mid pm dpz step nxt it : BitVec 64}
    {st stD st2 st3 st4 : PoolState} {ar arD : ArenaState}
    {P : FmpzPoly} {dDp : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {vz vzl vm1m2 vpm vdpz vstep vnxt : AcbVal} {mD4 : Mem 64}
    {J : Cont [i64]}
    (hAcbOv : Γ.Has "acb_overlaps" CaDeps.acbOverlapsReadsSpec)
    (hAcbIsReal : Γ.Has "acb_is_real" CaDeps.acbIsRealSpec)
    (hAcbSet : Γ.Has "acb_set" CaDeps.acbSetReadsSpec)
    (hStepD4 : CaPoolStep stD st4) (hStep24 : CaPoolStep st2 st4) (hitLt8 : it.toNat < 8)
    (hRootL : ∀ r : CComplex, evalZPolyC P r = (0, 0) → vz.contains r → vzl.contains r)
    (hRealL : caAcbIsReal vz = true → caAcbIsReal vzl = true)
    (hNxtRoot : ∀ r : CComplex, evalZPolyC P r = (0, 0) → vz.contains r → vnxt.contains r)
    (hmD4 : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st4 ⋆ AcbAt st4 nxt vnxt ⋆
      (AcbAt st3 step vstep ⋆ AcbAt st2 pm vpm ⋆ AcbAt st2 dpz vdpz ⋆
       AcbAt st2 mid vm1m2 ⋆ AcbAt st2 zPtr vzl ⋆ cell64 ctx L.polyPtr ⋆
       cell64 (ctx + 8#64) L.arbPtr ⋆ cell64 L.polyPtr L.poolPtr ⋆
       cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆ FlintArenaAt L.arenaPtr arD ⋆
       WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
       MemDom ar.retired ⋆ CaRefineFrame st pPtr P R)) mD4)
    (hBack : ∀ (y1 : Val i64) (ml' : Mem 64), 8 - y1.toNat < 8 - it.toNat →
      (∃ (stl : PoolState) (vzl' : AcbVal),
        CaPoolStep stD stl ∧ y1.toNat ≤ 8 ∧
        (∀ r : CComplex, evalZPolyC P r = (0, 0) → vz.contains r → vzl'.contains r) ∧
        (caAcbIsReal vz = true → caAcbIsReal vzl' = true) ∧
        (FlintArenaAt L.arenaPtr arD ⋆ WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
         AcbSlot mid ⋆ AcbSlot pm ⋆ AcbSlot dpz ⋆ AcbSlot step ⋆ AcbSlot nxt ⋆
         MemDom ar.retired ⋆ CaSubRest L ctx stl ⋆ AcbAt stl zPtr vzl' ⋆
         CaRefineFrame st pPtr P R) ml') → J (y1, ()) ml') :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ => Blocks.cons
          (fun _ => Expr.let_ ⟨OpCode.add i64, (Arg.var it, Arg.imm 1, ())⟩
            fun p => Expr.jump J (Arg.var p.fst, ()))
          Blocks.nil)
        (fun Js =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var ctx, Arg.imm 8, ())⟩ fun p =>
          Expr.load i64 (Arg.var p.fst) fun ld =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "acb_overlaps"
            (Arg.var ld, Arg.var nxt, Arg.var zPtr, ()) fun p =>
          Expr.let_ ⟨OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
            (Arg.var p.fst, Arg.imm 0, ())⟩ fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.group (sig := [[]])
              (fun _ => Blocks.cons (fun _ => Expr.jump Js.fst ()) Blocks.nil)
              (fun Js3 =>
                Expr.call (as := [i64]) (bs := [i64]) "acb_is_real" (Arg.var zPtr, ()) fun p =>
                Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                  (Arg.var p.fst, Arg.imm 0, ())⟩ fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.call (as := [i64, i64]) (bs := []) "acb_set"
                    (Arg.var zPtr, Arg.var nxt, ()) fun _ => Expr.jump Js3.fst ())
                  (Expr.group (sig := [[]])
                    (fun _ => Blocks.cons (fun _ => Expr.jump Js3.fst ()) Blocks.nil)
                    (fun Js4 =>
                      Expr.call (as := [i64]) (bs := [i64]) "acb_is_real" (Arg.var nxt, ()) fun p =>
                      Expr.let_ ⟨OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                        (Arg.var p.fst, Arg.imm 0, ())⟩ fun p =>
                      Expr.jnz (Arg.var p.fst)
                        (Expr.call (as := [i64, i64]) (bs := []) "acb_set"
                          (Arg.var zPtr, Arg.var nxt, ()) fun _ => Expr.jump Js4.fst ())
                        (Expr.jump Js4.fst ())))))
            (Expr.jump Js.fst ()))) mD4 := by
  have hIt1 : (it + 1#64).toNat = it.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
  refine wp_join_group
    (fun _ mJ => ∃ (stJ : PoolState) (vzl' : AcbVal),
      CaPoolStep stD stJ ∧
      (∀ r : CComplex, evalZPolyC P r = (0, 0) → vz.contains r → vzl'.contains r) ∧
      (caAcbIsReal vz = true → caAcbIsReal vzl' = true) ∧
      (FlintArenaAt L.arenaPtr arD ⋆
       WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
       AcbSlot mid ⋆ AcbSlot pm ⋆ AcbSlot dpz ⋆ AcbSlot step ⋆ AcbSlot nxt ⋆
       MemDom ar.retired ⋆ CaSubRest L ctx stJ ⋆ AcbAt stJ zPtr vzl' ⋆
       CaRefineFrame st pPtr P R) mJ)
    (fun _ _ mJ ⟨stJ, vzl', hSJ, hRJ, hRealJ, hmJ⟩ => by
      wp_unfold
      exact hBack (it + 1#64) mJ (by omega)
        ⟨stJ, vzl', hSJ, by omega, hRJ, hRealJ, hmJ⟩)
    (fun JNext hNext => ?_)
  wp_unfold
  have hldArb4 : loadVal mD4 i64 (ctx + 8#64) = some L.arbPtr :=
    loadVal_cell64 (by framecalc using hmD4)
  refine ⟨L.arbPtr, hldArb4, ?_⟩
  refine wp_call_spec hAcbOv ?_; dsimp only [vals, Arg.val]
  have hPreOv : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st4 ⋆
      (fun mR => AcbReads st4 mR nxt vnxt ∧ AcbReads st4 mR zPtr vzl ∧
        (AcbAt st4 nxt vnxt ⋆ AcbAt st3 step vstep ⋆ AcbAt st2 pm vpm ⋆
         AcbAt st2 dpz vdpz ⋆ AcbAt st2 mid vm1m2 ⋆ AcbAt st2 zPtr vzl ⋆
         cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆
         cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
         FlintArenaAt L.arenaPtr arD ⋆
         WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
         MemDom ar.retired ⋆ CaRefineFrame st pPtr P R) mR)) mD4 := by
    have hsp : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st4 ⋆
        (AcbAt st4 nxt vnxt ⋆ AcbAt st3 step vstep ⋆ AcbAt st2 pm vpm ⋆
         AcbAt st2 dpz vdpz ⋆ AcbAt st2 mid vm1m2 ⋆ AcbAt st2 zPtr vzl ⋆
         cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆
         cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
         FlintArenaAt L.arenaPtr arD ⋆
         WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
         MemDom ar.retired ⋆ CaRefineFrame st pPtr P R)) mD4 := by
      framecalc using hmD4
    obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hsp
    exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1,
      ⟨acbAt_to_acbReads (by framecalc using h2 : (AcbAt st4 nxt vnxt ⋆ _) m2),
       AcbReads.mono hStep24.2
         (acbAt_to_acbReads (by framecalc using h2 : (AcbAt st2 zPtr vzl ⋆ _) m2)),
       h2⟩⟩
  refine ⟨L.poolPtr, L.scrPtr, L.scrCap, st4, vnxt, vzl, _, hStepD4.1, hPreOv,
    fun rcOv st5 mD5 _ hStep5 _ hmD5 => ?_⟩
  have hStepD5 := CaPoolStep.trans hStepD4 hStep5
  have hStep25 := CaPoolStep.trans hStep24 hStep5
  have hmD5c : (AcbAt st5 zPtr vzl ⋆ AcbAt st5 nxt vnxt ⋆
      AcbSlot mid ⋆ AcbSlot pm ⋆ AcbSlot dpz ⋆ AcbSlot step ⋆
      FlintArenaAt L.arenaPtr arD ⋆
      WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
      MemDom ar.retired ⋆ CaSubRest L ctx st5 ⋆
      CaRefineFrame st pPtr P R) mD5 := by
    have s1 := sep_mono (P := AcbAt st3 step vstep) (P' := AcbSlot step)
      (fun _ h => acbAt_to_acbSlot h)
      (by framecalc using hmD5 : (AcbAt st3 step vstep ⋆ _) mD5)
    have s2 := sep_mono (P := AcbAt st2 pm vpm) (P' := AcbSlot pm)
      (fun _ h => acbAt_to_acbSlot h)
      (by framecalc using s1 : (AcbAt st2 pm vpm ⋆ _) mD5)
    have s3 := sep_mono (P := AcbAt st2 dpz vdpz) (P' := AcbSlot dpz)
      (fun _ h => acbAt_to_acbSlot h)
      (by framecalc using s2 : (AcbAt st2 dpz vdpz ⋆ _) mD5)
    have s4 := sep_mono (P := AcbAt st2 mid vm1m2) (P' := AcbSlot mid)
      (fun _ h => acbAt_to_acbSlot h)
      (by framecalc using s3 : (AcbAt st2 mid _ ⋆ _) mD5)
    have s5 := sep_mono (P := AcbAt st4 nxt vnxt) (P' := AcbAt st5 nxt vnxt)
      (fun _ h => AcbAt.mono hStep5.2 h)
      (by framecalc using s4 : (AcbAt st4 nxt vnxt ⋆ _) mD5)
    have s6 := sep_mono (P := AcbAt st2 zPtr vzl) (P' := AcbAt st5 zPtr vzl)
      (fun _ h => AcbAt.mono hStep25.2 h)
      (by framecalc using s5 : (AcbAt st2 zPtr vzl ⋆ _) mD5)
    unfold CaSubRest; framecalc using s6
  wp_unfold
  let InvOv : Tup Val [] → Mem 64 → Prop := fun _ mJ =>
    ∃ (stJ : PoolState) (vzl' : AcbVal),
      CaPoolStep stD stJ ∧
      (∀ r : CComplex, evalZPolyC P r = (0, 0) → vz.contains r → vzl'.contains r) ∧
      (caAcbIsReal vz = true → caAcbIsReal vzl' = true) ∧
      (FlintArenaAt L.arenaPtr arD ⋆
       WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
       AcbSlot mid ⋆ AcbSlot pm ⋆ AcbSlot dpz ⋆ AcbSlot step ⋆ AcbSlot nxt ⋆
       MemDom ar.retired ⋆ CaSubRest L ctx stJ ⋆ AcbAt stJ zPtr vzl' ⋆
       CaRefineFrame st pPtr P R) mJ
  fbranch hOvNe hOvZ
  · refine wp_join_group InvOv (fun _ _ mJ h => hNext () mJ h) (fun JNext3 hNext3 => ?_)
    have hDoSet : ∀ {Jn : Cont []}, (∀ mJ, InvOv () mJ → Jn () mJ) →
        (caAcbIsReal vz = true → caAcbIsReal vnxt = true) →
        wp Γ Q X (.call (as := [i64, i64]) (bs := []) "acb_set"
          (Arg.var zPtr, Arg.var nxt, ()) fun _ => .jump Jn ()) mD5 := by
      intro Jn hJn hNxtReal
      refine wp_call_spec hAcbSet ?_; dsimp only [vals, Arg.val]
      have hmD5z := sep_mono (P := AcbAt st5 zPtr vzl) (P' := AcbSlot zPtr)
        (fun _ h => acbAt_to_acbSlot h)
        (by framecalc using hmD5c : (AcbAt st5 zPtr vzl ⋆ _) mD5)
      have hZNeNxt : zPtr ≠ nxt := acbSlot_ne_acbAt (by framecalc using hmD5z :
        (AcbSlot zPtr ⋆ AcbAt st5 nxt vnxt ⋆
         (AcbSlot mid ⋆ AcbSlot pm ⋆ AcbSlot dpz ⋆ AcbSlot step ⋆ FlintArenaAt L.arenaPtr arD ⋆
          WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆ MemDom ar.retired ⋆
          CaSubRest L ctx st5 ⋆ CaRefineFrame st pPtr P R)) mD5)
      have hPreSetZ : (AcbSlot zPtr ⋆
          (fun mR => AcbReads st5 mR nxt vnxt ∧
            (AcbAt st5 nxt vnxt ⋆ AcbSlot mid ⋆ AcbSlot pm ⋆ AcbSlot dpz ⋆
             AcbSlot step ⋆ FlintArenaAt L.arenaPtr arD ⋆
             WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
             MemDom ar.retired ⋆ CaSubRest L ctx st5 ⋆
             CaRefineFrame st pPtr P R) mR)) mD5 := by
        have hsp : (AcbSlot zPtr ⋆
            (AcbAt st5 nxt vnxt ⋆ (AcbSlot mid ⋆ AcbSlot pm ⋆ AcbSlot dpz ⋆
             AcbSlot step ⋆ FlintArenaAt L.arenaPtr arD ⋆
             WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
             MemDom ar.retired ⋆ CaSubRest L ctx st5 ⋆
             CaRefineFrame st pPtr P R))) mD5 := by framecalc using hmD5z
        obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hsp
        exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1,
          ⟨acbAt_to_acbReads h2, by framecalc using h2⟩⟩
      refine ⟨st5, vnxt, _, hStep5.1, by simpa [hZNeNxt] using hPreSetZ,
        fun mD6 hmD6 => ?_⟩
      have hmD6n := sep_mono (P := AcbAt st5 nxt vnxt) (P' := AcbSlot nxt)
        (fun _ h => acbAt_to_acbSlot h)
        (by framecalc using hmD6 : (AcbAt st5 nxt vnxt ⋆ _) mD6)
      exact hJn mD6 ⟨st5, vnxt, hStepD5, hNxtRoot, hNxtReal,
        by framecalc using hmD6n⟩
    refine wp_call_spec hAcbIsReal ?_; dsimp only [vals, Arg.val]
    refine ⟨st5, vzl, _, hStep5.1, by framecalc using hmD5c, ?_⟩
    dsimp only; wp_unfold
    fbranch hZNotReal hZReal
    · exact hDoSet (hNext3 ()) (fun hzr => by
        have h1 := hRealL hzr; rw [h1] at hZNotReal; exact absurd hZNotReal (by decide))
    · refine wp_join_group InvOv (fun _ _ mJ h => hNext3 () mJ h) (fun JNext4 hNext4 => ?_)
      refine wp_call_spec hAcbIsReal ?_; dsimp only [vals, Arg.val]
      refine ⟨st5, vnxt, _, hStep5.1, by framecalc using hmD5c, ?_⟩
      dsimp only; wp_unfold
      fbranch hNxtRealB hNxtNotReal
      · refine hDoSet (hNext4 ()) (fun _ => ?_)
        cases h : caAcbIsReal vnxt with
        | true => rfl
        | false => rw [h] at hNxtRealB; exact absurd rfl hNxtRealB
      · have hmD5n := sep_mono (P := AcbAt st5 nxt vnxt) (P' := AcbSlot nxt)
          (fun _ h => acbAt_to_acbSlot h)
          (by framecalc using hmD5c : (AcbAt st5 nxt vnxt ⋆ _) mD5)
        exact hNext4 () mD5 ⟨st5, vzl, hStepD5, hRootL, hRealL, by framecalc using hmD5n⟩
  · have hmD5n := sep_mono (P := AcbAt st5 nxt vnxt) (P' := AcbSlot nxt)
      (fun _ h => acbAt_to_acbSlot h)
      (by framecalc using hmD5c : (AcbAt st5 nxt vnxt ⋆ _) mD5)
    exact hNext () mD5 ⟨st5, vzl, hStepD5, hRootL, hRealL, by framecalc using hmD5n⟩

private theorem ca_qqbar_refine_divsub_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {L : CaCtxLayout} {ctx zPtr pPtr dp mid pm dpz step nxt it wpPrec : BitVec 64}
    {st stD st2 : PoolState} {ar arD : ArenaState}
    {P : FmpzPoly} {dDp : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {vz vzl vpm vdpz : AcbVal} {vm1 vm2 : ArbVal} {m0r m0i : CReal} {mD2 : Mem 64}
    {J : Cont [i64]}
    (hAcbDiv : Γ.Has "acb_div" CaDeps.acbDivSpec)
    (hAcbSub : Γ.Has "acb_sub" CaDeps.acbSubSpec)
    (hAcbOv : Γ.Has "acb_overlaps" CaDeps.acbOverlapsReadsSpec)
    (hAcbIsReal : Γ.Has "acb_is_real" CaDeps.acbIsRealSpec)
    (hAcbSet : Γ.Has "acb_set" CaDeps.acbSetReadsSpec)
    (hStepD2 : CaPoolStep stD st2) (hitLt8 : it.toNat < 8)
    (hRootL : ∀ r : CComplex, evalZPolyC P r = (0, 0) → vz.contains r → vzl.contains r)
    (hRealL : caAcbIsReal vz = true → caAcbIsReal vzl = true)
    (hM0Z : vzl.contains (m0r, m0i)) (hM0Mid : AcbVal.contains (m0r, m0i) (vm1, vm2))
    (hPmCont : ∀ u : CComplex, AcbVal.contains u (vm1, vm2) → vpm.contains (evalZPolyC P u))
    (hDpzCont : ∀ u : CComplex, vzl.contains u → vdpz.contains (evalZPolyC (zPolyDeriv P) u))
    (hDpzNotZero : ¬ vdpz.contains (0, 0))
    (hmD2Ctx : (CaCtxSubPtrs L ctx st2 arD ⋆ AcbAt st2 dpz vdpz ⋆
      AcbAt st2 pm vpm ⋆ AcbAt st2 mid (vm1, vm2) ⋆ AcbAt st2 zPtr vzl ⋆
      WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆ AcbSlot step ⋆ AcbSlot nxt ⋆
      MemDom ar.retired ⋆ CaRefineFrame st pPtr P R) mD2)
    (hErrRet : ∀ (stE : PoolState) (mE : Mem 64), CaPoolStep stD stE →
      (FlintArenaAt L.arenaPtr arD ⋆ WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
       AcbSlot mid ⋆ AcbSlot pm ⋆ AcbSlot dpz ⋆ AcbSlot step ⋆ AcbSlot nxt ⋆
       MemDom ar.retired ⋆ CaSubRest L ctx stE ⋆ AcbAt stE zPtr vzl ⋆
       CaRefineFrame st pPtr P R) mE →
      wp Γ Q X (Expr.let_ ⟨OpCode.add i64, (Arg.var L.arenaPtr, Arg.imm 8, ())⟩ fun p =>
        Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 ar.top)) (Arg.var p.fst)
          (Expr.ret (Arg.imm (t := i64) 0, ()))) mE)
    (hBack : ∀ (y1 : Val i64) (ml' : Mem 64), 8 - y1.toNat < 8 - it.toNat →
      (∃ (stl : PoolState) (vzl' : AcbVal),
        CaPoolStep stD stl ∧ y1.toNat ≤ 8 ∧
        (∀ r : CComplex, evalZPolyC P r = (0, 0) → vz.contains r → vzl'.contains r) ∧
        (caAcbIsReal vz = true → caAcbIsReal vzl' = true) ∧
        (FlintArenaAt L.arenaPtr arD ⋆ WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
         AcbSlot mid ⋆ AcbSlot pm ⋆ AcbSlot dpz ⋆ AcbSlot step ⋆ AcbSlot nxt ⋆
         MemDom ar.retired ⋆ CaSubRest L ctx stl ⋆ AcbAt stl zPtr vzl' ⋆
         CaRefineFrame st pPtr P R) ml') → J (y1, ()) ml') :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ => Blocks.cons
          (fun _ => Expr.let_ ⟨OpCode.add i64, (Arg.var L.arenaPtr, Arg.imm 8, ())⟩ fun p =>
            Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 ar.top)) (Arg.var p.fst)
              (Expr.ret (Arg.imm (t := i64) 0, ())))
          Blocks.nil)
        (fun Js =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var ctx, Arg.imm 8, ())⟩ fun p =>
          Expr.load i64 (Arg.var p.fst) fun ld =>
          Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "acb_div"
            (Arg.var ld, Arg.var step, Arg.var pm, Arg.var dpz, Arg.var wpPrec, ()) fun p =>
          Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
            (Arg.var p.fst, Arg.imm 0, ())⟩ fun p =>
          Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst ())
            (Expr.let_ ⟨OpCode.add i64, (Arg.var ctx, Arg.imm 8, ())⟩ fun p =>
             Expr.load i64 (Arg.var p.fst) fun ld =>
             Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "acb_sub"
               (Arg.var ld, Arg.var nxt, Arg.var mid, Arg.var step, Arg.var wpPrec, ()) fun p =>
             Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
               (Arg.var p.fst, Arg.imm 0, ())⟩ fun p =>
             Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst ())
               (Expr.group (sig := [[]])
                 (fun _ => Blocks.cons
                   (fun _ => Expr.let_ ⟨OpCode.add i64, (Arg.var it, Arg.imm 1, ())⟩
                     fun p => Expr.jump J (Arg.var p.fst, ()))
                   Blocks.nil)
                 (fun Js2 =>
                   Expr.let_ ⟨OpCode.add i64, (Arg.var ctx, Arg.imm 8, ())⟩ fun p =>
                   Expr.load i64 (Arg.var p.fst) fun ld =>
                   Expr.call (as := [i64, i64, i64]) (bs := [i64]) "acb_overlaps"
                     (Arg.var ld, Arg.var nxt, Arg.var zPtr, ()) fun p =>
                   Expr.let_ ⟨OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                     (Arg.var p.fst, Arg.imm 0, ())⟩ fun p =>
                   Expr.jnz (Arg.var p.fst)
                     (Expr.group (sig := [[]])
                       (fun _ => Blocks.cons (fun _ => Expr.jump Js2.fst ()) Blocks.nil)
                       (fun Js3 =>
                         Expr.call (as := [i64]) (bs := [i64]) "acb_is_real"
                           (Arg.var zPtr, ()) fun p =>
                         Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                           (Arg.var p.fst, Arg.imm 0, ())⟩ fun p =>
                         Expr.jnz (Arg.var p.fst)
                           (Expr.call (as := [i64, i64]) (bs := []) "acb_set"
                             (Arg.var zPtr, Arg.var nxt, ()) fun _ => Expr.jump Js3.fst ())
                           (Expr.group (sig := [[]])
                             (fun _ => Blocks.cons (fun _ => Expr.jump Js3.fst ()) Blocks.nil)
                             (fun Js4 =>
                               Expr.call (as := [i64]) (bs := [i64]) "acb_is_real"
                                 (Arg.var nxt, ()) fun p =>
                               Expr.let_ ⟨OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                                 (Arg.var p.fst, Arg.imm 0, ())⟩ fun p =>
                               Expr.jnz (Arg.var p.fst)
                                 (Expr.call (as := [i64, i64]) (bs := []) "acb_set"
                                   (Arg.var zPtr, Arg.var nxt, ()) fun _ => Expr.jump Js4.fst ())
                                 (Expr.jump Js4.fst ())))))
                     (Expr.jump Js2.fst ())))))) mD2 := by
  refine wp_join_group
    (fun _ mE => ∃ stE : PoolState, CaPoolStep stD stE ∧
      (FlintArenaAt L.arenaPtr arD ⋆ WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
       AcbSlot mid ⋆ AcbSlot pm ⋆ AcbSlot dpz ⋆ AcbSlot step ⋆ AcbSlot nxt ⋆
       MemDom ar.retired ⋆ CaSubRest L ctx stE ⋆ AcbAt stE zPtr vzl ⋆
       CaRefineFrame st pPtr P R) mE)
    (fun _ _ mE ⟨stE, hSE, hmE⟩ => hErrRet stE mE hSE hmE)
    (fun JErr2 hErr2 => ?_)
  have hldArb2 : loadVal mD2 i64 (ctx + 8#64) = some L.arbPtr :=
    loadVal_cell64 (by unfold CaCtxSubPtrs at hmD2Ctx; framecalc using hmD2Ctx)
  wp_unfold; refine ⟨L.arbPtr, hldArb2, ?_⟩
  refine wp_call_spec hAcbDiv ?_; dsimp only [vals, Arg.val, CaDeps.acbDivSpec,
    CaDeps.acbBinCtxSpec]
  have hStepNePm : step ≠ pm := acbSlot_ne_acbAt (by framecalc using hmD2Ctx :
    (AcbSlot step ⋆ AcbAt st2 pm vpm ⋆
     (CaCtxSubPtrs L ctx st2 arD ⋆ AcbAt st2 dpz vdpz ⋆ AcbAt st2 mid (vm1, vm2) ⋆
      AcbAt st2 zPtr vzl ⋆ WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
      AcbSlot nxt ⋆ MemDom ar.retired ⋆ CaRefineFrame st pPtr P R)) mD2)
  have hPreDiv : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st2 ⋆
      AcbSlot step ⋆
      (fun mR => AcbReads st2 mR pm vpm ∧ AcbReads st2 mR dpz vdpz ∧
        (AcbAt st2 pm vpm ⋆ AcbAt st2 dpz vdpz ⋆ AcbAt st2 mid (vm1, vm2) ⋆
         AcbAt st2 zPtr vzl ⋆ cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆
         cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
         FlintArenaAt L.arenaPtr arD ⋆
         WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆ AcbSlot nxt ⋆
         MemDom ar.retired ⋆ CaRefineFrame st pPtr P R) mR)) mD2 := by
    have hsp : ((CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st2 ⋆ AcbSlot step) ⋆
        (AcbAt st2 pm vpm ⋆ AcbAt st2 dpz vdpz ⋆ AcbAt st2 mid (vm1, vm2) ⋆
         AcbAt st2 zPtr vzl ⋆ cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆
         cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
         FlintArenaAt L.arenaPtr arD ⋆
         WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆ AcbSlot nxt ⋆
         MemDom ar.retired ⋆ CaRefineFrame st pPtr P R)) mD2 := by
      unfold CaCtxSubPtrs at hmD2Ctx; framecalc using hmD2Ctx
    obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hsp
    exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1,
      ⟨acbAt_to_acbReads (by framecalc using h2 : (AcbAt st2 pm vpm ⋆ _) m2),
       acbAt_to_acbReads (by framecalc using h2 : (AcbAt st2 dpz vdpz ⋆ _) m2), h2⟩⟩
  refine ⟨L.poolPtr, L.scrPtr, L.scrCap, st2, vpm, vdpz, _, hStepD2.1,
    by simpa [hStepNePm] using hPreDiv, fun rc3 st3 vstep mD3 hrc3 hStep3 =>
      ⟨fun _ hDivCont hmD3 => ?_, fun _ hmD3 => ?_⟩⟩
  · have hStepD3 := CaPoolStep.trans hStepD2 hStep3
    wp_unfold; fbranch hbad3 _h3; · exact absurd hbad3 (by decide)
    have hldArb3 : loadVal mD3 i64 (ctx + 8#64) = some L.arbPtr :=
      loadVal_cell64 (by framecalc using hmD3)
    refine ⟨L.arbPtr, hldArb3, ?_⟩
    refine wp_call_spec hAcbSub ?_; dsimp only [vals, Arg.val, CaDeps.acbSubSpec,
      CaDeps.acbBinCtxSpec]
    have hNxtNeMid : nxt ≠ mid := acbSlot_ne_acbAt (by framecalc using hmD3 :
      (AcbSlot nxt ⋆ AcbAt st2 mid (vm1, vm2) ⋆
       (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st3 ⋆ AcbAt st3 step vstep ⋆
        AcbAt st2 pm vpm ⋆ AcbAt st2 dpz vdpz ⋆ AcbAt st2 zPtr vzl ⋆
        cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆
        cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
        FlintArenaAt L.arenaPtr arD ⋆ WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
        MemDom ar.retired ⋆ CaRefineFrame st pPtr P R)) mD3)
    have hPreSub : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st3 ⋆
        AcbSlot nxt ⋆
        (fun mR => AcbReads st3 mR mid (vm1, vm2) ∧ AcbReads st3 mR step vstep ∧
          (AcbAt st3 step vstep ⋆ AcbAt st2 pm vpm ⋆ AcbAt st2 dpz vdpz ⋆
           AcbAt st2 mid (vm1, vm2) ⋆ AcbAt st2 zPtr vzl ⋆ cell64 ctx L.polyPtr ⋆
           cell64 (ctx + 8#64) L.arbPtr ⋆ cell64 L.polyPtr L.poolPtr ⋆
           cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆ FlintArenaAt L.arenaPtr arD ⋆
           WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
           MemDom ar.retired ⋆ CaRefineFrame st pPtr P R) mR)) mD3 := by
      have hsp : ((CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st3 ⋆ AcbSlot nxt) ⋆
          (AcbAt st3 step vstep ⋆ AcbAt st2 pm vpm ⋆ AcbAt st2 dpz vdpz ⋆
           AcbAt st2 mid (vm1, vm2) ⋆ AcbAt st2 zPtr vzl ⋆ cell64 ctx L.polyPtr ⋆
           cell64 (ctx + 8#64) L.arbPtr ⋆ cell64 L.polyPtr L.poolPtr ⋆
           cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆ FlintArenaAt L.arenaPtr arD ⋆
           WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
           MemDom ar.retired ⋆ CaRefineFrame st pPtr P R)) mD3 := by framecalc using hmD3
      obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hsp
      exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1,
        ⟨AcbReads.mono hStep3.2
           (acbAt_to_acbReads (by framecalc using h2 : (AcbAt st2 mid _ ⋆ _) m2)),
         acbAt_to_acbReads (by framecalc using h2 : (AcbAt st3 step vstep ⋆ _) m2), h2⟩⟩
    refine ⟨L.poolPtr, L.scrPtr, L.scrCap, st3, (vm1, vm2), vstep, _, hStep3.1,
      by simpa [hNxtNeMid] using hPreSub, fun rc4 st4 vnxt mD4 hrc4 hStep4 =>
        ⟨fun _ hSubCont hmD4 => ?_, fun _ hmD4 => ?_⟩⟩
    · have hStepD4 := CaPoolStep.trans hStepD3 hStep4
      have hStep24 := CaPoolStep.trans hStep3 hStep4
      have hNxtRoot : ∀ r : CComplex, evalZPolyC P r = (0, 0) →
          vz.contains r → vnxt.contains r := fun r hr hzr0 =>
        caQqbarRefine_step_contains hr (hRootL r hr hzr0) hM0Z hM0Mid
          (hPmCont (m0r, m0i) hM0Mid) hDpzCont hDpzNotZero
          (fun u v hu hv hne => hDivCont u v hu hv hne)
          (fun u v hu hv => hSubCont u v hu hv trivial)
      wp_unfold; fbranch hbad4 _h4; · exact absurd hbad4 (by decide)
      exact ca_qqbar_refine_ov_wp hAcbOv hAcbIsReal hAcbSet hStepD4 hStep24 hitLt8
        hRootL hRealL hNxtRoot hmD4 hBack
    · wp_unfold; fbranch _h4 hbad4
      · have s1 := sep_mono (P := AcbAt st3 step vstep) (P' := AcbSlot step)
          (fun _ h => acbAt_to_acbSlot h)
          (by framecalc using hmD4 : (AcbAt st3 step vstep ⋆ _) mD4)
        have s2 := sep_mono (P := AcbAt st2 pm vpm) (P' := AcbSlot pm)
          (fun _ h => acbAt_to_acbSlot h)
          (by framecalc using s1 : (AcbAt st2 pm vpm ⋆ _) mD4)
        have s3 := sep_mono (P := AcbAt st2 dpz vdpz) (P' := AcbSlot dpz)
          (fun _ h => acbAt_to_acbSlot h)
          (by framecalc using s2 : (AcbAt st2 dpz vdpz ⋆ _) mD4)
        have s4 := sep_mono (P := AcbAt st2 mid (vm1, vm2)) (P' := AcbSlot mid)
          (fun _ h => acbAt_to_acbSlot h)
          (by framecalc using s3 : (AcbAt st2 mid _ ⋆ _) mD4)
        have s5 := sep_mono (P := AcbAt st2 zPtr vzl) (P' := AcbAt st4 zPtr vzl)
          (fun _ h => AcbAt.mono (CaPoolStep.trans hStep3 hStep4).2 h)
          (by framecalc using s4 : (AcbAt st2 zPtr vzl ⋆ _) mD4)
        exact hErr2 () mD4 ⟨st4, CaPoolStep.trans hStepD3 hStep4,
          by unfold CaSubRest; framecalc using s5⟩
      · exact absurd rfl hbad4
  · wp_unfold; fbranch _h3 hbad3
    · have s1 := sep_mono (P := AcbAt st2 pm vpm) (P' := AcbSlot pm)
        (fun _ h => acbAt_to_acbSlot h)
        (by framecalc using hmD3 : (AcbAt st2 pm vpm ⋆ _) mD3)
      have s2 := sep_mono (P := AcbAt st2 dpz vdpz) (P' := AcbSlot dpz)
        (fun _ h => acbAt_to_acbSlot h)
        (by framecalc using s1 : (AcbAt st2 dpz vdpz ⋆ _) mD3)
      have s3 := sep_mono (P := AcbAt st2 mid (vm1, vm2)) (P' := AcbSlot mid)
        (fun _ h => acbAt_to_acbSlot h)
        (by framecalc using s2 : (AcbAt st2 mid _ ⋆ _) mD3)
      have s4 := sep_mono (P := AcbAt st2 zPtr vzl) (P' := AcbAt st3 zPtr vzl)
        (fun _ h => AcbAt.mono hStep3.2 h)
        (by framecalc using s3 : (AcbAt st2 zPtr vzl ⋆ _) mD3)
      exact hErr2 () mD3 ⟨st3, CaPoolStep.trans hStepD2 hStep3,
        by unfold CaSubRest; framecalc using s4⟩
    · exact absurd rfl hbad3



private theorem ca_qqbar_refine_split_424 {L : CaCtxLayout}
  {ctx dp mid pm dpz step nxt zPtr pPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {P : FmpzPoly} {vz : AcbVal} {R : Mem 64 → Prop}
      {m6 : Mem 64}
    (hDpPtr' : dp = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hMid' : mid = dp + 24#64) (hPm' : pm = mid + 80#64)
    (hDpz' : dpz = pm + 80#64) (hStep' : step = dpz + 80#64) (hNxt' : nxt = step + 80#64)
    (hm6 : (FlintArenaAt L.arenaPtr (ar.clearRetired.bump 424) ⋆
      region (ar.bufPtr + BitVec.ofNat 64 ar.top) 424 ⋆ MemDom ar.retired ⋆
      (CaSubRest L ctx st ⋆ AcbAt st zPtr vz ⋆ CaRefineFrame st pPtr P R)) m6) :
    ∃ w0 w1 w2,
      (cell64 dp w0 ⋆ cell64 (dp + 8#64) w1 ⋆ cell64 (dp + 16#64) w2 ⋆
        (AcbSlot mid ⋆ AcbSlot pm ⋆ AcbSlot dpz ⋆ AcbSlot step ⋆ AcbSlot nxt ⋆
         FlintArenaAt L.arenaPtr (ar.clearRetired.bump 424) ⋆ MemDom ar.retired ⋆
         CaSubRest L ctx st ⋆ AcbAt st zPtr vz ⋆ CaRefineFrame st pPtr P R)) m6 := by
  have s0 : (region dp 424 ⋆ (FlintArenaAt L.arenaPtr (ar.clearRetired.bump 424) ⋆
      MemDom ar.retired ⋆ CaSubRest L ctx st ⋆ AcbAt st zPtr vz ⋆
      CaRefineFrame st pPtr P R)) m6 := by rw [hDpPtr']; framecalc using hm6
  have s1 := region_split_left (a := dp) (n1 := 24) (n2 := 400) (by omega) s0
  rw [← hMid'] at s1
  have s2 := region_split_left (a := mid) (n1 := 80) (n2 := 320) (by omega)
    (by framecalc using s1 : (region mid 400 ⋆ _) m6)
  rw [← hPm'] at s2
  have s3 := region_split_left (a := pm) (n1 := 80) (n2 := 240) (by omega)
    (by framecalc using s2 : (region pm 320 ⋆ _) m6)
  rw [← hDpz'] at s3
  have s4 := region_split_left (a := dpz) (n1 := 80) (n2 := 160) (by omega)
    (by framecalc using s3 : (region dpz 240 ⋆ _) m6)
  rw [← hStep'] at s4
  have s5 := region_split_left (a := step) (n1 := 80) (n2 := 80) (by omega)
    (by framecalc using s4 : (region step 160 ⋆ _) m6)
  rw [← hNxt'] at s5
  have c1 := sep_mono (P := region mid 80) (P' := AcbSlot mid) (fun _ h => region80_to_acbSlotC h)
    (by framecalc using s5 : (region mid 80 ⋆ _) m6)
  have c2 := sep_mono (P := region pm 80) (P' := AcbSlot pm) (fun _ h => region80_to_acbSlotC h)
    (by framecalc using c1 : (region pm 80 ⋆ _) m6)
  have c3 := sep_mono (P := region dpz 80) (P' := AcbSlot dpz) (fun _ h => region80_to_acbSlotC h)
    (by framecalc using c2 : (region dpz 80 ⋆ _) m6)
  have c4 := sep_mono (P := region step 80) (P' := AcbSlot step) (fun _ h => region80_to_acbSlotC h)
    (by framecalc using c3 : (region step 80 ⋆ _) m6)
  have c5 := sep_mono (P := region nxt 80) (P' := AcbSlot nxt) (fun _ h => region80_to_acbSlotC h)
    (by framecalc using c4 : (region nxt 80 ⋆ _) m6)
  obtain ⟨mDp, m6R, hEq6, hd6, hRegDp, h6R⟩ := sep_iff.mp
    (by framecalc using c5 : (region dp 24 ⋆ _) m6)
  obtain ⟨w0, w1, w2, hCellsDp⟩ := region24_to_cells3 hRegDp
  have h0 := sep_iff.mpr ⟨mDp, m6R, hEq6, hd6, hCellsDp, h6R⟩
  exact ⟨w0, w1, w2, by framecalc using h0⟩

private theorem ca_qqbar_refine_deriv_pre {L : CaCtxLayout}
    {ctx dp mid pm dpz step nxt zPtr pPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {P : FmpzPoly} {vz : AcbVal} {R : Mem 64 → Prop}
      {m9 : Mem 64}
    (hPROf : ∀ {st' : PoolState} {F : Mem 64 → Prop} {ml : Mem 64},
      st.Extends st' → (F ⋆ CaRefineFrame st pPtr P R) ml → FmpzPolyReads st' ml pPtr P)
    (hm9 : (cell64 dp 0#64 ⋆ cell64 (dp + 8#64) 0#64 ⋆ cell64 (dp + 16#64) 0#64 ⋆
      (AcbSlot mid ⋆ AcbSlot pm ⋆ AcbSlot dpz ⋆ AcbSlot step ⋆ AcbSlot nxt ⋆
       FlintArenaAt L.arenaPtr (ar.clearRetired.bump 424) ⋆ MemDom ar.retired ⋆
       CaSubRest L ctx st ⋆ AcbAt st zPtr vz ⋆ CaRefineFrame st pPtr P R)) m9) :
    (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st (ar.clearRetired.bump 424) ⋆
      WithDom (FmpzPolyEmptySlot dp) (inRange dp 24) ⋆
      (fun mR => FmpzPolyReads st mR pPtr P ∧
        (cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆
         cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
         cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆ region L.scrPtr L.scrCap ⋆
         AcbSlot mid ⋆ AcbSlot pm ⋆ AcbSlot dpz ⋆ AcbSlot step ⋆ AcbSlot nxt ⋆
         MemDom ar.retired ⋆ AcbAt st zPtr vz ⋆ CaRefineFrame st pPtr P R) mR)) m9 := by
  have hm9wd : (WithDom (FmpzPolyEmptySlot dp) (inRange dp 24) ⋆
      (AcbSlot mid ⋆ AcbSlot pm ⋆ AcbSlot dpz ⋆ AcbSlot step ⋆ AcbSlot nxt ⋆
       FlintArenaAt L.arenaPtr (ar.clearRetired.bump 424) ⋆ MemDom ar.retired ⋆
       CaSubRest L ctx st ⋆ AcbAt st zPtr vz ⋆ CaRefineFrame st pPtr P R)) m9 :=
    sep_mono (P := cell64 dp 0#64 ⋆ cell64 (dp + 8#64) 0#64 ⋆ cell64 (dp + 16#64) 0#64)
      (P' := WithDom (FmpzPolyEmptySlot dp) (inRange dp 24))
      (fun _ h => cells3_zero_to_withDom_empty h) (by framecalc using hm9)
  have hsp : ((CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st (ar.clearRetired.bump 424) ⋆
      WithDom (FmpzPolyEmptySlot dp) (inRange dp 24)) ⋆
      (cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆
       cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
       cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆ region L.scrPtr L.scrCap ⋆
       AcbSlot mid ⋆ AcbSlot pm ⋆ AcbSlot dpz ⋆ AcbSlot step ⋆ AcbSlot nxt ⋆
       MemDom ar.retired ⋆ AcbAt st zPtr vz ⋆ CaRefineFrame st pPtr P R)) m9 := by
    unfold CaSubRest at hm9wd; unfold CaPolyCtxPtrs
    obtain ⟨mA, mB, hEqA, hdA, hA, hB⟩ := sep_iff.mp
      (by framecalc using hm9wd : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st ⋆ _) m9)
    have hAll := sep_iff.mpr ⟨mA, mB, hEqA, hdA, hA.2.2.2, hB⟩
    framecalc using hAll
  obtain ⟨mA, mB, hEqAB, hdAB, hA, hB⟩ := sep_iff.mp hsp
  exact sep_iff.mpr ⟨mA, mB, hEqAB, hdAB, hA,
    ⟨hPROf (PoolState.Extends.refl st)
       (by framecalc using hB : (_ ⋆ CaRefineFrame st pPtr P R) mB), hB⟩⟩

private theorem ca_qqbar_refine_resub {L : CaCtxLayout} {ctx : BitVec 64}
    {st' : PoolState} {arD : ArenaState} {F : Mem 64 → Prop} {ml : Mem 64}
    (hScrWf : L.scrCap < 2 ^ 58 ∧ 0 < L.scrPtr.toNat ∧ L.scrPtr.toNat + L.scrCap < 2 ^ 64)
    (hml : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st' arD ⋆
      cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆
      cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
      cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆ region L.scrPtr L.scrCap ⋆ F) ml) :
    (FlintArenaAt L.arenaPtr arD ⋆ CaSubRest L ctx st' ⋆ F) ml := by
  unfold CaPolyCtxPtrs at hml
  have h0 : ((cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
      cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
      BiPool.At L.poolPtr st' ⋆ region L.scrPtr L.scrCap) ⋆
      (FlintArenaAt L.arenaPtr arD ⋆ cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆
       cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆ F)) ml := by
    framecalc using hml
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h0
  have hArb : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st' ⋆
      (FlintArenaAt L.arenaPtr arD ⋆ cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆
       cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆ F)) (m1.union m2) :=
    sep_iff.mpr ⟨m1, m2, rfl, hd, ⟨hScrWf.1, hScrWf.2.1, hScrWf.2.2, h1⟩, h2⟩
  unfold CaSubRest; framecalc using hArb


theorem ca_qqbar_refine_acb_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hDeriv : Γ.Has "fmpz_poly_derivative" fmpzPolyDerivCtxSpec)
    (hAcbSet : Γ.Has "acb_set" CaDeps.acbSetReadsSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hEvalPoly : Γ.Has "ca_eval_fmpz_poly_acb" caEvalFmpzPolyAcbFullSpec)
    (hContZero : Γ.Has "acb_contains_zero" CaDeps.acbContainsZeroSpec)
    (hAcbDiv : Γ.Has "acb_div" CaDeps.acbDivSpec)
    (hAcbSub : Γ.Has "acb_sub" CaDeps.acbSubSpec)
    (hAcbOv : Γ.Has "acb_overlaps" CaDeps.acbOverlapsReadsSpec)
    (hAcbIsReal : Γ.Has "acb_is_real" CaDeps.acbIsRealSpec) :
    ∀ xs m Q X, caQqbarRefineAcbFullSpec xs m Q X →
      Func.wp Γ ca_qqbar_refine_acb.body xs m Q X := by
  rintro ⟨ctx, zPtr, pPtr, prec, ⟨⟩⟩ m Q X ⟨L, st, ar, P, vz, R, hst, har, hm0, hQ⟩
  have hm : (CaCtxSubPtrs L ctx st ar ⋆ AcbAt st zPtr vz ⋆ CaRefineFrame st pPtr P R) m := hm0
  have hPROf : ∀ {st' : PoolState} {F : Mem 64 → Prop} {ml : Mem 64},
      st.Extends st' → (F ⋆ CaRefineFrame st pPtr P R) ml → FmpzPolyReads st' ml pPtr P := by
    intro st' F ml hExt hml
    obtain ⟨_, mR, rfl, _, _, hPR, _⟩ := sep_iff.mp hml
    exact FmpzPolyReads.mono hExt (fmpzPolyReads_mono_mem' memSub_union_right hPR)
  have hPR0 : FmpzPolyReads st m pPtr P := hPROf (PoolState.Extends.refl st)
    (by framecalc using hm : ((CaCtxSubPtrs L ctx st ar ⋆ AcbAt st zPtr vz) ⋆
      CaRefineFrame st pPtr P R) m)
  obtain ⟨_, _, alloc, _, _, hAllocLe, hAllocLt, _, _, hldLen, _, _⟩ := hPR0
  have hLenLt64 : P.length < 2 ^ 64 := by omega
  dsimp only [Func.wp, ca_qqbar_refine_acb, ca_qqbar_refine_acb_body]
  wp_unfold
  refine ⟨BitVec.ofNat 64 P.length, hldLen, ?_⟩
  fbranch hLe1 hGt1
  · -- p->length <= 1: return 1 immediately
    have hRR : (R ⋆ (CaCtxSubPtrs L ctx st ar ⋆ AcbAt st zPtr vz)) m :=
      sep_mono (P := CaRefineFrame st pPtr P R) (P' := R) (fun _ h => h.2)
        (by framecalc using hm)
    exact hQ 1#64 st vz m (Or.inr rfl) (CaPoolStep.refl hst) (fun _ _ h => h) id
      (by framecalc using hRR)
  · -- p->length > 1: enter mark/release frame and allocate 6 buffers (24 + 5*80 = 424 bytes)
    obtain ⟨hldPoly, _, hldArena, hldTop⟩ :=
      caCtxSubPtrs_loads (by framecalc using hm :
        (CaCtxSubPtrs L ctx st ar ⋆ (AcbAt st zPtr vz ⋆ CaRefineFrame st pPtr P R)) m)
    have hmEnter : (FlintArenaAt L.arenaPtr (ar.clearRetired.bump 0) ⋆
        region (ar.bufPtr + BitVec.ofNat 64 ar.top) 0 ⋆ MemDom ar.retired ⋆
        (CaSubRest L ctx st ⋆ AcbAt st zPtr vz ⋆ CaRefineFrame st pPtr P R)) m := by
      have h0 : (FlintArenaAt L.arenaPtr ar ⋆
          (CaSubRest L ctx st ⋆ AcbAt st zPtr vz ⋆ CaRefineFrame st pPtr P R)) m := by
        unfold CaCtxSubPtrs at hm; unfold CaSubRest; framecalc using hm
      have h1 := arena_enter_frame h0
      have hb0 : ar.clearRetired.bump 0 = ar.clearRetired := by
        simp [ArenaState.bump, ArenaState.clearRetired]
      rw [hb0, region_zero]; framecalc using h1
    refine ⟨L.polyPtr, hldPoly, L.arenaPtr, hldArena, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
    refine arena_alloc_step_used (sz := 24) hAlloc har (Nat.zero_le _) rfl (by omega) rfl (by omega)
      hmEnter ?_
    intro dp k1 m1 hk1 hk18 hDp hm1
    refine arena_alloc_step_used (sz := 80) hAlloc har hk1 hk18 (by omega) rfl (by omega) hm1 ?_
    intro mid k2 m2 hk2 hk28 hMid hm2
    refine arena_alloc_step_used (sz := 80) hAlloc har hk2 hk28 (by omega) rfl (by omega) hm2 ?_
    intro pm k3 m3 hk3 hk38 hPm hm3
    refine arena_alloc_step_used (sz := 80) hAlloc har hk3 hk38 (by omega) rfl (by omega) hm3 ?_
    intro dpz k4 m4 hk4 hk48 hDpz hm4
    refine arena_alloc_step_used (sz := 80) hAlloc har hk4 hk48 (by omega) rfl (by omega) hm4 ?_
    intro step k5 m5 hk5 hk58 hStep hm5
    refine arena_alloc_step_used (sz := 80) hAlloc har hk5 hk58 (by omega) rfl (by omega) hm5 ?_
    intro nxt k6 m6 hk6 hk68 hNxt hm6
    refine wp_join_group
      (fun _ ml => ∃ k : Nat, k ≤ ar.cap - ar.top ∧ k % 8 = 0 ∧
        (FlintArenaAt L.arenaPtr (ar.clearRetired.bump k) ⋆
         region (ar.bufPtr + BitVec.ofNat 64 ar.top) k ⋆ MemDom ar.retired ⋆
         (CaSubRest L ctx st ⋆ AcbAt st zPtr vz ⋆ CaRefineFrame st pPtr P R)) ml)
      (fun _ _ ml ⟨k, hk, hk8, hJ⟩ => by
        obtain ⟨hok, hmR⟩ := arena_release_region har hk hk8 hJ
        wp_unfold; refine ⟨hok, ?_⟩
        have hRR : (R ⋆ (FlintArenaAt L.arenaPtr ar ⋆ CaSubRest L ctx st ⋆ AcbAt st zPtr vz))
            (storeMem ml i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) :=
          sep_mono (P := CaRefineFrame st pPtr P R) (P' := R) (fun _ h => h.2)
            (by framecalc using hmR)
        exact hQ 0#64 st vz _ (Or.inl rfl) (CaPoolStep.refl hst) (fun _ _ h => h) id
          (by unfold CaCtxSubPtrs CaSubRest at *; framecalc using hRR))
      (fun J hJ => ?_)
    wp_unfold
    fbranch hZ1 hNe1; · exact hJ () m6 ⟨k6, hk6, hk68, hm6⟩
    fbranch hZ2 hNe2; · exact hJ () m6 ⟨k6, hk6, hk68, hm6⟩
    fbranch hZ3 hNe3; · exact hJ () m6 ⟨k6, hk6, hk68, hm6⟩
    fbranch hZ4 hNe4; · exact hJ () m6 ⟨k6, hk6, hk68, hm6⟩
    fbranch hZ5 hNe5; · exact hJ () m6 ⟨k6, hk6, hk68, hm6⟩
    fbranch hZ6 hNe6; · exact hJ () m6 ⟨k6, hk6, hk68, hm6⟩
    rcases hDp with ⟨h0, _⟩ | ⟨hDpPtr, _, rfl⟩; · exact absurd h0 hNe1
    rcases hMid with ⟨h0, _⟩ | ⟨hMidPtr, _, rfl⟩; · exact absurd h0 hNe2
    rcases hPm with ⟨h0, _⟩ | ⟨hPmPtr, _, rfl⟩; · exact absurd h0 hNe3
    rcases hDpz with ⟨h0, _⟩ | ⟨hDpzPtr, _, rfl⟩; · exact absurd h0 hNe4
    rcases hStep with ⟨h0, _⟩ | ⟨hStepPtr, _, rfl⟩; · exact absurd h0 hNe5
    rcases hNxt with ⟨h0, _⟩ | ⟨hNxtPtr, _, rfl⟩; · exact absurd h0 hNe6
    have hDpPtr' : dp = ar.bufPtr + BitVec.ofNat 64 ar.top := by simpa using hDpPtr
    have hMid' : mid = dp + 24#64 := by rw [hMidPtr, hDpPtr', BitVec.add_assoc, ← BitVec.ofNat_add]
    have hPm' : pm = mid + 80#64 := by
      rw [hPmPtr, hMidPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hDpz' : dpz = pm + 80#64 := by
      rw [hDpzPtr, hPmPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hStep' : step = dpz + 80#64 := by
      rw [hStepPtr, hDpzPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hNxt' : nxt = step + 80#64 := by
      rw [hNxtPtr, hStepPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨w0, w1, w2, hm6c⟩ := ca_qqbar_refine_split_424 hDpPtr' hMid' hPm' hDpz' hStep' hNxt'
      hm6
    obtain ⟨hok1, hm7⟩ := store_cell64 0#64 (by framecalc using hm6c : (cell64 dp w0 ⋆ _) m6)
    obtain ⟨hok2, hm8⟩ := store_cell64 0#64
      (by framecalc using hm7 : (cell64 (dp + 8#64) w1 ⋆ _) (storeMem m6 i64 dp 0#64))
    obtain ⟨hok3, hm9⟩ := store_cell64 0#64
      (by framecalc using hm8 :
        (cell64 (dp + 16#64) w2 ⋆ _) (storeMem (storeMem m6 i64 dp 0#64) i64 (dp + 8#64) 0#64))
    have hldPoly9 : loadVal (storeMem (storeMem (storeMem m6 i64 dp 0#64) i64 (dp + 8#64) 0#64)
        i64 (dp + 16#64) 0#64) i64 ctx = some L.polyPtr :=
      loadVal_cell64 (by unfold CaSubRest at hm9; framecalc using hm9)
    refine ⟨hok1, hok2, hok3, L.polyPtr, hldPoly9, ?_⟩
    have hAr424Wf : (ar.clearRetired.bump 424).Wf := by
      obtain ⟨h1, h2, h3, h4, h5⟩ := ArenaState.Wf.clearRetired har
      dsimp only [ArenaState.clearRetired] at h1 h2 h3 h4 h5
      refine ⟨by dsimp [ArenaState.bump, ArenaState.clearRetired]; omega, h2,
        by dsimp [ArenaState.bump, ArenaState.clearRetired]; omega, h4, h5⟩
    have hDerivPre := ca_qqbar_refine_deriv_pre (L := L) (ctx := ctx) (dp := dp) (mid := mid)
      (pm := pm) (dpz := dpz) (step := step) (nxt := nxt) (zPtr := zPtr) (ar := ar) (vz := vz)
      (m9 := storeMem (storeMem (storeMem m6 i64 dp 0#64) i64 (dp + 8#64) 0#64)
        i64 (dp + 16#64) 0#64) hPROf (by framecalc using hm9)
    have hScrWf : L.scrCap < 2 ^ 58 ∧ 0 < L.scrPtr.toNat ∧ L.scrPtr.toNat + L.scrCap < 2 ^ 64 := by
      have hU := caArbCtxPtrs_unpack (by unfold CaCtxSubPtrs at hm; framecalc using hm :
        (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st ⋆
         (cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆
          cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
          FlintArenaAt L.arenaPtr ar ⋆ AcbAt st zPtr vz ⋆ CaRefineFrame st pPtr P R)) m)
      exact ⟨hU.1, hU.2.1, hU.2.2.1⟩
    refine wp_call_spec hDeriv ?_; dsimp only [vals, Arg.val]
    refine ⟨L.poolPtr, L.arenaPtr, st, ar.clearRetired.bump 424, P, inRange dp 24, _,
      hst, hAr424Wf, hDerivPre, fun rcD stD arD dDp mD hrcD hPolyD hConsD =>
        ⟨fun _ hmD => ?_, fun _ hmD => ?_⟩⟩
    · -- fmpz_poly_derivative succeeded (rcD = 1)
      have hmD' : (FlintArenaAt L.arenaPtr arD ⋆ WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
          AcbSlot mid ⋆ AcbSlot pm ⋆ AcbSlot dpz ⋆ AcbSlot step ⋆ AcbSlot nxt ⋆
          MemDom ar.retired ⋆ CaSubRest L ctx stD ⋆ AcbAt stD zPtr vz ⋆
          CaRefineFrame st pPtr P R) mD := by
        have hZ := sep_mono (P := AcbAt st zPtr vz) (P' := AcbAt stD zPtr vz)
          (fun _ h => AcbAt.mono hPolyD.2.1 h) (by framecalc using hmD : (AcbAt st zPtr vz ⋆ _) mD)
        have h0 := ca_qqbar_refine_resub (ml := mD) hScrWf
          (F := WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
            AcbSlot mid ⋆ AcbSlot pm ⋆ AcbSlot dpz ⋆ AcbSlot step ⋆ AcbSlot nxt ⋆
            MemDom ar.retired ⋆ AcbAt stD zPtr vz ⋆ CaRefineFrame st pPtr P R)
          (by framecalc using hZ)
        framecalc using h0
      have hRelD : ∀ (st' : PoolState) (vzl : AcbVal) (ml : Mem 64),
          stD.Extends st' →
          (FlintArenaAt L.arenaPtr arD ⋆ WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
           AcbSlot mid ⋆ AcbSlot pm ⋆ AcbSlot dpz ⋆ AcbSlot step ⋆ AcbSlot nxt ⋆
           MemDom ar.retired ⋆ CaSubRest L ctx st' ⋆ AcbAt st' zPtr vzl ⋆
           CaRefineFrame st pPtr P R) ml →
          storeOk ml i64 (L.arenaPtr + 8#64) ∧
          (CaCtxSubPtrs L ctx st' ar ⋆ AcbAt st' zPtr vzl ⋆ R)
            (storeMem ml i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
        intro st' vzl ml _ hml
        have hDom : (MemDom dDp ⋆ (FlintArenaAt L.arenaPtr arD ⋆ AcbSlot mid ⋆ AcbSlot pm ⋆
            AcbSlot dpz ⋆ AcbSlot step ⋆ AcbSlot nxt ⋆ MemDom ar.retired ⋆
            CaSubRest L ctx st' ⋆ AcbAt st' zPtr vzl ⋆ CaRefineFrame st pPtr P R)) ml :=
          sep_mono (P := WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp) (P' := MemDom dDp)
            (fun _ h => h.2) (by framecalc using hml)
        obtain ⟨hok, hres⟩ := conserves_release_424 (m := ml) har hPolyD.2.2.1 hPolyD.2.2.2
          (by omega) hDpPtr' hMid' hPm' hDpz' hStep' hNxt' hConsD (by framecalc using hDom)
        have hRR : (R ⋆ (CaCtxSubPtrs L ctx st' ar ⋆ AcbAt st' zPtr vzl))
            (storeMem ml i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) :=
          sep_mono (P := CaRefineFrame st pPtr P R) (P' := R) (fun _ h => h.2)
            (by framecalc using hres)
        exact ⟨hok, by framecalc using hRR⟩
      wp_unfold; fbranch hbad _h; · exact absurd hbad (by decide)
      -- Join block for `break` + loop exit (`arena->top = saved_top; return 1ULL;`)
      refine wp_join_group
        (fun _ ml => ∃ (stl : PoolState) (vzl : AcbVal),
          CaPoolStep stD stl ∧
          (∀ r : CComplex, evalZPolyC P r = (0, 0) → vz.contains r → vzl.contains r) ∧
          (caAcbIsReal vz = true → caAcbIsReal vzl = true) ∧
          (FlintArenaAt L.arenaPtr arD ⋆ WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
           AcbSlot mid ⋆ AcbSlot pm ⋆ AcbSlot dpz ⋆ AcbSlot step ⋆ AcbSlot nxt ⋆
           MemDom ar.retired ⋆ CaSubRest L ctx stl ⋆ AcbAt stl zPtr vzl ⋆
           CaRefineFrame st pPtr P R) ml)
        (fun _ _ ml ⟨stl, vzl, hStepL, hRootL, hRealL, hml⟩ => by
          obtain ⟨hok, hmEnd⟩ := hRelD stl vzl ml hStepL.2 hml
          wp_unfold; refine ⟨hok, ?_⟩
          exact hQ 1#64 stl vzl _ (Or.inr rfl)
            (CaPoolStep.trans ⟨hPolyD.1, hPolyD.2.1⟩ hStepL) hRootL hRealL hmEnd)
        (fun JExit hExit => ?_)
      -- Main Newton loop: while (iter < 8ULL)
      fwhile_vars (μ := fun it => 8 - it.toNat)
        (inv := fun it ml => ∃ (stl : PoolState) (vzl : AcbVal),
          CaPoolStep stD stl ∧ it.toNat ≤ 8 ∧
          (∀ r : CComplex, evalZPolyC P r = (0, 0) → vz.contains r → vzl.contains r) ∧
          (caAcbIsReal vz = true → caAcbIsReal vzl = true) ∧
          (FlintArenaAt L.arenaPtr arD ⋆ WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
           AcbSlot mid ⋆ AcbSlot pm ⋆ AcbSlot dpz ⋆ AcbSlot step ⋆ AcbSlot nxt ⋆
           MemDom ar.retired ⋆ CaSubRest L ctx stl ⋆ AcbAt stl zPtr vzl ⋆
           CaRefineFrame st pPtr P R) ml)
      · rintro ⟨stl, vzl, hStepL, hitLe, hRootL, hRealL, hml⟩
        wp_unfold
        fbranch hItLt hItGe
        · -- iter < 8
          have hitLt8 : it.toNat < 8 := by
            have h8 : (8 : BitVec 64).toNat = 8 := rfl; omega
          have hStep0L : CaPoolStep st stl := CaPoolStep.trans ⟨hPolyD.1, hPolyD.2.1⟩ hStepL
          -- 1. acb_set(mid, z)
          refine wp_call_spec hAcbSet ?_; dsimp only [vals, Arg.val]
          have hMidNeZ : mid ≠ zPtr := by
            intro heq; subst heq
            have hsp : (AcbSlot mid ⋆ (AcbAt stl mid vzl ⋆
                (FlintArenaAt L.arenaPtr arD ⋆ WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
                 AcbSlot pm ⋆ AcbSlot dpz ⋆ AcbSlot step ⋆ AcbSlot nxt ⋆ MemDom ar.retired ⋆
                 CaSubRest L ctx stl ⋆ CaRefineFrame st pPtr P R))) ml := by framecalc using hml
            obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hsp
            exact acbSlot_ne_acbReads_eval
              (sep_iff.mpr ⟨m1, m2, rfl, hd, h1, ⟨acbAt_to_acbReads h2, h2⟩⟩) rfl
          have hPreSetM : (AcbSlot mid ⋆
              (fun mR => AcbReads stl mR zPtr vzl ∧
                (AcbAt stl zPtr vzl ⋆ FlintArenaAt L.arenaPtr arD ⋆
                 WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆ AcbSlot pm ⋆ AcbSlot dpz ⋆
                 AcbSlot step ⋆ AcbSlot nxt ⋆ MemDom ar.retired ⋆ CaSubRest L ctx stl ⋆
                 CaRefineFrame st pPtr P R) mR)) ml := by
            have hsp : (AcbSlot mid ⋆
                (AcbAt stl zPtr vzl ⋆ (FlintArenaAt L.arenaPtr arD ⋆
                 WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆ AcbSlot pm ⋆ AcbSlot dpz ⋆
                 AcbSlot step ⋆ AcbSlot nxt ⋆ MemDom ar.retired ⋆ CaSubRest L ctx stl ⋆
                 CaRefineFrame st pPtr P R))) ml := by framecalc using hml
            obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hsp
            exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1,
              ⟨acbAt_to_acbReads h2, by framecalc using h2⟩⟩
          refine ⟨stl, vzl, _, hStepL.1, by simpa [hMidNeZ] using hPreSetM, fun mA hmA => ?_⟩
          -- 2. mag_zero(&mid->real.rad) and mag_zero(&mid->imag.rad)
          have hmAu := acbAt_unpack (by framecalc using hmA : (AcbAt stl mid vzl ⋆ _) mA)
          obtain ⟨mv1, rv1, hma1, hSp1⟩ := arbAt_split_mag (st := stl) (p := mid) (v := vzl.1)
            (m := mA) (by framecalc using hmAu)
          wp_unfold
          refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
          refine ⟨_, by framecalc using hSp1, fun mB hmB => ?_⟩
          obtain ⟨vm1, hcm1, hrz1, hmB1⟩ := arbAt_repack_magZero hma1
            (by framecalc using hmB : (MagAt (mid + 24#64) (some 0) ⋆ ArfAt stl mid mv1 ⋆ _) mB)
          obtain ⟨mv2, rv2, hma2, hSp2⟩ := arbAt_split_mag (st := stl) (p := mid + 40#64)
            (v := vzl.2) (m := mB)
            (by framecalc using hmB1 : (ArbAt stl (mid + 40#64) vzl.2 ⋆ _) mB)
          wp_unfold
          refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
          refine ⟨_, by
            rw [show mid + 40#64 + 24#64 = mid + 64#64 by rw [BitVec.add_assoc]; rfl] at hSp2
            framecalc using hSp2, fun mC hmC => ?_⟩
          have hmC' : (MagAt (mid + 40#64 + 24#64) (some 0) ⋆ ArfAt stl (mid + 40#64) mv2 ⋆
              (ArbAt stl mid vm1 ⋆ AcbAt stl zPtr vzl ⋆ FlintArenaAt L.arenaPtr arD ⋆
               WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆ AcbSlot pm ⋆ AcbSlot dpz ⋆
               AcbSlot step ⋆ AcbSlot nxt ⋆ MemDom ar.retired ⋆ CaSubRest L ctx stl ⋆
               CaRefineFrame st pPtr P R)) mC := by
            rw [show mid + 40#64 + 24#64 = mid + 64#64 by rw [BitVec.add_assoc]; rfl]
            framecalc using hmC
          obtain ⟨vm2, hcm2, hrz2, hmC2⟩ := arbAt_repack_magZero hma2 hmC'
          have hmCmid : (AcbAt stl mid (vm1, vm2) ⋆ AcbAt stl zPtr vzl ⋆
              FlintArenaAt L.arenaPtr arD ⋆ WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
              AcbSlot pm ⋆ AcbSlot dpz ⋆ AcbSlot step ⋆ AcbSlot nxt ⋆ MemDom ar.retired ⋆
              CaSubRest L ctx stl ⋆ CaRefineFrame st pPtr P R) mC := by
            have h := acbAt_packC (st := stl) (p := mid) (vr := vm1) (vi := vm2) (m := mC)
              (F := AcbAt stl zPtr vzl ⋆ FlintArenaAt L.arenaPtr arD ⋆
                    WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆ AcbSlot pm ⋆ AcbSlot dpz ⋆
                    AcbSlot step ⋆ AcbSlot nxt ⋆ MemDom ar.retired ⋆ CaSubRest L ctx stl ⋆
                    CaRefineFrame st pPtr P R)
              (by framecalc using hmC2)
            framecalc using h
          obtain ⟨m0r, hzr, hmr⟩ := hcm1 0
          obtain ⟨m0i, hzi, hmi⟩ := hcm2 0
          have hM0Z : vzl.contains (m0r, m0i) := ⟨hzr, hzi⟩
          have hM0Mid : AcbVal.contains (m0r, m0i) (vm1, vm2) := ⟨hmr, hmi⟩
          -- 3. if (ca_eval_fmpz_poly_acb(ctx, pm, p, mid, wp) == 0 ||
          --        ca_eval_fmpz_poly_acb(ctx, dpz, dp, z, wp) == 0) { arena->top = saved_top;
          -- return 0; }
          wp_unfold
          refine wp_join_group
            (fun _ mE => ∃ stE : PoolState, CaPoolStep stD stE ∧
              (FlintArenaAt L.arenaPtr arD ⋆ WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
               AcbSlot mid ⋆ AcbSlot pm ⋆ AcbSlot dpz ⋆ AcbSlot step ⋆ AcbSlot nxt ⋆
               MemDom ar.retired ⋆ CaSubRest L ctx stE ⋆ AcbAt stE zPtr vzl ⋆
               CaRefineFrame st pPtr P R) mE)
            (fun _ _ mE ⟨stE, hSE, hmE⟩ => by
              obtain ⟨hok, hmEnd⟩ := hRelD stE vzl mE hSE.2 hmE
              wp_unfold; refine ⟨hok, ?_⟩
              exact hQ 0#64 stE vzl _ (Or.inl rfl)
                (CaPoolStep.trans ⟨hPolyD.1, hPolyD.2.1⟩ hSE) hRootL hRealL hmEnd)
            (fun JErr1 hErr1 => ?_)
          -- Call ca_eval_fmpz_poly_acb(ctx, pm, p, mid, wp)
          refine wp_call_spec hEvalPoly ?_; dsimp only [vals, Arg.val]
          have hPreEv1 : (CaCtxSubPtrs L ctx stl arD ⋆ AcbSlot pm ⋆
              (fun mR => FmpzPolyReads stl mR pPtr P ∧ AcbReads stl mR mid (vm1, vm2) ∧
                (AcbAt stl mid (vm1, vm2) ⋆ AcbAt stl zPtr vzl ⋆
                 WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆ AcbSlot dpz ⋆
                 AcbSlot step ⋆ AcbSlot nxt ⋆ MemDom ar.retired ⋆
                 CaRefineFrame st pPtr P R) mR)) mC := by
            have hsp : ((CaCtxSubPtrs L ctx stl arD ⋆ AcbSlot pm) ⋆
                (AcbAt stl mid (vm1, vm2) ⋆ AcbAt stl zPtr vzl ⋆
                 WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆ AcbSlot dpz ⋆
                 AcbSlot step ⋆ AcbSlot nxt ⋆ MemDom ar.retired ⋆
                 CaRefineFrame st pPtr P R)) mC := by
              unfold CaSubRest at hmCmid
              unfold CaCtxSubPtrs
              framecalc using hmCmid
            obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hsp
            exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1,
              ⟨hPROf hStep0L.2 (by framecalc using h2),
               acbAt_to_acbReads (by framecalc using h2 : (AcbAt stl mid (vm1, vm2) ⋆ _) m2), h2⟩⟩
          refine ⟨L, stl, arD, P, (vm1, vm2), _, hStepL.1, hPolyD.2.2.1, hPreEv1,
            fun rc1 st1 vpm mD1 hrc1 hStep1 => ⟨fun _ hPmCont hmD1 => ?_, fun _ hmD1 => ?_⟩⟩
          · -- First eval succeeded (rc1 = 1); now call ca_eval_fmpz_poly_acb(ctx, dpz, dp, z, wp)
            have hStepD1 := CaPoolStep.trans hStepL hStep1
            wp_unfold; fbranch hbad _h; · exact absurd hbad (by decide)
            refine wp_call_spec hEvalPoly ?_; dsimp only [vals, Arg.val]
            have hPreEv2 : (CaCtxSubPtrs L ctx st1 arD ⋆ AcbSlot dpz ⋆
                (fun mR => FmpzPolyReads st1 mR dp (zPolyDeriv P) ∧ AcbReads st1 mR zPtr vzl ∧
                  (AcbAt st1 pm vpm ⋆ AcbAt stl mid (vm1, vm2) ⋆ AcbAt stl zPtr vzl ⋆
                   WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆ AcbSlot step ⋆ AcbSlot nxt ⋆
                   MemDom ar.retired ⋆ CaRefineFrame st pPtr P R) mR)) mD1 := by
              have hsp : ((CaCtxSubPtrs L ctx st1 arD ⋆ AcbSlot dpz) ⋆
                  (AcbAt st1 pm vpm ⋆ AcbAt stl mid (vm1, vm2) ⋆ AcbAt stl zPtr vzl ⋆
                   WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆ AcbSlot step ⋆ AcbSlot nxt ⋆
                   MemDom ar.retired ⋆ CaRefineFrame st pPtr P R)) mD1 := by framecalc using hmD1
              obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hsp
              have hDpR : FmpzPolyReads st1 m2 dp (zPolyDeriv P) := by
                have h0 : (WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
                    (AcbAt st1 pm vpm ⋆ AcbAt stl mid (vm1, vm2) ⋆ AcbAt stl zPtr vzl ⋆
                     AcbSlot step ⋆ AcbSlot nxt ⋆ MemDom ar.retired ⋆
                     CaRefineFrame st pPtr P R)) m2 := by
                  framecalc using h2
                obtain ⟨ma, _, rfl, hda, ⟨hDpAt, _⟩, _⟩ := sep_iff.mp h0
                exact FmpzPolyReads.mono hStepD1.2
                  (fmpzPolyReads_mono_mem' (memSub_union_left hda)
                    (fmpzPolyAt_to_fmpzPolyReads hDpAt))
              have hZR : AcbReads st1 m2 zPtr vzl :=
                AcbReads.mono hStep1.2
                  (acbAt_to_acbReads (by framecalc using h2 : (AcbAt stl zPtr vzl ⋆ _) m2))
              exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1, ⟨hDpR, hZR, h2⟩⟩
            refine ⟨L, st1, arD, zPolyDeriv P, vzl, _, hStep1.1, hPolyD.2.2.1, hPreEv2,
              fun rc2 st2 vdpz mD2 hrc2 hStep2 =>
                ⟨fun _ hDpzCont hmD2 => ?_, fun _ hmD2 => ?_⟩⟩
            · -- Both evals succeeded! Check acb_contains_zero(ctx->poly->pool, dpz)
              have hStepD2 := CaPoolStep.trans hStepD1 hStep2
              have hStepL2 := CaPoolStep.trans hStep1 hStep2
              wp_unfold; fbranch hbad2 _h2; · exact absurd hbad2 (by decide)
              have hldPoly2 : loadVal mD2 i64 ctx = some L.polyPtr :=
                loadVal_cell64 (by unfold CaCtxSubPtrs at hmD2; framecalc using hmD2)
              have hldPool2 : loadVal mD2 i64 L.polyPtr = some L.poolPtr :=
                loadVal_cell64 (by unfold CaCtxSubPtrs at hmD2; framecalc using hmD2)
              refine ⟨L.polyPtr, hldPoly2, L.poolPtr, hldPool2, ?_⟩
              refine wp_call_spec hContZero ?_; dsimp only [vals, Arg.val]
              have hmD2Pool : (BiPool.At L.poolPtr st2 ⋆ AcbAt st2 dpz vdpz ⋆
                  (cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆
                   cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
                   cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
                   cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆ region L.scrPtr L.scrCap ⋆
                   FlintArenaAt L.arenaPtr arD ⋆ AcbAt st1 pm vpm ⋆ AcbAt stl mid (vm1, vm2) ⋆
                   AcbAt stl zPtr vzl ⋆ WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆
                   AcbSlot step ⋆ AcbSlot nxt ⋆ MemDom ar.retired ⋆
                   CaRefineFrame st pPtr P R)) mD2 := by
                have hU :=
                  (caArbCtxPtrs_unpack (by unfold CaCtxSubPtrs at hmD2; framecalc using hmD2 :
                  (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st2 ⋆ _) mD2)).2.2.2
                framecalc using hU
              refine ⟨st2, vdpz, _, hStep2.1, hmD2Pool, fun rcZ hrcZ hNz => ?_⟩
              -- Reassemble CaCtxSubPtrs
              have hmD2Ctx : (CaCtxSubPtrs L ctx st2 arD ⋆ AcbAt st2 dpz vdpz ⋆
                  AcbAt st2 pm vpm ⋆ AcbAt st2 mid (vm1, vm2) ⋆ AcbAt st2 zPtr vzl ⋆
                  WithDom (FmpzPolyAt stD dp (zPolyDeriv P)) dDp ⋆ AcbSlot step ⋆ AcbSlot nxt ⋆
                  MemDom ar.retired ⋆ CaRefineFrame st pPtr P R) mD2 := by
                have a1 := sep_mono (P := AcbAt st1 pm vpm) (P' := AcbAt st2 pm vpm)
                  (fun _ h => AcbAt.mono hStep2.2 h)
                    (by framecalc using hmD2 : (AcbAt st1 pm vpm ⋆ _) mD2)
                have a2 := sep_mono (P := AcbAt stl mid (vm1, vm2)) (P' := AcbAt st2 mid (vm1, vm2))
                  (fun _ h => AcbAt.mono hStepL2.2 h)
                    (by framecalc using a1 : (AcbAt stl mid _ ⋆ _) mD2)
                have a3 := sep_mono (P := AcbAt stl zPtr vzl) (P' := AcbAt st2 zPtr vzl)
                  (fun _ h => AcbAt.mono hStepL2.2 h)
                    (by framecalc using a2 : (AcbAt stl zPtr _ ⋆ _) mD2)
                framecalc using a3
              wp_unfold
              fbranch hCzNe hCzZero
              · -- dpz contains zero -> break!
                have hSl1 := sep_mono (P := AcbAt st2 dpz vdpz) (P' := AcbSlot dpz)
                  (fun _ h => acbAt_to_acbSlot h)
                    (by framecalc using hmD2Ctx : (AcbAt st2 dpz vdpz ⋆ _) mD2)
                have hSl2 := sep_mono (P := AcbAt st2 pm vpm) (P' := AcbSlot pm)
                  (fun _ h => acbAt_to_acbSlot h)
                    (by framecalc using hSl1 : (AcbAt st2 pm vpm ⋆ _) mD2)
                have hSl3 := sep_mono (P := AcbAt st2 mid (vm1, vm2)) (P' := AcbSlot mid)
                  (fun _ h => acbAt_to_acbSlot h)
                    (by framecalc using hSl2 : (AcbAt st2 mid _ ⋆ _) mD2)
                exact hExit (it, ()) mD2 ⟨st2, vzl, hStepD2, hRootL, hRealL,
                  by unfold CaCtxSubPtrs CaSubRest at *; framecalc using hSl3⟩
              · -- dpz does NOT contain zero!
                have hDpzNotZero : ¬ vdpz.contains (0, 0) := hNz hCzZero
                exact ca_qqbar_refine_divsub_wp hAcbDiv hAcbSub hAcbOv hAcbIsReal hAcbSet hStepD2
                  hitLt8 hRootL hRealL hM0Z hM0Mid hPmCont hDpzCont hDpzNotZero
                  hmD2Ctx (fun stE mE hSE hmE => by
                    obtain ⟨hok, hmEnd⟩ := hRelD stE vzl mE hSE.2 hmE
                    wp_unfold; refine ⟨hok, ?_⟩
                    exact hQ 0#64 stE vzl _ (Or.inl rfl)
                      (CaPoolStep.trans ⟨hPolyD.1, hPolyD.2.1⟩ hSE) hRootL hRealL hmEnd) hBack
            · -- Second eval returned 0
              wp_unfold; fbranch _h2 hbad2
              · have s1 := sep_mono (P := AcbAt st1 pm vpm) (P' := AcbSlot pm)
                  (fun _ h => acbAt_to_acbSlot h)
                  (by framecalc using hmD2 : (AcbAt st1 pm vpm ⋆ _) mD2)
                have s2 := sep_mono (P := AcbAt stl mid (vm1, vm2)) (P' := AcbSlot mid)
                  (fun _ h => acbAt_to_acbSlot h)
                  (by framecalc using s1 : (AcbAt stl mid _ ⋆ _) mD2)
                have s3 := sep_mono (P := AcbAt stl zPtr vzl) (P' := AcbAt st2 zPtr vzl)
                  (fun _ h => AcbAt.mono (CaPoolStep.trans hStep1 hStep2).2 h)
                  (by framecalc using s2 : (AcbAt stl zPtr vzl ⋆ _) mD2)
                exact hErr1 () mD2 ⟨st2, CaPoolStep.trans hStepD1 hStep2,
                  by unfold CaCtxSubPtrs CaSubRest at *; framecalc using s3⟩
              · exact absurd rfl hbad2
          · -- First eval returned 0
            wp_unfold; fbranch _h1 hbad1
            · have s1 := sep_mono (P := AcbAt stl mid (vm1, vm2)) (P' := AcbSlot mid)
                (fun _ h => acbAt_to_acbSlot h)
                (by framecalc using hmD1 : (AcbAt stl mid _ ⋆ _) mD1)
              have s2 := sep_mono (P := AcbAt stl zPtr vzl) (P' := AcbAt st1 zPtr vzl)
                (fun _ h => AcbAt.mono hStep1.2 h)
                (by framecalc using s1 : (AcbAt stl zPtr vzl ⋆ _) mD1)
              exact hErr1 () mD1 ⟨st1, CaPoolStep.trans hStepL hStep1,
                by unfold CaCtxSubPtrs CaSubRest at *; framecalc using s2⟩
            · exact absurd rfl hbad1
        · -- iter >= 8: exit loop via JExit
          exact hExit (it, ()) ml ⟨stl, vzl, hStepL, hRootL, hRealL, hml⟩
      · -- Loop entry (iter = 0)
        wp_unfold
        exact hJ 0#64 mD ⟨stD, vz, CaPoolStep.refl hPolyD.1, Nat.zero_le _,
          fun _ _ h => h, id, hmD'⟩
    · -- fmpz_poly_derivative returned 0
      wp_unfold; fbranch _h0 hbad0
      · have hZ := sep_mono (P := AcbAt st zPtr vz) (P' := AcbAt stD zPtr vz)
          (fun _ h => AcbAt.mono hPolyD.2.1 h) (by framecalc using hmD : (AcbAt st zPtr vz ⋆ _) mD)
        have hDom := sep_mono (P := WithDom (FmpzPolySlot dp) dDp) (P' := MemDom dDp)
          (fun _ h => h.2) (by framecalc using hZ : (WithDom (FmpzPolySlot dp) dDp ⋆ _) mD)
        have hSubD := ca_qqbar_refine_resub (ml := mD) hScrWf (by framecalc using hDom)
        obtain ⟨hok, hmEnd⟩ := conserves_release_424 (m := mD) har hPolyD.2.2.1 hPolyD.2.2.2
          (by omega) hDpPtr' hMid' hPm' hDpz' hStep' hNxt' hConsD (by framecalc using hSubD)
        refine ⟨hok, ?_⟩
        have hRR : (R ⋆ (CaCtxSubPtrs L ctx stD ar ⋆ AcbAt stD zPtr vz))
            (storeMem mD i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) :=
          sep_mono (P := CaRefineFrame st pPtr P R) (P' := R) (fun _ h => h.2)
            (by framecalc using hmEnd)
        exact hQ 0#64 stD vz _ (Or.inl rfl) ⟨hPolyD.1, hPolyD.2.1⟩ (fun _ _ h => h) id
          (by framecalc using hRR)
      · exact absurd rfl hbad0

#assert_std3 ca_qqbar_refine_acb_wp
end

end LeanQbe.T.Examples.Flint.Proofs
