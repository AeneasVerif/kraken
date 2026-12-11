/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.QqbarRoots
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsHeap
import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsSturmBuildBody
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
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
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.Repack
meta import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.FrameCalcExt.MonoPool

/-!
# Sturm Chain Builder FrameCalc WP Proof (`Proofs/QqbarRootsSturmBuild.lean`)

Verified FrameCalc WP proof (`set_option framecalc.check true`, `<= std3`, `0` `sorry`) for:
- Fn 5: `qqbar_sturm_build` (builds a certified Sturm sequence `IsSturmChain sturmPolys P`
  with exact `ar.Conserves ar' dSturm dSturm'` arena accounting on both success and OOM).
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
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.QqbarDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section


set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
theorem qqbar_sturm_build_wp (Γ : Env)
    (hArenaAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hAllocQp : Γ.Has "qqbar_alloc_qp" qqbarAllocQpSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetFullSpec)
    (hDeriv : Γ.Has "fmpz_poly_derivative" fmpzPolyDerivativeCapSpec)
    (hQRem : Γ.Has "fmpq_poly_rem" fmpqPolyRemCapSpec)
    (hQNeg : Γ.Has "fmpq_poly_neg" fmpqPolyNegSpec)
    (hCont : Γ.Has "fmpz_poly_content" fmpzPolyContentFullSpec)
    (hScalarDiv : Γ.Has "fmpz_poly_scalar_divexact_fmpz" fmpzPolyScalarDivexactFmpzFullSpec) :
    ∀ xs m Q X, qqbarSturmBuildSpec xs m Q X → Func.wp Γ qqbar_sturm_build.body xs m Q X := by
  rintro ⟨ctxPtr, sturmPtr, pSfPtr, ⟨⟩⟩ m Q X
    ⟨poolPtr, arenaPtr, st, ar, P, allocP, dSturm, dP, R, hwf, har, hPge2, hPlenLt, hm, hQ⟩
  dsimp only [Func.wp, qqbar_sturm_build, qqbar_sturm_build_body]
  have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hldAr : loadVal m i64 (ctxPtr + 8#64) = some arenaPtr :=
    flintPolyCtxPtrs_load_arena (by
      framecalc using hm : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ _) m)
  have hldPool : loadVal m i64 ctxPtr = some poolPtr :=
    flintPolyCtxPtrs_load_pool (by
      framecalc using hm : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ _) m)
  obtain ⟨_, _, _, hPnorm, _, _, _, _, hPflat⟩ := fmpzPolyAtCap_unpack
    (withDom_elim (by framecalc using hm : (WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ _) m))
  have hldLen : loadVal m i64 (pSfPtr + 8#64) = some (BitVec.ofNat 64 P.length) :=
    loadVal_cell64 (by framecalc using hPflat)
  have hlen8 : BitVec.ofNat 64 P.length * 8 = BitVec.ofNat 64 (8 * P.length) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have halLen8 :
      (((if (BitVec.ofNat 64 P.length * 8).toNat = 0 then 8
         else (BitVec.ofNat 64 P.length * 8).toNat) + 7) / 8) * 8 = 8 * P.length := by
    rw [hlen8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hnz : 8 * P.length ≠ 0 := by omega
    simp only [hnz, ↓reduceIte]; omega
  have hPlenBv : (BitVec.ofNat 64 P.length).toNat = P.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hPne0 : P.length ≠ 0 := by omega
  wp_unfold; refine ⟨arenaPtr, hldAr, poolPtr, hldPool, BitVec.ofNat 64 P.length, hldLen, ?_⟩
  unfold FlintPolyCtxPtrs at hm
  refine wp_call_spec hArenaAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, _, har, by framecalc using hm, fun b0 m1 hb0Res => ?_⟩
  dsimp only; rw [halLen8] at hb0Res
  have hB0 : ∃ (ar1 : ArenaState) (d0 : BitVec 64 → Prop) (PB0 : Mem 64 → Prop),
      ar1.Wf ∧ ar.Extends ar1 ∧ ar.Conserves ar1 (fun _ => False) d0 ∧
      (b0 ≠ 0#64 → PB0 = region b0 (8 * P.length) ∧ d0 = inRange b0 (8 * P.length)) ∧
      (b0 = 0#64 → PB0 = emp ∧ d0 = fun _ => False) ∧
      (FlintArenaAt arenaPtr ar1 ⋆ PB0 ⋆ cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
       BiPool.At poolPtr st ⋆ WithDom (FmpzPolyHdrSlotsAt sturmPtr (P.length + 1)) dSturm ⋆
       WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ R) m1 := by
    rcases hb0Res with ⟨hb0, hm1⟩ | ⟨hbEq, hbNe, _, har1, hExtB0, hm1⟩
    · exact ⟨ar, fun _ => False, emp, har, ArenaState.Extends.refl ar,
        ArenaState.Conserves.refl ar _,
        fun h => absurd hb0 h, fun _ => ⟨rfl, rfl⟩, by framecalc using hm1⟩
    · exact ⟨ar.bump (8 * P.length), inRange b0 (8 * P.length), region b0 (8 * P.length),
        har1, hExtB0, sb_conserves_bump (fun k => by rw [hbEq]),
        fun _ => ⟨rfl, rfl⟩, fun h => absurd h hbNe, by framecalc using hm1⟩
  obtain ⟨ar1, d0, PB0, har1, hExt01, hCons01, hB0T, hB0F, hm1⟩ := hB0
  wp_unfold; refine wp_call_spec hArenaAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar1, _, har1, by framecalc using hm1, fun b1 m2 hb1Res => ?_⟩
  dsimp only; rw [halLen8] at hb1Res
  have hB1 : ∃ (ar2 : ArenaState) (d1 : BitVec 64 → Prop) (PB1 : Mem 64 → Prop),
      ar2.Wf ∧ ar1.Extends ar2 ∧ ar1.Conserves ar2 (fun _ => False) d1 ∧
      (b1 ≠ 0#64 → PB1 = region b1 (8 * P.length) ∧ d1 = inRange b1 (8 * P.length)) ∧
      (b1 = 0#64 → PB1 = emp ∧ d1 = fun _ => False) ∧
      (FlintArenaAt arenaPtr ar2 ⋆ PB0 ⋆ PB1 ⋆ cell64 ctxPtr poolPtr ⋆
       cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
       WithDom (FmpzPolyHdrSlotsAt sturmPtr (P.length + 1)) dSturm ⋆
       WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ R) m2 := by
    rcases hb1Res with ⟨hb1, hm2⟩ | ⟨hbEq, hbNe, _, har2, hExtB1, hm2⟩
    · exact ⟨ar1, fun _ => False, emp, har1, ArenaState.Extends.refl ar1,
        ArenaState.Conserves.refl ar1 _,
        fun h => absurd hb1 h, fun _ => ⟨rfl, rfl⟩, by framecalc using hm2⟩
    · exact ⟨ar1.bump (8 * P.length), inRange b1 (8 * P.length), region b1 (8 * P.length),
        har2, hExtB1, sb_conserves_bump (fun k => by rw [hbEq]),
        fun _ => ⟨rfl, rfl⟩, fun h => absurd h hbNe, by framecalc using hm2⟩
  obtain ⟨ar2, d1, PB1, har2, hExt12, hCons12, hB1T, hB1F, hm2⟩ := hB1
  refine wp_call_spec hAllocQp ?_; dsimp only [vals, Arg.val]
  refine ⟨ar2, _, har2, by omega, by framecalc using hm2, fun qa ar3 m3 har3 hExt23 hqaRes => ?_⟩
  dsimp only; rw [hPlenBv] at hqaRes; simp only [hPne0, ↓reduceIte] at hqaRes
  have hQa : ∃ (dQa : BitVec 64 → Prop) (PQa : Mem 64 → Prop),
      ar2.Conserves ar3 (fun _ => False) dQa ∧
      (qa ≠ 0#64 → PQa = WithDom (FmpqPolySlotCap qa P.length) dQa) ∧
      (qa = 0#64 → PQa = emp ∧ dQa = fun _ => False) ∧
      (FlintArenaAt arenaPtr ar3 ⋆ PB0 ⋆ PB1 ⋆ PQa ⋆ cell64 ctxPtr poolPtr ⋆
       cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
       WithDom (FmpzPolyHdrSlotsAt sturmPtr (P.length + 1)) dSturm ⋆
       WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ R) m3 := by
    rcases hqaRes with ⟨h0, hcons, hm3⟩ | ⟨hEq, hNe, har3Eq, hm3⟩
    · exact ⟨fun _ => False, emp, hcons, fun h => absurd h0 h, fun _ => ⟨rfl, rfl⟩, by
        framecalc using hm3⟩
    · exact ⟨inRange qa (32 + 8 * P.length),
        WithDom (FmpqPolySlotCap qa P.length) (inRange qa (32 + 8 * P.length)),
        by rw [har3Eq]; exact sb_conserves_bump (fun k => by rw [hEq]),
        fun _ => rfl, fun h => absurd h hNe, by framecalc using hm3⟩
  obtain ⟨dQa, PQa, hCons23, hQaT, hQaF, hm3⟩ := hQa
  refine wp_call_spec hAllocQp ?_; dsimp only [vals, Arg.val]
  refine ⟨ar3, _, har3, by omega, by framecalc using hm3, fun qb ar4 m4 har4 hExt34 hqbRes => ?_⟩
  dsimp only; rw [hPlenBv] at hqbRes; simp only [hPne0, ↓reduceIte] at hqbRes
  have hQb : ∃ (dQb : BitVec 64 → Prop) (PQb : Mem 64 → Prop),
      ar3.Conserves ar4 (fun _ => False) dQb ∧
      (qb ≠ 0#64 → PQb = WithDom (FmpqPolySlotCap qb P.length) dQb) ∧
      (qb = 0#64 → PQb = emp ∧ dQb = fun _ => False) ∧
      (FlintArenaAt arenaPtr ar4 ⋆ PB0 ⋆ PB1 ⋆ PQa ⋆ PQb ⋆ cell64 ctxPtr poolPtr ⋆
       cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
       WithDom (FmpzPolyHdrSlotsAt sturmPtr (P.length + 1)) dSturm ⋆
       WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ R) m4 := by
    rcases hqbRes with ⟨h0, hcons, hm4⟩ | ⟨hEq, hNe, har4Eq, hm4⟩
    · exact ⟨fun _ => False, emp, hcons, fun h => absurd h0 h, fun _ => ⟨rfl, rfl⟩, by
        framecalc using hm4⟩
    · exact ⟨inRange qb (32 + 8 * P.length),
        WithDom (FmpqPolySlotCap qb P.length) (inRange qb (32 + 8 * P.length)),
        by rw [har4Eq]; exact sb_conserves_bump (fun k => by rw [hEq]),
        fun _ => rfl, fun h => absurd h hNe, by framecalc using hm4⟩
  obtain ⟨dQb, PQb, hCons34, hQbT, hQbF, hm4⟩ := hQb
  refine wp_call_spec hAllocQp ?_; dsimp only [vals, Arg.val]
  refine ⟨ar4, _, har4, by omega, by framecalc using hm4, fun qr ar5 m5 har5 hExt45 hqrRes => ?_⟩
  dsimp only; rw [hPlenBv] at hqrRes; simp only [hPne0, ↓reduceIte] at hqrRes
  have hQr : ∃ (dQr : BitVec 64 → Prop) (PQr : Mem 64 → Prop),
      ar4.Conserves ar5 (fun _ => False) dQr ∧
      (qr ≠ 0#64 → PQr = WithDom (FmpqPolySlotCap qr P.length) dQr) ∧
      (qr = 0#64 → PQr = emp ∧ dQr = fun _ => False) ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar5 ⋆ PB0 ⋆ PB1 ⋆ PQa ⋆ PQb ⋆ PQr ⋆
       WithDom (FmpzPolyHdrSlotsAt sturmPtr (P.length + 1)) dSturm ⋆
       WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ R) m5 := by
    rcases hqrRes with ⟨h0, hcons, hm5⟩ | ⟨hEq, hNe, har5Eq, hm5⟩
    · exact ⟨fun _ => False, emp, hcons, fun h => absurd h0 h, fun _ => ⟨rfl, rfl⟩,
        by unfold FlintPolyCtxPtrs; framecalc using hm5⟩
    · exact ⟨inRange qr (32 + 8 * P.length),
        WithDom (FmpqPolySlotCap qr P.length) (inRange qr (32 + 8 * P.length)),
        by rw [har5Eq]; exact sb_conserves_bump (fun k => by rw [hEq]),
        fun _ => rfl, fun h => absurd h hNe, by unfold FlintPolyCtxPtrs; framecalc using hm5⟩
  obtain ⟨dQr, PQr, hCons45, hQrT, hQrF, hm5⟩ := hQr
  have hExt02 := ArenaState.Extends.trans hExt01 hExt12
  have hExt03 := ArenaState.Extends.trans hExt02 hExt23
  have hExt04 := ArenaState.Extends.trans hExt03 hExt34
  have hExt05 := ArenaState.Extends.trans hExt04 hExt45
  have hC02 := sb_conserves_merge har2 hExt01 hExt12 hCons01 hCons12
  have hC03 := sb_conserves_merge har3 hExt02 hExt23 hC02 hCons23
  have hC04 := sb_conserves_merge har4 hExt03 hExt34 hC03 hCons34
  have hC05 := sb_conserves_merge har5 hExt04 hExt45 hC04 hCons45
  have hFail5 : Q (0#64, ()) m5 := by
    have ha0 : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar5 ⋆ MemDom d0 ⋆ PB1 ⋆ PQa ⋆ PQb ⋆
      PQr ⋆
        WithDom (FmpzPolyHdrSlotsAt sturmPtr (P.length + 1)) dSturm ⋆
        WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ R) m5 := by
      by_cases hb : b0 = 0#64
      · rw [(hB0F hb).1] at hm5; rw [(hB0F hb).2, memDom_empty]; framecalc using hm5
      · rw [(hB0T hb).1] at hm5; rw [(hB0T hb).2]
        have h :=
          sep_mono (P := region b0 (8 * P.length)) (P' := MemDom (inRange b0 (8 * P.length)))
          (fun _ hr => region_to_memDom (by omega) hr) (by
            framecalc using hm5 : (region b0 (8 * P.length) ⋆ _) m5)
        framecalc using h
    have ha1 : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar5 ⋆ MemDom d0 ⋆ MemDom d1 ⋆ PQa ⋆
      PQb ⋆ PQr ⋆
        WithDom (FmpzPolyHdrSlotsAt sturmPtr (P.length + 1)) dSturm ⋆
        WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ R) m5 := by
      by_cases hb : b1 = 0#64
      · rw [(hB1F hb).1] at ha0; rw [(hB1F hb).2, memDom_empty]; framecalc using ha0
      · rw [(hB1T hb).1] at ha0; rw [(hB1T hb).2]
        have h :=
          sep_mono (P := region b1 (8 * P.length)) (P' := MemDom (inRange b1 (8 * P.length)))
          (fun _ hr => region_to_memDom (by omega) hr) (by
            framecalc using ha0 : (region b1 (8 * P.length) ⋆ _) m5)
        framecalc using h
    have ha2 : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar5 ⋆ MemDom d0 ⋆ MemDom d1 ⋆
      MemDom dQa ⋆ PQb ⋆ PQr ⋆
        WithDom (FmpzPolyHdrSlotsAt sturmPtr (P.length + 1)) dSturm ⋆
        WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ R) m5 := by
      by_cases hb : qa = 0#64
      · rw [(hQaF hb).1] at ha1; rw [(hQaF hb).2, memDom_empty]; framecalc using ha1
      · rw [hQaT hb] at ha1
        have h :=
          withDom_toMemDom (by
          framecalc using ha1 : (WithDom (FmpqPolySlotCap qa P.length) dQa ⋆ _) m5)
        framecalc using h
    have ha3 : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar5 ⋆ MemDom d0 ⋆ MemDom d1 ⋆
      MemDom dQa ⋆
        MemDom dQb ⋆ PQr ⋆ WithDom (FmpzPolyHdrSlotsAt sturmPtr (P.length + 1)) dSturm ⋆
        WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ R) m5 := by
      by_cases hb : qb = 0#64
      · rw [(hQbF hb).1] at ha2; rw [(hQbF hb).2, memDom_empty]; framecalc using ha2
      · rw [hQbT hb] at ha2
        have h :=
          withDom_toMemDom (by
          framecalc using ha2 : (WithDom (FmpqPolySlotCap qb P.length) dQb ⋆ _) m5)
        framecalc using h
    have ha4 : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar5 ⋆ MemDom d0 ⋆ MemDom d1 ⋆
      MemDom dQa ⋆
        MemDom dQb ⋆ MemDom dQr ⋆ WithDom (FmpzPolyHdrSlotsAt sturmPtr (P.length + 1)) dSturm ⋆
        WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ R) m5 := by
      by_cases hb : qr = 0#64
      · rw [(hQrF hb).1] at ha3; rw [(hQrF hb).2, memDom_empty]; framecalc using ha3
      · rw [hQrT hb] at ha3
        have h :=
          withDom_toMemDom (by
          framecalc using ha3 : (WithDom (FmpqPolySlotCap qr P.length) dQr ⋆ _) m5)
        framecalc using h
    have hmA := memDom_merge (by framecalc using ha4 : (MemDom d0 ⋆ MemDom d1 ⋆ _) m5)
    have hmB :=
      memDom_merge (by framecalc using hmA : (MemDom (fun k => d0 k ∨ d1 k) ⋆ MemDom dQa ⋆ _) m5)
    have hmC := memDom_merge (by framecalc using hmB :
      (MemDom (fun k => (d0 k ∨ d1 k) ∨ dQa k) ⋆ MemDom dQb ⋆ _) m5)
    have hmD := memDom_merge (by framecalc using hmC :
      (MemDom (fun k => ((d0 k ∨ d1 k) ∨ dQa k) ∨ dQb k) ⋆ MemDom dQr ⋆ _) m5)
    let dDrop : BitVec 64 → Prop := fun k => (((d0 k ∨ d1 k) ∨ dQa k) ∨ dQb k) ∨ dQr k
    have hAbs := sb_absorb_memDom (by framecalc using hmD :
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar5 ⋆ MemDom dDrop ⋆ _) m5)
    have hExtAbs : ar.Extends { ar5 with retired := fun k => ar5.retired k ∨ dDrop k } :=
      ⟨hExt05.1, hExt05.2.1, hExt05.2.2.1, fun k hk => Or.inl (hExt05.2.2.2 k hk)⟩
    have hConsAbs : ar.Conserves { ar5 with retired := fun k => ar5.retired k ∨ dDrop k }
        dSturm dSturm := by
      intro k; have hc := hC05 k; unfold ArenaState.Delta at hc ⊢; dsimp only [dDrop] at hc ⊢; grind
    exact (hQ 0#64 st { ar5 with retired := fun k => ar5.retired k ∨ dDrop k } dSturm m5
      hwf (PoolState.Extends.refl st) har5 hExtAbs hConsAbs).1 rfl
      (by framecalc using hAbs)
  fbranch hb0z hb0nz
  · exact hFail5
  · fbranch hb1z hb1nz
    · exact hFail5
    · fbranch hqaz hqanz
      · exact hFail5
      · fbranch hqbz hqbnz
        · exact hFail5
        · fbranch hqrz hqrnz
          · exact hFail5
          · rw [(hB0T hb0nz).1, (hB1T hb1nz).1, hQaT hqanz, hQbT hqbnz, hQrT hqrnz] at hm5
            have hd0Eq := (hB0T hb0nz).2; have hd1Eq := (hB1T hb1nz).2
            obtain ⟨dH0, dH1, dHtail0, hdSturm0, hmS1⟩ := sb_hdrSlots_split2 (by omega)
              (by
                framecalc using hm5 : (WithDom (FmpzPolyHdrSlotsAt sturmPtr (P.length +
                1)) dSturm ⋆ _) m5)
            obtain ⟨w00, w01, w02, hdH0, hmU0⟩ := sb_hdrSlot_unpack
              (by framecalc using hmS1 : (WithDom (FmpzPolyHdrSlot sturmPtr) dH0 ⋆ _) m5)
            obtain ⟨w10, w11, w12, hdH1, hmU1⟩ := sb_hdrSlot_unpack
              (by framecalc using hmU0 : (WithDom (FmpzPolyHdrSlot (sturmPtr + 24#64)) dH1 ⋆ _) m5)
            obtain ⟨ws0, hws0Len, hmArr0⟩ := sb_region_to_array64_sep P.length b0 (by omega)
              (by framecalc using hmU1 : (region b0 (8 * P.length) ⋆ _) m5)
            obtain ⟨ws1, hws1Len, hmArr1⟩ := sb_region_to_array64_sep P.length b1 (by omega)
              (by framecalc using hmArr0 : (region b1 (8 * P.length) ⋆ _) m5)
            obtain ⟨hs0, m6a⟩ :=
              store_cell64 b0 (by framecalc using hmArr1 : (cell64 sturmPtr w00 ⋆ _) m5)
            wp_unfold
            rw [show sturmPtr + (0 : BitVec 64) * 24 = sturmPtr from by simp,
                show sturmPtr + (1 : BitVec 64) * 24 = sturmPtr + 24#64 from by simp,
                show sturmPtr + 24#64 + 8 = sturmPtr + 32#64 from by rw [BitVec.add_assoc]; rfl,
                show sturmPtr + 24#64 + 16 = sturmPtr + 40#64 from by rw [BitVec.add_assoc]; rfl]
            refine ⟨hs0, ?_⟩
            generalize storeMem m5 i64 sturmPtr b0 = mem6a at m6a ⊢
            obtain ⟨hs1, m6b⟩ :=
              store_cell64 0#64 (by framecalc using m6a : (cell64 (sturmPtr + 8#64) w01 ⋆ _) mem6a)
            refine ⟨hs1, ?_⟩
            generalize storeMem mem6a i64 (sturmPtr + 8#64) 0#64 = mem6b at m6b ⊢
            obtain ⟨hs2, m6c⟩ := store_cell64 (BitVec.ofNat 64 P.length)
              (by framecalc using m6b : (cell64 (sturmPtr + 16#64) w02 ⋆ _) mem6b)
            refine ⟨hs2, ?_⟩
            generalize storeMem mem6b i64 (sturmPtr + 16#64) (BitVec.ofNat 64 P.length) =
              mem6c at m6c ⊢
            obtain ⟨hs3, m6d⟩ :=
              store_cell64 b1 (by framecalc using m6c : (cell64 (sturmPtr + 24#64) w10 ⋆ _) mem6c)
            refine ⟨hs3, ?_⟩
            generalize storeMem mem6c i64 (sturmPtr + 24#64) b1 = mem6d at m6d ⊢
            obtain ⟨hs4, m6e⟩ := store_cell64 0#64
              (by
                rw [show sturmPtr + 24#64 + 8#64 = sturmPtr + 32#64 by
                  rw [BitVec.add_assoc]; rfl] at m6d
                framecalc using m6d : (cell64 (sturmPtr + 32#64) w11 ⋆ _) mem6d)
            refine ⟨hs4, ?_⟩
            generalize storeMem mem6d i64 (sturmPtr + 32#64) 0#64 = mem6e at m6e ⊢
            obtain ⟨hs5, m6f⟩ := store_cell64 (BitVec.ofNat 64 P.length)
              (by
                rw [show sturmPtr + 24#64 + 16#64 = sturmPtr + 40#64 by
                  rw [BitVec.add_assoc]; rfl] at m6e
                framecalc using m6e : (cell64 (sturmPtr + 40#64) w12 ⋆ _) mem6e)
            refine ⟨hs5, ?_⟩
            generalize storeMem mem6e i64 (sturmPtr + 40#64) (BitVec.ofNat 64 P.length) =
              mem6f at m6f ⊢
            have hSl0 := sb_hdrSlot_pack_slotCap hws0Len (by omega) hdH0
              (by framecalc using m6f : (cell64 sturmPtr b0 ⋆ cell64 (sturmPtr + 8#64) 0#64 ⋆
                cell64 (sturmPtr + 16#64) (BitVec.ofNat 64 P.length) ⋆ array64 b0 ws0 ⋆ _) mem6f)
            have hSl1 :=
              sb_hdrSlot_pack_slotCap (p := sturmPtr + 24#64) (m := mem6f) hws1Len (by omega) hdH1
              (by rw [show sturmPtr + 24#64 + 8#64 = sturmPtr + 32#64 by rw [BitVec.add_assoc]; rfl,
                    show sturmPtr + 24#64 + 16#64 = sturmPtr + 40#64 by rw [BitVec.add_assoc]; rfl]
                  framecalc using hSl0)
            have hne0P : sturmPtr ≠ pSfPtr :=
              sb_fmpzPoly_ne_of_sep (m := mem6f) (by framecalc using hSl1)
            unfold FlintPolyCtxPtrs at hSl1
            refine wp_call_spec hSet (Or.inr ?_); dsimp only [vals, Arg.val]
            refine ⟨st, ar5, P, P.length, allocP, fun k => dH0 k ∨ inRange b0 (8 * P.length) k, dP,
              _, hwf, har5,
              by unfold FmpzPolyUnaryCapPre; simp only [hne0P, ↓reduceIte]; framecalc using hSl1,
              fun rcS arS allocS dS mS _ _ _ _ hNoS => ⟨?_, ?_⟩⟩
            · rintro rfl hmS
              obtain ⟨rfl, rfl, rfl⟩ := hNoS (Nat.le_refl _)
              unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hmS
              simp only [hne0P, ↓reduceIte] at hmS
              fbranch hsFail hsOk
              · exact absurd hsFail (by decide)
              · have hne1P : sturmPtr + 24#64 ≠ pSfPtr :=
                  sb_fmpzPoly_ne_of_sep (m := mS) (by framecalc using hmS)
                wp_unfold
                rw [show sturmPtr + (1 : BitVec 64) * 24 = sturmPtr + 24#64 from by simp]
                refine wp_call_spec hDeriv ?_; dsimp only [vals, Arg.val]
                refine ⟨poolPtr, arenaPtr, st, arS, P, P.length, allocP,
                  fun k => dH1 k ∨ inRange b1 (8 * P.length) k, dP, _, hwf, har5,
                  by
                    unfold FlintPolyCtxPtrs FmpzPolyUnaryCapPre
                    simp only [hne1P, ↓reduceIte]; framecalc using hmS,
                  fun rcD stD arD allocD dD mD _ hwfD hExtD _ _ _ hNoD => ⟨?_, ?_⟩⟩
                · rintro rfl hmD
                  obtain ⟨rfl, rfl, rfl⟩ := hNoD (by omega)
                  unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hmD
                  simp only [hne1P, ↓reduceIte] at hmD
                  fbranch hdFail hdOk
                  · exact absurd hdFail (by decide)
                  · have hSt0D :=
                      sep_mono (P' := WithDom (FmpzPolyAt stD sturmPtr P) (fun k => dH0 k ∨ d0 k))
                      (fun _ h => ⟨fmpzPolyAtCap_to_at (FmpzPolyAtCap.mono hExtD h.1), by
                        rw [hd0Eq]; exact h.2⟩)
                      (by framecalc using hmD : (WithDom (FmpzPolyAtCap st sturmPtr P P.length)
                        (fun k => dH0 k ∨ inRange b0 (8 * P.length) k) ⋆ _) mD)
                    have hSt1D :=
                      sep_mono (P' := WithDom (FmpzPolyAt stD (sturmPtr + 24#64) (zPolyDeriv P))
                        (fun k => dH1 k ∨ d1 k))
                      (fun _ h => ⟨fmpzPolyAtCap_to_at h.1, by rw [hd1Eq]; exact h.2⟩)
                      (by
                        framecalc using hSt0D : (WithDom (FmpzPolyAtCap stD (sturmPtr +
                        24#64) (zPolyDeriv P) P.length)
                        (fun k => dH1 k ∨ inRange b1 (8 * P.length) k) ⋆ _) mD)
                    have hArr2 := sb_withDom_sep_pack (by framecalc using hSt1D :
                      (WithDom (FmpzPolyAt stD sturmPtr P) (fun k => dH0 k ∨ d0 k) ⋆
                       WithDom (FmpzPolyAt stD (sturmPtr + 24#64) (zPolyDeriv P)) (fun k => dH1 k ∨
                         d1 k) ⋆ _) mD)
                    have hArr2' :=
                      sep_mono (P' := WithDom (FmpzPolyArrayAt stD sturmPtr [P, zPolyDeriv P])
                        (fun k => (dH0 k ∨ d0 k) ∨ dH1 k ∨ d1 k))
                      (fun _ h =>
                        ⟨by have h1 := h.1; simp only [FmpzPolyArrayAt]; framecalc using h1,
                        h.2⟩) hArr2
                    obtain ⟨hDn, hDne, hDlen⟩ := sb_zPolyDeriv_props hPnorm hPge2
                    fjoin_vars (inv := fun cntE mE =>
                      ∃ (stE : PoolState) (arE : ArenaState) (SE : List FmpzPoly)
                        (dArrE dTailE : BitVec 64 → Prop),
                        cntE ≠ 0#64 ∧ SE.length = cntE.toNat ∧ cntE.toNat ≤ P.length ∧
                        IsSturmChain SE P ∧ stE.Wf ∧ st.Extends stE ∧ arE.Wf ∧ ar.Extends arE ∧
                        ar.Conserves arE dSturm (fun k => (dArrE k ∨ dTailE k) ∨ dQa k ∨ dQb k ∨
                          dQr k) ∧
                        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stE arE ⋆
                         WithDom (FmpzPolyArrayAt stE sturmPtr SE) dArrE ⋆
                         WithDom (FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cntE.toNat))
                           (P.length + 1 - cntE.toNat)) dTailE ⋆
                         MemDom dQa ⋆ MemDom dQb ⋆ MemDom dQr ⋆
                         WithDom (FmpzPolyAtCap stE pSfPtr P allocP) dP ⋆ R) mE)
                    · rintro ⟨stE, arE, SE, dArrE, dTailE, hnzE, hlenE, hleE, hChE, hwfE, hExtE,
                        harE, hExtArE, hConsE, hmE⟩
                      wp_unfold
                      exact sb_finish_sturm hnzE hlenE hleE hChE hwfE hExtE harE hExtArE hConsE hmE
                        hQ
                    · have hBrk := hJ
                      exact sb_sturm_main_loop_wp (dH0 := dH0) (d0 := d0) (dH1 := dH1) (d1 := d1)
                        (dHtail0 := dHtail0) hArenaAlloc hQRem hQNeg hCont hScalarDiv
                        hPge2 hPlenLt hPnorm hPne hqrnz hPlenBv hDn hDne (by omega) hwfD hExtD
                        har5 hExt05
                        (by intro k; have hc := hC05 k; have hs := hdSturm0 k
                            unfold ArenaState.Delta at hc ⊢; grind)
                        (by framecalc using hArr2') hBrk hQ
                · rintro rfl hmD
                  obtain ⟨rfl, rfl, rfl⟩ := hNoD (by omega)
                  unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hmD
                  simp only [hne1P, ↓reduceIte] at hmD
                  fbranch hdFail hdOk
                  · exact sb_fail_init (qa := qa) (qb := qb) (qr :=
                      qr) hPge2 hwfD hExtD har5 hExt05 hdSturm0 hC05 (by
                      have h0sl :=
                        sep_mono (P' :=
                        WithDom (FmpzPolySlotCap sturmPtr P.length) (fun k => dH0 k ∨ d0 k))
                        (fun _ h => ⟨fmpzPolyAtCap_to_slotCap h.1, by rw [hd0Eq]; exact h.2⟩)
                        (by framecalc using hmD : (WithDom (FmpzPolyAtCap st sturmPtr P P.length)
                          (fun k => dH0 k ∨ inRange b0 (8 * P.length) k) ⋆ _) mD)
                      rw [← hd1Eq] at h0sl; framecalc using h0sl) hQ
                  · exact absurd rfl hdOk
            · rintro rfl hmS
              obtain ⟨rfl, rfl, rfl⟩ := hNoS (Nat.le_refl _)
              unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hmS
              simp only [hne0P, ↓reduceIte] at hmS
              fbranch hsFail hsOk
              · exact sb_fail_init (qa := qa) (qb := qb) (qr :=
                  qr) hPge2 hwf (PoolState.Extends.refl st) har5 hExt05 hdSturm0 hC05
                  (by unfold FlintPolyCtxPtrs; rw [← hd0Eq, ← hd1Eq] at hmS; framecalc using hmS) hQ
              · exact absurd rfl hsOk

end

end LeanQbe.T.Examples.Flint.Proofs
