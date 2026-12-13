/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Qqbar
public import LeanQbe.T.Examples.Flint.Spec.CaDeps
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarAuxMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarHeap
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRoot
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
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
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Calcium Upstream Dependency Bridges for FLINT `qqbar` & `qqbar_roots`
(`Proofs/CaDepsBridgeQqbar.lean`)

Bridges `flintQqbarModuleSpecs` / `flintQqbarRootsFullSpecs` into `CaDeps.caDepsSpecs`
(`set_option framecalc.check true`, `<= std3`, `0` `sorry`):
* `qqbarInit_le_ca : Spec.Le CaDeps.qqbarInitHdrSpec qqbarInitSpec`
* `qqbarTrigLaws_of_ca : CaTransLaws → QqbarTrigLaws`
* `qqbar_root_of_unity_ca_wp`: exact `caComplexExp (0, (2 * p / q) * π)` WP proof matching
  `CaDeps.qqbarRootOfUnityCtxSpec` on `qqbar_root_of_unity.body` (all `p : BitVec 64`,
  including `INT64_MIN`)
* `qqbarRootsRealCert_le_ca_any` & `qqbarRootsFmpqPoly_le_ca_any`: exact `Spec.Le` bridges
  for `qqbar_roots_fmpq_poly_real_cert` and `qqbar_roots_fmpq_poly` using `QqbarAnySlotsAt`
  (retiring any pre-existing slot backing buffers into `ar'.retired`).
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

@[expose] public section

/-! ## 1. `QqbarAnySlotsAt` Root-Isolation Bridge Specs -/

/-- `qqbar_roots_fmpq_poly_real_cert` contract matching `CaDeps.qqbarRootsRealCertCtxSpec`
with `QqbarAnySlotsAt` on untouched tail and failure slots. -/
def qqbarRootsRealCertAnyCtxSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (qctx, rootsOut, ivalsOut, pPtr, ()) m Q _ =>
    ∃ (poly arb pool arena scr : BitVec 64) (cap : Nat) (st : PoolState) (ar : ArenaState)
      (P : FmpqPoly) (n : Nat) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ P.length = n + 1 ∧ 1 ≤ n ∧ n < 2 ^ 50 ∧
      rootsOut ≠ 0#64 ∧ ivalsOut ≠ 0#64 ∧
      (CaQqbarCtxPtrs qctx poly arb pool arena scr cap st ar ⋆ QqbarEmptySlotsAt rootsOut n ⋆
       QqbarIsoIntervalSlotsAt ivalsOut n ⋆ FmpqPolyAt st pPtr P ⋆ R) m ∧
      ∀ (cnt : BitVec 64) (st' : PoolState) (ar' : ArenaState)
        (rs : List (FmpzPoly × CComplex)) (ivs : List (Rat × Rat)) (m' : Mem 64),
        CaPolyStep st st' ar ar' → ((cnt = 0xFFFFFFFFFFFFFFFF#64 ∧
          (CaQqbarCtxPtrs qctx poly arb pool arena scr cap st' ar' ⋆
           QqbarAnySlotsAt rootsOut n ⋆ QqbarIsoIntervalSlotsAt ivalsOut n ⋆
           FmpqPolyAt st' pPtr P ⋆ R) m') ∨
         (cnt.toNat ≤ n ∧ rs.length = cnt.toNat ∧ ivs.length = cnt.toNat ∧
          (∀ rz ∈ rs, evalQPolyC P rz.2 = (0, 0) ∧ rz.2.2 = 0) ∧
          (∀ (i j : Nat) (hi : i < rs.length) (hj : j < rs.length), i < j →
            (rs[i]'hi).2.1 ≠ (rs[j]'hj).2.1) ∧
          (CaQqbarCtxPtrs qctx poly arb pool arena scr cap st' ar' ⋆
           CaDeps.QqbarQSepArrayAt st' rootsOut rs ⋆
           QqbarAnySlotsAt (rootsOut + BitVec.ofNat 64 (104 * cnt.toNat)) (n - cnt.toNat) ⋆
           QqbarIsoIntervalArrayAt st' ivalsOut ivs ⋆
           QqbarIsoIntervalSlotsAt (ivalsOut + BitVec.ofNat 64 (32 * cnt.toNat)) (n - cnt.toNat) ⋆
           FmpqPolyAt st' pPtr P ⋆ R) m')) → Q (cnt, ()) m'

/-- `qqbar_roots_fmpq_poly` contract matching `CaDeps.qqbarRootsFmpqPolyCtxSpec`
with `QqbarAnySlotsAt` on input, untouched tail, and failure slots. -/
def qqbarRootsFmpqPolyAnyCtxSpec : Spec [i64, i64, i64] [i64] :=
  fun (qctx, rootsOut, pPtr, ()) m Q _ =>
    ∃ (poly arb pool arena scr : BitVec 64) (cap : Nat) (st : PoolState) (ar : ArenaState)
      (P : FmpqPoly) (n : Nat) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ P.length = n + 1 ∧ 1 ≤ n ∧ n < 2 ^ 50 ∧ rootsOut ≠ 0#64 ∧
      (CaQqbarCtxPtrs qctx poly arb pool arena scr cap st ar ⋆ QqbarAnySlotsAt rootsOut n ⋆
       FmpqPolyAt st pPtr P ⋆ R) m ∧
      ∀ (cnt : BitVec 64) (st' : PoolState) (ar' : ArenaState)
        (rs : List (FmpzPoly × CComplex)) (m' : Mem 64),
        CaPolyStep st st' ar ar' → ((cnt = 0xFFFFFFFFFFFFFFFF#64 ∧
          (CaQqbarCtxPtrs qctx poly arb pool arena scr cap st' ar' ⋆
           QqbarAnySlotsAt rootsOut n ⋆ FmpqPolyAt st' pPtr P ⋆ R) m') ∨
         (cnt.toNat ≤ n ∧ rs.length = cnt.toNat ∧ (∀ rz ∈ rs, evalQPolyC P rz.2 = (0, 0)) ∧
          (∀ (i j : Nat) (hi : i < rs.length) (hj : j < rs.length), i < j →
            (rs[i]'hi).2 ≠ (rs[j]'hj).2) ∧
          (CaQqbarCtxPtrs qctx poly arb pool arena scr cap st' ar' ⋆
           CaDeps.QqbarQSepArrayAt st' rootsOut rs ⋆
           QqbarAnySlotsAt (rootsOut + BitVec.ofNat 64 (104 * cnt.toNat)) (n - cnt.toNat) ⋆
           FmpqPolyAt st' pPtr P ⋆ R) m')) → Q (cnt, ()) m'

end

public section

/-! ## 2. Heap & Spec Bridges (`qqbar_init`, `QqbarIsoAt` ↔ `QqbarQSepAt`, Root Isolation) -/

theorem caQqbarCtxPtrs_eq (qctx poly arb pool arena scr : BitVec 64) (cap : Nat)
    (st : PoolState) (ar : ArenaState) :
    CaQqbarCtxPtrs qctx poly arb pool arena scr cap st ar =
      QqbarCtxPtrs qctx poly arb pool arena st ar scr cap := rfl

theorem qqbarInit_le_ca : Spec.Le CaDeps.qqbarInitHdrSpec qqbarInitSpec :=
  Spec.Le.refl _

theorem qqbarIsoAt_to_qSepAt {st : PoolState} {p : BitVec 64} {P : FmpzPoly} {z : CComplex}
    {m : Mem 64} (hm : QqbarIsoAt st p P z m) : CaDeps.QqbarQSepAt st p P z m := by
  obtain ⟨enc, hne, hrt, hcon, huniq, hsep⟩ := hm
  obtain ⟨m1, m2, hu, hd, hpoly, hacb⟩ := sep_iff.mp hsep
  have hlen : 2 ≤ P.length := q_qqbarIsoAt_len_ge2 hpoly.1 hne hrt
  exact ⟨enc, hlen, hrt, ⟨hcon, huniq⟩, sep_iff.mpr ⟨m1, m2, hu, hd, hpoly, hacb⟩⟩

theorem qqbarIsoArrayAt_to_qSepArrayAt {st : PoolState} :
    ∀ {p : BitVec 64} {rs : List (FmpzPoly × CComplex)} {m : Mem 64},
      QqbarIsoArrayAt st p rs m → CaDeps.QqbarQSepArrayAt st p rs m
  | _, [], _, hm => hm
  | _, (_, _) :: _, _, hm => by
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨m1, m2, hu, hd, qqbarIsoAt_to_qSepAt h1, qqbarIsoArrayAt_to_qSepArrayAt h2⟩

theorem qqbarEmptySlot_to_hdrSlot {p : BitVec 64} {m : Mem 64} (hm : QqbarEmptySlot p m) :
    QqbarHdrSlot p m := by
  obtain ⟨m1, m2, hu, hd, ⟨cPtr, hc⟩, hacb⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨cPtr, 0#64, 0#64, hc⟩, hacb⟩

theorem qqbarEmptySlotsAt_to_hdrSlotsAt :
    ∀ {p : BitVec 64} {n : Nat} {m : Mem 64},
      QqbarEmptySlotsAt p n m → QqbarHdrSlotsAt p n m
  | _, 0, _, hm => hm
  | _, _ + 1, _, hm => by
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨m1, m2, hu, hd, qqbarEmptySlot_to_hdrSlot h1,
      qqbarEmptySlotsAt_to_hdrSlotsAt h2⟩

theorem qqbarSlot_to_hdrSlot_memDom {p : BitVec 64} {m : Mem 64} (hm : QqbarSlot p m) :
    ∃ dOld : BitVec 64 → Prop, (QqbarHdrSlot p ⋆ MemDom dOld) m := by
  obtain ⟨m1, m2, hu, hd, ⟨_, n, ws, _, cPtr, _, _, hcells⟩, hacb⟩ := sep_iff.mp hm
  have h1 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length)) ⋆ array64 cPtr ws) m1 := by
    framecalc using hcells
  obtain ⟨mH, mA, hu1, hd1, hH, _hA⟩ := sep_iff.mp h1
  have hdom : MemDom (fun k => k ∈ mA) mA := fun _ => Iff.rfl
  have h2 : ((FmpzPolyHdrSlot p ⋆ MemDom (fun k => k ∈ mA)) ⋆ AcbSlot (p + 24#64)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd,
      sep_iff.mpr ⟨mH, mA, hu1, hd1, ⟨cPtr, BitVec.ofNat 64 n, BitVec.ofNat 64 ws.length, hH⟩,
        hdom⟩, hacb⟩
  exact ⟨fun k => k ∈ mA, by unfold QqbarHdrSlot; framecalc using h2⟩

theorem qqbarAnySlot_to_hdrSlot_memDom {p : BitVec 64} {m : Mem 64} (hm : QqbarAnySlot p m) :
    ∃ dOld : BitVec 64 → Prop, (QqbarHdrSlot p ⋆ MemDom dOld) m := by
  rcases hm with hSlot | hHdr
  · exact qqbarSlot_to_hdrSlot_memDom hSlot
  · exact ⟨fun _ => False, by rw [memDom_empty]; framecalc using hHdr⟩

theorem qqbarAnySlotsAt_to_hdrSlotsAt_memDom :
    ∀ {p : BitVec 64} {n : Nat} {m : Mem 64},
      QqbarAnySlotsAt p n m →
      ∃ dOld : BitVec 64 → Prop, (QqbarHdrSlotsAt p n ⋆ MemDom dOld) m
  | _, 0, _, hm =>
    ⟨fun _ => False, by
      simp only [QqbarAnySlotsAt, QqbarHdrSlotsAt] at hm ⊢
      rw [memDom_empty]; framecalc using hm⟩
  | p, n + 1, m, hm => by
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    obtain ⟨d1, h1'⟩ := qqbarAnySlot_to_hdrSlot_memDom h1
    obtain ⟨d2, h2'⟩ := qqbarAnySlotsAt_to_hdrSlotsAt_memDom h2
    have hcomb : ((QqbarHdrSlot p ⋆ MemDom d1) ⋆ (QqbarHdrSlotsAt (p + 104#64) n ⋆ MemDom d2)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, h1', h2'⟩
    have hre : ((QqbarHdrSlot p ⋆ QqbarHdrSlotsAt (p + 104#64) n) ⋆ (MemDom d1 ⋆ MemDom d2)) m := by
      framecalc using hcomb
    obtain ⟨mL, mR, huR, hdR, hL, hMD⟩ := sep_iff.mp hre
    obtain ⟨ma, mb, rfl, _, ha, hb⟩ := sep_iff.mp hMD
    refine ⟨fun k => d1 k ∨ d2 k, sep_iff.mpr ⟨mL, ma ∪ mb, huR, hdR, hL, fun k => ?_⟩⟩
    rw [mem_union_iff, ha k, hb k]

theorem qqbarSlotsAt_to_anySlotsAt :
    ∀ {p : BitVec 64} {n : Nat} {m : Mem 64},
      QqbarSlotsAt p n m → QqbarAnySlotsAt p n m
  | _, 0, _, hm => hm
  | _, _ + 1, _, hm => by
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨m1, m2, hu, hd, Or.inl h1, qqbarSlotsAt_to_anySlotsAt h2⟩

theorem qqbarQSepAt_to_anySlot {st : PoolState} {p : BitVec 64} {P : FmpzPoly} {z : CComplex}
    {m : Mem 64} (hm : CaDeps.QqbarQSepAt st p P z m) : QqbarAnySlot p m := by
  obtain ⟨_, _, _, _, hsep⟩ := hm
  obtain ⟨m1, m2, hu, hd, hpoly, hacb⟩ := sep_iff.mp hsep
  exact Or.inl (sep_iff.mpr ⟨m1, m2, hu, hd, fmpzPolyAt_to_slot hpoly, q_acbAt_to_slot hacb⟩)

theorem qqbarQSepArrayAt_to_anySlotsAt {st : PoolState} :
    ∀ {p : BitVec 64} {rs : List (FmpzPoly × CComplex)} {m : Mem 64},
      CaDeps.QqbarQSepArrayAt st p rs m → QqbarAnySlotsAt p rs.length m
  | _, [], _, hm => hm
  | _, (_, _) :: _, _, hm => by
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨m1, m2, hu, hd, qqbarQSepAt_to_anySlot h1,
      qqbarQSepArrayAt_to_anySlotsAt h2⟩

theorem qqbarAnySlotsAt_add_eq :
    ∀ (p : BitVec 64) (a b : Nat),
      QqbarAnySlotsAt p (a + b) =
        (QqbarAnySlotsAt p a ⋆ QqbarAnySlotsAt (p + BitVec.ofNat 64 (104 * a)) b)
  | p, 0, b => by
    funext m
    simp only [Nat.zero_add, QqbarAnySlotsAt, Nat.mul_zero, BitVec.add_zero]
    exact propext ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩
  | p, a + 1, b => by
    have hstep : p + 104#64 + BitVec.ofNat 64 (104 * a) = p + BitVec.ofNat 64 (104 * (a + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    have ih := qqbarAnySlotsAt_add_eq (p + 104#64) a b
    rw [hstep] at ih
    funext m
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [QqbarAnySlotsAt]
    rw [ih]
    exact propext ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩

theorem caQqbarCtxPtrs_retire {qctx poly arb pool arena scr : BitVec 64} {cap : Nat}
    {st : PoolState} {ar : ArenaState} {dOld : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaQqbarCtxPtrs qctx poly arb pool arena scr cap st ar ⋆ MemDom dOld ⋆ R) m) :
    (CaQqbarCtxPtrs qctx poly arb pool arena scr cap st (ar.retire dOld) ⋆ R) m := by
  rw [caQqbarCtxPtrs_eq] at hm ⊢
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack
    (by framecalc using hm : (QqbarCtxPtrs qctx poly arb pool arena st ar scr cap ⋆
      (MemDom dOld ⋆ R)) m)
  unfold FlintArenaAt at hu
  have hM : ((MemDom ar.retired ⋆ MemDom dOld) ⋆
      (cell64 qctx poly ⋆ cell64 (qctx + 8#64) arb ⋆ cell64 poly pool ⋆
       cell64 (poly + 8#64) arena ⋆ cell64 arb pool ⋆ cell64 (arb + 8#64) scr ⋆
       cell64 (arb + 16#64) (BitVec.ofNat 64 cap) ⋆ BiPool.At pool st ⋆
       cell64 arena ar.bufPtr ⋆ cell64 (arena + 8#64) (BitVec.ofNat 64 ar.top) ⋆
       cell64 (arena + 16#64) (BitVec.ofNat 64 ar.cap) ⋆
       region (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar.cap - ar.top) ⋆
       region scr cap ⋆ R)) m := by
    framecalc using hu
  obtain ⟨m1, m2, hu12, hd12, hmd, hrest⟩ := sep_iff.mp hM
  obtain ⟨ma, mb, rfl, _, ha, hb⟩ := sep_iff.mp hmd
  have hret : MemDom (ar.retire dOld).retired (ma ∪ mb) := fun k => by
    simp only [ArenaState.retire, mem_union_iff, ha k, hb k]
  have hBack := sep_iff.mpr ⟨ma ∪ mb, m2, hu12, hd12, hret, hrest⟩
  exact qqbarCtxPtrs_pack h1 h2 h3 (by
    unfold FlintArenaAt; dsimp only [ArenaState.retire]; framecalc using hBack)

theorem caPolyStep_retire {st st' : PoolState} {ar ar' : ArenaState} {dOld : BitVec 64 → Prop}
    (h : CaPolyStep st st' ar ar') : CaPolyStep st st' ar (ar'.retire dOld) :=
  ⟨h.1, h.2.1, h.2.2.1,
    ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun k hk => Or.inl (h.2.2.2.2.2.2 k hk)⟩⟩

private theorem sep_attach_withDom {P R : Mem 64 → Prop} {m : Mem 64} (hm : (P ⋆ R) m) :
    ∃ d : BitVec 64 → Prop, (WithDom P d ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  exact ⟨fun k => k ∈ m1, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨h1, fun _ => Iff.rfl⟩, h2⟩⟩

theorem qqbarRootsRealCert_le_ca_any :
    Spec.Le qqbarRootsRealCertAnyCtxSpec qqbarRootsFmpqPolyRealCertFullSpec := by
  rintro ⟨qctx, rootsOut, ivalsOut, pPtr, ⟨⟩⟩ m Q X
    ⟨poly, arb, pool, arena, scr, cap, st, ar, P, n, R,
     hwfSt, hwfAr, hPlen, hn1, hn50, hrootsNe, hivalsNe, hm, hQ⟩
  rw [caQqbarCtxPtrs_eq] at hm
  have hmHdr := sep_mono (P' := QqbarHdrSlotsAt rootsOut n)
    (fun _ h => qqbarEmptySlotsAt_to_hdrSlotsAt h)
    (by framecalc using hm : (QqbarEmptySlotsAt rootsOut n ⋆ _) m)
  obtain ⟨dRoots, hmDom⟩ := sep_attach_withDom hmHdr
  refine ⟨poly, arb, pool, arena, scr, cap, st, ar, P, n, dRoots, R,
    hwfSt, hwfAr, by omega, by omega, by omega, ?_, fun cnt st' ar' dRoots' m'
      hwfSt' hExtSt hwfAr' hExtAr _ => ⟨fun hne roots ivals _ hRLen hILen hCntLe hCert hm' => ?_,
        fun herr hm' => ?_⟩⟩
  · unfold OptQqbarHdrSlotsAt OptQqbarIsoIntervalSlotsAt
    simp only [hrootsNe, hivalsNe, ↓reduceIte]
    framecalc using hmDom
  · unfold OptQqbarIsoTailAt OptQqbarIsoIntervalTailAt at hm'
    simp only [hrootsNe, hivalsNe, ↓reduceIte] at hm'
    have hm1 := withDom_elim (by framecalc using hm' : (WithDom _ dRoots' ⋆ _) m')
    rw [hRLen, hILen] at hm1
    have hmQ := sep_mono (P' := CaDeps.QqbarQSepArrayAt st' rootsOut roots)
      (fun _ h => qqbarIsoArrayAt_to_qSepArrayAt h)
      (by framecalc using hm1 : (QqbarIsoArrayAt st' rootsOut roots ⋆ _) m')
    have hmAny := sep_mono
      (P' := QqbarAnySlotsAt (rootsOut + BitVec.ofNat 64 (104 * cnt.toNat)) (n - cnt.toNat))
      (fun _ h => qqbarHdrSlotsAt_to_anySlots h)
      (by framecalc using hmQ :
        (QqbarHdrSlotsAt (rootsOut + BitVec.ofNat 64 (104 * cnt.toNat)) (n - cnt.toNat) ⋆ _) m')
    obtain ⟨Psf, _, _, _, _, _, hIvEqR, _, hEach, _, hDist, _⟩ := hCert
    refine hQ cnt st' ar' roots ivals m' ⟨hwfSt', hExtSt, hwfAr', hExtAr⟩
      (Or.inr ⟨hCntLe, hRLen, hILen, ?_, ?_, ?_⟩)
    · intro rz hmem
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
      have hE := hEach i hi (by omega)
      exact ⟨hE.2.2.1, hE.2.2.2.1⟩
    · intro i j hi hj hij hreEq
      have hneZ := hDist i j hi hj (by omega)
      have hEi := hEach i hi (by omega)
      have hEj := hEach j hj (by omega)
      exact hneZ (Prod.ext hreEq (hEi.2.2.2.1.trans hEj.2.2.2.1.symm))
    · rw [caQqbarCtxPtrs_eq]; framecalc using hmAny
  · subst herr
    unfold OptQqbarAnySlotsAt OptQqbarIsoIntervalSlotsAt at hm'
    simp only [hrootsNe, hivalsNe, ↓reduceIte] at hm'
    have hm1 := withDom_elim (by framecalc using hm' : (WithDom _ dRoots' ⋆ _) m')
    exact hQ qqbarErrCount st' ar' [] [] m' ⟨hwfSt', hExtSt, hwfAr', hExtAr⟩
      (Or.inl ⟨rfl, by rw [caQqbarCtxPtrs_eq]; framecalc using hm1⟩)

theorem qqbarRootsFmpqPoly_le_ca_any :
    Spec.Le qqbarRootsFmpqPolyAnyCtxSpec qqbarRootsFmpqPolyFullSpec := by
  rintro ⟨qctx, rootsOut, pPtr, ⟨⟩⟩ m Q X
    ⟨poly, arb, pool, arena, scr, cap, st, ar, P, n, R,
     hwfSt, hwfAr, hPlen, hn1, hn50, hrootsNe, hm, hQ⟩
  rw [caQqbarCtxPtrs_eq] at hm
  obtain ⟨m1, m2, hu, hd, hAny, hRest⟩ := sep_iff.mp
    (by framecalc using hm : (QqbarAnySlotsAt rootsOut n ⋆ _) m)
  obtain ⟨dOld, hHdrOld⟩ := qqbarAnySlotsAt_to_hdrSlotsAt_memDom hAny
  have hmSplit : (QqbarHdrSlotsAt rootsOut n ⋆ (MemDom dOld ⋆
      QqbarCtxPtrs qctx poly arb pool arena st ar scr cap ⋆ FmpqPolyAt st pPtr P ⋆ R)) m := by
    have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hHdrOld, hRest⟩
    framecalc using h0
  obtain ⟨dRoots, hmDom⟩ := sep_attach_withDom hmSplit
  refine ⟨poly, arb, pool, arena, scr, cap, st, ar, P, n, dRoots, MemDom dOld ⋆ R,
    hwfSt, hwfAr, hrootsNe, by omega, by omega, by omega, ?_,
    fun cnt st' ar' dRoots' m' hwfSt' hExtSt hwfAr' hExtAr _ =>
      ⟨fun hne roots _ hRLen hCntLe hCert hm' => ?_, fun herr hm' => ?_⟩⟩
  · framecalc using hmDom
  · have hm1 := withDom_elim (by framecalc using hm' : (WithDom _ dRoots' ⋆ _) m')
    have hmQ := sep_mono (P' := CaDeps.QqbarQSepArrayAt st' rootsOut roots)
      (fun _ h => qqbarIsoArrayAt_to_qSepArrayAt h)
      (by framecalc using hm1 : (QqbarIsoArrayAt st' rootsOut roots ⋆ _) m')
    have hmAny := sep_mono
      (P' := QqbarAnySlotsAt (rootsOut + BitVec.ofNat 64 (104 * cnt.toNat)) (n - cnt.toNat))
      (fun _ h => qqbarHdrSlotsAt_to_anySlots h)
      (by framecalc using hmQ :
        (QqbarHdrSlotsAt (rootsOut + BitVec.ofNat 64 (104 * cnt.toNat)) (n - cnt.toNat) ⋆ _) m')
    have hmRet := caQqbarCtxPtrs_retire (dOld := dOld) (m := m')
      (by rw [caQqbarCtxPtrs_eq]; framecalc using hmAny)
    obtain ⟨_, hEval, hDist, _⟩ := hCert
    exact hQ cnt st' (ar'.retire dOld) roots m'
      (caPolyStep_retire ⟨hwfSt', hExtSt, hwfAr', hExtAr⟩)
      (Or.inr ⟨hCntLe, hRLen, hEval, fun i j hi hj hij => hDist i j hi hj (by omega),
        by framecalc using hmRet⟩)
  · subst herr
    have hm1 := withDom_elim (by framecalc using hm' : (WithDom _ dRoots' ⋆ _) m')
    have hmRet := caQqbarCtxPtrs_retire (dOld := dOld) (m := m')
      (by rw [caQqbarCtxPtrs_eq]; framecalc using hm1)
    exact hQ qqbarErrCount st' (ar'.retire dOld) [] m'
      (caPolyStep_retire ⟨hwfSt', hExtSt, hwfAr', hExtAr⟩)
      (Or.inl ⟨rfl, by framecalc using hmRet⟩)

/-! ## 3. Trigonometric Bridge & Exact `qqbar_root_of_unity` Math -/

/-- Construct `QqbarTrigLaws` directly from `CaTransLaws` (`<= std3`, `0` `sorry`). -/
theorem qqbarTrigLaws_of_ca (hT : CaTransLaws) : QqbarTrigLaws where
  cPi_pos := hT.cPi_pos
  cExp_zero := hT.cExp_zero
  cSin_zero := hT.cSin_zero
  cCos_zero := hT.cCos_zero
  cSin_cCos_add := hT.cSin_cCos_add
  cSin_cCos_half_pi := hT.cSin_cCos_half_pi
  cCos_ne_one_of_pos_lt_two_pi := by
    intro θ hpos hlt hcos
    have hsq := hT.cSin_sq_add_cCos_sq θ
    rw [hcos] at hsq
    have hsin0 : cSin θ = 0 := by grind
    rcases CReal.le_total θ cPi with hle | hge
    · by_cases heq : θ = cPi
      · rw [heq, hT.cSin_cCos_pi.2] at hcos; grind
      · have hsp := hT.cSin_pos_of_pos_lt_pi θ hpos ⟨hle, heq⟩
        exact hsp.2 hsin0.symm
    · by_cases heq : θ = cPi
      · rw [heq, hT.cSin_cCos_pi.2] at hcos; grind
      · let s : CReal := CReal.ofRat 2 * cPi - θ
        have h2piEq : CReal.ofRat 2 * cPi = cPi + cPi := by
          have h2 : CReal.ofRat 2 = 1 + 1 := by
            rw [show (2 : Rat) = 1 + 1 by grind, CReal.ofRat_add, CReal.ofRat_one]
          rw [h2]; grind
        have hsPos : (0 : CReal) < s := by
          refine ⟨by dsimp only [s]; grind, fun h0 => ?_⟩
          have : θ = CReal.ofRat 2 * cPi := by dsimp only [s] at h0; grind
          exact hlt.2 this
        have hsPi : s < cPi := by
          refine ⟨by dsimp only [s]; rw [h2piEq]; grind, fun h0 => ?_⟩
          have : θ = cPi := by dsimp only [s] at h0; rw [h2piEq] at h0; grind
          exact heq this
        have h2pi := (hT.cSin_cCos_add θ s).1
        rw [show θ + s = CReal.ofRat 2 * cPi by dsimp only [s]; grind,
          hT.cSin_cCos_two_pi.1, hsin0, hcos] at h2pi
        have hss0 : cSin s = 0 := by grind
        exact (hT.cSin_pos_of_pos_lt_pi s hsPos hsPi).2 hss0.symm

private theorem q_trig_pi (hT : QqbarTrigLaws) : cSin cPi = 0 ∧ cCos cPi = -1 := by
  have h := hT.cSin_cCos_add (CReal.ofRat (1 / 2) * cPi) (CReal.ofRat (1 / 2) * cPi)
  rw [show CReal.ofRat (1 / 2) * cPi + CReal.ofRat (1 / 2) * cPi = cPi by grind,
    hT.cSin_cCos_half_pi.1, hT.cSin_cCos_half_pi.2] at h
  exact ⟨by grind, by grind⟩

private theorem q_trig_add_two_pi_nat (hT : QqbarTrigLaws) (x : CReal) (k : Nat) :
    cSin (x + (k : CReal) * (CReal.ofRat 2 * cPi)) = cSin x ∧
    cCos (x + (k : CReal) * (CReal.ofRat 2 * cPi)) = cCos x := by
  have hadd := hT.cSin_cCos_add x ((k : CReal) * (CReal.ofRat 2 * cPi))
  have h2 := cSin_cCos_two_pi_nat hT k
  rw [h2.1, h2.2] at hadd
  exact ⟨by grind, by grind⟩

private theorem q_trig_add_two_pi_int (hT : QqbarTrigLaws) (x : CReal) (k : Int) :
    cSin (x + CReal.ofRat (k : Rat) * (CReal.ofRat 2 * cPi)) = cSin x ∧
    cCos (x + CReal.ofRat (k : Rat) * (CReal.ofRat 2 * cPi)) = cCos x := by
  by_cases hk : 0 ≤ k
  · have hke : k = (k.toNat : Int) := by omega
    rw [hke, Rat.intCast_natCast]
    exact q_trig_add_two_pi_nat hT x k.toNat
  · let n : Nat := (-k).toNat
    have hkn : (k : Rat) + (n : Rat) = 0 := by
      have h1 : k + (n : Int) = 0 := by dsimp only [n]; omega
      have h2 := congrArg (fun z : Int => (z : Rat)) h1
      simpa [Rat.intCast_add, Rat.intCast_natCast] using h2
    have hsum : x + CReal.ofRat (k : Rat) * (CReal.ofRat 2 * cPi) +
        (n : CReal) * (CReal.ofRat 2 * cPi) = x := by
      have h0 : CReal.ofRat (k : Rat) + (n : CReal) = 0 := by
        change CReal.ofRat (k : Rat) + CReal.ofRat (n : Rat) = CReal.ofRat 0
        rw [← CReal.ofRat_add, hkn]
      grind
    have h := q_trig_add_two_pi_nat hT (x + CReal.ofRat (k : Rat) * (CReal.ofRat 2 * cPi)) n
    rw [hsum] at h
    exact ⟨h.1.symm, h.2.symm⟩

private theorem q_caComplexExp_eq_reduced (hT : QqbarTrigLaws) {p : Int} {q up pr qr g : Nat}
    (hq : 1 ≤ q) (hg : 1 ≤ g) (hmulU : pr * g = up) (hmulQ : qr * g = q)
    (hmod : ∃ k : Int, p = k * (q : Int) + (up : Int)) :
    caComplexExp (0, CReal.ofRat (2 * (p : Rat) / (q : Rat)) * cPi) =
      cComplexExp (0, CReal.ofRat 2 * cPi * CReal.ofRat ((pr : Rat) / (qr : Rat))) := by
  obtain ⟨k, hk⟩ := hmod
  have hqNe : (q : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hq)
  have hgNe : (g : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hg)
  have hqrPos : 1 ≤ qr := by
    cases qr with
    | zero => simp at hmulQ; omega
    | succ _ => omega
  have hqrNe : (qr : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hqrPos)
  have hupR : (up : Rat) = (pr : Rat) * (g : Rat) := by
    simpa [Rat.natCast_mul] using (congrArg (fun n : Nat => (n : Rat)) hmulU).symm
  have hqR : (q : Rat) = (qr : Rat) * (g : Rat) := by
    simpa [Rat.natCast_mul] using (congrArg (fun n : Nat => (n : Rat)) hmulQ).symm
  have hpR : (p : Rat) = (k : Rat) * (q : Rat) + (up : Rat) := by
    simpa [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast] using
      congrArg (fun z : Int => (z : Rat)) hk
  have hdivEq : (up : Rat) / (q : Rat) = (pr : Rat) / (qr : Rat) := by
    rw [hupR, hqR, Rat.div_def, Rat.div_def]; grind
  have hrat : 2 * (p : Rat) / (q : Rat) =
      2 * ((pr : Rat) / (qr : Rat)) + (k : Rat) * 2 := by
    rw [hpR, ← hdivEq, Rat.div_def, Rat.div_def]; grind
  have harg : CReal.ofRat (2 * (p : Rat) / (q : Rat)) * cPi =
      CReal.ofRat 2 * cPi * CReal.ofRat ((pr : Rat) / (qr : Rat)) +
        CReal.ofRat (k : Rat) * (CReal.ofRat 2 * cPi) := by
    rw [hrat, CReal.ofRat_add, CReal.ofRat_mul, CReal.ofRat_mul]; grind
  unfold caComplexExp cComplexExp; dsimp only
  have hper := q_trig_add_two_pi_int hT
    (CReal.ofRat 2 * cPi * CReal.ofRat ((pr : Rat) / (qr : Rat))) k
  rw [harg, hper.1, hper.2]

private theorem q_cComplexExp_zero_val (hT : QqbarTrigLaws) :
    cComplexExp (0, CReal.ofRat 2 * cPi * CReal.ofRat ((0 : Rat) / (1 : Rat))) = (1, 0) := by
  have h0 : CReal.ofRat 2 * cPi * CReal.ofRat ((0 : Rat) / (1 : Rat)) = 0 := by
    rw [show ((0 : Rat) / (1 : Rat)) = 0 by grind]; grind
  unfold cComplexExp; dsimp only
  rw [h0, hT.cExp_zero, hT.cCos_zero, hT.cSin_zero]
  apply Prod.ext <;> dsimp only <;> grind

private theorem q_cComplexExp_half_val (hT : QqbarTrigLaws) :
    cComplexExp (0, CReal.ofRat 2 * cPi * CReal.ofRat ((1 : Rat) / (2 : Rat))) = (-1, 0) := by
  have hpi : CReal.ofRat 2 * cPi * CReal.ofRat ((1 : Rat) / (2 : Rat)) = cPi := by
    have h2 : CReal.ofRat 2 * CReal.ofRat ((1 : Rat) / (2 : Rat)) = 1 := by
      rw [← CReal.ofRat_mul, show (2 : Rat) * (1 / 2) = 1 by grind]; rfl
    grind
  unfold cComplexExp; dsimp only
  rw [hpi, hT.cExp_zero, (q_trig_pi hT).1, (q_trig_pi hT).2]
  apply Prod.ext <;> dsimp only <;> grind

private theorem q_cComplexExp_quarter_val (hT : QqbarTrigLaws) :
    cComplexExp (0, CReal.ofRat 2 * cPi * CReal.ofRat ((1 : Rat) / (4 : Rat))) = (0, 1) := by
  have hh : CReal.ofRat 2 * cPi * CReal.ofRat ((1 : Rat) / (4 : Rat)) =
      CReal.ofRat (1 / 2) * cPi := by
    have h2 : CReal.ofRat 2 * CReal.ofRat ((1 : Rat) / (4 : Rat)) = CReal.ofRat (1 / 2) := by
      rw [← CReal.ofRat_mul, show (2 : Rat) * (1 / 4) = 1 / 2 by grind]
    grind
  unfold cComplexExp; dsimp only
  rw [hh, hT.cExp_zero, hT.cSin_cCos_half_pi.1, hT.cSin_cCos_half_pi.2]
  apply Prod.ext <;> dsimp only <;> grind

private theorem q_cComplexExp_three_quarter_val (hT : QqbarTrigLaws) :
    cComplexExp (0, CReal.ofRat 2 * cPi * CReal.ofRat ((3 : Rat) / (4 : Rat))) = (0, -1) := by
  have h3 : CReal.ofRat 2 * cPi * CReal.ofRat ((3 : Rat) / (4 : Rat)) =
      cPi + CReal.ofRat (1 / 2) * cPi := by
    have h2 : CReal.ofRat 2 * CReal.ofRat ((3 : Rat) / (4 : Rat)) =
        1 + CReal.ofRat (1 / 2) := by
      rw [← CReal.ofRat_mul, show (2 : Rat) * (3 / 4) = 1 + 1 / 2 by grind, CReal.ofRat_add]
      rfl
    grind
  have hadd := hT.cSin_cCos_add cPi (CReal.ofRat (1 / 2) * cPi)
  have hpi := q_trig_pi hT
  rw [hpi.1, hpi.2, hT.cSin_cCos_half_pi.1, hT.cSin_cCos_half_pi.2] at hadd
  unfold cComplexExp; dsimp only
  rw [h3, hT.cExp_zero, hadd.1, hadd.2]
  apply Prod.ext <;> dsimp only <;> grind

private theorem q_bv64_neg_toNat_of_neg {p : BitVec 64} (hp : p.toInt < 0) :
    ((0#64 - p).toNat : Int) = -p.toInt := by
  have hpGe : 2 ^ 63 ≤ p.toNat := by
    rw [BitVec.toInt_eq_toNat_cond] at hp; split at hp <;> omega
  have hpLt : p.toNat < 2 ^ 64 := p.isLt
  have hpInt : p.toInt = (p.toNat : Int) - (2 ^ 64 : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hnot : ¬ (2 * p.toNat < 2 ^ 64) := by omega
    simp only [hnot, ↓reduceIte]; rfl
  have hsub : (0#64 - p).toNat = 2 ^ 64 - p.toNat := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
    have : (2 ^ 64 - p.toNat + 0) % 2 ^ 64 = 2 ^ 64 - p.toNat := by
      rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    exact this
  omega

private theorem q_bv64_toInt_eq_toNat_of_nonneg {p : BitVec 64} (hp : 0 ≤ p.toInt) :
    p.toInt = (p.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond] at hp ⊢
  split at hp
  · simp_all
  · have := p.isLt; omega

private theorem q_mod_ge0 {p q : BitVec 64} (hp : 0 ≤ p.toInt) :
    ∃ k : Int, p.toInt = k * (q.toNat : Int) + ((p % q).toNat : Int) := by
  refine ⟨((p.toNat / q.toNat : Nat) : Int), ?_⟩
  rw [q_bv64_toInt_eq_toNat_of_nonneg hp, BitVec.toNat_umod]
  have hdm : p.toNat / q.toNat * q.toNat + p.toNat % q.toNat = p.toNat := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod p.toNat q.toNat
  have hdmI := congrArg (fun n : Nat => (n : Int)) hdm
  simp only [Int.natCast_add, Int.natCast_mul] at hdmI
  omega

private theorem q_mod_neg {p q : BitVec 64} (hp : p.toInt < 0) :
    ∃ k : Int, p.toInt = k * (q.toNat : Int) - (((0#64 - p) % q).toNat : Int) := by
  let a := (0#64 - p).toNat
  have ha : (a : Int) = -p.toInt := q_bv64_neg_toNat_of_neg hp
  refine ⟨-((a / q.toNat : Nat) : Int), ?_⟩
  rw [BitVec.toNat_umod]
  have hdm : a / q.toNat * q.toNat + a % q.toNat = a := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod a q.toNat
  have hdmI := congrArg (fun n : Nat => (n : Int)) hdm
  simp only [Int.natCast_add, Int.natCast_mul] at hdmI
  change p.toInt = -((a / q.toNat : Nat) : Int) * (q.toNat : Int) - ((a % q.toNat : Nat) : Int)
  rw [Int.neg_mul]; omega

/-! ## 4. Local Helpers & `qqbar_root_of_unity_ca_wp` (`CaDeps.qqbarRootOfUnityCtxSpec`) -/

private theorem ca_rou_i_iso {s : Bool} {st : PoolState} {resPtr : BitVec 64}
    {dP dE : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyAt st resPtr [1, 0, 1]) dP ⋆
      WithDom (AcbAt st (resPtr + 24#64)
        (.ball (RatBall.point 0), .ball (RatBall.point (if s then 1 else -1)))) dE ⋆ R) m) :
    (WithDom (QqbarIsoAt st resPtr [1, 0, 1] (0, if s then (1 : CReal) else -1))
      (fun k => dP k ∨ dE k) ⋆ R) m := by
  have h1 : ((WithDom (FmpzPolyAt st resPtr [1, 0, 1]) dP ⋆
      WithDom (AcbAt st (resPtr + 24#64)
        (.ball (RatBall.point 0), .ball (RatBall.point (if s then 1 else -1)))) dE) ⋆ R) m := by
    framecalc using hm
  have h2 := sep_mono (fun _ hx => withDom_sep_intro hx) h1
  refine withDom_mono_pred (fun _ hsep => ?_) h2
  refine ⟨(.ball (RatBall.point 0), .ball (RatBall.point (if s then 1 else -1))),
    by simp, ?_, ?_, ?_, hsep⟩
  · rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_x2_plus_1_iff]; cases s <;> simp
  · refine ⟨ArbVal.contains_point 0, ?_⟩
    cases s
    · have h1 : (-1 : CReal) = CReal.ofRat (-1) := (CReal.ofRat_neg 1).symm
      rw [show (if false = true then (1 : Rat) else -1) = -1 from rfl,
        show (if false = true then (1 : CReal) else -1) = -1 from rfl, h1]
      exact ArbVal.contains_point (-1)
    · exact ArbVal.contains_point 1
  · intro w ⟨hw1, hw2⟩ _
    have hre := q_arbVal_point_eq hw1; have him := q_arbVal_point_eq hw2
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, CReal.ofRat_neg] at him ⊢; exact Prod.ext hre him
    · simp only [↓reduceIte] at him ⊢; exact Prod.ext hre him

private theorem ca_rou_carve_256 {s0 awPtr zargPtr fracPtr : BitVec 64} {u3 : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hu3 : u3 = 256) (haw : awPtr = s0) (hz : zargPtr = s0 + 80#64) (hf : fracPtr = s0 + 240#64)
    (hm : (region s0 u3 ⋆ R) m) :
    (ArbSlot awPtr ⋆ ArbSlot (awPtr + 40#64) ⋆ AcbSlot zargPtr ⋆
      AcbSlot (zargPtr + 80#64) ⋆ BigRat.Slot fracPtr ⋆ R) m := by
  rw [hu3, show (256 : Nat) = 40 + (40 + (80 + (80 + 16))) by decide,
    region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide)] at hm
  have h1 := sep_mono (P' := ArbSlot s0) (fun _ h => q_region40_to_arbSlot h)
    (by framecalc using hm : (region s0 40 ⋆ _) m)
  have h2 := sep_mono (P' := ArbSlot (s0 + 40#64)) (fun _ h => q_region40_to_arbSlot h)
    (by framecalc using h1 : (region (s0 + 40#64) 40 ⋆ _) m)
  have h3 := sep_mono (P' := AcbSlot (s0 + 80#64)) (fun _ h => q_region80_to_acbSlot h)
    (by rw [show s0 + 40#64 + 40#64 = s0 + 80#64 by bv_omega] at h2
        framecalc using h2 : (region (s0 + 80#64) 80 ⋆ _) m)
  have h4 := sep_mono (P' := AcbSlot (s0 + 160#64)) (fun _ h => q_region80_to_acbSlot h)
    (by rw [show s0 + 80#64 + 80#64 = s0 + 160#64 by bv_omega] at h3
        framecalc using h3 : (region (s0 + 160#64) 80 ⋆ _) m)
  have h5 := sep_mono (P' := BigRat.Slot (s0 + 240#64)) (fun _ h => q_region16_to_bigRatSlot h)
    (by rw [show s0 + 160#64 + 80#64 = s0 + 240#64 by bv_omega] at h4
        framecalc using h4 : (region (s0 + 240#64) 16 ⋆ _) m)
  rw [haw, hz, hf, show s0 + 80#64 + 80#64 = s0 + 160#64 by bv_omega]; framecalc using h5

private theorem ca_rou_rejoin_256 {s0 awPtr zargPtr fracPtr : BitVec 64} {u3 : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hu3 : u3 = 256) (haw : awPtr = s0) (hz : zargPtr = s0 + 80#64) (hf : fracPtr = s0 + 240#64)
    (hm : (ArbSlot awPtr ⋆ ArbSlot (awPtr + 40#64) ⋆ AcbSlot zargPtr ⋆
      AcbSlot (zargPtr + 80#64) ⋆ BigRat.Slot fracPtr ⋆ R) m) :
    (region s0 u3 ⋆ R) m := by
  have h1 := sep_mono (P' := region awPtr 40) (fun _ h => q_arbSlot_to_region40 h)
    (by framecalc using hm : (ArbSlot awPtr ⋆ _) m)
  have h2 := sep_mono (P' := region (awPtr + 40#64) 40) (fun _ h => q_arbSlot_to_region40 h)
    (by framecalc using h1 : (ArbSlot (awPtr + 40#64) ⋆ _) m)
  have h3 := sep_mono (P' := region zargPtr 80) (fun _ h => q_acbSlot_to_region80 h)
    (by framecalc using h2 : (AcbSlot zargPtr ⋆ _) m)
  have h4 := sep_mono (P' := region (zargPtr + 80#64) 80) (fun _ h => q_acbSlot_to_region80 h)
    (by framecalc using h3 : (AcbSlot (zargPtr + 80#64) ⋆ _) m)
  have h5 := sep_mono (P' := region fracPtr 16) (fun _ h => q_bigRatSlot_to_region16 h)
    (by framecalc using h4 : (BigRat.Slot fracPtr ⋆ _) m)
  rw [haw, hz, hf, show s0 + 80#64 + 80#64 = s0 + 160#64 by bv_omega] at h5
  have h6 : ((region s0 40 ⋆ region (s0 + 40#64) 40 ⋆ region (s0 + 80#64) 80 ⋆
      region (s0 + 160#64) 80 ⋆ region (s0 + 240#64) 16) ⋆ R) m := by framecalc using h5
  rw [hu3, show (256 : Nat) = 40 + (40 + (80 + (80 + 16))) by decide,
    region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide),
    show s0 + 40#64 + 40#64 = s0 + 80#64 by bv_omega,
    show s0 + 80#64 + 80#64 = s0 + 160#64 by bv_omega,
    show s0 + 160#64 + 80#64 = s0 + 240#64 by bv_omega]
  framecalc using h6

private def CaRouLoopMem (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr awPtr zargPtr
    fracPtr : BitVec 64)
    (c0 u3 alloc1 : Nat) (ar1 : ArenaState) (Phi : FmpzPoly) (qRat : Rat)
    (dP1 dE0 : BitVec 64 → Prop) (R : Mem 64 → Prop) (stL : PoolState) (mL : Mem 64) : Prop :=
  (ArbCtxPtrs arbPtr poolPtr stL (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
   ArbSlot awPtr ⋆ ArbSlot (awPtr + 40#64) ⋆ AcbSlot zargPtr ⋆ AcbSlot (zargPtr + 80#64) ⋆
   BigRat.AtRat stL fracPtr qRat ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
   cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆
   WithDom (FmpzPolyAtCap stL resPtr Phi alloc1) dP1 ⋆
   WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ R) mL

private def CaRouOkPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr : BitVec 64)
    (c0 u3 alloc1 : Nat) (st1 : PoolState) (ar1 : ArenaState) (Phi : FmpzPoly) (z0 : CComplex)
    (dP1 dE0 : BitVec 64 → Prop) (R : Mem 64 → Prop) (ok : BitVec 64) (m : Mem 64) : Prop :=
  ∃ stF : PoolState, (ok = 0#64 ∨ ok = 1#64) ∧ stF.Wf ∧ st1.Extends stF ∧
    (ok = 1#64 → ∃ encF : AcbVal, encF.contains z0 ∧
      (∀ w : CComplex, encF.contains w → evalZPolyC Phi w = (0, 0) → w = z0) ∧
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆
       ArbCtxPtrs arbPtr poolPtr stF (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ region s0 u3 ⋆
       WithDom (FmpzPolyAtCap stF resPtr Phi alloc1) dP1 ⋆
       WithDom (AcbAt stF (resPtr + 24#64) encF) dE0 ⋆ R) m) ∧
    (ok = 0#64 →
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆
       ArbCtxPtrs arbPtr poolPtr stF (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ region s0 u3 ⋆
       WithDom (FmpzPolyAtCap stF resPtr Phi alloc1) dP1 ⋆
       WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ R) m)

private theorem ca_rou_fail_of_slots {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr
    awPtr zargPtr fracPtr : BitVec 64} {c0 u3 alloc1 : Nat} {st1 stF : PoolState}
    {ar1 : ArenaState} {Phi : FmpzPoly} {z0 : CComplex} {dP1 dE0 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hu3 : u3 = 256) (haw : awPtr = s0) (hz : zargPtr = s0 + 80#64) (hf : fracPtr = s0 + 240#64)
    (hwfF : stF.Wf) (hExt : st1.Extends stF)
    (hm : (ArbCtxPtrs arbPtr poolPtr stF (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
      ArbSlot awPtr ⋆ ArbSlot (awPtr + 40#64) ⋆ AcbSlot zargPtr ⋆ AcbSlot (zargPtr + 80#64) ⋆
      BigRat.Slot fracPtr ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆
      WithDom (FmpzPolyAtCap stF resPtr Phi alloc1) dP1 ⋆
      WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ R) m) :
    CaRouOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr c0 u3 alloc1 st1 ar1 Phi z0
      dP1 dE0 R 0#64 m := by
  have hreg := ca_rou_rejoin_256 (m := m) hu3 haw hz hf (by framecalc using hm)
  exact ⟨stF, Or.inl rfl, hwfF, hExt, fun h => absurd h (by decide),
    fun _ => by framecalc using hreg⟩

private theorem ca_rou_case4_neg {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr : BitVec 64}
    {c0 : Nat} {st st1 : PoolState} {ar ar1 : ArenaState}
    {zTarget : CComplex} {dRes1 dP dE : BitVec 64 → Prop} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hAcbNeg : Γ.Has "acb_neg" acbNegFullSpec) (hzEq : (0, -1) = zTarget)
    (hwf1 : st1.Wf) (hExt1 : st.Extends st1) (hwfAr1 : ar1.Wf) (hExtAr1 : ar.Extends ar1)
    (hdEq : ∀ j, dRes1 j ↔ dP j ∨ dE j)
    (hm1s : (WithDom (FmpzPolyAt st1 resPtr [1, 0, 1]) dP ⋆
      WithDom (AcbAt st1 (resPtr + 24#64) (.ball (RatBall.point 0), .ball (RatBall.point 1))) dE ⋆
      QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar1 s0 c0 ⋆ R) m1)
    (hK : ∀ rc m', Q (rc, ()) m' → wp Γ Q X (k (rc, ())) m')
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (P : FmpzPoly) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → (CaQqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 c0 st' ar' ⋆
        CaDeps.QqbarQSepAt st' resPtr P zTarget ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaQqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 c0 st' ar' ⋆
        QqbarSlot resPtr ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "acb_neg"
      (Arg.var poolPtr, Arg.var (resPtr + 24#64), Arg.var (resPtr + 24#64), ()) k) m1 := by
  obtain ⟨hc0, hs0, hfit, hctxU⟩ := qqbarCtxPtrs_unpack (by framecalc using hm1s :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar1 s0 c0 ⋆ _) m1)
  obtain ⟨hdE, hmFlat⟩ := q_withDom_acbAt_dom (by framecalc using hctxU :
    (WithDom (AcbAt st1 (resPtr + 24#64)
      (.ball (RatBall.point 0), .ball (RatBall.point 1))) dE ⋆ _) m1)
  refine wp_call_spec (hAcbNeg.of_le Spec.le_or_right) ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, (.ball (RatBall.point 0), .ball (RatBall.point 1)), _, rfl, hwf1,
    by framecalc using hmFlat, fun rcN st2 vres m2 _ hwf2 hExt12 =>
      ⟨fun h1N hvEq _ hm2 => ?_, fun h0N hm2 => ?_⟩⟩
  · subst h1N
    have hP2 := sep_mono (P' := WithDom (FmpzPolyAt st2 resPtr [1, 0, 1]) dP)
      (fun _ ⟨hp, hd⟩ => ⟨q_fmpzPolyAt_mono hExt12 hp, hd⟩)
      (by framecalc using hm2 : (WithDom (FmpzPolyAt st1 resPtr [1, 0, 1]) dP ⋆ _) m2)
    have hvN : vres = (.ball (RatBall.point 0), .ball (RatBall.point (-1))) := by
      rw [hvEq]; apply Prod.ext <;> simp [Spec.ArbVal.neg, RatBall.neg, RatBall.point]
    rw [hvN] at hP2
    have hctx2 := qqbarCtxPtrs_pack hc0 hs0 hfit (by framecalc using hP2 :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st2 ⋆
       FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ _) m2)
    have hE2 := q_acbAt_to_withDom hdE (by framecalc using hctx2 :
      (AcbAt st2 (resPtr + 24#64) (.ball (RatBall.point 0), .ball (RatBall.point (-1))) ⋆ _) m2)
    have hiso := withDom_elim (q_withDom_congr (fun j => (hdEq j).symm)
      (ca_rou_i_iso (s := false) (by framecalc using hE2 :
        (WithDom (FmpzPolyAt st2 resPtr [1, 0, 1]) dP ⋆ WithDom (AcbAt st2 (resPtr + 24#64)
          (.ball (RatBall.point 0), .ball (RatBall.point (-1)))) dE ⋆ _) m2)))
    have hqsep := sep_mono (P' := CaDeps.QqbarQSepAt st2 resPtr [1, 0, 1] zTarget)
      (fun _ h => by rw [← hzEq]; exact qqbarIsoAt_to_qSepAt h) hiso
    exact hK 1#64 m2 ((hQ 1#64 st2 ar1 [1, 0, 1] m2 (Or.inr rfl)
      ⟨hwf2, PoolState.Extends.trans hExt1 hExt12, hwfAr1, hExtAr1⟩).1 rfl (by
        rw [caQqbarCtxPtrs_eq]; framecalc using hqsep))
  · subst h0N
    have hctx2 := qqbarCtxPtrs_pack hc0 hs0 hfit (by framecalc using hm2 :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st2 ⋆
       FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ _) m2)
    have hPslot := sep_mono (P' := FmpzPolySlot resPtr) (fun _ hp => fmpzPolyAt_to_slot hp.1)
      (by framecalc using hctx2 : (WithDom (FmpzPolyAt st1 resPtr [1, 0, 1]) dP ⋆ _) m2)
    exact hK 0#64 m2 ((hQ 0#64 st2 ar1 [] m2 (Or.inl rfl)
      ⟨hwf2, PoolState.Extends.trans hExt1 hExt12, hwfAr1, hExtAr1⟩).2 rfl (by
        rw [caQqbarCtxPtrs_eq]; unfold QqbarSlot; framecalc using hPslot))

private theorem ca_rou_refine_call {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr : BitVec 64}
    {c0 alloc1 : Nat} {st stF : PoolState} {ar ar1 : ArenaState} {Phi : FmpzPoly}
    {encF : AcbVal} {z0 zTarget : CComplex} {dP1 dE0 : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {mR0 : Mem 64} {precArg : Arg Val i64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    (hwfF : stF.Wf) (hExt0F : st.Extends stF) (hwfAr1 : ar1.Wf) (hExtAr1 : ar.Extends ar1)
    (hz0Eq : z0 = zTarget) (hPhiNe : Phi ≠ []) (hz0Root : evalZPolyC Phi z0 = (0, 0))
    (hConF : encF.contains z0)
    (hUniqF : ∀ w : CComplex, encF.contains w → evalZPolyC Phi w = (0, 0) → w = z0)
    (hmR : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar1 s0 c0 ⋆
      WithDom (FmpzPolyAtCap stF resPtr Phi alloc1) dP1 ⋆
      WithDom (AcbAt stF (resPtr + 24#64) encF) dE0 ⋆ R) mR0)
    (hK : ∀ rc m', Q (rc, ()) m' → wp Γ Q X (k (rc, ())) m')
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (P : FmpzPoly) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → (CaQqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 c0 st' ar' ⋆
        CaDeps.QqbarQSepAt st' resPtr P zTarget ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaQqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 c0 st' ar' ⋆
        QqbarSlot resPtr ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_refine_enclosure"
      (Arg.var arbPtr, Arg.var (resPtr + 24#64), Arg.var resPtr, precArg, ()) k) mR0 := by
  have hmArbR := qqbarCtxPtrs_to_arbCtx (by framecalc using hmR :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar1 s0 c0 ⋆ _) mR0)
  obtain ⟨hdE0, hmFlat⟩ := q_withDom_acbAt_dom (by framecalc using hmArbR :
    (WithDom (AcbAt stF (resPtr + 24#64) encF) dE0 ⋆ _) mR0)
  refine wp_call_spec hRefine ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0, c0, stF, Phi, alloc1, dP1, encF, z0, _,
    hwfF, hPhiNe, hz0Root, hConF, hUniqF, by framecalc using hmFlat,
    fun rcR stR encR mR _ hwfR hExtFR => ⟨fun h1R hConR hUniqR hmR' => ?_, fun h0R hmR' => ?_⟩⟩
  · subst h1R
    have hctxR := qqbarCtxPtrs_of_arbCtx (by framecalc using hmR' :
      (ArbCtxPtrs arbPtr poolPtr stR s0 c0 ⋆ _) mR)
    have hE' := q_acbAt_to_withDom hdE0 (by framecalc using hctxR :
      (AcbAt stR (resPtr + 24#64) encR ⋆ _) mR)
    have hiso := withDom_elim (qqbarIsoAt_withDom_pack hPhiNe hz0Root hConR hUniqR
      (by framecalc using hE' : (WithDom (FmpzPolyAtCap stR resPtr Phi alloc1) dP1 ⋆
        WithDom (AcbAt stR (resPtr + 24#64) encR) dE0 ⋆ _) mR))
    have hqsep := sep_mono (P' := CaDeps.QqbarQSepAt stR resPtr Phi z0)
      (fun _ h => qqbarIsoAt_to_qSepAt h) hiso
    exact hK 1#64 mR ((hQ 1#64 stR ar1 Phi mR (Or.inr rfl)
      ⟨hwfR, PoolState.Extends.trans hExt0F hExtFR, hwfAr1, hExtAr1⟩).1 rfl (by
        rw [caQqbarCtxPtrs_eq, ← hz0Eq]; framecalc using hqsep))
  · subst h0R
    have hctxR := qqbarCtxPtrs_of_arbCtx (by framecalc using hmR' :
      (ArbCtxPtrs arbPtr poolPtr stR s0 c0 ⋆ _) mR)
    have hPslot := sep_mono (P' := FmpzPolySlot resPtr)
      (fun _ hp => ⟨alloc1, fmpzPolyAtCap_to_slotCap hp.1⟩)
      (by framecalc using hctxR : (WithDom (FmpzPolyAtCap stR resPtr Phi alloc1) dP1 ⋆ _) mR)
    exact hK 0#64 mR ((hQ 0#64 stR ar1 [] mR (Or.inl rfl)
      ⟨hwfR, PoolState.Extends.trans hExt0F hExtFR, hwfAr1, hExtAr1⟩).2 rfl (by
        rw [caQqbarCtxPtrs_eq]; unfold QqbarSlot; framecalc using hPslot))

private theorem ca_rou_mul_step {Γ : Env} {arbPtr poolPtr s0 awPtr zargPtr : BitVec 64}
    {c0 u3 : Nat} {stP2 : PoolState} {v2Pi vFq : ArbVal} {R : Mem 64 → Prop} {mP3 : Mem 64}
    {wpArg : Arg Val i64} {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hArbMul : Γ.Has "arb_mul" arbMulFullSpec) (hwfP2 : stP2.Wf)
    (hawEq : awPtr = s0) (hzS : zargPtr = s0 + 80#64)
    (hmP3 : (ArbCtxPtrs arbPtr poolPtr stP2 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
      ArbSlot (zargPtr + 40#64) ⋆ ArbAt stP2 awPtr v2Pi ⋆
      ArbAt stP2 (awPtr + 40#64) vFq ⋆ R) mP3)
    (hK : ∀ (rc : BitVec 64) (stP4 : PoolState) (vTh : ArbVal) (mP4 : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → stP4.Wf → stP2.Extends stP4 →
      (rc = 1#64 → (∀ x y, v2Pi.contains x → vFq.contains y → vTh.contains (x * y)) →
        (ArbCtxPtrs arbPtr poolPtr stP4 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
         ArbAt stP4 (zargPtr + 40#64) vTh ⋆ ArbAt stP4 awPtr v2Pi ⋆
         ArbAt stP4 (awPtr + 40#64) vFq ⋆ R) mP4 → wp Γ Q X (k (1#64, ())) mP4) ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr stP4 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
         ArbSlot (zargPtr + 40#64) ⋆ ArbAt stP4 awPtr v2Pi ⋆
         ArbAt stP4 (awPtr + 40#64) vFq ⋆ R) mP4 → wp Γ Q X (k (0#64, ())) mP4)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_mul"
      (Arg.var arbPtr, Arg.var (zargPtr + 40#64), Arg.var awPtr,
       Arg.var (awPtr + BitVec.signExtend 64 (1 : BitVec 32) * 40#64), wpArg, ()) k) mP3 := by
  have hse : BitVec.signExtend 64 (1 : BitVec 32) * 40#64 = 40#64 := by decide
  have hawNe : awPtr ≠ awPtr + 40#64 := fun h => by
    have h1 := congrArg BitVec.toNat h; rw [BitVec.toNat_add] at h1
    change awPtr.toNat = (awPtr.toNat + 40) % 2 ^ 64 at h1; omega
  have hz1 : zargPtr + 40#64 ≠ awPtr := by
    rw [hawEq, hzS]; intro h
    have h1 := congrArg BitVec.toNat h; rw [BitVec.toNat_add, BitVec.toNat_add] at h1
    change ((s0.toNat + 80) % 2 ^ 64 + 40) % 2 ^ 64 = s0.toNat at h1; omega
  have hz2 : zargPtr + 40#64 ≠ awPtr + 40#64 := by
    rw [hawEq, hzS]; intro h
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add] at h1
    change ((s0.toNat + 80) % 2 ^ 64 + 40) % 2 ^ 64 = (s0.toNat + 40) % 2 ^ 64 at h1; omega
  refine wp_call_spec hArbMul ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0 + BitVec.ofNat 64 u3, stP2, c0 - u3, v2Pi, vFq, R, hwfP2,
    by unfold ArbBinPre; rw [hse]; simp only [hz1, hz2, hawNe, ↓reduceIte]; framecalc using hmP3,
    fun rc stP4 vTh mP4 h01 hwfP4 hExt24 => ⟨fun h1 hvTh _ hmP4 => ?_, fun h0 hmP4 => ?_⟩⟩
  · subst h1; unfold ArbBinRest at hmP4; rw [hse] at hmP4
    simp only [hz1, hz2, hawNe, ↓reduceIte] at hmP4
    exact (hK 1#64 stP4 vTh mP4 h01 hwfP4 hExt24).1 rfl (fun x y hx hy => hvTh x y hx hy trivial)
      (by framecalc using hmP4)
  · subst h0; unfold ArbBinRest at hmP4; rw [hse] at hmP4
    simp only [hz1, hz2, hawNe, ↓reduceIte] at hmP4
    exact (hK 0#64 stP4 vTh mP4 h01 hwfP4 hExt24).2 rfl (by framecalc using hmP4)

private theorem ca_rou_exp_step {Γ : Env} {arbPtr poolPtr s0 resPtr zargPtr : BitVec 64}
    {c0 u3 : Nat} {stP4 : PoolState} {vZ : AcbVal} {dE0 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mP5 : Mem 64} {wpBv : BitVec 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hAcbExp : Γ.Has "acb_exp" acbExpFullSpec) (hwfP4 : stP4.Wf) (hwpLe : wpBv.toNat ≤ 2 ^ 27)
    (hmP5 : (ArbCtxPtrs arbPtr poolPtr stP4 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
      WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ AcbAt stP4 zargPtr vZ ⋆ R) mP5)
    (hK : ∀ (rc : BitVec 64) (stP6 : PoolState) (vEnc : AcbVal) (mP6 : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → stP6.Wf → stP4.Extends stP6 →
      (rc = 1#64 → (∀ w, vZ.contains w → vEnc.contains (cComplexExp w)) →
        (∀ k, dE0 k ↔ inRange (resPtr + 24#64) 80 k) →
        (ArbCtxPtrs arbPtr poolPtr stP6 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
         AcbAt stP6 (resPtr + 24#64) vEnc ⋆ AcbAt stP6 zargPtr vZ ⋆ R) mP6 →
        wp Γ Q X (k (1#64, ())) mP6) ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr stP6 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
         WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ AcbAt stP6 zargPtr vZ ⋆ R) mP6 →
        wp Γ Q X (k (0#64, ())) mP6)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "acb_exp"
      (Arg.var arbPtr, Arg.var (resPtr + 24#64), Arg.var zargPtr, Arg.var wpBv, ()) k) mP5 := by
  obtain ⟨hdE0, hflat⟩ := q_withDom_acbSlot_dom (by framecalc using hmP5 :
    (WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ _) mP5)
  obtain ⟨hc5, hs5, hfit5, hAcb5⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hflat :
    (ArbCtxPtrs arbPtr poolPtr stP4 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ _) mP5)
  refine wp_call_spec hAcbExp ?_; dsimp only [vals, Arg.val]
  refine ⟨hwpLe, Or.inl ⟨poolPtr, s0 + BitVec.ofNat 64 u3, c0 - u3, stP4, vZ, R,
    hwfP4, hc5, hs5, hfit5, by framecalc using hAcb5,
    fun rc stP6 vEnc mP6 h01 hwfP6 hExt46 => ⟨fun h1 hvEnc hmP6 => ?_, fun h0 hmP6 => ?_⟩⟩⟩
  · subst h1
    have hArb6 := acbCtxPtrs_to_arbCtx hc5 hs5 hfit5 (by framecalc using hmP6 :
      (AcbCtxPtrs arbPtr poolPtr stP6 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ _) mP6)
    exact (hK 1#64 stP6 vEnc mP6 h01 hwfP6 hExt46).1 rfl (fun w hw => hvEnc w hw trivial) hdE0
      (by framecalc using hArb6)
  · subst h0
    have hArb6 := acbCtxPtrs_to_arbCtx hc5 hs5 hfit5 (by framecalc using hmP6 :
      (AcbCtxPtrs arbPtr poolPtr stP6 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ _) mP6)
    have hE6 := q_acbSlot_to_withDom hdE0 (by framecalc using hArb6 :
      (AcbSlot (resPtr + 24#64) ⋆ _) mP6)
    exact (hK 0#64 stP6 vEnc mP6 h01 hwfP6 hExt46).2 rfl (by framecalc using hE6)

private theorem ca_rou_drop_post_exp {stA stB : PoolState} {awPtr zargPtr fracPtr : BitVec 64}
    {v1 v2 : ArbVal} {vz : AcbVal} {qRat : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbAt stA awPtr v1 ⋆ ArbAt stA (awPtr + 40#64) v2 ⋆
      AcbAt stB zargPtr vz ⋆ BigRat.AtRat stA fracPtr qRat ⋆ R) m) :
    (ArbSlot awPtr ⋆ ArbSlot (awPtr + 40#64) ⋆ AcbSlot zargPtr ⋆ BigRat.Slot fracPtr ⋆ R) m := by
  have h1 := q_arbAt_to_slot_sep (by framecalc using hm : (ArbAt stA awPtr v1 ⋆ _) m)
  have h2 := q_arbAt_to_slot_sep (by framecalc using h1 : (ArbAt stA (awPtr + 40#64) v2 ⋆ _) m)
  have h3 := q_acbAt_to_slot_sep (by framecalc using h2 : (AcbAt stB zargPtr vz ⋆ _) m)
  have h4 := sep_mono (P' := BigRat.Slot fracPtr) (fun _ h => q_bigRatAtRat_to_slot h)
    (by framecalc using h3 : (BigRat.AtRat stA fracPtr qRat ⋆ _) m)
  framecalc using h4

private theorem ca_rou_acb_zero_step {Γ : Env} {arbPtr poolPtr s0 zargPtr : BitVec 64}
    {c0 u3 : Nat} {stP7 : PoolState} {vD : AcbVal} {R : Mem 64 → Prop} {mP7 : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hAcbZero : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec) (hwfP7 : stP7.Wf)
    (hmP7 : (ArbCtxPtrs arbPtr poolPtr stP7 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
      AcbAt stP7 (zargPtr + 80#64) vD ⋆ R) mP7)
    (hK : ∀ rcZ : BitVec 64, (rcZ = 0#64 → ¬ vD.contains (0, 0)) →
      (ArbCtxPtrs arbPtr poolPtr stP7 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
        AcbSlot (zargPtr + 80#64) ⋆ R) mP7 → wp Γ Q X (k (rcZ, ())) mP7) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "acb_contains_zero"
      (Arg.var poolPtr, Arg.var (zargPtr + 80#64), ()) k) mP7 := by
  obtain ⟨hc7, hs7, hfit7, hAcb7⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hmP7 :
    (ArbCtxPtrs arbPtr poolPtr stP7 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ _) mP7)
  unfold AcbCtxPtrs at hAcb7
  refine wp_call_spec hAcbZero ?_; dsimp only [vals, Arg.val]
  refine ⟨stP7, vD, _, hwfP7, by framecalc using hAcb7, fun rcZ _ hZ0 => ?_⟩
  have hArb7 := acbCtxPtrs_to_arbCtx hc7 hs7 hfit7 (by unfold AcbCtxPtrs; framecalc using hAcb7 :
    (AcbCtxPtrs arbPtr poolPtr stP7 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ _) mP7)
  have hZ1S := q_acbAt_to_slot_sep (by framecalc using hArb7 :
    (AcbAt stP7 (zargPtr + 80#64) vD ⋆ _) mP7)
  exact hK rcZ hZ0 (by framecalc using hZ1S)

private theorem ca_rou_pi_step {Γ : Env} {arbPtr poolPtr s0 resPtr awPtr fracPtr : BitVec 64}
    {c0 u3 alloc1 : Nat} {stL : PoolState} {Phi : FmpzPoly} {qRat : Rat}
    {dP1 : BitVec 64 → Prop} {R : Mem 64 → Prop} {mL : Mem 64} {wpBv : BitVec 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hPi : Γ.Has "arb_const_pi" arbConstPiFullSpec) (hwfL : stL.Wf) (hwpLe : wpBv.toNat ≤ 2 ^ 27)
    (hmL : (ArbCtxPtrs arbPtr poolPtr stL (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ ArbSlot awPtr ⋆
      BigRat.AtRat stL fracPtr qRat ⋆ WithDom (FmpzPolyAtCap stL resPtr Phi alloc1) dP1 ⋆ R) mL)
    (hK : ∀ (rc : BitVec 64) (stP1 : PoolState) (vPi : ArbVal) (mP1 : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → stP1.Wf → stL.Extends stP1 →
      (rc = 1#64 → vPi.contains cPi →
        (ArbCtxPtrs arbPtr poolPtr stP1 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ ArbAt stP1 awPtr vPi ⋆
         BigRat.AtRat stP1 fracPtr qRat ⋆
         WithDom (FmpzPolyAtCap stP1 resPtr Phi alloc1) dP1 ⋆ R) mP1 →
        wp Γ Q X (k (1#64, ())) mP1) ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr stP1 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ ArbSlot awPtr ⋆
         BigRat.Slot fracPtr ⋆ WithDom (FmpzPolyAtCap stP1 resPtr Phi alloc1) dP1 ⋆ R) mP1 →
        wp Γ Q X (k (0#64, ())) mP1)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_const_pi"
      (Arg.var arbPtr, Arg.var awPtr, Arg.var wpBv, ()) k) mL := by
  refine wp_call_spec hPi ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0 + BitVec.ofNat 64 u3, stL, c0 - u3, _, hwfL, hwpLe, by framecalc using hmL,
    fun rc stP1 vPi mP1 h01 hwfP1 hExtLP1 => ⟨fun h1 hvPi hmP1 => ?_, fun h0 hmP1 => ?_⟩⟩
  · subst h1
    have hP1 := sep_mono (P' := WithDom (FmpzPolyAtCap stP1 resPtr Phi alloc1) dP1)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtLP1 h)
      (by framecalc using hmP1 : (WithDom (FmpzPolyAtCap stL resPtr Phi alloc1) dP1 ⋆ _) mP1)
    have hF1 := sep_mono (P' := BigRat.AtRat stP1 fracPtr qRat)
      (fun _ h => BigRat.AtRat.mono hExtLP1 h)
      (by framecalc using hP1 : (BigRat.AtRat stL fracPtr qRat ⋆ _) mP1)
    exact (hK 1#64 stP1 vPi mP1 h01 hwfP1 hExtLP1).1 rfl hvPi (by framecalc using hF1)
  · subst h0
    have hP1 := sep_mono (P' := WithDom (FmpzPolyAtCap stP1 resPtr Phi alloc1) dP1)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtLP1 h)
      (by framecalc using hmP1 : (WithDom (FmpzPolyAtCap stL resPtr Phi alloc1) dP1 ⋆ _) mP1)
    have hF1 := sep_mono (P' := BigRat.Slot fracPtr) (fun _ h => q_bigRatAtRat_to_slot h)
      (by framecalc using hP1 : (BigRat.AtRat stL fracPtr qRat ⋆ _) mP1)
    exact (hK 0#64 stP1 vPi mP1 h01 hwfP1 hExtLP1).2 rfl (by framecalc using hF1)

private theorem ca_rou_fmpq_step {Γ : Env} {arbPtr poolPtr s0 resPtr awPtr fracPtr : BitVec 64}
    {c0 u3 alloc1 : Nat} {stP1 : PoolState} {Phi : FmpzPoly} {vPi : ArbVal} {qRat : Rat}
    {dP1 : BitVec 64 → Prop} {R : Mem 64 → Prop} {mP1 : Mem 64} {wpArg : Arg Val i64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hArbFmpq : Γ.Has "arb_set_fmpq" arbSetFmpqFullSpec) (hwfP1 : stP1.Wf)
    (hmP1 : (ArbCtxPtrs arbPtr poolPtr stP1 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
      ArbAt stP1 awPtr vPi ⋆ ArbSlot (awPtr + 40#64) ⋆ BigRat.AtRat stP1 fracPtr qRat ⋆
      WithDom (FmpzPolyAtCap stP1 resPtr Phi alloc1) dP1 ⋆ R) mP1)
    (hK : ∀ (rc : BitVec 64) (stP2 : PoolState) (vFq : ArbVal) (mP2 : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → stP2.Wf → stP1.Extends stP2 →
      (rc = 1#64 → vFq.contains (CReal.ofRat qRat) →
        (ArbCtxPtrs arbPtr poolPtr stP2 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
         ArbAt stP2 awPtr vPi ⋆ ArbAt stP2 (awPtr + 40#64) vFq ⋆ BigRat.AtRat stP2 fracPtr qRat ⋆
         WithDom (FmpzPolyAtCap stP2 resPtr Phi alloc1) dP1 ⋆ R) mP2 →
        wp Γ Q X (k (1#64, ())) mP2) ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr stP2 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
         ArbSlot awPtr ⋆ ArbSlot (awPtr + 40#64) ⋆ BigRat.Slot fracPtr ⋆
         WithDom (FmpzPolyAtCap stP2 resPtr Phi alloc1) dP1 ⋆ R) mP2 →
        wp Γ Q X (k (0#64, ())) mP2)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "arb_set_fmpq"
      (Arg.var arbPtr, Arg.var (awPtr + BitVec.signExtend 64 (1 : BitVec 32) * 40#64),
       Arg.var fracPtr, wpArg, ()) k) mP1 := by
  have hse : BitVec.signExtend 64 (1 : BitVec 32) * 40#64 = 40#64 := by decide
  refine wp_call_spec hArbFmpq ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0 + BitVec.ofNat 64 u3, stP1, c0 - u3, qRat, _, hwfP1,
    by rw [hse]; framecalc using hmP1,
    fun rc stP2 vFq mP2 h01 hwfP2 hExt12 => ⟨fun h1 hvFq hmP2 => ?_, fun h0 hmP2 => ?_⟩⟩
  · subst h1; rw [hse] at hmP2
    have hP2 := sep_mono (P' := WithDom (FmpzPolyAtCap stP2 resPtr Phi alloc1) dP1)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt12 h)
      (by framecalc using hmP2 : (WithDom (FmpzPolyAtCap stP1 resPtr Phi alloc1) dP1 ⋆ _) mP2)
    have hPi2 := sep_mono (P' := ArbAt stP2 awPtr vPi) (fun _ h => q_arbAt_mono hExt12 h)
      (by framecalc using hP2 : (ArbAt stP1 awPtr vPi ⋆ _) mP2)
    exact (hK 1#64 stP2 vFq mP2 h01 hwfP2 hExt12).1 rfl hvFq (by framecalc using hPi2)
  · subst h0; rw [hse] at hmP2
    have hP2 := sep_mono (P' := WithDom (FmpzPolyAtCap stP2 resPtr Phi alloc1) dP1)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt12 h)
      (by framecalc using hmP2 : (WithDom (FmpzPolyAtCap stP1 resPtr Phi alloc1) dP1 ⋆ _) mP2)
    have hAwS := q_arbAt_to_slot_sep (by framecalc using hP2 : (ArbAt stP1 awPtr vPi ⋆ _) mP2)
    have hFrS := sep_mono (P' := BigRat.Slot fracPtr) (fun _ h => q_bigRatAtRat_to_slot h)
      (by framecalc using hAwS : (BigRat.AtRat stP2 fracPtr qRat ⋆ _) mP2)
    exact (hK 0#64 stP2 vFq mP2 h01 hwfP2 hExt12).2 rfl (by framecalc using hFrS)

private theorem ca_rou_br_norm_step {Γ : Env} {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr
    awPtr zargPtr fracPtr : BitVec 64} {c0 u3 alloc1 : Nat} {st1 st3 : PoolState}
    {ar1 : ArenaState} {Phi : FmpzPoly} {prN qrN : Nat} {z0 : CComplex}
    {dP1 dE0 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m3 : Mem 64} {hp hq : BitVec 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hwf3 : st3.Wf) (hExt13 : st1.Extends st3) (hqrGe1 : 1 ≤ qrN) (hcop : Nat.gcd prN qrN = 1)
    (hu3Val : u3 = 256) (hawEq : awPtr = s0) (hzS : zargPtr = s0 + 80#64)
    (hfS : fracPtr = s0 + 240#64)
    (hhpD : BigInt.Denotes st3 hp (prN : Int)) (hhqD : BigInt.Denotes st3 hq (qrN : Int))
    (hm3 : (ArbCtxPtrs arbPtr poolPtr st3 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
      region s0 u3 ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆
      WithDom (FmpzPolyAtCap st3 resPtr Phi alloc1) dP1 ⋆
      WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ R) m3)
    (hK : ∀ (rcB : BitVec 64) (st4 : PoolState) (m4 : Mem 64),
      (rcB = 0#64 ∨ rcB = 1#64) → st4.Wf → st3.Extends st4 →
      (rcB = 1#64 →
        CaRouLoopMem ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr awPtr zargPtr fracPtr
          c0 u3 alloc1 ar1 Phi ((prN : Rat) / (qrN : Rat)) dP1 dE0 R st4 m4 →
        wp Γ Q X (k (1#64, ())) m4) ∧
      (rcB = 0#64 →
        CaRouOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr c0 u3 alloc1 st1 ar1
          Phi z0 dP1 dE0 R 0#64 m4 →
        wp Γ Q X (k (0#64, ())) m4)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_normalize"
      (Arg.var poolPtr, Arg.var fracPtr, Arg.var hp, Arg.var hq, ()) k) m3 := by
  have hcarve := ca_rou_carve_256 hu3Val hawEq hzS hfS
    (by framecalc using hm3 : (region s0 u3 ⋆ _) m3)
  obtain ⟨hc3', hs3', hfit3', hAcb3⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hcarve :
    (ArbCtxPtrs arbPtr poolPtr st3 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ _) m3)
  unfold AcbCtxPtrs at hAcb3
  refine wp_call_spec hBrNorm ?_; dsimp only [vals, Arg.val]
  refine ⟨st3, (prN : Int), (qrN : Int), _, hwf3, hhpD, hhqD, by framecalc using hAcb3,
    fun rcB st4 m4 h01 hwf4 hExt34 => ⟨fun h1B hqrNeI hm4 => ?_, fun h0B hm4 => ?_⟩⟩
  · subst h1B
    have hP4 := sep_mono (P' := WithDom (FmpzPolyAtCap st4 resPtr Phi alloc1) dP1)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt34 h)
      (by framecalc using hm4 : (WithDom (FmpzPolyAtCap st3 resPtr Phi alloc1) dP1 ⋆ _) m4)
    have hAtR : BigRat.At st4 fracPtr (BigRat.mkNorm (prN : Int) (qrN : Int) hqrNeI) =
        BigRat.AtRat st4 fracPtr ((prN : Rat) / (qrN : Rat)) := by
      unfold BigRat.AtRat; rw [q_bigRat_mkNorm_coprime hqrGe1 hcop hqrNeI]
    rw [hAtR] at hP4
    have hmLoop0 := acbCtxPtrs_to_arbCtx hc3' hs3' hfit3'
      (by unfold AcbCtxPtrs; framecalc using hP4 :
        (AcbCtxPtrs arbPtr poolPtr st4 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ _) m4)
    exact (hK 1#64 st4 m4 h01 hwf4 hExt34).1 rfl (by unfold CaRouLoopMem; framecalc using hmLoop0)
  · subst h0B
    have hP4 := sep_mono (P' := WithDom (FmpzPolyAtCap st4 resPtr Phi alloc1) dP1)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt34 h)
      (by framecalc using hm4 : (WithDom (FmpzPolyAtCap st3 resPtr Phi alloc1) dP1 ⋆ _) m4)
    have hmArb4 := acbCtxPtrs_to_arbCtx hc3' hs3' hfit3'
      (by unfold AcbCtxPtrs; framecalc using hP4 :
        (AcbCtxPtrs arbPtr poolPtr st4 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ _) m4)
    exact (hK 0#64 st4 m4 h01 hwf4 hExt34).2 rfl
      (ca_rou_fail_of_slots hu3Val hawEq hzS hfS hwf4 (PoolState.Extends.trans hExt13 hExt34)
        (by framecalc using hmArb4))

private theorem ca_rou_eval_deriv_step {Γ : Env} {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr
    awPtr zargPtr fracPtr : BitVec 64} {c0 u3 alloc1 : Nat} {st1 stP4 stP6 : PoolState}
    {ar1 : ArenaState} {Phi : FmpzPoly} {v2Pi vFq : ArbVal} {vZ vEnc : AcbVal}
    {qRat : Rat} {z0 : CComplex} {dP1 dE0 : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {mP6 : Mem 64} {wpArg : Arg Val i64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hEvalD : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    (hwfP6 : stP6.Wf) (hExt16 : st1.Extends stP6)
    (hu3Val : u3 = 256) (hawEq : awPtr = s0) (hzS : zargPtr = s0 + 80#64)
    (hfS : fracPtr = s0 + 240#64) (hdE0 : ∀ j, dE0 j ↔ inRange (resPtr + 24#64) 80 j)
    (hmP6 : (ArbCtxPtrs arbPtr poolPtr stP6 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
      AcbSlot (zargPtr + 80#64) ⋆ WithDom (FmpzPolyAtCap stP6 resPtr Phi alloc1) dP1 ⋆
      AcbAt stP6 (resPtr + 24#64) vEnc ⋆ ArbAt stP4 awPtr v2Pi ⋆
      ArbAt stP4 (awPtr + 40#64) vFq ⋆ AcbAt stP6 zargPtr vZ ⋆
      BigRat.AtRat stP4 fracPtr qRat ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      FlintArenaAt arenaPtr ar1 ⋆ R) mP6)
    (hK : ∀ (rcD : BitVec 64) (stP7 : PoolState) (vD : AcbVal) (mP7 : Mem 64),
      (rcD = 0#64 ∨ rcD = 1#64) → stP7.Wf → stP6.Extends stP7 →
      (rcD = 1#64 → (∀ u, vEnc.contains u → vD.contains (evalZPolyC (zPolyDeriv Phi) u)) →
        (ArbCtxPtrs arbPtr poolPtr stP7 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
         AcbAt stP7 (zargPtr + 80#64) vD ⋆ WithDom (FmpzPolyAtCap stP7 resPtr Phi alloc1) dP1 ⋆
         AcbAt stP7 (resPtr + 24#64) vEnc ⋆ ArbAt stP4 awPtr v2Pi ⋆
         ArbAt stP4 (awPtr + 40#64) vFq ⋆ AcbAt stP6 zargPtr vZ ⋆
         BigRat.AtRat stP4 fracPtr qRat ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
         cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
         FlintArenaAt arenaPtr ar1 ⋆ R) mP7 → wp Γ Q X (k (1#64, ())) mP7) ∧
      (rcD = 0#64 →
        CaRouOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr c0 u3 alloc1 st1 ar1
          Phi z0 dP1 dE0 R 0#64 mP7 →
        wp Γ Q X (k (0#64, ())) mP7)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "qqbar_eval_poly_deriv_acb"
      (Arg.var arbPtr, Arg.var (zargPtr + BitVec.signExtend 64 (1 : BitVec 32) * 80#64),
       Arg.var resPtr, Arg.var (resPtr + 24#64), wpArg, ()) k) mP6 := by
  have hse8 : BitVec.signExtend 64 (1 : BitVec 32) * 80#64 = 80#64 := by decide
  refine wp_call_spec hEvalD ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0 + BitVec.ofNat 64 u3, c0 - u3, stP6, Phi, alloc1, dP1, vEnc, _,
    hwfP6, by rw [hse8]; framecalc using hmP6,
    fun rcD stP7 vD mP7 h01 hwfP7 hExt67 => ⟨fun h1D hvD hmP7 => ?_, fun h0D hmP7 => ?_⟩⟩
  · subst h1D; rw [hse8] at hmP7
    exact (hK 1#64 stP7 vD mP7 h01 hwfP7 hExt67).1 rfl hvD (by framecalc using hmP7)
  · subst h0D; rw [hse8] at hmP7
    have hDrop := ca_rou_drop_post_exp (zargPtr := zargPtr) (m := mP7) (by framecalc using hmP7)
    have hES := q_acbAt_to_slot_sep (by framecalc using hDrop :
      (AcbAt stP7 (resPtr + 24#64) vEnc ⋆ _) mP7)
    have hE7 := q_acbSlot_to_withDom hdE0 (by framecalc using hES :
      (AcbSlot (resPtr + 24#64) ⋆ _) mP7)
    exact (hK 0#64 stP7 vD mP7 h01 hwfP7 hExt67).2 rfl
      (ca_rou_fail_of_slots hu3Val hawEq hzS hfS hwfP7 (PoolState.Extends.trans hExt16 hExt67)
        (by framecalc using hE7))

private theorem ca_rou_loop_cert {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr awPtr zargPtr
    fracPtr : BitVec 64} {c0 u3 alloc1 : Nat} {st1 stP4 stP6 stP7 : PoolState} {ar1 : ArenaState}
    {Phi : FmpzPoly} {v2Pi vFq : ArbVal} {vZ vEnc vD : AcbVal} {qRat : Rat} {z0 : CComplex}
    {dP1 dE0 : BitVec 64 → Prop} {R : Mem 64 → Prop} {mP7 : Mem 64}
    (hu3 : u3 = 256) (haw : awPtr = s0) (hz : zargPtr = s0 + 80#64) (hf : fracPtr = s0 + 240#64)
    (hwfP7 : stP7.Wf) (hExt17 : st1.Extends stP7) (hz0Root : evalZPolyC Phi z0 = (0, 0))
    (hConZ0 : vEnc.contains z0)
    (hvD : ∀ u, vEnc.contains u → vD.contains (evalZPolyC (zPolyDeriv Phi) u))
    (hZ0 : ¬ vD.contains (0, 0)) (hdE0 : ∀ j, dE0 j ↔ inRange (resPtr + 24#64) 80 j)
    (hm : (ArbCtxPtrs arbPtr poolPtr stP7 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
      AcbSlot (zargPtr + 80#64) ⋆ WithDom (FmpzPolyAtCap stP7 resPtr Phi alloc1) dP1 ⋆
      AcbAt stP7 (resPtr + 24#64) vEnc ⋆ ArbAt stP4 awPtr v2Pi ⋆
      ArbAt stP4 (awPtr + 40#64) vFq ⋆ AcbAt stP6 zargPtr vZ ⋆ BigRat.AtRat stP4 fracPtr qRat ⋆
      cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ R) mP7) :
    CaRouOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr c0 u3 alloc1 st1 ar1 Phi z0
      dP1 dE0 R 1#64 mP7 := by
  have hDrop := ca_rou_drop_post_exp (zargPtr := zargPtr) (m := mP7) (by framecalc using hm)
  have hreg := ca_rou_rejoin_256 (m := mP7) hu3 haw hz hf (by framecalc using hDrop)
  have hE := q_acbAt_to_withDom hdE0 (by framecalc using hreg :
    (AcbAt stP7 (resPtr + 24#64) vEnc ⋆ _) mP7)
  have hUniq : ∀ w : CComplex, vEnc.contains w → evalZPolyC Phi w = (0, 0) → w = z0 :=
    fun w hw hwr => by
      rw [evalZPolyC_eq_evalZPolyComplex] at hwr
      exact qqbar_unique_root_of_any_deriv_encl
        (fun u hu => by rw [← evalZPolyC_eq_evalZPolyComplex]; exact hvD u hu)
        hZ0 w z0 hw hConZ0 hwr (by rw [← evalZPolyC_eq_evalZPolyComplex]; exact hz0Root)
  exact ⟨stP7, Or.inr rfl, hwfP7, hExt17, fun _ => ⟨vEnc, hConZ0, hUniq, by framecalc using hE⟩,
    fun h => absurd h (by decide)⟩

private theorem ca_rou_loop_cont {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr awPtr zargPtr
    fracPtr : BitVec 64} {c0 u3 alloc1 : Nat} {stP4 stP6 stP7 : PoolState} {ar1 : ArenaState}
    {Phi : FmpzPoly} {v2Pi vFq : ArbVal} {vZ vEnc : AcbVal} {qRat : Rat}
    {dP1 dE0 : BitVec 64 → Prop} {R : Mem 64 → Prop} {mP7 : Mem 64}
    (hExt47 : stP4.Extends stP7) (hdE0 : ∀ j, dE0 j ↔ inRange (resPtr + 24#64) 80 j)
    (hm : (ArbCtxPtrs arbPtr poolPtr stP7 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
      AcbSlot (zargPtr + 80#64) ⋆ WithDom (FmpzPolyAtCap stP7 resPtr Phi alloc1) dP1 ⋆
      AcbAt stP7 (resPtr + 24#64) vEnc ⋆ ArbAt stP4 awPtr v2Pi ⋆
      ArbAt stP4 (awPtr + 40#64) vFq ⋆ AcbAt stP6 zargPtr vZ ⋆ BigRat.AtRat stP4 fracPtr qRat ⋆
      cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ R) mP7) :
    CaRouLoopMem ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr awPtr zargPtr fracPtr
      c0 u3 alloc1 ar1 Phi qRat dP1 dE0 R stP7 mP7 := by
  have h1 := q_arbAt_to_slot_sep (by framecalc using hm : (ArbAt stP4 awPtr v2Pi ⋆ _) mP7)
  have h2 := q_arbAt_to_slot_sep (by framecalc using h1 : (ArbAt stP4 (awPtr + 40#64) vFq ⋆ _) mP7)
  have h3 := q_acbAt_to_slot_sep (by framecalc using h2 : (AcbAt stP6 zargPtr vZ ⋆ _) mP7)
  have h4 := q_acbAt_to_slot_sep (by framecalc using h3 :
    (AcbAt stP7 (resPtr + 24#64) vEnc ⋆ _) mP7)
  have h5 := q_acbSlot_to_withDom hdE0 (by framecalc using h4 : (AcbSlot (resPtr + 24#64) ⋆ _) mP7)
  have h6 := sep_mono (P' := BigRat.AtRat stP7 fracPtr qRat) (fun _ h => BigRat.AtRat.mono hExt47 h)
    (by framecalc using h5 : (BigRat.AtRat stP4 fracPtr qRat ⋆ _) mP7)
  unfold CaRouLoopMem; framecalc using h6

private theorem ca_rou_loop_fail_m {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr awPtr zargPtr
    fracPtr : BitVec 64} {c0 u3 alloc1 : Nat} {st1 stP2 stP4 : PoolState} {ar1 : ArenaState}
    {Phi : FmpzPoly} {v2Pi vFq : ArbVal} {qRat : Rat} {z0 : CComplex}
    {dP1 dE0 : BitVec 64 → Prop} {R : Mem 64 → Prop} {mP4 : Mem 64}
    (hu3 : u3 = 256) (haw : awPtr = s0) (hz : zargPtr = s0 + 80#64) (hf : fracPtr = s0 + 240#64)
    (hwfP4 : stP4.Wf) (hExt14 : st1.Extends stP4) (hExt24 : stP2.Extends stP4)
    (hm : (ArbCtxPtrs arbPtr poolPtr stP4 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
      ArbSlot (zargPtr + 40#64) ⋆ ArbAt stP4 awPtr v2Pi ⋆ ArbAt stP4 (awPtr + 40#64) vFq ⋆
      ArbSlot zargPtr ⋆ AcbSlot (zargPtr + 80#64) ⋆ BigRat.AtRat stP2 fracPtr qRat ⋆
      WithDom (FmpzPolyAtCap stP2 resPtr Phi alloc1) dP1 ⋆ WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆
      cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ R) mP4) :
    CaRouOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr c0 u3 alloc1 st1 ar1 Phi z0
      dP1 dE0 R 0#64 mP4 := by
  have hP := sep_mono (P' := WithDom (FmpzPolyAtCap stP4 resPtr Phi alloc1) dP1)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt24 h)
    (by framecalc using hm : (WithDom (FmpzPolyAtCap stP2 resPtr Phi alloc1) dP1 ⋆ _) mP4)
  have h1 := q_arbAt_to_slot_sep (by framecalc using hP : (ArbAt stP4 awPtr v2Pi ⋆ _) mP4)
  have h2 := q_arbAt_to_slot_sep (by framecalc using h1 : (ArbAt stP4 (awPtr + 40#64) vFq ⋆ _) mP4)
  have h3 := q_acbSlot_pack (by framecalc using h2 :
    (ArbSlot zargPtr ⋆ ArbSlot (zargPtr + 40#64) ⋆ _) mP4)
  have h4 := sep_mono (P' := BigRat.Slot fracPtr) (fun _ h => q_bigRatAtRat_to_slot h)
    (by framecalc using h3 : (BigRat.AtRat stP2 fracPtr qRat ⋆ _) mP4)
  exact ca_rou_fail_of_slots hu3 haw hz hf hwfP4 hExt14 (by framecalc using h4)

private theorem ca_rou_cyc_step {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr : BitVec 64}
    {c0 : Nat} {st : PoolState} {ar : ArenaState} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} {qrArg : Arg Val i64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hCyc : Γ.Has "fmpz_poly_cyclotomic" fmpzPolyCyclotomicPtrsSpec)
    (hwfSt : st.Wf) (hwfAr : ar.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      WithDom (QqbarSlot resPtr) dRes ⋆ R) m)
    (hK : ∀ (rcC : BitVec 64) (st1 : PoolState) (ar1 : ArenaState) (alloc1 : Nat)
      (dP1 dE0 : BitVec 64 → Prop) (m1 : Mem 64),
      (rcC = 0#64 ∨ rcC = 1#64) → st1.Wf → st.Extends st1 → ar1.Wf → ar.Extends ar1 →
      c0 < 2 ^ 58 → 0 < s0.toNat → s0.toNat + c0 < 2 ^ 64 →
      (rcC = 1#64 → ∀ Phi : FmpzPoly, IsCyclotomic qrArg.val.toNat Phi →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar1 s0 c0 ⋆
         WithDom (FmpzPolyAtCap st1 resPtr Phi alloc1) dP1 ⋆
         WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ R) m1 → wp Γ Q X (k (1#64, ())) m1) ∧
      (rcC = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar1 s0 c0 ⋆
         WithDom (QqbarSlot resPtr) (fun j => dP1 j ∨ dE0 j) ⋆ R) m1 →
        wp Γ Q X (k (0#64, ())) m1)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_cyclotomic"
      (Arg.var polyPtr, Arg.var resPtr, qrArg, ()) k) m := by
  obtain ⟨alloc0, dP0, dE0, _hdRes0, hmS0⟩ := qqbarSlot_withDom_unpack (by framecalc using hm :
    (WithDom (QqbarSlot resPtr) dRes ⋆ _) m)
  obtain ⟨hc0, hs0, hfit, hmPoly⟩ := qqbarCtxPtrs_to_polyCtx (by framecalc using hmS0 :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  refine wp_call_spec hCyc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, alloc0, dP0, _, hwfSt, hwfAr, by framecalc using hmPoly,
    fun rcC st1 ar1 alloc1 dP1 m1 h01 hwf1 hExt1 hwfAr1 hExtAr1 _ _ =>
      ⟨fun h1 Phi hCycPhi hm1 => ?_, fun h0 hm1 => ?_⟩⟩
  · subst h1
    have hmCtx1 := qqbarCtxPtrs_of_polyCtx hc0 hs0 hfit (by framecalc using hm1 :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st1 ar1 ⋆
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) s0 ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆
         region s0 c0 ⋆ _)) m1)
    exact (hK 1#64 st1 ar1 alloc1 dP1 dE0 m1 h01 hwf1 hExt1 hwfAr1 hExtAr1 hc0 hs0 hfit).1
      rfl Phi hCycPhi (by framecalc using hmCtx1)
  · subst h0
    have hmCtx1 := qqbarCtxPtrs_of_polyCtx hc0 hs0 hfit (by framecalc using hm1 :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st1 ar1 ⋆
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) s0 ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆
         region s0 c0 ⋆ _)) m1)
    have hQslot := qqbarSlot_withDom_pack (by framecalc using hmCtx1 :
      (WithDom (FmpzPolySlotCap resPtr alloc1) dP1 ⋆ WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ _) m1)
    exact (hK 0#64 st1 ar1 alloc1 dP1 dE0 m1 h01 hwf1 hExt1 hwfAr1 hExtAr1 hc0 hs0 hfit).2
      rfl (by framecalc using hQslot)

private theorem ca_rou_gcd_div_props (hT : QqbarTrigLaws) {pBv qBv up : BitVec 64}
    (hqPos : qBv.toNat > 0) (hupLt : up.toNat < qBv.toNat)
    (hmodUp : ∃ k : Int, pBv.toInt = k * (qBv.toNat : Int) + (up.toNat : Int)) :
    BitVec.ofNat 64 (Nat.gcd up.toNat qBv.toNat) ≠ 0#64 ∧
    (up / BitVec.ofNat 64 (Nat.gcd up.toNat qBv.toNat)).toNat <
      (qBv / BitVec.ofNat 64 (Nat.gcd up.toNat qBv.toNat)).toNat ∧
    Nat.gcd (up / BitVec.ofNat 64 (Nat.gcd up.toNat qBv.toNat)).toNat
      (qBv / BitVec.ofNat 64 (Nat.gcd up.toNat qBv.toNat)).toNat = 1 ∧
    ((qBv / BitVec.ofNat 64 (Nat.gcd up.toNat qBv.toNat)).toNat ≠ 1 →
      2 ≤ (qBv / BitVec.ofNat 64 (Nat.gcd up.toNat qBv.toNat)).toNat ∧
      1 ≤ (up / BitVec.ofNat 64 (Nat.gcd up.toNat qBv.toNat)).toNat) ∧
    caComplexExp (0, CReal.ofRat (2 * (pBv.toInt : Rat) / (qBv.toNat : Rat)) * cPi) =
      cComplexExp (0, CReal.ofRat 2 * cPi *
        CReal.ofRat (((up / BitVec.ofNat 64 (Nat.gcd up.toNat qBv.toNat)).toNat : Rat) /
          ((qBv / BitVec.ofNat 64 (Nat.gcd up.toNat qBv.toNat)).toNat : Rat))) := by
  obtain ⟨hg1, hgLe, hmulQ, hprLt, hcop, hqr2⟩ := q_root_of_unity_gcd_props hqPos hupLt
  let gNat := Nat.gcd up.toNat qBv.toNat
  have hgNat : (BitVec.ofNat 64 gNat).toNat = gNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hgNe0 : BitVec.ofNat 64 gNat ≠ 0#64 := fun h0 => by
    have := congrArg BitVec.toNat h0; rw [hgNat] at this; simp at this; omega
  let prBv := up / BitVec.ofNat 64 gNat
  let qrBv := qBv / BitVec.ofNat 64 gNat
  have hprN : prBv.toNat = up.toNat / gNat := by rw [BitVec.toNat_udiv, hgNat]
  have hqrN : qrBv.toNat = qBv.toNat / gNat := by rw [BitVec.toNat_udiv, hgNat]
  have hmulU : prBv.toNat * gNat = up.toNat := by
    rw [hprN]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left up.toNat qBv.toNat)
  have hqrMulG : qrBv.toNat * gNat = qBv.toNat := by rw [hqrN]; exact hmulQ
  refine ⟨hgNe0,
    by change prBv.toNat < qrBv.toNat; rw [hprN, hqrN]; exact hprLt,
    by change Nat.gcd prBv.toNat qrBv.toNat = 1; rw [hprN, hqrN]; exact hcop,
    fun hne => ?_, q_caComplexExp_eq_reduced hT hqPos hg1 hmulU hqrMulG hmodUp⟩
  change qrBv.toNat ≠ 1 at hne
  obtain ⟨h1, h2⟩ := hqr2 (by rw [← hqrN]; exact hne)
  rw [← hqrN] at h1; rw [← hprN] at h2; exact ⟨h1, h2⟩

private theorem ca_rou_slot_fail {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr : BitVec 64}
    {c0 : Nat} {st st' : PoolState} {ar ar' : ArenaState} {zTarget : CComplex}
    {dRes' : BitVec 64 → Prop} {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post [i64]}
    (hwf' : st'.Wf) (hExt' : st.Extends st') (hwfAr' : ar'.Wf) (hExtAr' : ar.Extends ar')
    (hm' : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
      WithDom (QqbarSlot resPtr) dRes' ⋆ R) m')
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (P : FmpzPoly) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → (CaQqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 c0 st' ar' ⋆
        CaDeps.QqbarQSepAt st' resPtr P zTarget ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaQqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 c0 st' ar' ⋆
        QqbarSlot resPtr ⋆ R) m' → Q (0#64, ()) m')) :
    Q (0#64, ()) m' := by
  have hsl := withDom_elim (by framecalc using hm' : (WithDom _ dRes' ⋆ _) m')
  exact (hQ 0#64 st' ar' [] m' (Or.inl rfl) ⟨hwf', hExt', hwfAr', hExtAr'⟩).2 rfl (by
    rw [caQqbarCtxPtrs_eq]; framecalc using hsl)

private theorem ca_rou_one_pre {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr : BitVec 64}
    {c0 prN qrN : Nat} {st : PoolState} {ar : ArenaState} {zTarget : CComplex}
    {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} {Q Q' : Post [i64]} {X : XPost}
    (hT : QqbarTrigLaws) (hprLt : prN < qrN) (hqrEq1 : qrN = 1)
    (hzRed : zTarget =
      cComplexExp (0, CReal.ofRat 2 * cPi * CReal.ofRat ((prN : Rat) / (qrN : Rat))))
    (hwfSt : st.Wf) (hwfAr : ar.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      WithDom (QqbarSlot resPtr) dRes ⋆ R) m)
    (hK : ∀ rc m', Q (rc, ()) m' → Q' (rc, ()) m')
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (P : FmpzPoly) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → (CaQqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 c0 st' ar' ⋆
        CaDeps.QqbarQSepAt st' resPtr P zTarget ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaQqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 c0 st' ar' ⋆
        QqbarSlot resPtr ⋆ R) m' → Q (0#64, ()) m')) :
    qqbarOneFullSpec (ctxPtr, resPtr, ()) m Q' X := by
  have hprEq0 : prN = 0 := by omega
  have hz1 : (1, 0) = zTarget := by
    rw [hzRed, hprEq0, hqrEq1]; exact (q_cComplexExp_zero_val hT).symm
  exact ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, dRes, R, hwfSt, hwfAr, hm,
    fun rc st' ar' dRes' m' _ hwf' hExt' hwfAr' hExtAr' _ =>
      ⟨fun h1 P hm' => by
        subst h1
        have hiso := withDom_elim (by framecalc using hm' : (WithDom _ dRes' ⋆ _) m')
        have hqsep := sep_mono (P' := CaDeps.QqbarQSepAt st' resPtr P zTarget)
          (fun _ h => by rw [← hz1]; exact qqbarIsoAt_to_qSepAt h) hiso
        exact hK 1#64 m' ((hQ 1#64 st' ar' P m' (Or.inr rfl) ⟨hwf', hExt', hwfAr', hExtAr'⟩).1
          rfl (by rw [caQqbarCtxPtrs_eq]; framecalc using hqsep)),
       fun h0 hm' => by
        subst h0
        exact hK 0#64 m' (ca_rou_slot_fail hwf' hExt' hwfAr' hExtAr' hm' hQ)⟩⟩

private theorem ca_rou_set_neg1_pre {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr v : BitVec 64}
    {c0 prN qrN : Nat} {st : PoolState} {ar : ArenaState} {zTarget : CComplex}
    {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} {Q Q' : Post [i64]} {X : XPost}
    (hT : QqbarTrigLaws) (hprLt : prN < qrN) (hcop : Nat.gcd prN qrN = 1) (hqrEq2 : qrN = 2)
    (hzRed : zTarget =
      cComplexExp (0, CReal.ofRat 2 * cPi * CReal.ofRat ((prN : Rat) / (qrN : Rat))))
    (hv : v.toInt = -1) (hwfSt : st.Wf) (hwfAr : ar.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      WithDom (QqbarSlot resPtr) dRes ⋆ R) m)
    (hK : ∀ rc m', Q (rc, ()) m' → Q' (rc, ()) m')
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (P : FmpzPoly) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → (CaQqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 c0 st' ar' ⋆
        CaDeps.QqbarQSepAt st' resPtr P zTarget ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaQqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 c0 st' ar' ⋆
        QqbarSlot resPtr ⋆ R) m' → Q (0#64, ()) m')) :
    qqbarSetSiFullSpec (ctxPtr, resPtr, v, ()) m Q' X := by
  have hprEq1 : prN = 1 := by
    rw [hqrEq2] at hcop hprLt
    rcases (by omega : prN = 0 ∨ prN = 1) with h0 | h1
    · rw [h0] at hcop; simp at hcop
    · exact h1
  have hzm1 : (-1, 0) = zTarget := by
    rw [hzRed, hprEq1, hqrEq2]; exact (q_cComplexExp_half_val hT).symm
  have hneg1 : (CReal.ofRat (v.toInt : Rat), (0 : CReal)) = (-1, 0) :=
    congrArg (fun x => (x, (0 : CReal))) (by rw [hv, Rat.intCast_neg, CReal.ofRat_neg]; rfl)
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, dRes, R, hwfSt, hwfAr, hm,
    fun rc st' ar' dRes' m' _ hwf' hExt' hwfAr' hExtAr' _ =>
      ⟨fun h1 P hm' => ?_, fun h0 hm' => by
        subst h0; exact hK 0#64 m' (ca_rou_slot_fail hwf' hExt' hwfAr' hExtAr' hm' hQ)⟩⟩
  subst h1; rw [hneg1] at hm'
  have hiso := withDom_elim (by framecalc using hm' : (WithDom _ dRes' ⋆ _) m')
  have hqsep := sep_mono (P' := CaDeps.QqbarQSepAt st' resPtr P zTarget)
    (fun _ h => by rw [← hzm1]; exact qqbarIsoAt_to_qSepAt h) hiso
  exact hK 1#64 m' ((hQ 1#64 st' ar' P m' (Or.inr rfl) ⟨hwf', hExt', hwfAr', hExtAr'⟩).1 rfl (by
    rw [caQqbarCtxPtrs_eq]; framecalc using hqsep))

private theorem ca_rou_pr13 {prN qrN : Nat} (hqrEq4 : qrN = 4) (hprLt : prN < qrN)
    (hcop : Nat.gcd prN qrN = 1) : prN = 1 ∨ prN = 3 := by
  rw [hqrEq4] at hprLt hcop
  rcases (by omega : prN = 0 ∨ prN = 1 ∨ prN = 2 ∨ prN = 3) with h0 | h1 | h2 | h3
  · rw [h0] at hcop; simp at hcop
  · exact Or.inl h1
  · rw [h2] at hcop; simp at hcop
  · exact Or.inr h3

private theorem ca_rou_case4_pos {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr : BitVec 64}
    {c0 : Nat} {st st1 : PoolState} {ar ar1 : ArenaState} {zTarget : CComplex}
    {dRes1 dP dE : BitVec 64 → Prop} {R : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]}
    (hzPosI : (0, 1) = zTarget) (hwf1 : st1.Wf) (hExt1 : st.Extends st1)
    (hwfAr1 : ar1.Wf) (hExtAr1 : ar.Extends ar1)
    (hdEq : ∀ j, dRes1 j ↔ dP j ∨ dE j)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (P : FmpzPoly) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → (CaQqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 c0 st' ar' ⋆
        CaDeps.QqbarQSepAt st' resPtr P zTarget ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaQqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 c0 st' ar' ⋆
        QqbarSlot resPtr ⋆ R) m' → Q (0#64, ()) m'))
    (hm1s : (WithDom (FmpzPolyAt st1 resPtr [1, 0, 1]) dP ⋆
      WithDom (AcbAt st1 (resPtr + 24#64) (.ball (RatBall.point 0), .ball (RatBall.point 1))) dE ⋆
      QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar1 s0 c0 ⋆ R) m1) :
    Q (1#64, ()) m1 := by
  have hiso := withDom_elim (q_withDom_congr (fun j => (hdEq j).symm)
    (ca_rou_i_iso (s := true) (by framecalc using hm1s :
      (WithDom (FmpzPolyAt st1 resPtr [1, 0, 1]) dP ⋆ WithDom (AcbAt st1 (resPtr + 24#64)
        (.ball (RatBall.point 0), .ball (RatBall.point 1))) dE ⋆ _) m1)))
  have hqsep := sep_mono (P' := CaDeps.QqbarQSepAt st1 resPtr [1, 0, 1] zTarget)
    (fun _ h => by rw [← hzPosI]; exact qqbarIsoAt_to_qSepAt h) hiso
  exact (hQ 1#64 st1 ar1 [1, 0, 1] m1 (Or.inr rfl) ⟨hwf1, hExt1, hwfAr1, hExtAr1⟩).1 rfl (by
    rw [caQqbarCtxPtrs_eq]; framecalc using hqsep)

private theorem ca_rou_ok0_fail {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr : BitVec 64}
    {c0 alloc1 : Nat} {st stF : PoolState} {ar ar1 : ArenaState} {Phi : FmpzPoly}
    {zTarget : CComplex} {dP1 dE0 : BitVec 64 → Prop} {R : Mem 64 → Prop} {mR0 : Mem 64}
    {Q : Post [i64]}
    (hwfF : stF.Wf) (hExt0F : st.Extends stF) (hwfAr1 : ar1.Wf) (hExtAr1 : ar.Extends ar1)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (P : FmpzPoly) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → (CaQqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 c0 st' ar' ⋆
        CaDeps.QqbarQSepAt st' resPtr P zTarget ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaQqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 c0 st' ar' ⋆
        QqbarSlot resPtr ⋆ R) m' → Q (0#64, ()) m'))
    (hmR : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar1 s0 c0 ⋆
      WithDom (FmpzPolyAtCap stF resPtr Phi alloc1) dP1 ⋆
      WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ R) mR0) :
    Q (0#64, ()) mR0 := by
  have hPslot := sep_mono (P' := FmpzPolySlot resPtr)
    (fun _ hp => ⟨alloc1, fmpzPolyAtCap_to_slotCap hp.1⟩)
    (by framecalc using hmR : (WithDom (FmpzPolyAtCap stF resPtr Phi alloc1) dP1 ⋆ _) mR0)
  have hEslot := withDom_elim (by framecalc using hPslot :
    (WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ _) mR0)
  exact (hQ 0#64 stF ar1 [] mR0 (Or.inl rfl) ⟨hwfF, hExt0F, hwfAr1, hExtAr1⟩).2 rfl (by
    rw [caQqbarCtxPtrs_eq]; unfold QqbarSlot; framecalc using hEslot)

private theorem ca_rou_arb_of_acb {arbPtr poolPtr s0 : BitVec 64} {c0 u3 : Nat} {st3 : PoolState}
    {P : Mem 64 → Prop} {m3 : Mem 64}
    (hc3 : c0 - u3 < 2 ^ 58) (hs3 : 0 < (s0 + BitVec.ofNat 64 u3).toNat)
    (hfit3 : (s0 + BitVec.ofNat 64 u3).toNat + (c0 - u3) < 2 ^ 64)
    (hP3 : (cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) (s0 + BitVec.ofNat 64 u3) ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (c0 - u3)) ⋆ BiPool.At poolPtr st3 ⋆
      region (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ P) m3) :
    (ArbCtxPtrs arbPtr poolPtr st3 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ P) m3 :=
  acbCtxPtrs_to_arbCtx hc3 hs3 hfit3 (by unfold AcbCtxPtrs; framecalc using hP3)

private theorem ca_rou_hip_done_fail {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr
    awPtr zargPtr fracPtr : BitVec 64} {c0 u3 alloc1 : Nat} {st1 stL : PoolState}
    {ar1 : ArenaState} {Phi : FmpzPoly} {qRat : Rat} {z0 : CComplex}
    {dP1 dE0 : BitVec 64 → Prop} {R : Mem 64 → Prop} {mL : Mem 64}
    (hu3 : u3 = 256) (haw : awPtr = s0) (hz : zargPtr = s0 + 80#64) (hf : fracPtr = s0 + 240#64)
    (hwfL : stL.Wf) (hExt1L : st1.Extends stL)
    (hmL : CaRouLoopMem ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr awPtr zargPtr fracPtr
      c0 u3 alloc1 ar1 Phi qRat dP1 dE0 R stL mL) :
    CaRouOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr c0 u3 alloc1 st1 ar1 Phi z0
      dP1 dE0 R 0#64 mL := by
  unfold CaRouLoopMem at hmL
  have hFrS := sep_mono (P' := BigRat.Slot fracPtr) (fun _ h => q_bigRatAtRat_to_slot h)
    (by framecalc using hmL : (BigRat.AtRat stL fracPtr qRat ⋆ _) mL)
  exact ca_rou_fail_of_slots hu3 haw hz hf hwfL hExt1L (by framecalc using hFrS)

private theorem ca_rou_loop_fail_exp {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr
    awPtr zargPtr fracPtr : BitVec 64} {c0 u3 alloc1 : Nat} {st1 stP4 stP6 : PoolState}
    {ar1 : ArenaState} {Phi : FmpzPoly} {v2Pi vFq : ArbVal} {vZ : AcbVal} {qRat : Rat}
    {z0 : CComplex} {dP1 dE0 : BitVec 64 → Prop} {R : Mem 64 → Prop} {mP6 : Mem 64}
    (hu3 : u3 = 256) (haw : awPtr = s0) (hz : zargPtr = s0 + 80#64) (hf : fracPtr = s0 + 240#64)
    (hwfP6 : stP6.Wf) (hExt16 : st1.Extends stP6) (hExt46 : stP4.Extends stP6)
    (hmP6 : (ArbCtxPtrs arbPtr poolPtr stP6 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
      WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ AcbAt stP6 zargPtr vZ ⋆
      AcbSlot (zargPtr + 80#64) ⋆ ArbAt stP4 awPtr v2Pi ⋆ ArbAt stP4 (awPtr + 40#64) vFq ⋆
      BigRat.AtRat stP4 fracPtr qRat ⋆ WithDom (FmpzPolyAtCap stP4 resPtr Phi alloc1) dP1 ⋆
      cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ R) mP6) :
    CaRouOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr c0 u3 alloc1 st1 ar1 Phi z0
      dP1 dE0 R 0#64 mP6 := by
  have hP_P6 := sep_mono (P' := WithDom (FmpzPolyAtCap stP6 resPtr Phi alloc1) dP1)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt46 h)
    (by framecalc using hmP6 : (WithDom (FmpzPolyAtCap stP4 resPtr Phi alloc1) dP1 ⋆ _) mP6)
  have hDrop := ca_rou_drop_post_exp (zargPtr := zargPtr) (m := mP6) (by framecalc using hP_P6)
  exact ca_rou_fail_of_slots hu3 haw hz hf hwfP6 hExt16 (by framecalc using hDrop)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
/-- Exact `CaDeps.qqbarRootOfUnityCtxSpec` WP proof on `qqbar_root_of_unity.body`
(all `p : BitVec 64`, including `INT64_MIN`, `<= std3`, `0` `sorry`). -/
theorem qqbar_root_of_unity_ca_wp (Γ : Env) (hT : QqbarTrigLaws)
    (hGcd : Γ.Has "qqbar_u64_gcd" qqbarU64GcdSpec)
    (hOne : Γ.Has "qqbar_one" qqbarOneFullSpec)
    (hSetSi : Γ.Has "qqbar_set_si" qqbarSetSiFullSpec)
    (hI : Γ.Has "qqbar_i" qqbarIFullSpec)
    (hAcbNeg : Γ.Has "acb_neg" acbNegFullSpec)
    (hCyc : Γ.Has "fmpz_poly_cyclotomic" fmpzPolyCyclotomicPtrsSpec)
    (hArbAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hMag1 : Γ.Has "bi_from_mag1" biFromMag1OomSpec)
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hClamp : Γ.Has "qqbar_clamp_prec" qqbarClampPrecSpec)
    (hPi : Γ.Has "arb_const_pi" arbConstPiFullSpec)
    (hArbFmpq : Γ.Has "arb_set_fmpq" arbSetFmpqFullSpec)
    (hMul2Exp : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiFullSpec)
    (hArbMul : Γ.Has "arb_mul" arbMulFullSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hAcbExp : Γ.Has "acb_exp" acbExpFullSpec)
    (hEvalD : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    (hAcbZero : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec) :
    ∀ xs m Q X, CaDeps.qqbarRootOfUnityCtxSpec xs m Q X →
      Func.wp Γ qqbar_root_of_unity.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, pBv, qBv, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, R, hwfSt, hwfAr, hqGe1, hm0, hQ⟩
  rw [caQqbarCtxPtrs_eq] at hm0
  have hqPos : qBv.toNat > 0 := hqGe1
  have hmSlot := sep_mono (P' := QqbarSlot resPtr) (fun _ h => qqbarEmptySlot_to_slot h)
    (by framecalc using hm0 : (QqbarEmptySlot resPtr ⋆ _) m)
  obtain ⟨dRes, hmDom⟩ := sep_attach_withDom hmSlot
  have hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      WithDom (QqbarSlot resPtr) dRes ⋆ R) m := by
    framecalc using hmDom
  let zTarget : CComplex :=
    caComplexExp (0, CReal.ofRat (2 * (pBv.toInt : Rat) / (qBv.toNat : Rat)) * cPi)
  dsimp only [Func.wp, qqbar_root_of_unity, qqbar_root_of_unity_body]
  have hqNe0 : qBv ≠ 0#64 := fun h0 => by subst h0; simp at hqPos
  fbranch hq0 hqNz
  · exact absurd hq0 hqNe0
  fjoin_vars (inv := fun up0 m1 => m = m1 ∧ up0.toNat < qBv.toNat ∧
    (0 ≤ pBv.toInt → ∃ k : Int, pBv.toInt = k * (qBv.toNat : Int) + (up0.toNat : Int)) ∧
    (pBv.toInt < 0 → ∃ k : Int, pBv.toInt = k * (qBv.toNat : Int) - (up0.toNat : Int)))
  rotate_left
  · fbranch hpGe0 hpNeg
    · rw [wp_let_urem_eq]; refine ⟨hqNe0, ?_⟩
      wp_unfold; exact hJ (pBv % qBv) m ⟨rfl, by rw [BitVec.toNat_umod]; exact Nat.mod_lt _ hqPos,
        fun h => q_mod_ge0 h, fun h => by omega⟩
    · wp_unfold; rw [wp_let_urem_eq]; refine ⟨hqNe0, ?_⟩
      wp_unfold; exact hJ ((0#64 - pBv) % qBv) m
        ⟨rfl, by rw [BitVec.toNat_umod]; exact Nat.mod_lt _ hqPos,
          fun h => by omega, fun h => q_mod_neg h⟩
  rintro ⟨rfl, hup0Lt, hmodGe0, hmodNeg⟩
  fjoin_vars (inv := fun up m2 => m = m2 ∧ up.toNat < qBv.toNat ∧
    ∃ k : Int, pBv.toInt = k * (qBv.toNat : Int) + (up.toNat : Int))
  rotate_left
  · fbranch hpNeg hpGe0
    · fbranch hupNz hup0
      · wp_unfold
        have hupPos : 1 ≤ up0.toNat := by
          have : up0.toNat ≠ 0 := fun h => hupNz (BitVec.eq_of_toNat_eq h); omega
        have hsubEq : (qBv - up0).toNat = qBv.toNat - up0.toNat :=
          BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
        obtain ⟨k, hk⟩ := hmodNeg hpNeg
        exact hJ (qBv - up0) m ⟨rfl, by omega, k - 1, by
          rw [hsubEq, Int.ofNat_sub (by omega), Int.sub_mul, Int.one_mul]; omega⟩
      · wp_unfold
        obtain ⟨k, hk⟩ := hmodNeg hpNeg
        have hu0 : up0.toNat = 0 := by subst hup0; rfl
        exact hJ up0 m ⟨rfl, hup0Lt, k, by omega⟩
    · wp_unfold; exact hJ up0 m ⟨rfl, hup0Lt, hmodGe0 hpGe0⟩
  rintro ⟨rfl, hupLt, hmodUp⟩
  refine wp_call_spec hGcd ?_; dsimp only [vals, Arg.val]; unfold qqbarU64GcdSpec; dsimp only
  let gNat := Nat.gcd up.toNat qBv.toNat
  let prBv := up / BitVec.ofNat 64 gNat; let qrBv := qBv / BitVec.ofNat 64 gNat
  obtain ⟨hgNe0, hprLtQr, hcopBv, hqr2, hzRed⟩ := ca_rou_gcd_div_props hT hqPos hupLt hmodUp
  have hzRed : zTarget = cComplexExp (0, CReal.ofRat 2 * cPi *
      CReal.ofRat ((prBv.toNat : Rat) / (qrBv.toNat : Rat))) := hzRed
  rw [wp_let_udiv_eq]; refine ⟨hgNe0, ?_⟩
  rw [wp_let_udiv_eq]; refine ⟨hgNe0, ?_⟩
  fbranch hqr1 hqrNe1
  · refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
    exact ca_rou_one_pre hT hprLtQr
      (by simpa [qrBv, gNat] using congrArg BitVec.toNat hqr1 : qrBv.toNat = 1)
      hzRed hwfSt hwfAr hm (fun _ _ h => h) hQ
  fbranch hqr2Eq hqrNe2
  · wp_unfold; refine wp_call_spec hSetSi ?_; dsimp only [vals, Arg.val]
    exact ca_rou_set_neg1_pre hT hprLtQr hcopBv
      (by simpa [qrBv, gNat] using congrArg BitVec.toNat hqr2Eq : qrBv.toNat = 2)
      hzRed (by decide) hwfSt hwfAr hm (fun _ _ h => h) hQ
  fbranch hqr4Eq hqrNe4
  · have hqrEq4 : qrBv.toNat = 4 := by simpa [qrBv, gNat] using congrArg BitVec.toNat hqr4Eq
    have hpr13 : prBv.toNat = 1 ∨ prBv.toNat = 3 := ca_rou_pr13 hqrEq4 hprLtQr hcopBv
    refine wp_call_spec hI ?_; dsimp only [vals, Arg.val]
    refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, dRes, R, hwfSt, hwfAr, hm,
      fun rc st1 ar1 dRes1 m1 _ hwf1 hExt1 hwfAr1 hExtAr1 _ =>
        ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩
    · subst h1; dsimp only; fbranch hi0 hiNz
      · exact absurd hi0 (by decide)
      obtain ⟨dP, dE, hdEq, hm1s⟩ := q_withDom_sep_unpack (by framecalc using hm1 :
        (WithDom (FmpzPolyAt st1 resPtr [1, 0, 1] ⋆
          AcbAt st1 (resPtr + 24#64) (.ball (RatBall.point 0), .ball (RatBall.point 1))) dRes1 ⋆
         _) m1)
      fjoin_vars (inv := fun rcF mF => Q (rcF, ()) mF)
      · intro hqf; wp_unfold; exact hqf
      fbranch hpr3 hprNe3
      · have hprEq3 : prBv.toNat = 3 := by simpa [prBv, gNat] using congrArg BitVec.toNat hpr3
        have hzNegI : (0, -1) = zTarget := by
          rw [hzRed, hprEq3, hqrEq4]; exact (q_cComplexExp_three_quarter_val hT).symm
        wp_unfold; refine ⟨arbPtr, q_qqbarCtxPtrs_load_arb (by framecalc using hm1s),
          poolPtr, q_qqbarCtxPtrs_load_arb_pool (by framecalc using hm1s), ?_⟩
        exact ca_rou_case4_neg hAcbNeg hzNegI hwf1 hExt1 hwfAr1 hExtAr1 hdEq
          (by framecalc using hm1s) (fun rc m' h => by wp_unfold; exact hJ rc m' h) hQ
      · have hprEq1 : prBv.toNat = 1 :=
          hpr13.resolve_right (fun h3 => hprNe3 (BitVec.eq_of_toNat_eq (by
            simpa [prBv, gNat] using h3)))
        have hzPosI : (0, 1) = zTarget := by
          rw [hzRed, hprEq1, hqrEq4]; exact (q_cComplexExp_quarter_val hT).symm
        wp_unfold
        exact hJ 1#64 m1 (ca_rou_case4_pos hzPosI hwf1 hExt1 hwfAr1 hExtAr1 hdEq hQ
          (by framecalc using hm1s))
    · subst h0; dsimp only; fbranch hi0 hiNz
      · wp_unfold; exact ca_rou_slot_fail hwf1 hExt1 hwfAr1 hExtAr1 hm1 hQ
      · exact absurd rfl hiNz
  obtain ⟨hqrGe2, hprGe1⟩ := hqr2 (fun h => hqrNe1 (BitVec.eq_of_toNat_eq h))
  wp_unfold; refine ⟨polyPtr, q_qqbarCtxPtrs_load_poly (by framecalc using hm), ?_⟩
  refine ca_rou_cyc_step hCyc hwfSt hwfAr (by framecalc using hm)
    (fun rcC st1 ar1 alloc1 dP1 dE0 m1 _ hwf1 hExt1 hwfAr1 hExtAr1 hc0 hs0 hfit =>
      ⟨fun h1 Phi hCycPhi hmCtx1 => ?_, fun h0 hmCtx1 => ?_⟩)
  rotate_left
  · subst h0; dsimp only; fbranch hcyc0 hcycNz
    · wp_unfold; exact ca_rou_slot_fail hwf1 hExt1 hwfAr1 hExtAr1 hmCtx1 hQ
    · exact absurd rfl hcycNz
  subst h1; dsimp only; fbranch hcyc0 hcycNz
  · exact absurd hcyc0 (by decide)
  wp_unfold; refine ⟨arbPtr, q_qqbarCtxPtrs_load_arb (by framecalc using hmCtx1), s0,
    q_qqbarCtxPtrs_load_scr (by framecalc using hmCtx1), BitVec.ofNat 64 c0,
    q_qqbarCtxPtrs_load_cap (by framecalc using hmCtx1), ?_⟩
  let Rf1 : Mem 64 → Prop := cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
    cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
    FlintArenaAt arenaPtr ar1 ⋆ WithDom (FmpzPolyAtCap st1 resPtr Phi alloc1) dP1 ⋆
    WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ R
  have hmArb1 : (ArbCtxPtrs arbPtr poolPtr st1 (s0 + BitVec.ofNat 64 0) (c0 - 0) ⋆
      region s0 0 ⋆ Rf1) m1 := by
    rw [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero,
      Nat.sub_zero, region_zero]
    have h0 := qqbarCtxPtrs_to_arbCtx (by framecalc using hmCtx1 :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar1 s0 c0 ⋆ _) m1)
    dsimp only [Rf1]; framecalc using h0
  refine q_arbCtx_alloc_join_step hArbAlloc (al := 80) (Nat.zero_le c0) hc0 hs0 hfit
    (by decide) hmArb1 (fun awPtr u1 mA hu1 hmA hAwOk => ?_)
  refine q_arbCtx_alloc_join_step hArbAlloc (al := 160) hu1 hc0 hs0 hfit
    (by decide) hmA (fun zargPtr u2 mB hu2 hmB hZargOk => ?_)
  refine q_arbCtx_alloc_join_step hArbAlloc (al := 16) hu2 hc0 hs0 hfit
    (by decide) hmB (fun fracPtr u3 mC hu3 hmCReg hFracOk => ?_)
  let qRat : Rat := (prBv.toNat : Rat) / (qrBv.toNat : Rat)
  let θ : CReal := CReal.ofRat 2 * cPi * CReal.ofRat qRat
  let z0 : CComplex := cComplexExp (0, θ)
  have hz0Eq : z0 = zTarget := hzRed.symm
  have hPhiNe : Phi ≠ [] := q_isCyclotomic_ne_nil hCycPhi (Nat.le_trans (by decide) hqrGe2)
  obtain ⟨hPrim, _⟩ := qqbar_root_of_unity_primitive hT (g := gNat) hqrGe2 hprGe1 hprLtQr hcopBv
  have hz0Root : evalZPolyC Phi z0 = (0, 0) := by
    rw [evalZPolyC_eq_evalZPolyComplex]; exact qqbar_cyclotomic_root_of_primitive hCycPhi hPrim
  let RPost := CaRouOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr
    c0 u3 alloc1 st1 ar1 Phi z0 dP1 dE0 R
  fjoin_vars (inv := fun ok mF => RPost ok mF)
  · rintro ⟨stF, hok01, hwfF, hExt1F, hOk1, hOk0⟩
    have hExt0F := PoolState.Extends.trans hExt1 hExt1F
    rcases hok01 with rfl | rfl
    · have hmF0 := hOk0 rfl
      obtain ⟨hok1, hok2, hmR⟩ := q_qqbarCtxPtrs_restore_scr hu3 hc0 hs0 hfit
        (by framecalc using hmF0 : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
          cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
          FlintArenaAt arenaPtr ar1 ⋆
          ArbCtxPtrs arbPtr poolPtr stF (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
          region s0 u3 ⋆ _) mF)
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      generalize hmR0 : storeMem (storeMem mF i64 (arbPtr + 8#64) s0) i64
        (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
      fjoin_vars (inv := fun rcF mF => Q (rcF, ()) mF)
      · intro hqf; wp_unfold; exact hqf
      fbranch hokNz hokZ
      · exact absurd rfl hokNz
      wp_unfold
      exact hJ 0#64 mR0 (ca_rou_ok0_fail (Phi := Phi) (alloc1 := alloc1) (dP1 := dP1) (dE0 := dE0)
        hwfF hExt0F hwfAr1 hExtAr1 hQ (by framecalc using hmR))
    · obtain ⟨encF, hConF, hUniqF, hmF⟩ := hOk1 rfl
      obtain ⟨hok1, hok2, hmR⟩ := q_qqbarCtxPtrs_restore_scr hu3 hc0 hs0 hfit
        (by framecalc using hmF : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
          cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
          FlintArenaAt arenaPtr ar1 ⋆
          ArbCtxPtrs arbPtr poolPtr stF (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
          region s0 u3 ⋆ _) mF)
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      generalize hmR0 : storeMem (storeMem mF i64 (arbPtr + 8#64) s0) i64
        (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
      fjoin_vars (inv := fun rcF mF => Q (rcF, ()) mF)
      · intro hqf; wp_unfold; exact hqf
      fbranch hokNz hokZ; rotate_left
      · exact absurd hokZ (by decide)
      wp_unfold
      exact ca_rou_refine_call hRefine hwfF hExt0F hwfAr1 hExtAr1 hz0Eq
        hPhiNe hz0Root hConF hUniqF (by framecalc using hmR)
        (fun rc m' h => by wp_unfold; exact hJ rc m' h) hQ
  have hExit := hJ
  have hRetFailC : RPost 0#64 mC :=
    ⟨st1, Or.inl rfl, hwf1, PoolState.Extends.refl st1,
     fun h => absurd h (by decide), fun _ => by dsimp only [Rf1] at hmCReg; framecalc using hmCReg⟩
  fbranch hawNz haw0; rotate_left
  · wp_unfold; exact hExit 0#64 mC hRetFailC
  fbranch hzargNz hzarg0; rotate_left
  · wp_unfold; exact hExit 0#64 mC hRetFailC
  fbranch hfracNz hfrac0; rotate_left
  · wp_unfold; exact hExit 0#64 mC hRetFailC
  obtain ⟨hawEq0, hu1E⟩ := hAwOk hawNz
  obtain ⟨hzEq0, hu2E⟩ := hZargOk hzargNz
  obtain ⟨hfEq0, hu3E⟩ := hFracOk hfracNz
  have hawEq : awPtr = s0 := by
    rw [hawEq0, show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
  have hu3Val : u3 = 256 := by omega
  have hzS : zargPtr = s0 + 80#64 := by rw [hzEq0, hu1E]
  have hfS : fracPtr = s0 + 240#64 := by rw [hfEq0, hu2E, hu1E]
  dsimp only [Rf1] at hmCReg
  wp_unfold; refine ⟨poolPtr, arbCtxPtrs_load_pool (by framecalc using hmCReg), ?_⟩
  obtain ⟨hc3, hs3, hfit3, hAcbC⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hmCReg :
    (ArbCtxPtrs arbPtr poolPtr st1 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ _) mC)
  unfold AcbCtxPtrs at hAcbC
  refine q_bi_from_mag1_at hMag1 hwf1 (Or.inl rfl) (by framecalc using hAcbC)
    (fun hp st2 m2 hwf2 hExt12 hpRes hm2 => ?_)
  have hP2 := sep_mono (P' := WithDom (FmpzPolyAtCap st2 resPtr Phi alloc1) dP1)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt12 h)
    (by framecalc using hm2 : (WithDom (FmpzPolyAtCap st1 resPtr Phi alloc1) dP1 ⋆ _) m2)
  wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hP2), ?_⟩
  refine q_bi_from_mag1_at hMag1 hwf2 (Or.inl rfl) (by framecalc using hP2)
    (fun hq st3 m3 hwf3 hExt23 hqRes hm3 => ?_)
  have hExt13 := PoolState.Extends.trans hExt12 hExt23
  have hP3 := sep_mono (P' := WithDom (FmpzPolyAtCap st3 resPtr Phi alloc1) dP1)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt23 h)
    (by framecalc using hm3 : (WithDom (FmpzPolyAtCap st2 resPtr Phi alloc1) dP1 ⋆ _) m3)
  wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hP3), ?_⟩
  refine wp_call_spec hMaxBits ?_; dsimp only [vals, Arg.val]
  refine ⟨st3, Phi, alloc1, dP1, _, hwf3, by framecalc using hP3, fun _ => ?_⟩
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, hldLenPhi, _, _⟩ :=
    fmpzPolyAtCap_reads (withDom_elim (by framecalc using hP3 :
      (WithDom (FmpzPolyAtCap st3 resPtr Phi alloc1) dP1 ⋆ _) m3))
  wp_unfold; refine ⟨BitVec.ofNat 64 Phi.length, hldLenPhi, ?_⟩
  have hmArb3 := ca_rou_arb_of_acb (arbPtr := arbPtr) (poolPtr := poolPtr) (st3 := st3) (m3 := m3)
    hc3 hs3 hfit3 (by framecalc using hP3)
  fjoin_vars (inv := fun okI mI => RPost okI mI)
  · intro hI; wp_unfold; exact hExit okI mI hI
  have hIfExit := hJ
  have hRetFail3 : RPost 0#64 m3 := ⟨st3, Or.inl rfl, hwf3, hExt13,
    fun h => absurd h (by decide), fun _ => by framecalc using hmArb3⟩
  fbranch hhpNz hhp0; rotate_left
  · wp_unfold; exact hIfExit 0#64 m3 hRetFail3
  fbranch hhqNz hhq0; rotate_left
  · wp_unfold; exact hIfExit 0#64 m3 hRetFail3
  wp_unfold; refine ⟨poolPtr, arbCtxPtrs_load_pool (by framecalc using hmArb3), ?_⟩
  have hhpD : BigInt.Denotes st3 hp (prBv.toNat : Int) := by
    have h := hpRes.resolve_left hhpNz
    simp only [show ((0 : BitVec 64) = 0#64) from rfl, ↓reduceIte] at h
    exact BigInt.Denotes.mono hExt23 h
  have hhqD : BigInt.Denotes st3 hq (qrBv.toNat : Int) := by
    have h := hqRes.resolve_left hhqNz
    simp only [show ((0 : BitVec 64) = 0#64) from rfl, ↓reduceIte] at h; exact h
  refine ca_rou_br_norm_step (z0 := z0) hBrNorm hwf3 hExt13 (Nat.le_of_succ_le hqrGe2) hcopBv
    hu3Val hawEq hzS hfS hhpD hhqD (by framecalc using hmArb3)
    (fun rcB st4 m4 _ hwf4 hExt34 => ⟨fun h1B hmLoop0 => ?_, fun h0B hF4 => ?_⟩)
  rotate_left
  · subst h0B; dsimp only; fbranch hbrNz hbr0
    · exact absurd hbrNz (by decide)
    · wp_unfold; exact hIfExit 0#64 m4 hF4
  subst h1B; dsimp only; fbranch hbrNz hbr0; rotate_left
  · exact absurd hbr0 (by decide)
  have hExt14 := PoolState.Extends.trans hExt13 hExt34
  let LM := CaRouLoopMem ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr
    awPtr zargPtr fracPtr c0 u3 alloc1 ar1 Phi qRat dP1 dE0 R
  fjoin_vars (inv := fun okL ipE mL => RPost okL mL)
  · intro hL; wp_unfold; exact hIfExit okL mL hL
  have hLoopExit := hJ
  fwhile_vars (μ := fun ip => 8192 - ip.toNat)
    (inv := fun ip mL => ∃ stL : PoolState, stL.Wf ∧ st4.Extends stL ∧
      128 ≤ ip.toNat ∧ ip.toNat ≤ 8192 ∧ LM stL mL)
  rotate_left
  · exact hJ 128#64 m4 ⟨st4, hwf4, PoolState.Extends.refl st4, by decide, by decide, hmLoop0⟩
  rintro ⟨stL, hwfL, hExt4L, hip128, hipLe, hmL⟩
  have hExt1L := PoolState.Extends.trans hExt14 hExt4L
  fbranch hipOk hipDone; rotate_left
  · wp_unfold
    exact hLoopExit 0#64 ip mL (ca_rou_hip_done_fail hu3Val hawEq hzS hfS hwfL hExt1L hmL)
  have hip4096 : ip.toNat ≤ 4096 := hipOk
  wp_unfold; refine wp_call_spec hClamp ?_; dsimp only [vals, Arg.val]
  have hwpLe : (if arbPrecMax < (ip + 32#64).toNat then
      BitVec.ofNat 64 arbPrecMax else ip + 32#64).toNat ≤ 2 ^ 27 :=
    Nat.le_trans (q_clamp_prec_le_max (ip + 32#64)) (by unfold arbPrecMax; decide)
  wp_unfold; refine wp_call_spec hClamp ?_; dsimp only [vals, Arg.val]
  unfold LM CaRouLoopMem at hmL
  refine ca_rou_pi_step hPi hwfL hwpLe (by framecalc using hmL)
    (fun rcPi stP1 vPi mP1 _ hwfP1 hExtLP1 => ⟨fun h1P hvPi hmP1 => ?_, fun h0P hmP1 => ?_⟩)
  rotate_left
  · subst h0P; dsimp only; fbranch hpi0 hpiNz
    · wp_unfold; exact hLoopExit 0#64 ip mP1 (ca_rou_fail_of_slots hu3Val hawEq hzS hfS hwfP1
        (PoolState.Extends.trans hExt1L hExtLP1) (by framecalc using hmP1))
    · exact absurd rfl hpiNz
  subst h1P; dsimp only; fbranch hpi0 hpiNz
  · exact absurd hpi0 (by decide)
  wp_unfold
  refine ca_rou_fmpq_step hArbFmpq hwfP1 (by framecalc using hmP1)
    (fun rcFq stP2 vFq mP2 _ hwfP2 hExt12 => ⟨fun h1F hvFq hmP2 => ?_, fun h0F hmP2 => ?_⟩)
  rotate_left
  · subst h0F; dsimp only; fbranch hfq0 hfqNz
    · wp_unfold; exact hLoopExit 0#64 ip mP2 (ca_rou_fail_of_slots hu3Val hawEq hzS hfS hwfP2
        (PoolState.Extends.trans hExt1L (PoolState.Extends.trans hExtLP1 hExt12))
        (by framecalc using hmP2))
    · exact absurd rfl hfqNz
  subst h1F; dsimp only
  have hExtLP2 := PoolState.Extends.trans hExtLP1 hExt12
  fbranch hfq0 hfqNz
  · exact absurd hfq0 (by decide)
  wp_unfold; refine wp_call_spec hMul2Exp ?_; dsimp only [vals, Arg.val]
  refine ⟨stP2, vPi, _, hwfP2, by unfold ArbUnaryPre; simp only [↓reduceIte]; framecalc using hmP2,
    fun v2Pi mP3 hv2Pi _ _ hmP3 => ?_⟩
  dsimp only; unfold ArbUnaryRest at hmP3; simp only [↓reduceIte] at hmP3
  have hv2PiC : v2Pi.contains (CReal.ofRat 2 * cPi) := by
    have h0 := hv2Pi cPi hvPi; rw [q_dyadicVal_1_se1] at h0; rwa [CReal.mul_comm] at h0
  have hzUnp := q_acbSlot_unpack (by framecalc using hmP3 : (AcbSlot zargPtr ⋆ _) mP3)
  wp_unfold
  refine ca_rou_mul_step hArbMul hwfP2 hawEq hzS (by framecalc using hzUnp)
    (fun rcM stP4 vTh mP4 _ hwfP4 hExt24 => ⟨fun h1M hvTh hmP4 => ?_, fun h0M hmP4 => ?_⟩)
  rotate_left
  · subst h0M; dsimp only; fbranch hm0 hmNz
    · wp_unfold; exact hLoopExit 0#64 ip mP4 (ca_rou_loop_fail_m hu3Val hawEq hzS hfS hwfP4
        (PoolState.Extends.trans hExt1L (PoolState.Extends.trans hExtLP2 hExt24))
        hExt24 (by framecalc using hmP4))
    · exact absurd rfl hmNz
  subst h1M; dsimp only
  have hExtLP4 := PoolState.Extends.trans hExtLP2 hExt24
  have hP_P4 := sep_mono (P' := WithDom (FmpzPolyAtCap stP4 resPtr Phi alloc1) dP1)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt24 h)
    (by framecalc using hmP4 : (WithDom (FmpzPolyAtCap stP2 resPtr Phi alloc1) dP1 ⋆ _) mP4)
  have hFR_P4 := sep_mono (P' := BigRat.AtRat stP4 fracPtr qRat)
    (fun _ h => BigRat.AtRat.mono hExt24 h)
    (by framecalc using hP_P4 : (BigRat.AtRat stP2 fracPtr qRat ⋆ _) mP4)
  fbranch hm0 hmNz
  · exact absurd hm0 (by decide)
  refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
  refine ⟨stP4, _, hwfP4, by framecalc using hFR_P4, fun mP5 hmP5 => ?_⟩
  dsimp only
  have hzPack := q_acbAt_pack (by framecalc using hmP5 :
    (ArbAt stP4 zargPtr (.ball (RatBall.point 0)) ⋆ ArbAt stP4 (zargPtr + 40#64) vTh ⋆ _) mP5)
  have hvZarg : AcbVal.contains (0, θ) (.ball (RatBall.point 0), vTh) :=
    ⟨ArbVal.contains_point 0, hvTh _ _ hv2PiC hvFq⟩
  wp_unfold
  refine ca_rou_exp_step hAcbExp hwfP4 (by omega) (by framecalc using hzPack)
    (fun rcE stP6 vEnc mP6 _ hwfP6 hExt46 => ⟨fun h1E hvEnc hdE0 hmP6 => ?_, fun h0E hmP6 => ?_⟩)
  rotate_left
  · subst h0E; dsimp only; fbranch hexp0 hexpNz
    · wp_unfold
      exact hLoopExit 0#64 ip mP6 (ca_rou_loop_fail_exp (v2Pi := v2Pi) (vFq := vFq)
        (vZ := (.ball (RatBall.point 0), vTh)) (qRat := qRat) hu3Val hawEq hzS hfS hwfP6
        (PoolState.Extends.trans hExt1L (PoolState.Extends.trans hExtLP4 hExt46)) hExt46
        (by framecalc using hmP6))
    · exact absurd rfl hexpNz
  subst h1E; dsimp only
  have hExtLP6 := PoolState.Extends.trans hExtLP4 hExt46
  have hP_P6 := sep_mono (P' := WithDom (FmpzPolyAtCap stP6 resPtr Phi alloc1) dP1)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt46 h)
    (by framecalc using hmP6 : (WithDom (FmpzPolyAtCap stP4 resPtr Phi alloc1) dP1 ⋆ _) mP6)
  fbranch hexp0 hexpNz
  · exact absurd hexp0 (by decide)
  wp_unfold
  refine ca_rou_eval_deriv_step (z0 := z0) hEvalD hwfP6 (PoolState.Extends.trans hExt1L hExtLP6)
    hu3Val hawEq hzS hfS hdE0 (by framecalc using hP_P6)
    (fun rcD stP7 vD mP7 _ hwfP7 hExt67 => ⟨fun h1D hvD hmP7 => ?_, fun h0D hF7 => ?_⟩)
  rotate_left
  · subst h0D; dsimp only; fbranch hdv0 hdvNz
    · wp_unfold; exact hLoopExit 0#64 ip mP7 hF7
    · exact absurd rfl hdvNz
  subst h1D; dsimp only
  have hExt47 := PoolState.Extends.trans hExt46 hExt67
  have hExtLP7 := PoolState.Extends.trans hExtLP6 hExt67
  fbranch hdv0 hdvNz
  · exact absurd hdv0 (by decide)
  wp_unfold; refine ⟨poolPtr, arbCtxPtrs_load_pool (by framecalc using hmP7), ?_⟩
  refine ca_rou_acb_zero_step hAcbZero hwfP7 (by framecalc using hmP7) (fun rcZ hZ0 hZ1S7 => ?_)
  fbranch hcz0 hczNz
  · wp_unfold
    exact hLoopExit 1#64 ip mP7 (ca_rou_loop_cert hu3Val hawEq hzS hfS hwfP7
      (PoolState.Extends.trans hExt1L hExtLP7) hz0Root (hvEnc (0, θ) hvZarg) hvD (hZ0 hcz0) hdE0
      (by framecalc using hZ1S7))
  · have hip2N : (ip * 2#64).toNat = ip.toNat * 2 := by
      rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    wp_unfold; exact hBack (ip * 2#64) mP7 (by omega) ⟨stP7, hwfP7,
      PoolState.Extends.trans hExt4L hExtLP7, by omega, by omega,
      ca_rou_loop_cont hExt47 hdE0 (by framecalc using hZ1S7)⟩

#assert_std3 caQqbarCtxPtrs_eq
#assert_std3 qqbarInit_le_ca
#assert_std3 qqbarIsoAt_to_qSepAt
#assert_std3 qqbarIsoArrayAt_to_qSepArrayAt
#assert_std3 qqbarEmptySlot_to_hdrSlot
#assert_std3 qqbarEmptySlotsAt_to_hdrSlotsAt
#assert_std3 qqbarSlot_to_hdrSlot_memDom
#assert_std3 qqbarAnySlot_to_hdrSlot_memDom
#assert_std3 qqbarAnySlotsAt_to_hdrSlotsAt_memDom
#assert_std3 qqbarSlotsAt_to_anySlotsAt
#assert_std3 qqbarQSepAt_to_anySlot
#assert_std3 qqbarQSepArrayAt_to_anySlotsAt
#assert_std3 qqbarAnySlotsAt_add_eq
#assert_std3 caQqbarCtxPtrs_retire
#assert_std3 caPolyStep_retire
#assert_std3 qqbarRootsRealCert_le_ca_any
#assert_std3 qqbarRootsFmpqPoly_le_ca_any
#assert_std3 qqbarTrigLaws_of_ca
#assert_std3 qqbar_root_of_unity_ca_wp

end

end LeanQbe.T.Examples.Flint.Proofs
