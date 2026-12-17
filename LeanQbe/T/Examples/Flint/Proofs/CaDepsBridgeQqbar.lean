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

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩

private theorem q_bv_add_ne {a b c : BitVec 64} (h : b ≠ c) : a + b ≠ a + c := fun heq =>
  h (by
    have h0 := congrArg (· - a) heq
    rw [BitVec.add_comm a b, BitVec.add_sub_cancel, BitVec.add_comm a c, BitVec.add_sub_cancel]
      at h0
    exact h0)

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
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length)) ⋆ array64 cPtr ws) m1 := fperm% hcells
  obtain ⟨mH, mA, hu1, hd1, hH, _hA⟩ := sep_iff.mp h1
  have hdom : MemDom (fun k => k ∈ mA) mA := fun _ => Iff.rfl
  have h2 : ((FmpzPolyHdrSlot p ⋆ MemDom (fun k => k ∈ mA)) ⋆ AcbSlot (p + 24#64)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd,
      sep_iff.mpr ⟨mH, mA, hu1, hd1, ⟨cPtr, BitVec.ofNat 64 n, BitVec.ofNat 64 ws.length, hH⟩,
        hdom⟩, hacb⟩
  exact ⟨fun k => k ∈ mA, fperm% [QqbarHdrSlot] h2⟩

theorem qqbarAnySlot_to_hdrSlot_memDom {p : BitVec 64} {m : Mem 64} (hm : QqbarAnySlot p m) :
    ∃ dOld : BitVec 64 → Prop, (QqbarHdrSlot p ⋆ MemDom dOld) m := by
  rcases hm with hSlot | hHdr
  · exact qqbarSlot_to_hdrSlot_memDom hSlot
  · exact ⟨fun _ => False, by rw [memDom_empty]; exact fperm% hHdr⟩

theorem qqbarAnySlotsAt_to_hdrSlotsAt_memDom :
    ∀ {p : BitVec 64} {n : Nat} {m : Mem 64},
      QqbarAnySlotsAt p n m →
      ∃ dOld : BitVec 64 → Prop, (QqbarHdrSlotsAt p n ⋆ MemDom dOld) m
  | _, 0, _, hm =>
    ⟨fun _ => False, by
      simp only [QqbarAnySlotsAt, QqbarHdrSlotsAt] at hm ⊢
      rw [memDom_empty]; exact fperm% hm⟩
  | p, n + 1, m, hm => by
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    obtain ⟨d1, h1'⟩ := qqbarAnySlot_to_hdrSlot_memDom h1
    obtain ⟨d2, h2'⟩ := qqbarAnySlotsAt_to_hdrSlotsAt_memDom h2
    have hcomb : ((QqbarHdrSlot p ⋆ MemDom d1) ⋆ (QqbarHdrSlotsAt (p + 104#64) n ⋆ MemDom d2)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, h1', h2'⟩
    have hre : ((QqbarHdrSlot p ⋆ QqbarHdrSlotsAt (p + 104#64) n) ⋆ (MemDom d1 ⋆ MemDom d2)) m :=
      fperm% hcomb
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
    exact propext ⟨fun h => fperm% h, fun h => fperm% h⟩
  | p, a + 1, b => by
    have hstep : p + 104#64 + BitVec.ofNat 64 (104 * a) = p + BitVec.ofNat 64 (104 * (a + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1; rw [Nat.mul_succ, Nat.add_comm]
    have ih := qqbarAnySlotsAt_add_eq (p + 104#64) a b
    rw [hstep] at ih
    funext m
    rw [Nat.add_right_comm a 1 b]
    simp only [QqbarAnySlotsAt]
    rw [ih]
    exact propext ⟨fun h => fperm% h, fun h => fperm% h⟩

theorem caQqbarCtxPtrs_retire {qctx poly arb pool arena scr : BitVec 64} {cap : Nat}
    {st : PoolState} {ar : ArenaState} {dOld : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaQqbarCtxPtrs qctx poly arb pool arena scr cap st ar ⋆ MemDom dOld ⋆ R) m) :
    (CaQqbarCtxPtrs qctx poly arb pool arena scr cap st (ar.retire dOld) ⋆ R) m := by
  rw [caQqbarCtxPtrs_eq] at hm ⊢
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack (fperm% hm)
  unfold FlintArenaAt at hu
  have hM : ((MemDom ar.retired ⋆ MemDom dOld) ⋆
      (cell64 qctx poly ⋆ cell64 (qctx + 8#64) arb ⋆ cell64 poly pool ⋆
       cell64 (poly + 8#64) arena ⋆ cell64 arb pool ⋆ cell64 (arb + 8#64) scr ⋆
       cell64 (arb + 16#64) (BitVec.ofNat 64 cap) ⋆ BiPool.At pool st ⋆
       cell64 arena ar.bufPtr ⋆ cell64 (arena + 8#64) (BitVec.ofNat 64 ar.top) ⋆
       cell64 (arena + 16#64) (BitVec.ofNat 64 ar.cap) ⋆
       region (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar.cap - ar.top) ⋆
       region scr cap ⋆ R)) m := fperm% hu
  obtain ⟨m1, m2, hu12, hd12, hmd, hrest⟩ := sep_iff.mp hM
  obtain ⟨ma, mb, rfl, _, ha, hb⟩ := sep_iff.mp hmd
  have hret : MemDom (ar.retire dOld).retired (ma ∪ mb) := fun k => by
    simp only [ArenaState.retire, mem_union_iff, ha k, hb k]
  have hBack := sep_iff.mpr ⟨ma ∪ mb, m2, hu12, hd12, hret, hrest⟩
  exact qqbarCtxPtrs_pack h1 h2 h3 (by
    unfold FlintArenaAt; dsimp only [ArenaState.retire]; exact fperm% hBack)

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
  fsep_apply [qqbarEmptySlotsAt_to_hdrSlotsAt] at hm
  obtain ⟨dRoots, hmDom⟩ := sep_attach_withDom (fperm% hm : (QqbarHdrSlotsAt rootsOut n ⋆ _) m)
  refine ⟨poly, arb, pool, arena, scr, cap, st, ar, P, n, dRoots, R,
    hwfSt, hwfAr,
    by rw [hPlen]; exact Nat.lt_trans (Nat.succ_lt_succ hn50) (by decide),
    by rw [hPlen, Nat.add_sub_cancel]; exact Nat.le_refl n,
    Nat.lt_trans hn50 (by decide), ?_, fun cnt st' ar' dRoots' m'
      hwfSt' hExtSt hwfAr' hExtAr _ => ⟨fun hne roots ivals _ hRLen hILen hCntLe hCert hm' => ?_,
        fun herr hm' => ?_⟩⟩
  · unfold OptQqbarHdrSlotsAt OptQqbarIsoIntervalSlotsAt
    simp only [hrootsNe, hivalsNe, ↓reduceIte]
    exact fperm% hmDom
  · unfold OptQqbarIsoTailAt OptQqbarIsoIntervalTailAt at hm'
    simp only [hrootsNe, hivalsNe, ↓reduceIte] at hm'
    fsep_apply [withDom_elim (D := dRoots')] at hm'
    rw [hRLen, hILen] at hm'
    fsep_apply [qqbarIsoArrayAt_to_qSepArrayAt, qqbarHdrSlotsAt_to_anySlots] at hm'
    obtain ⟨Psf, _, _, _, _, _, hIvEqR, _, hEach, _, hDist, _⟩ := hCert
    refine hQ cnt st' ar' roots ivals m' ⟨hwfSt', hExtSt, hwfAr', hExtAr⟩
      (Or.inr ⟨hCntLe, hRLen, hILen, ?_, ?_, ?_⟩)
    · intro rz hmem
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
      have hE := hEach i hi (hIvEqR.symm ▸ hi)
      exact ⟨hE.2.2.1, hE.2.2.2.1⟩
    · intro i j hi hj hij hreEq
      have hneZ := hDist i j hi hj (Nat.ne_of_lt hij)
      have hEi := hEach i hi (hIvEqR.symm ▸ hi)
      have hEj := hEach j hj (hIvEqR.symm ▸ hj)
      exact hneZ (Prod.ext hreEq (hEi.2.2.2.1.trans hEj.2.2.2.1.symm))
    · rw [caQqbarCtxPtrs_eq]; exact fperm% hm'
  · subst herr
    unfold OptQqbarAnySlotsAt OptQqbarIsoIntervalSlotsAt at hm'
    simp only [hrootsNe, hivalsNe, ↓reduceIte] at hm'
    fsep_apply [withDom_elim (D := dRoots')] at hm'
    exact hQ qqbarErrCount st' ar' [] [] m' ⟨hwfSt', hExtSt, hwfAr', hExtAr⟩
      (Or.inl ⟨rfl, by rw [caQqbarCtxPtrs_eq]; exact fperm% hm'⟩)

theorem qqbarRootsFmpqPoly_le_ca_any :
    Spec.Le qqbarRootsFmpqPolyAnyCtxSpec qqbarRootsFmpqPolyFullSpec := by
  rintro ⟨qctx, rootsOut, pPtr, ⟨⟩⟩ m Q X
    ⟨poly, arb, pool, arena, scr, cap, st, ar, P, n, R,
     hwfSt, hwfAr, hPlen, hn1, hn50, hrootsNe, hm, hQ⟩
  rw [caQqbarCtxPtrs_eq] at hm
  obtain ⟨m1, m2, hu, hd, hAny, hRest⟩ :=
    sep_iff.mp (fperm% hm : (QqbarAnySlotsAt rootsOut n ⋆ _) m)
  obtain ⟨dOld, hHdrOld⟩ := qqbarAnySlotsAt_to_hdrSlotsAt_memDom hAny
  have hmSplit : (QqbarHdrSlotsAt rootsOut n ⋆ (MemDom dOld ⋆
      QqbarCtxPtrs qctx poly arb pool arena st ar scr cap ⋆ FmpqPolyAt st pPtr P ⋆ R)) m :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hd, hHdrOld, hRest⟩)
  obtain ⟨dRoots, hmDom⟩ := sep_attach_withDom hmSplit
  refine ⟨poly, arb, pool, arena, scr, cap, st, ar, P, n, dRoots, MemDom dOld ⋆ R,
    hwfSt, hwfAr, hrootsNe,
    by rw [hPlen]; exact Nat.lt_trans (Nat.succ_lt_succ hn50) (by decide),
    by rw [hPlen, Nat.add_sub_cancel]; exact Nat.le_refl n,
    Nat.lt_trans hn50 (by decide), fperm% hmDom,
    fun cnt st' ar' dRoots' m' hwfSt' hExtSt hwfAr' hExtAr _ =>
      ⟨fun hne roots _ hRLen hCntLe hCert hm' => ?_, fun herr hm' => ?_⟩⟩
  · fsep_apply [withDom_elim (D := dRoots'), qqbarIsoArrayAt_to_qSepArrayAt,
      qqbarHdrSlotsAt_to_anySlots, ← caQqbarCtxPtrs_eq,
      caQqbarCtxPtrs_retire (dOld := dOld)] at hm'
    obtain ⟨_, hEval, hDist, _⟩ := hCert
    exact hQ cnt st' (ar'.retire dOld) roots m'
      (caPolyStep_retire ⟨hwfSt', hExtSt, hwfAr', hExtAr⟩)
      (Or.inr ⟨hCntLe, hRLen, hEval, fun i j hi hj hij => hDist i j hi hj (Nat.ne_of_lt hij),
        fperm% hm'⟩)
  · subst herr
    fsep_apply [withDom_elim (D := dRoots'), ← caQqbarCtxPtrs_eq,
      caQqbarCtxPtrs_retire (dOld := dOld)] at hm'
    exact hQ qqbarErrCount st' (ar'.retire dOld) [] m'
      (caPolyStep_retire ⟨hwfSt', hExtSt, hwfAr', hExtAr⟩)
      (Or.inl ⟨rfl, fperm% hm'⟩)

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
  · have hke : k = (k.toNat : Int) := (Int.toNat_of_nonneg hk).symm
    rw [hke, Rat.intCast_natCast]
    exact q_trig_add_two_pi_nat hT x k.toNat
  · let n : Nat := (-k).toNat
    have hkn : (k : Rat) + (n : Rat) = 0 := by
      have h1 : k + (n : Int) = 0 := by
        dsimp only [n]
        cases k with
        | ofNat m => exact absurd (Int.natCast_nonneg m) hk
        | negSucc m => grind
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
    | zero => rw [Nat.zero_mul] at hmulQ; subst hmulQ; cases hq
    | succ m => exact Nat.succ_pos m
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
  have hnot : ¬ (2 * p.toNat < 2 ^ 64) := fun h => by
    rw [BitVec.toInt_eq_toNat_cond] at hp; simp only [h, ↓reduceIte] at hp
    exact absurd hp (Int.not_lt.mpr (Int.natCast_nonneg p.toNat))
  have hpPos : 0 < p.toNat :=
    Nat.pos_of_ne_zero (fun h0 => by
      have hp0 : p = 0#64 := BitVec.eq_of_toNat_eq h0
      subst hp0; exact absurd hp (by decide))
  have hpInt : p.toInt = (p.toNat : Int) - (2 ^ 64 : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp only [hnot, ↓reduceIte]; rfl
  have hsub : (0#64 - p).toNat = 2 ^ 64 - p.toNat := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
    rw [Nat.add_zero, Nat.mod_eq_of_lt (Nat.sub_lt (by decide) hpPos)]
  rw [hsub, hpInt, Int.ofNat_sub (Nat.le_of_lt p.isLt), Int.neg_sub]; rfl

private theorem q_bv64_toInt_eq_toNat_of_nonneg {p : BitVec 64} (hp : 0 ≤ p.toInt) :
    p.toInt = (p.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond] at hp ⊢
  by_cases h : 2 * p.toNat < 2 ^ 64
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte] at hp
    have hle := Int.add_le_add_right hp ((2 ^ 64 : Nat) : Int)
    rw [Int.zero_add, Int.sub_add_cancel] at hle
    exact absurd hle (Int.not_le.mpr (Int.ofNat_lt.mpr p.isLt))

private theorem q_mod_ge0 {p q : BitVec 64} (hp : 0 ≤ p.toInt) :
    ∃ k : Int, p.toInt = k * (q.toNat : Int) + ((p % q).toNat : Int) := by
  refine ⟨((p.toNat / q.toNat : Nat) : Int), ?_⟩
  rw [q_bv64_toInt_eq_toNat_of_nonneg hp, BitVec.toNat_umod]
  have hdm : p.toNat / q.toNat * q.toNat + p.toNat % q.toNat = p.toNat := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod p.toNat q.toNat
  have hdmI := congrArg (fun n : Nat => (n : Int)) hdm
  simp only [Int.natCast_add, Int.natCast_mul] at hdmI
  exact hdmI.symm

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
  have hneg := congrArg Neg.neg hdmI
  rw [ha, Int.neg_neg, Int.neg_add] at hneg
  change p.toInt = -((a / q.toNat : Nat) : Int) * (q.toNat : Int) - ((a % q.toNat : Nat) : Int)
  rw [Int.neg_mul, ← hneg]; rfl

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
        (.ball (RatBall.point 0), .ball (RatBall.point (if s then 1 else -1)))) dE) ⋆ R) m :=
    fperm% hm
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
  fsep_apply! [q_region40_to_arbSlot, q_region80_to_acbSlot, q_region16_to_bigRatSlot] at hm
  rw [haw, hz, hf]; exact fperm!% hm

private theorem ca_rou_rejoin_256 {s0 awPtr zargPtr fracPtr : BitVec 64} {u3 : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hu3 : u3 = 256) (haw : awPtr = s0) (hz : zargPtr = s0 + 80#64) (hf : fracPtr = s0 + 240#64)
    (hm : (ArbSlot awPtr ⋆ ArbSlot (awPtr + 40#64) ⋆ AcbSlot zargPtr ⋆
      AcbSlot (zargPtr + 80#64) ⋆ BigRat.Slot fracPtr ⋆ R) m) :
    (region s0 u3 ⋆ R) m := by
  fsep_apply! [q_arbSlot_to_region40, q_acbSlot_to_region80, q_bigRatSlot_to_region16] at hm
  rw [haw, hz, hf] at hm
  rw [hu3, show (256 : Nat) = 40 + (40 + (80 + (80 + 16))) by decide,
    region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide)]
  exact fperm!% hm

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
  fsep_apply [ca_rou_rejoin_256 hu3 haw hz hf] at hm
  exact ⟨stF, Or.inl rfl, hwfF, hExt, fun h => absurd h (by decide), fun _ => fperm% hm⟩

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
  obtain ⟨hc0, hs0, hfit, hctxU⟩ := qqbarCtxPtrs_unpack (fperm% hm1s)
  obtain ⟨hdE, hmFlat⟩ := q_withDom_acbAt_dom (fperm% hctxU)
  refine wp_call_spec (hAcbNeg.of_le Spec.le_or_right) ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, (.ball (RatBall.point 0), .ball (RatBall.point 1)), _, rfl, hwf1,
    fperm% hmFlat, fun rcN st2 vres m2 _ hwf2 hExt12 =>
      ⟨fun h1N hvEq _ hm2 => ?_, fun h0N hm2 => ?_⟩⟩
  · subst h1N
    have hvN : vres = (.ball (RatBall.point 0), .ball (RatBall.point (-1))) := by
      rw [hvEq]; apply Prod.ext <;> simp [Spec.ArbVal.neg, RatBall.neg, RatBall.point]
    rw [hvN] at hm2
    fsep_apply [
      withDom_mono_pred (P' := FmpzPolyAt st2 resPtr [1, 0, 1]) (D := dP)
        (fun _ hp => q_fmpzPolyAt_mono hExt12 hp),
      qqbarCtxPtrs_pack hc0 hs0 hfit,
      q_acbAt_to_withDom hdE] at hm2
    have hIso := @ca_rou_i_iso false st2 resPtr dP dE
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar1 s0 c0 ⋆ R) m2
    simp only [Bool.false_eq_true, ↓reduceIte] at hIso
    have hm2 := hIso (fperm% hm2)
    fsep_apply [
      q_withDom_congr (fun j => (hdEq j).symm),
      withDom_elim (D := dRes1),
      fun (m0 : Mem 64) (h : QqbarIsoAt st2 resPtr [1, 0, 1] (0, -1) m0) =>
        (by rw [← hzEq]; exact qqbarIsoAt_to_qSepAt h :
          CaDeps.QqbarQSepAt st2 resPtr [1, 0, 1] zTarget m0)] at hm2
    exact hK 1#64 m2 ((hQ 1#64 st2 ar1 [1, 0, 1] m2 (Or.inr rfl)
      ⟨hwf2, PoolState.Extends.trans hExt1 hExt12, hwfAr1, hExtAr1⟩).1 rfl
      (by rw [caQqbarCtxPtrs_eq]; exact fperm% hm2))
  · subst h0N
    fsep_apply [
      qqbarCtxPtrs_pack hc0 hs0 hfit,
      fun (m0 : Mem 64) (hp : WithDom (FmpzPolyAt st1 resPtr [1, 0, 1]) dP m0) =>
        fmpzPolyAt_to_slot hp.1] at hm2
    exact hK 0#64 m2 ((hQ 0#64 st2 ar1 [] m2 (Or.inl rfl)
      ⟨hwf2, PoolState.Extends.trans hExt1 hExt12, hwfAr1, hExtAr1⟩).2 rfl
      (by rw [caQqbarCtxPtrs_eq]; exact fperm% [QqbarSlot] hm2))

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
  fsep_apply [qqbarCtxPtrs_to_arbCtx] at hmR
  obtain ⟨hdE0, hmFlat⟩ := q_withDom_acbAt_dom (fperm% hmR)
  refine wp_call_spec hRefine ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0, c0, stF, Phi, alloc1, dP1, encF, z0, _,
    hwfF, hPhiNe, hz0Root, hConF, hUniqF, fperm% hmFlat,
    fun rcR stR encR mR _ hwfR hExtFR => ⟨fun h1R hConR hUniqR hmR' => ?_, fun h0R hmR' => ?_⟩⟩
  · subst h1R
    fsep_apply [
      qqbarCtxPtrs_of_arbCtx, q_acbAt_to_withDom hdE0,
      qqbarIsoAt_withDom_pack hPhiNe hz0Root hConR hUniqR,
      withDom_elim (D := fun k => dP1 k ∨ dE0 k), qqbarIsoAt_to_qSepAt] at hmR'
    exact hK 1#64 mR ((hQ 1#64 stR ar1 Phi mR (Or.inr rfl)
      ⟨hwfR, PoolState.Extends.trans hExt0F hExtFR, hwfAr1, hExtAr1⟩).1 rfl
      (by rw [caQqbarCtxPtrs_eq, ← hz0Eq]; exact fperm% hmR'))
  · subst h0R
    fsep_apply [qqbarCtxPtrs_of_arbCtx] at hmR'
    have hPslot := sep_mono (P' := FmpzPolySlot resPtr)
      (fun _ hp => ⟨alloc1, fmpzPolyAtCap_to_slotCap hp.1⟩)
      (fperm% hmR' : (WithDom (FmpzPolyAtCap stR resPtr Phi alloc1) dP1 ⋆ _) mR)
    exact hK 0#64 mR ((hQ 0#64 stR ar1 [] mR (Or.inl rfl)
      ⟨hwfR, PoolState.Extends.trans hExt0F hExtFR, hwfAr1, hExtAr1⟩).2 rfl
      (by rw [caQqbarCtxPtrs_eq]; exact fperm% [QqbarSlot] hPslot))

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
       Arg.var (awPtr + 40#64), wpArg, ()) k) mP3 := by
  have hawNe : awPtr ≠ awPtr + 40#64 := by
    simpa only [BitVec.add_zero] using q_bv_add_ne (a := awPtr) (b := 0#64) (c := 40#64) (by decide)
  have hz1 : zargPtr + 40#64 ≠ awPtr := by
    rw [hawEq, hzS, BitVec.add_assoc, show (80#64 : BitVec 64) + 40#64 = 120#64 from rfl]
    simpa only [BitVec.add_zero] using q_bv_add_ne (a := s0) (b := 120#64) (c := 0#64) (by decide)
  have hz2 : zargPtr + 40#64 ≠ awPtr + 40#64 := by
    rw [hawEq, hzS, BitVec.add_assoc, show (80#64 : BitVec 64) + 40#64 = 120#64 from rfl]
    exact q_bv_add_ne (a := s0) (b := 120#64) (c := 40#64) (by decide)
  refine wp_call_spec hArbMul ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0 + BitVec.ofNat 64 u3, stP2, c0 - u3, v2Pi, vFq, R, hwfP2,
    by unfold ArbBinPre; simp only [hz1, hz2, hawNe, ↓reduceIte]; exact fperm% hmP3,
    fun rc stP4 vTh mP4 h01 hwfP4 hExt24 => ⟨fun h1 hvTh _ hmP4 => ?_, fun h0 hmP4 => ?_⟩⟩
  · subst h1; unfold ArbBinRest at hmP4
    simp only [hz1, hz2, hawNe, ↓reduceIte] at hmP4
    exact (hK 1#64 stP4 vTh mP4 h01 hwfP4 hExt24).1 rfl (fun x y hx hy => hvTh x y hx hy trivial)
      (fperm% hmP4)
  · subst h0; unfold ArbBinRest at hmP4
    simp only [hz1, hz2, hawNe, ↓reduceIte] at hmP4
    exact (hK 0#64 stP4 vTh mP4 h01 hwfP4 hExt24).2 rfl (fperm% hmP4)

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
  obtain ⟨hdE0, hflat⟩ := q_withDom_acbSlot_dom (fperm% hmP5)
  obtain ⟨hc5, hs5, hfit5, hAcb5⟩ := arbCtxPtrs_to_acbCtx (fperm% hflat)
  refine wp_call_spec hAcbExp ?_; dsimp only [vals, Arg.val]
  refine ⟨hwpLe, Or.inl ⟨poolPtr, s0 + BitVec.ofNat 64 u3, c0 - u3, stP4, vZ, R,
    hwfP4, hc5, hs5, hfit5, fperm% hAcb5,
    fun rc stP6 vEnc mP6 h01 hwfP6 hExt46 => ⟨fun h1 hvEnc hmP6 => ?_, fun h0 hmP6 => ?_⟩⟩⟩
  · subst h1
    fsep_apply [acbCtxPtrs_to_arbCtx hc5 hs5 hfit5] at hmP6
    exact (hK 1#64 stP6 vEnc mP6 h01 hwfP6 hExt46).1 rfl (fun w hw => hvEnc w hw trivial) hdE0
      (fperm% hmP6)
  · subst h0
    fsep_apply [acbCtxPtrs_to_arbCtx hc5 hs5 hfit5, q_acbSlot_to_withDom hdE0] at hmP6
    exact (hK 0#64 stP6 vEnc mP6 h01 hwfP6 hExt46).2 rfl (fperm% hmP6)

private theorem ca_rou_drop_post_exp {stA stB : PoolState} {awPtr zargPtr fracPtr : BitVec 64}
    {v1 v2 : ArbVal} {vz : AcbVal} {qRat : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbAt stA awPtr v1 ⋆ ArbAt stA (awPtr + 40#64) v2 ⋆
      AcbAt stB zargPtr vz ⋆ BigRat.AtRat stA fracPtr qRat ⋆ R) m) :
    (ArbSlot awPtr ⋆ ArbSlot (awPtr + 40#64) ⋆ AcbSlot zargPtr ⋆ BigRat.Slot fracPtr ⋆ R) m := by
  fsep_apply [
    q_arbAt_to_slot_sep (p := awPtr), q_arbAt_to_slot_sep (p := awPtr + 40#64),
    q_acbAt_to_slot_sep (p := zargPtr), q_bigRatAtRat_to_slot] at hm
  exact fperm% hm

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
  obtain ⟨hc7, hs7, hfit7, hAcb7⟩ := arbCtxPtrs_to_acbCtx (fperm% hmP7)
  refine wp_call_spec hAcbZero ?_; dsimp only [vals, Arg.val]
  refine ⟨stP7, vD, _, hwfP7, fperm% [AcbCtxPtrs] hAcb7, fun rcZ _ hZ0 => ?_⟩
  fsep_apply [acbCtxPtrs_to_arbCtx hc7 hs7 hfit7, q_acbAt_to_slot_sep (p := zargPtr + 80#64)] at
    hAcb7
  exact hK rcZ hZ0 (fperm% hAcb7)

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
  refine ⟨poolPtr, s0 + BitVec.ofNat 64 u3, stL, c0 - u3, _, hwfL, hwpLe, fperm% hmL,
    fun rc stP1 vPi mP1 h01 hwfP1 hExtLP1 => ⟨fun h1 hvPi hmP1 => ?_, fun h0 hmP1 => ?_⟩⟩
  · subst h1
    fsep_apply [q_fmpzPolyAtCap_withDom_mono hExtLP1, BigRat.AtRat.mono hExtLP1] at hmP1
    exact (hK 1#64 stP1 vPi mP1 h01 hwfP1 hExtLP1).1 rfl hvPi (fperm% hmP1)
  · subst h0
    fsep_apply [q_fmpzPolyAtCap_withDom_mono hExtLP1, q_bigRatAtRat_to_slot] at hmP1
    exact (hK 0#64 stP1 vPi mP1 h01 hwfP1 hExtLP1).2 rfl (fperm% hmP1)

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
      (Arg.var arbPtr, Arg.var (awPtr + 40#64), Arg.var fracPtr, wpArg, ()) k) mP1 := by
  refine wp_call_spec hArbFmpq ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0 + BitVec.ofNat 64 u3, stP1, c0 - u3, qRat, _, hwfP1, fperm% hmP1,
    fun rc stP2 vFq mP2 h01 hwfP2 hExt12 => ⟨fun h1 hvFq hmP2 => ?_, fun h0 hmP2 => ?_⟩⟩
  · subst h1
    fsep_apply [q_fmpzPolyAtCap_withDom_mono hExt12, q_arbAt_mono hExt12] at hmP2
    exact (hK 1#64 stP2 vFq mP2 h01 hwfP2 hExt12).1 rfl hvFq (fperm% hmP2)
  · subst h0
    fsep_apply [
      q_fmpzPolyAtCap_withDom_mono hExt12, q_arbAt_to_slot_sep (p := awPtr),
      q_bigRatAtRat_to_slot] at hmP2
    exact (hK 0#64 stP2 vFq mP2 h01 hwfP2 hExt12).2 rfl (fperm% hmP2)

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
  fsep_apply [ca_rou_carve_256 hu3Val hawEq hzS hfS] at hm3
  obtain ⟨hc3', hs3', hfit3', hAcb3⟩ := arbCtxPtrs_to_acbCtx (fperm% hm3)
  refine wp_call_spec hBrNorm ?_; dsimp only [vals, Arg.val]
  refine ⟨st3, (prN : Int), (qrN : Int), _, hwf3, hhpD, hhqD, fperm% [AcbCtxPtrs] hAcb3,
    fun rcB st4 m4 h01 hwf4 hExt34 => ⟨fun h1B hqrNeI hm4 => ?_, fun h0B hm4 => ?_⟩⟩
  · subst h1B
    have hAtR : BigRat.At st4 fracPtr (BigRat.mkNorm (prN : Int) (qrN : Int) hqrNeI) =
        BigRat.AtRat st4 fracPtr ((prN : Rat) / (qrN : Rat)) := by
      unfold BigRat.AtRat; rw [q_bigRat_mkNorm_coprime hqrGe1 hcop hqrNeI]
    rw [hAtR] at hm4
    fsep_apply [q_fmpzPolyAtCap_withDom_mono hExt34] at hm4
    have hmLoop0 := acbCtxPtrs_to_arbCtx hc3' hs3' hfit3' (fperm% [AcbCtxPtrs] hm4)
    exact (hK 1#64 st4 m4 h01 hwf4 hExt34).1 rfl (by unfold CaRouLoopMem; exact fperm% hmLoop0)
  · subst h0B
    fsep_apply [q_fmpzPolyAtCap_withDom_mono hExt34] at hm4
    have hmArb4 := acbCtxPtrs_to_arbCtx hc3' hs3' hfit3' (fperm% [AcbCtxPtrs] hm4)
    exact (hK 0#64 st4 m4 h01 hwf4 hExt34).2 rfl
      (ca_rou_fail_of_slots hu3Val hawEq hzS hfS hwf4 (PoolState.Extends.trans hExt13 hExt34)
        (fperm% hmArb4))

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
      (Arg.var arbPtr, Arg.var (zargPtr + 80#64),
       Arg.var resPtr, Arg.var (resPtr + 24#64), wpArg, ()) k) mP6 := by
  refine wp_call_spec hEvalD ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0 + BitVec.ofNat 64 u3, c0 - u3, stP6, Phi, alloc1, dP1, vEnc, _,
    hwfP6, fperm% hmP6,
    fun rcD stP7 vD mP7 h01 hwfP7 hExt67 => ⟨fun h1D hvD hmP7 => ?_, fun h0D hmP7 => ?_⟩⟩
  · subst h1D
    exact (hK 1#64 stP7 vD mP7 h01 hwfP7 hExt67).1 rfl hvD (fperm% hmP7)
  · subst h0D
    fsep_apply [
      ca_rou_drop_post_exp (zargPtr := zargPtr),
      q_acbAt_to_slot_sep (p := resPtr + 24#64), q_acbSlot_to_withDom hdE0] at hmP7
    exact (hK 0#64 stP7 vD mP7 h01 hwfP7 hExt67).2 rfl
      (ca_rou_fail_of_slots hu3Val hawEq hzS hfS hwfP7 (PoolState.Extends.trans hExt16 hExt67)
        (fperm% hmP7))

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
  fsep_apply [
    ca_rou_drop_post_exp (zargPtr := zargPtr), ca_rou_rejoin_256 hu3 haw hz hf,
    q_acbAt_to_withDom hdE0] at hm
  have hUniq : ∀ w : CComplex, vEnc.contains w → evalZPolyC Phi w = (0, 0) → w = z0 :=
    fun w hw hwr => by
      rw [evalZPolyC_eq_evalZPolyComplex] at hwr
      exact qqbar_unique_root_of_any_deriv_encl
        (fun u hu => by rw [← evalZPolyC_eq_evalZPolyComplex]; exact hvD u hu)
        hZ0 w z0 hw hConZ0 hwr (by rw [← evalZPolyC_eq_evalZPolyComplex]; exact hz0Root)
  exact ⟨stP7, Or.inr rfl, hwfP7, hExt17, fun _ => ⟨vEnc, hConZ0, hUniq, fperm% hm⟩,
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
  fsep_apply [
    q_arbAt_to_slot_sep (p := awPtr), q_arbAt_to_slot_sep (p := awPtr + 40#64),
    q_acbAt_to_slot_sep (p := zargPtr), q_acbAt_to_slot_sep (p := resPtr + 24#64),
    q_acbSlot_to_withDom hdE0, BigRat.AtRat.mono hExt47] at hm
  unfold CaRouLoopMem; exact fperm% hm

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
  fsep_apply [
    q_fmpzPolyAtCap_withDom_mono hExt24, q_arbAt_to_slot_sep (p := awPtr),
    q_arbAt_to_slot_sep (p := awPtr + 40#64), q_acbSlot_pack (p := zargPtr),
    q_bigRatAtRat_to_slot] at hm
  exact ca_rou_fail_of_slots hu3 haw hz hf hwfP4 hExt14 (fperm% hm)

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
  obtain ⟨alloc0, dP0, dE0, _hdRes0, hmS0⟩ := qqbarSlot_withDom_unpack (fperm% hm)
  obtain ⟨hc0, hs0, hfit, hmPoly⟩ := qqbarCtxPtrs_to_polyCtx (fperm% hmS0)
  refine wp_call_spec hCyc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, alloc0, dP0, _, hwfSt, hwfAr, fperm% hmPoly,
    fun rcC st1 ar1 alloc1 dP1 m1 h01 hwf1 hExt1 hwfAr1 hExtAr1 _ _ =>
      ⟨fun h1 Phi hCycPhi hm1 => ?_, fun h0 hm1 => ?_⟩⟩
  · subst h1
    fsep_apply [qqbarCtxPtrs_of_polyCtx hc0 hs0 hfit] at hm1
    exact (hK 1#64 st1 ar1 alloc1 dP1 dE0 m1 h01 hwf1 hExt1 hwfAr1 hExtAr1 hc0 hs0 hfit).1
      rfl Phi hCycPhi (fperm% hm1)
  · subst h0
    fsep_apply [qqbarCtxPtrs_of_polyCtx hc0 hs0 hfit, qqbarSlot_withDom_pack] at hm1
    exact (hK 0#64 st1 ar1 alloc1 dP1 dE0 m1 h01 hwf1 hExt1 hwfAr1 hExtAr1 hc0 hs0 hfit).2
      rfl (fperm% hm1)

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
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hgLe qBv.isLt)]
  have hgNe0 : BitVec.ofNat 64 gNat ≠ 0#64 := fun h0 => by
    have := congrArg BitVec.toNat h0; rw [hgNat] at this; simp at this
    exact absurd this (Nat.ne_of_gt hg1)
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
  fsep_apply [withDom_elim (D := dRes')] at hm'
  exact (hQ 0#64 st' ar' [] m' (Or.inl rfl) ⟨hwf', hExt', hwfAr', hExtAr'⟩).2 rfl
    (by rw [caQqbarCtxPtrs_eq]; exact fperm% hm')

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
  have hprEq0 : prN = 0 := Nat.lt_one_iff.mp (hqrEq1 ▸ hprLt)
  have hz1 : (1, 0) = zTarget := by
    rw [hzRed, hprEq0, hqrEq1]; exact (q_cComplexExp_zero_val hT).symm
  exact ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, dRes, R, hwfSt, hwfAr, hm,
    fun rc st' ar' dRes' m' _ hwf' hExt' hwfAr' hExtAr' _ =>
      ⟨fun h1 P hm' => by
        subst h1
        fsep_apply [withDom_elim (D := dRes'), qqbarIsoAt_to_qSepAt] at hm'
        exact hK 1#64 m' ((hQ 1#64 st' ar' P m' (Or.inr rfl) ⟨hwf', hExt', hwfAr', hExtAr'⟩).1
          rfl (by rw [caQqbarCtxPtrs_eq, ← hz1]; exact fperm% hm')),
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
    match prN with
    | 0 => simp at hcop
    | 1 => rfl
    | n + 2 => exact absurd hprLt (Nat.not_lt.mpr (Nat.le_add_left 2 n))
  have hzm1 : (-1, 0) = zTarget := by
    rw [hzRed, hprEq1, hqrEq2]; exact (q_cComplexExp_half_val hT).symm
  have hneg1 : (CReal.ofRat (v.toInt : Rat), (0 : CReal)) = (-1, 0) :=
    congrArg (fun x => (x, (0 : CReal))) (by rw [hv, Rat.intCast_neg, CReal.ofRat_neg]; rfl)
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, dRes, R, hwfSt, hwfAr, hm,
    fun rc st' ar' dRes' m' _ hwf' hExt' hwfAr' hExtAr' _ =>
      ⟨fun h1 P hm' => ?_, fun h0 hm' => by
        subst h0; exact hK 0#64 m' (ca_rou_slot_fail hwf' hExt' hwfAr' hExtAr' hm' hQ)⟩⟩
  subst h1; rw [hneg1] at hm'
  fsep_apply [withDom_elim (D := dRes'), qqbarIsoAt_to_qSepAt] at hm'
  exact hK 1#64 m' ((hQ 1#64 st' ar' P m' (Or.inr rfl) ⟨hwf', hExt', hwfAr', hExtAr'⟩).1 rfl
    (by rw [caQqbarCtxPtrs_eq, ← hzm1]; exact fperm% hm'))

private theorem ca_rou_pr13 {prN qrN : Nat} (hqrEq4 : qrN = 4) (hprLt : prN < qrN)
    (hcop : Nat.gcd prN qrN = 1) : prN = 1 ∨ prN = 3 := by
  rw [hqrEq4] at hprLt hcop
  match prN with
  | 0 => simp at hcop
  | 1 => exact Or.inl rfl
  | 2 => simp at hcop
  | 3 => exact Or.inr rfl
  | n + 4 => exact absurd hprLt (Nat.not_lt.mpr (Nat.le_add_left 4 n))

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
  have hIso := @ca_rou_i_iso true st1 resPtr dP dE
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar1 s0 c0 ⋆ R) m1
  simp only [↓reduceIte] at hIso
  have hm1s := hIso (fperm% hm1s)
  fsep_apply [q_withDom_congr (fun j => (hdEq j).symm), withDom_elim (D := dRes1),
    qqbarIsoAt_to_qSepAt] at hm1s
  exact (hQ 1#64 st1 ar1 [1, 0, 1] m1 (Or.inr rfl) ⟨hwf1, hExt1, hwfAr1, hExtAr1⟩).1 rfl
    (by rw [caQqbarCtxPtrs_eq, ← hzPosI]; exact fperm% hm1s)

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
    (fperm% hmR : (WithDom (FmpzPolyAtCap stF resPtr Phi alloc1) dP1 ⋆ _) mR0)
  fsep_apply [withDom_elim (D := dE0)] at hPslot
  exact (hQ 0#64 stF ar1 [] mR0 (Or.inl rfl) ⟨hwfF, hExt0F, hwfAr1, hExtAr1⟩).2 rfl
    (by rw [caQqbarCtxPtrs_eq]; exact fperm% [QqbarSlot] hPslot)

private theorem ca_rou_arb_of_acb {arbPtr poolPtr s0 : BitVec 64} {c0 u3 : Nat} {st3 : PoolState}
    {P : Mem 64 → Prop} {m3 : Mem 64}
    (hc3 : c0 - u3 < 2 ^ 58) (hs3 : 0 < (s0 + BitVec.ofNat 64 u3).toNat)
    (hfit3 : (s0 + BitVec.ofNat 64 u3).toNat + (c0 - u3) < 2 ^ 64)
    (hP3 : (cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) (s0 + BitVec.ofNat 64 u3) ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (c0 - u3)) ⋆ BiPool.At poolPtr st3 ⋆
      region (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ P) m3) :
    (ArbCtxPtrs arbPtr poolPtr st3 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ P) m3 :=
  acbCtxPtrs_to_arbCtx hc3 hs3 hfit3 (fperm% [AcbCtxPtrs] hP3)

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
  fsep_apply [q_bigRatAtRat_to_slot] at hmL
  exact ca_rou_fail_of_slots hu3 haw hz hf hwfL hExt1L (fperm% hmL)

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
  fsep_apply [q_fmpzPolyAtCap_withDom_mono hExt46, ca_rou_drop_post_exp (zargPtr := zargPtr)] at
    hmP6
  exact ca_rou_fail_of_slots hu3 haw hz hf hwfP6 hExt16 (fperm% hmP6)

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
  fsep_apply [qqbarEmptySlot_to_slot] at hm0
  obtain ⟨dRes, hmDom⟩ := sep_attach_withDom (fperm% hm0 : (QqbarSlot resPtr ⋆ _) m)
  have hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      WithDom (QqbarSlot resPtr) dRes ⋆ R) m := fperm% hmDom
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
    · fsteps_straight
      exact hJ (pBv % qBv) m ⟨rfl, by rw [BitVec.toNat_umod]; exact Nat.mod_lt _ hqPos,
        fun h => q_mod_ge0 h, fun h => absurd h (Int.not_lt.mpr hpGe0)⟩
    · fsteps_straight
      exact hJ ((0#64 - pBv) % qBv) m
        ⟨rfl, by rw [BitVec.toNat_umod]; exact Nat.mod_lt _ hqPos,
          fun h => absurd hpNeg (Int.not_lt.mpr h), fun h => q_mod_neg h⟩
  rintro ⟨rfl, hup0Lt, hmodGe0, hmodNeg⟩
  fjoin_vars (inv := fun up m2 => m = m2 ∧ up.toNat < qBv.toNat ∧
    ∃ k : Int, pBv.toInt = k * (qBv.toNat : Int) + (up.toNat : Int))
  rotate_left
  · fbranch hpNeg hpGe0
    · fbranch hupNz hup0
      · fsteps_straight
        have hupPos : 1 ≤ up0.toNat :=
          Nat.pos_of_ne_zero (fun h => hupNz (BitVec.eq_of_toNat_eq h))
        have hsubEq : (qBv - up0).toNat = qBv.toNat - up0.toNat :=
          BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hup0Lt))
        obtain ⟨k, hk⟩ := hmodNeg hpNeg
        exact hJ (qBv - up0) m ⟨rfl, by rw [hsubEq]; exact Nat.sub_lt hqPos hupPos, k - 1, by
          rw [hsubEq, Int.ofNat_sub (Nat.le_of_lt hup0Lt), Int.sub_mul, Int.one_mul, hk]; grind⟩
      · fsteps_straight
        obtain ⟨k, hk⟩ := hmodNeg hpNeg
        have hu0 : up0.toNat = 0 := by subst hup0; rfl
        exact hJ up0 m ⟨rfl, hup0Lt, k, by rw [hk, hu0]; simp⟩
    · fsteps_straight; exact hJ up0 m ⟨rfl, hup0Lt, hmodGe0 hpGe0⟩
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
  · fsteps_straight; refine wp_call_spec hSetSi ?_; dsimp only [vals, Arg.val]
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
    · subst h1; dsimp only; fguard
      obtain ⟨dP, dE, hdEq, hm1s⟩ := q_withDom_sep_unpack (fperm% hm1)
      fjoin_vars (inv := fun rcF mF => Q (rcF, ()) mF)
      · intro hqf; fsteps_straight; exact hqf
      fbranch hpr3 hprNe3
      · have hprEq3 : prBv.toNat = 3 := by simpa [prBv, gNat] using congrArg BitVec.toNat hpr3
        have hzNegI : (0, -1) = zTarget := by
          rw [hzRed, hprEq3, hqrEq4]; exact (q_cComplexExp_three_quarter_val hT).symm
        fsteps_straight
        refine wp_ld (q_qqbarCtxPtrs_load_arb (fperm% hm1s)) ?_
        refine wp_ld (q_qqbarCtxPtrs_load_arb_pool (fperm% hm1s)) ?_; fsteps_straight
        exact ca_rou_case4_neg hAcbNeg hzNegI hwf1 hExt1 hwfAr1 hExtAr1 hdEq
          (fperm% hm1s) (fun rc m' h => by fsteps_straight; exact hJ rc m' h) hQ
      · have hprEq1 : prBv.toNat = 1 :=
          hpr13.resolve_right (fun h3 => hprNe3 (BitVec.eq_of_toNat_eq (by
            simpa [prBv, gNat] using h3)))
        have hzPosI : (0, 1) = zTarget := by
          rw [hzRed, hprEq1, hqrEq4]; exact (q_cComplexExp_quarter_val hT).symm
        fsteps_straight
        exact hJ 1#64 m1 (ca_rou_case4_pos hzPosI hwf1 hExt1 hwfAr1 hExtAr1 hdEq hQ (fperm% hm1s))
    · subst h0; dsimp only; fguard; fsteps_straight
      exact ca_rou_slot_fail hwf1 hExt1 hwfAr1 hExtAr1 hm1 hQ
  obtain ⟨hqrGe2, hprGe1⟩ := hqr2 (fun h => hqrNe1 (BitVec.eq_of_toNat_eq h))
  refine wp_ld (q_qqbarCtxPtrs_load_poly (fperm% hm)) ?_
  refine ca_rou_cyc_step hCyc hwfSt hwfAr (fperm% hm)
    (fun rcC st1 ar1 alloc1 dP1 dE0 m1 _ hwf1 hExt1 hwfAr1 hExtAr1 hc0 hs0 hfit =>
      ⟨fun h1 Phi hCycPhi hmCtx1 => ?_, fun h0 hmCtx1 => ?_⟩)
  rotate_left
  · subst h0; dsimp only; fguard; fsteps_straight
    exact ca_rou_slot_fail hwf1 hExt1 hwfAr1 hExtAr1 hmCtx1 hQ
  subst h1; dsimp only; fguard; fsteps_straight
  refine wp_ld (q_qqbarCtxPtrs_load_arb (fperm% hmCtx1)) ?_; fsteps_straight
  refine wp_ld (q_qqbarCtxPtrs_load_scr (fperm% hmCtx1)) ?_; fsteps_straight
  refine wp_ld (q_qqbarCtxPtrs_load_cap (fperm% hmCtx1)) ?_
  let Rf1 : Mem 64 → Prop := cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
    cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
    FlintArenaAt arenaPtr ar1 ⋆ WithDom (FmpzPolyAtCap st1 resPtr Phi alloc1) dP1 ⋆
    WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ R
  have hmArb1 : (ArbCtxPtrs arbPtr poolPtr st1 (s0 + BitVec.ofNat 64 0) (c0 - 0) ⋆
      region s0 0 ⋆ Rf1) m1 := by
    rw [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero,
      Nat.sub_zero, region_zero]
    fsep_apply [qqbarCtxPtrs_to_arbCtx] at hmCtx1
    exact fperm% [Rf1] hmCtx1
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
      obtain ⟨hok1, hok2, hmR⟩ := q_qqbarCtxPtrs_restore_scr hu3 hc0 hs0 hfit (fperm% hmF0)
      fsteps_straight; refine wp_st hok1 ?_; fsteps_straight; refine wp_st hok2 ?_
      generalize hmR0 : storeMem (storeMem mF i64 (arbPtr + 8#64) s0) i64
        (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
      fjoin_vars (inv := fun rcF mF => Q (rcF, ()) mF)
      · intro hqf; fsteps_straight; exact hqf
      fguard; fsteps_straight
      exact hJ 0#64 mR0 (ca_rou_ok0_fail (Phi := Phi) (alloc1 := alloc1) (dP1 := dP1) (dE0 := dE0)
        hwfF hExt0F hwfAr1 hExtAr1 hQ (fperm% hmR))
    · obtain ⟨encF, hConF, hUniqF, hmF⟩ := hOk1 rfl
      obtain ⟨hok1, hok2, hmR⟩ := q_qqbarCtxPtrs_restore_scr hu3 hc0 hs0 hfit (fperm% hmF)
      fsteps_straight; refine wp_st hok1 ?_; fsteps_straight; refine wp_st hok2 ?_
      generalize hmR0 : storeMem (storeMem mF i64 (arbPtr + 8#64) s0) i64
        (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
      fjoin_vars (inv := fun rcF mF => Q (rcF, ()) mF)
      · intro hqf; fsteps_straight; exact hqf
      fguard; fsteps_straight
      exact ca_rou_refine_call hRefine hwfF hExt0F hwfAr1 hExtAr1 hz0Eq
        hPhiNe hz0Root hConF hUniqF (fperm% hmR)
        (fun rc m' h => by fsteps_straight; exact hJ rc m' h) hQ
  have hExit := hJ
  have hRetFailC : RPost 0#64 mC :=
    ⟨st1, Or.inl rfl, hwf1, PoolState.Extends.refl st1,
     fun h => absurd h (by decide), fun _ => fperm% [Rf1] hmCReg⟩
  fbranch hawNz haw0; rotate_left
  · fsteps_straight; exact hExit 0#64 mC hRetFailC
  fbranch hzargNz hzarg0; rotate_left
  · fsteps_straight; exact hExit 0#64 mC hRetFailC
  fbranch hfracNz hfrac0; rotate_left
  · fsteps_straight; exact hExit 0#64 mC hRetFailC
  obtain ⟨hawEq0, hu1E⟩ := hAwOk hawNz
  obtain ⟨hzEq0, hu2E⟩ := hZargOk hzargNz
  obtain ⟨hfEq0, hu3E⟩ := hFracOk hfracNz
  have hawEq : awPtr = s0 := by
    rw [hawEq0, show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
  have hu3Val : u3 = 256 := by rw [hu3E, hu2E, hu1E]
  have hzS : zargPtr = s0 + 80#64 := by rw [hzEq0, hu1E]
  have hfS : fracPtr = s0 + 240#64 := by rw [hfEq0, hu2E, hu1E]
  dsimp only [Rf1] at hmCReg
  refine wp_ld (arbCtxPtrs_load_pool (fperm% hmCReg)) ?_
  obtain ⟨hc3, hs3, hfit3, hAcbC⟩ := arbCtxPtrs_to_acbCtx (fperm% hmCReg)
  unfold AcbCtxPtrs at hAcbC
  refine q_bi_from_mag1_at hMag1 hwf1 (Or.inl rfl) (fperm% hAcbC)
    (fun hp st2 m2 hwf2 hExt12 hpRes hm2 => ?_)
  fsep_apply [q_fmpzPolyAtCap_withDom_mono hExt12] at hm2
  refine wp_ld (loadVal_cell64 (fperm% hm2)) ?_
  refine q_bi_from_mag1_at hMag1 hwf2 (Or.inl rfl) (fperm% hm2)
    (fun hq st3 m3 hwf3 hExt23 hqRes hm3 => ?_)
  have hExt13 := PoolState.Extends.trans hExt12 hExt23
  fsep_apply [q_fmpzPolyAtCap_withDom_mono hExt23] at hm3
  refine wp_ld (loadVal_cell64 (fperm% hm3)) ?_
  refine wp_call_spec hMaxBits ?_; dsimp only [vals, Arg.val]
  refine ⟨st3, Phi, alloc1, dP1, _, hwf3, fperm% hm3, fun _ => ?_⟩
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, hldLenPhi, _, _⟩ :=
    fmpzPolyAtCap_reads (withDom_elim (D := dP1) (fperm% hm3))
  fsteps_straight; refine wp_ld hldLenPhi ?_; fsteps_straight
  have hmArb3 := ca_rou_arb_of_acb (arbPtr := arbPtr) (poolPtr := poolPtr) (st3 := st3) (m3 := m3)
    hc3 hs3 hfit3 (fperm% hm3)
  fjoin_vars (inv := fun okI mI => RPost okI mI)
  · intro hI; fsteps_straight; exact hExit okI mI hI
  have hIfExit := hJ
  have hRetFail3 : RPost 0#64 m3 := ⟨st3, Or.inl rfl, hwf3, hExt13,
    fun h => absurd h (by decide), fun _ => fperm% hmArb3⟩
  fbranch hhpNz hhp0; rotate_left
  · fsteps_straight; exact hIfExit 0#64 m3 hRetFail3
  fbranch hhqNz hhq0; rotate_left
  · fsteps_straight; exact hIfExit 0#64 m3 hRetFail3
  refine wp_ld (arbCtxPtrs_load_pool (fperm% hmArb3)) ?_
  have hhpD : BigInt.Denotes st3 hp (prBv.toNat : Int) := by
    have h := hpRes.resolve_left hhpNz
    simp only [show ((0 : BitVec 64) = 0#64) from rfl, ↓reduceIte] at h
    exact BigInt.Denotes.mono hExt23 h
  have hhqD : BigInt.Denotes st3 hq (qrBv.toNat : Int) := by
    have h := hqRes.resolve_left hhqNz
    simp only [show ((0 : BitVec 64) = 0#64) from rfl, ↓reduceIte] at h; exact h
  refine ca_rou_br_norm_step (z0 := z0) hBrNorm hwf3 hExt13 (Nat.le_of_succ_le hqrGe2) hcopBv
    hu3Val hawEq hzS hfS hhpD hhqD (fperm% hmArb3)
    (fun rcB st4 m4 _ hwf4 hExt34 => ⟨fun h1B hmLoop0 => ?_, fun h0B hF4 => ?_⟩)
  rotate_left
  · subst h0B; dsimp only; fguard; fsteps_straight; exact hIfExit 0#64 m4 hF4
  subst h1B; dsimp only; fguard
  have hExt14 := PoolState.Extends.trans hExt13 hExt34
  let LM := CaRouLoopMem ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr
    awPtr zargPtr fracPtr c0 u3 alloc1 ar1 Phi qRat dP1 dE0 R
  fjoin_vars (inv := fun okL ipE mL => RPost okL mL)
  · intro hL; fsteps_straight; exact hIfExit okL mL hL
  have hLoopExit := hJ
  fwhile_vars (μ := fun ip => 8192 - ip.toNat)
    (inv := fun ip mL => ∃ stL : PoolState, stL.Wf ∧ st4.Extends stL ∧
      128 ≤ ip.toNat ∧ ip.toNat ≤ 8192 ∧ LM stL mL)
  rotate_left
  · exact hJ 128#64 m4 ⟨st4, hwf4, PoolState.Extends.refl st4, by decide, by decide, hmLoop0⟩
  rintro ⟨stL, hwfL, hExt4L, hip128, hipLe, hmL⟩
  have hExt1L := PoolState.Extends.trans hExt14 hExt4L
  fbranch hipOk hipDone; rotate_left
  · fsteps_straight
    exact hLoopExit 0#64 ip mL (ca_rou_hip_done_fail hu3Val hawEq hzS hfS hwfL hExt1L hmL)
  have hip4096 : ip.toNat ≤ 4096 := hipOk
  fsteps_straight; refine wp_call_spec hClamp ?_; dsimp only [vals, Arg.val]
  have hwpLe : (if arbPrecMax < (ip + 32#64).toNat then
      BitVec.ofNat 64 arbPrecMax else ip + 32#64).toNat ≤ 2 ^ 27 :=
    Nat.le_trans (q_clamp_prec_le_max (ip + 32#64)) (by unfold arbPrecMax; decide)
  fsteps_straight; refine wp_call_spec hClamp ?_; dsimp only [vals, Arg.val]
  unfold LM CaRouLoopMem at hmL
  refine ca_rou_pi_step hPi hwfL hwpLe (fperm% hmL)
    (fun rcPi stP1 vPi mP1 _ hwfP1 hExtLP1 => ⟨fun h1P hvPi hmP1 => ?_, fun h0P hmP1 => ?_⟩)
  rotate_left
  · subst h0P; dsimp only; fguard; fsteps_straight
    exact hLoopExit 0#64 ip mP1 (ca_rou_fail_of_slots hu3Val hawEq hzS hfS hwfP1
      (PoolState.Extends.trans hExt1L hExtLP1) (fperm% hmP1))
  subst h1P; dsimp only; fguard; fsteps_straight
  refine ca_rou_fmpq_step hArbFmpq hwfP1 (fperm% hmP1)
    (fun rcFq stP2 vFq mP2 _ hwfP2 hExt12 => ⟨fun h1F hvFq hmP2 => ?_, fun h0F hmP2 => ?_⟩)
  rotate_left
  · subst h0F; dsimp only; fguard; fsteps_straight
    exact hLoopExit 0#64 ip mP2 (ca_rou_fail_of_slots hu3Val hawEq hzS hfS hwfP2
      (PoolState.Extends.trans hExt1L (PoolState.Extends.trans hExtLP1 hExt12))
      (fperm% hmP2))
  subst h1F; dsimp only
  have hExtLP2 := PoolState.Extends.trans hExtLP1 hExt12
  fguard; fsteps_straight; refine wp_call_spec hMul2Exp ?_; dsimp only [vals, Arg.val]
  refine ⟨stP2, vPi, _, hwfP2, by unfold ArbUnaryPre; simp only [↓reduceIte]; exact fperm% hmP2,
    fun v2Pi mP3 hv2Pi _ _ hmP3 => ?_⟩
  dsimp only; unfold ArbUnaryRest at hmP3; simp only [↓reduceIte] at hmP3
  have hv2PiC : v2Pi.contains (CReal.ofRat 2 * cPi) := by
    have h0 := hv2Pi cPi hvPi
    rw [show dyadicVal 1 (1#64 : BitVec 64).toInt = 2 from q_dyadicVal_1_se1] at h0
    rwa [CReal.mul_comm] at h0
  fsep_apply [q_acbSlot_unpack (p := zargPtr)] at hmP3
  fsteps_straight
  refine ca_rou_mul_step hArbMul hwfP2 hawEq hzS (fperm% hmP3)
    (fun rcM stP4 vTh mP4 _ hwfP4 hExt24 => ⟨fun h1M hvTh hmP4 => ?_, fun h0M hmP4 => ?_⟩)
  rotate_left
  · subst h0M; dsimp only; fguard; fsteps_straight
    exact hLoopExit 0#64 ip mP4 (ca_rou_loop_fail_m hu3Val hawEq hzS hfS hwfP4
      (PoolState.Extends.trans hExt1L (PoolState.Extends.trans hExtLP2 hExt24))
      hExt24 (fperm% hmP4))
  subst h1M; dsimp only
  have hExtLP4 := PoolState.Extends.trans hExtLP2 hExt24
  fsep_apply [q_fmpzPolyAtCap_withDom_mono hExt24, BigRat.AtRat.mono hExt24] at hmP4
  fguard
  refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
  refine ⟨stP4, _, hwfP4, fperm% hmP4, fun mP5 hmP5 => ?_⟩
  dsimp only
  fsep_apply [q_acbAt_pack (p := zargPtr)] at hmP5
  have hvZarg : AcbVal.contains (0, θ) (.ball (RatBall.point 0), vTh) :=
    ⟨ArbVal.contains_point 0, hvTh _ _ hv2PiC hvFq⟩
  fsteps_straight
  refine ca_rou_exp_step hAcbExp hwfP4 (Nat.le_trans hip4096 (by decide)) (fperm% hmP5)
    (fun rcE stP6 vEnc mP6 _ hwfP6 hExt46 => ⟨fun h1E hvEnc hdE0 hmP6 => ?_, fun h0E hmP6 => ?_⟩)
  rotate_left
  · subst h0E; dsimp only; fguard; fsteps_straight
    exact hLoopExit 0#64 ip mP6 (ca_rou_loop_fail_exp (v2Pi := v2Pi) (vFq := vFq)
      (vZ := (.ball (RatBall.point 0), vTh)) (qRat := qRat) hu3Val hawEq hzS hfS hwfP6
      (PoolState.Extends.trans hExt1L (PoolState.Extends.trans hExtLP4 hExt46)) hExt46
      (fperm% hmP6))
  subst h1E; dsimp only
  have hExtLP6 := PoolState.Extends.trans hExtLP4 hExt46
  fsep_apply [q_fmpzPolyAtCap_withDom_mono hExt46] at hmP6
  fguard; fsteps_straight
  refine ca_rou_eval_deriv_step (z0 := z0) hEvalD hwfP6 (PoolState.Extends.trans hExt1L hExtLP6)
    hu3Val hawEq hzS hfS hdE0 (fperm% hmP6)
    (fun rcD stP7 vD mP7 _ hwfP7 hExt67 => ⟨fun h1D hvD hmP7 => ?_, fun h0D hF7 => ?_⟩)
  rotate_left
  · subst h0D; dsimp only; fguard; fsteps_straight; exact hLoopExit 0#64 ip mP7 hF7
  subst h1D; dsimp only
  have hExt47 := PoolState.Extends.trans hExt46 hExt67
  have hExtLP7 := PoolState.Extends.trans hExtLP6 hExt67
  fguard; refine wp_ld (arbCtxPtrs_load_pool (fperm% hmP7)) ?_; fsteps_straight
  refine ca_rou_acb_zero_step hAcbZero hwfP7 (fperm% hmP7) (fun rcZ hZ0 hZ1S7 => ?_)
  fbranch hcz0 hczNz
  · fsteps_straight
    exact hLoopExit 1#64 ip mP7 (ca_rou_loop_cert hu3Val hawEq hzS hfS hwfP7
      (PoolState.Extends.trans hExt1L hExtLP7) hz0Root (hvEnc (0, θ) hvZarg) hvD (hZ0 hcz0) hdE0
      (fperm% hZ1S7))
  · have hip2N : (ip * 2#64).toNat = ip.toNat * 2 := by
      rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 2 hip4096) (by decide))]
    fsteps_straight
    exact hBack (ip * 2#64) mP7
      (by
        rw [hip2N, Nat.mul_two]
        exact Nat.sub_lt_sub_left (Nat.lt_of_le_of_lt hip4096 (by decide))
          (Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide) hip128)))
      ⟨stP7, hwfP7, PoolState.Extends.trans hExt4L hExtLP7,
        by rw [hip2N]; exact Nat.le_trans hip128 (Nat.le_mul_of_pos_right _ (by decide)),
        by rw [hip2N]; exact Nat.mul_le_mul_right 2 hip4096,
        ca_rou_loop_cont hExt47 hdE0 (fperm% hZ1S7)⟩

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
