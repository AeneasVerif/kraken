/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.PoolTransfer
public import LeanQbe.T.Examples.BRep.Spec.PoolTransfer
import LeanQbe.T.Examples.BRep.Proofs.PoolTransferBiWp
import LeanQbe.T.Examples.BRep.Proofs.PoolTransferScalarWp
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2 WP Proofs — Cross-Pool Poly & `qqbar_t` Deep Transfer
  (`BRep/Proofs/PoolTransferPolyWp.lean`)

`Γ`-parametric `FrameCalc` V2 (`sym => fsteps`, `floop_inv`, `fperm`, `<= std3`, `0 sorry`)
WP proofs for:
* `brep_zpoly_transfer_wp`
* `brep_qpoly_transfer_wp`
* `brep_qqbar_transfer_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Src.PoolTransfer
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## Private Monotonicity, List-Denotes, & Arena-Retire Helpers -/

private theorem sep_apply_p {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m → Q m) (hp : P m) : Q m :=
  h hp

private theorem sep_lift_l {P P' R : Mem 64 → Prop} {m : Mem 64}
    (h : ∀ m0, P m0 → P' m0) (hm : (P ⋆ R) m) : (P' ⋆ R) m :=
  sep_mono h hm

private theorem poolExt_refl (st : PoolState) : st.Extends st :=
  ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, rfl⟩

private theorem poolExt_trans {s1 s2 s3 : PoolState}
    (h12 : s1.Extends s2) (h23 : s2.Extends s3) : s1.Extends s3 := by
  refine ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, h23.2.2.1.trans h12.2.2.1,
    h23.2.2.2.1.trans h12.2.2.2.1, Nat.le_trans h12.2.2.2.2.1 h23.2.2.2.2.1, ?_⟩
  have h1 := congrArg (List.take s1.len) h23.2.2.2.2.2
  rw [List.take_take, Nat.min_eq_left h12.2.2.2.2.1, List.take_take,
    Nat.min_eq_left h12.2.2.2.2.1] at h1
  exact h1.trans h12.2.2.2.2.2

private theorem arenaExt_refl (ar : ArenaState) : ar.Extends ar :=
  ⟨rfl, rfl, Nat.le_refl _, fun _ h => h⟩

private theorem arenaExt_trans {a1 a2 a3 : ArenaState}
    (h12 : a1.Extends a2) (h23 : a2.Extends a3) : a1.Extends a3 :=
  ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, Nat.le_trans h12.2.2.1 h23.2.2.1,
    fun k hk => h23.2.2.2 k (h12.2.2.2 k hk)⟩

private theorem biDen_mono {s1 s2 : PoolState} {h : BitVec 64} {z : Int}
    (hext : s1.Extends s2) (hd : BigInt.Denotes s1 h z) : BigInt.Denotes s2 h z := by
  rcases hd with hinl | ⟨hni, hne, hand, hbound, h1n, hnmax, hheq, hhdr, hval, htop⟩
  · exact Or.inl hinl
  · refine Or.inr ⟨hni, hne, hand, Nat.le_trans hbound hext.2.2.2.2.1, h1n, hnmax, hheq, ?_, ?_, ?_⟩
    · have hlt : (h >>> 1).toNat - 1 < s1.len := by omega
      have htake := congrArg (fun l => l.getD ((h >>> 1).toNat - 1) 0#64) hext.2.2.2.2.2
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hlt] at htake
      rw [List.getD_eq_getElem?_getD, htake, ← List.getD_eq_getElem?_getD]; exact hhdr
    · have hEq : (s2.limbs.drop ((h >>> 1).toNat - 1 + 1)).take (biLimbs z) =
          (s1.limbs.drop ((h >>> 1).toNat - 1 + 1)).take (biLimbs z) := by
        have htake := congrArg (fun l => (l.drop ((h >>> 1).toNat - 1 + 1)).take (biLimbs z))
          hext.2.2.2.2.2
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)] at htake
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)] at htake
        exact htake
      rwa [hEq]
    · have hlt : (h >>> 1).toNat - 1 + biLimbs z < s1.len := by omega
      have htake := congrArg (fun l => l.getD ((h >>> 1).toNat - 1 + biLimbs z) 0#64) hext.2.2.2.2.2
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hlt] at htake
      rw [List.getD_eq_getElem?_getD, htake, ← List.getD_eq_getElem?_getD]; exact htop

private theorem biListDen_mono {s1 s2 : PoolState} (hext : s1.Extends s2) :
    ∀ {hs : List (BitVec 64)} {zs : List Int},
      BigIntListDenotes s1 hs zs → BigIntListDenotes s2 hs zs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, t⟩ => ⟨biDen_mono hext h, biListDen_mono hext t⟩

private theorem biListDen_getElem {st : PoolState} :
    ∀ {hs : List (BitVec 64)} {zs : List Int} {i : Nat}
      (hh : i < hs.length) (hz : i < zs.length),
      BigIntListDenotes st hs zs → BigInt.Denotes st (hs[i]'hh) (zs[i]'hz)
  | _ :: _, _ :: _, 0, _, _, ⟨h, _⟩ => h
  | _ :: _, _ :: _, _ + 1, hh, hz, ⟨_, t⟩ =>
      biListDen_getElem (Nat.lt_of_succ_lt_succ hh) (Nat.lt_of_succ_lt_succ hz) t

private theorem biListDen_of_getElem {st : PoolState} :
    ∀ {hs : List (BitVec 64)} {zs : List Int},
      hs.length = zs.length →
      (∀ (i : Nat) (hh : i < hs.length) (hz : i < zs.length),
        BigInt.Denotes st (hs[i]'hh) (zs[i]'hz)) →
      BigIntListDenotes st hs zs
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, hlen, hall =>
      ⟨hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _),
       biListDen_of_getElem (Nat.succ.inj hlen) fun i hh hz =>
         hall (i + 1) (Nat.succ_lt_succ hh) (Nat.succ_lt_succ hz)⟩

private theorem flintArena_retire_array64 {arPtr a : BitVec 64} {ar : ArenaState}
    {ws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : 8 * ws.length ≤ 2 ^ 64)
    (hm : (FlintArenaAt arPtr ar ⋆ array64 a ws ⋆ R) m) :
    (FlintArenaAt arPtr (ar.retire (inRange a (8 * ws.length))) ⋆ R) m := by
  have h1 : (array64 a ws ⋆ (FlintArenaAt arPtr ar ⋆ R)) m := by fperm hm
  have h2 : (MemDom (inRange a (8 * ws.length)) ⋆ (FlintArenaAt arPtr ar ⋆ R)) m :=
    sep_mono (fun _ ha => region_to_memDom hfit (array64_to_region hfit ha)) h1
  unfold FlintArenaAt at h2 ⊢
  unfold ArenaState.retire
  have h3 : ((MemDom ar.retired ⋆ MemDom (inRange a (8 * ws.length))) ⋆
      (cell64 arPtr ar.bufPtr ⋆ cell64 (arPtr + 8#64) (BitVec.ofNat 64 ar.top) ⋆
       cell64 (arPtr + 16#64) (BitVec.ofNat 64 ar.cap) ⋆
       region (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar.cap - ar.top) ⋆ R)) m := by fperm h2
  have h4 : (MemDom (fun k => ar.retired k ∨ inRange a (8 * ws.length) k) ⋆
      (cell64 arPtr ar.bufPtr ⋆ cell64 (arPtr + 8#64) (BitVec.ofNat 64 ar.top) ⋆
       cell64 (arPtr + 16#64) (BitVec.ofNat 64 ar.cap) ⋆
       region (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar.cap - ar.top) ⋆ R)) m :=
    sep_mono (fun _ hu => by
      rcases sep_iff.mp hu with ⟨m1, m2, rfl, _, hm1, hm2⟩
      intro k; rw [union_eq, mem_union_iff, hm1 k, hm2 k]) h3
  fperm h4

private theorem fmpzPolyAt_of_extends {s1 s2 : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {m : Mem 64} (hext : s1.Extends s2) (hm : FmpzPolyAt s1 p P m) :
    FmpzPolyAt s2 p P m := by
  rcases hm with ⟨hnorm, cPtr, hs, tail, hlen, hlt, hden, hmem⟩
  exact ⟨hnorm, cPtr, hs, tail, hlen, hlt, biListDen_mono hext hden, hmem⟩

private theorem fmpzPolyAt_to_slot {st : PoolState} {p : BitVec 64} {P : FmpzPoly} {m : Mem 64}
    (hm : FmpzPolyAt st p P m) : FmpzPolySlot p m := by
  rcases hm with ⟨_, cPtr, hs, tail, hlen, hlt, _, hmem⟩
  refine ⟨hs.length + tail.length, P.length, hs ++ tail, by simp, ?_⟩
  refine ⟨cPtr, by simp [hlen], by simp [hlt], ?_⟩
  simpa [List.length_append] using hmem

private theorem fmpzPolyEmptySlot_to_slot {p : BitVec 64} {m : Mem 64}
    (hm : FmpzPolyEmptySlot p m) : FmpzPolySlot p m := by
  rcases hm with ⟨cPtr, hmem⟩
  refine ⟨0, 0, [], rfl, cPtr, Nat.le_refl _, by decide, ?_⟩
  unfold array64
  fperm hmem

/-! ## 1. `brep_zpoly_transfer_wp` (`6`) -/

public theorem brep_zpoly_transfer_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hBi : Γ.Has "brep_bi_transfer" brepBiTransferSpec) :
    ∀ xs m Q X, brepZpolyTransferSpec xs m Q X → Func.wp Γ brep_zpoly_transfer.body xs m Q X := by
  dsimp [brep_zpoly_transfer]
  rintro ⟨dstCtx, dstP, srcPool, srcP, ⟨⟩⟩ m Q X
    ⟨stDst, stSrc, arDst, P, R, hDstWf, hSrcWf, hArWf, hm, hQ⟩
  have hmCtx : (FlintPolyCtxAt dstCtx stDst arDst ⋆ (FmpzPolyEmptySlot dstP ⋆
      BiPool.At srcPool stSrc ⋆ FmpzPolyAt stSrc srcP P ⋆ R)) m := by fperm hm
  rcases sep_iff.mp hmCtx with ⟨mC, mR1, huC, hdC, ⟨poolPtr, arenaPtr, hmC⟩, hmR1⟩
  have hmUnp0 : (FmpzPolyEmptySlot dstP ⋆ (FmpzPolyAt stSrc srcP P ⋆
      (cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
       BiPool.At poolPtr stDst ⋆ FlintArenaAt arenaPtr arDst ⋆
       BiPool.At srcPool stSrc ⋆ R))) m := by
    have h0 := sep_iff.mpr ⟨mC, mR1, huC, hdC, hmC, hmR1⟩
    fperm h0
  rcases sep_iff.mp hmUnp0 with ⟨mE, mR2, huE, hdE, ⟨dstC0, hmE⟩, hmR2⟩
  rcases sep_iff.mp hmR2 with ⟨mS, mR3, huS, hdS,
    ⟨hPnorm, scPtr, shs, stail, hshsLen, hshsAlloc, hshsDen, hmS⟩, hmR3⟩
  have hflat : (cell64 dstP dstC0 ⋆ cell64 (dstP + 8#64) 0#64 ⋆ cell64 (dstP + 16#64) 0#64 ⋆
      cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (srcP + 16#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
      array64 scPtr (shs ++ stail) ⋆
      cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
      BiPool.At poolPtr stDst ⋆ FlintArenaAt arenaPtr arDst ⋆
      BiPool.At srcPool stSrc ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨mE, mR2, huE, hdE, hmE, sep_iff.mpr ⟨mS, mR3, huS, hdS, hmS, hmR3⟩⟩
    fperm h0
  have hPLenLt : P.length < 2 ^ 58 := by omega
  have hPackCtxSrc : ∀ {st1 : PoolState} {ar1 : ArenaState} {m1 : Mem 64} {Pdst : Mem 64 → Prop},
      (Pdst ⋆ cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) (BitVec.ofNat 64 P.length) ⋆
       cell64 (srcP + 16#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
       array64 scPtr (shs ++ stail) ⋆
       cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
       BiPool.At poolPtr st1 ⋆ FlintArenaAt arenaPtr ar1 ⋆
       BiPool.At srcPool stSrc ⋆ R) m1 →
      (FlintPolyCtxAt dstCtx st1 ar1 ⋆ Pdst ⋆ BiPool.At srcPool stSrc ⋆
       FmpzPolyAt stSrc srcP P ⋆ R) m1 := by
    intro st1 ar1 m1 Pdst hm1
    have h0 : ((cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
        BiPool.At poolPtr st1 ⋆ FlintArenaAt arenaPtr ar1) ⋆
        (Pdst ⋆ (BiPool.At srcPool stSrc ⋆
          ((cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) (BitVec.ofNat 64 P.length) ⋆
            cell64 (srcP + 16#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
            array64 scPtr (shs ++ stail)) ⋆ R)))) m1 := by fperm hm1
    rcases sep_iff.mp h0 with ⟨ma, mb, hua, hda, hma, hmb⟩
    rcases sep_iff.mp hmb with ⟨mc, md, huc, hdc, hmc, hmd⟩
    rcases sep_iff.mp hmd with ⟨me, mf, hue, hde, hme, hmf⟩
    rcases sep_iff.mp hmf with ⟨mg, mh, hug, hdg, hmg, hmh⟩
    have hCtxA : FlintPolyCtxAt dstCtx st1 ar1 ma := ⟨poolPtr, arenaPtr, hma⟩
    have hSrcG : FmpzPolyAt stSrc srcP P mg :=
      ⟨hPnorm, scPtr, shs, stail, hshsLen, hshsAlloc, hshsDen, hmg⟩
    have hOut := sep_iff.mpr ⟨ma, mb, hua, hda, hCtxA,
      sep_iff.mpr ⟨mc, md, huc, hdc, hmc,
        sep_iff.mpr ⟨me, mf, hue, hde, hme,
          sep_iff.mpr ⟨mg, mh, hug, hdg, hSrcG, hmh⟩⟩⟩⟩
    fperm hOut
  unfold Func.wp brep_zpoly_transfer_body
  sym =>
    fsteps_nogrp
    · fsteps
      tactic =>
        have hPnil : P = [] := List.eq_nil_of_length_eq_zero (by
          have := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 P.length = 0#64)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this)
        apply (hQ 1#64 stDst arDst _ (Or.inr rfl) hDstWf (poolExt_refl stDst)
          hArWf (arenaExt_refl arDst)).1 rfl
        apply hPackCtxSrc (Pdst := FmpzPolyAt stDst dstP P)
        subst hPnil
        have hnil : ∀ m0, (cell64 dstP 0#64 ⋆ cell64 (dstP + 8#64) 0#64 ⋆
            cell64 (dstP + 16#64) 0#64) m0 → FmpzPolyAt stDst dstP [] m0 := by
          intro m0 hm0
          exact ⟨hPnorm, 0#64, [], [], rfl, by decide, trivial,
            by simp only [List.append_nil, array64]; fperm hm0⟩
        apply sep_apply_p (P := FmpzPolyAt stDst dstP [] ⋆
          (cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) (BitVec.ofNat 64 ([] : FmpzPoly).length) ⋆
           cell64 (srcP + 16#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
           array64 scPtr (shs ++ stail) ⋆ cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
           BiPool.At poolPtr stDst ⋆ FlintArenaAt arenaPtr arDst ⋆ BiPool.At srcPool stSrc ⋆ R))
          (fun h => by fperm h)
        apply sep_lift_l hnil; fperm
    · ftactic =>
        have hPpos : 0 < P.length := Classical.byContradiction fun h0 => by
          have hne : BitVec.ofNat 64 P.length ≠ 0#64 := by assumption
          have hzero : P.length = 0 := by omega
          exact hne (by simp [hzero])
        have hmul8 : (BitVec.ofNat 64 P.length * (8 : BitVec 64)).toNat = 8 * P.length := by
          c0_grind
        have hldArena : loadVal m i64 (dstCtx + 8#64) = some arenaPtr := by
          have h0 : (cell64 (dstCtx + 8#64) arenaPtr ⋆
              (cell64 dstP dstC0 ⋆ cell64 (dstP + 8#64) 0#64 ⋆ cell64 (dstP + 16#64) 0#64 ⋆
               cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) (BitVec.ofNat 64 P.length) ⋆
               cell64 (srcP + 16#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
               array64 scPtr (shs ++ stail) ⋆ cell64 dstCtx poolPtr ⋆
               BiPool.At poolPtr stDst ⋆ FlintArenaAt arenaPtr arDst ⋆
               BiPool.At srcPool stSrc ⋆ R)) m := by fperm hflat
          exact loadVal_cell64 h0
        refine ⟨arenaPtr, hldArena, ?_⟩
        wp_unfold
        apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
        refine ⟨arDst, cell64 dstP dstC0 ⋆ cell64 (dstP + 8#64) 0#64 ⋆ cell64 (dstP + 16#64) 0#64 ⋆
          cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) (BitVec.ofNat 64 P.length) ⋆
          cell64 (srcP + 16#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
          array64 scPtr (shs ++ stail) ⋆
          cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
          BiPool.At poolPtr stDst ⋆ BiPool.At srcPool stSrc ⋆ R, hArWf, by fperm hflat, ?_⟩
        dsimp only
        intro nbuf m1 hres
        have hreq : (if (BitVec.ofNat 64 P.length * (8 : BitVec 64)).toNat = 0 then 8
            else (BitVec.ofNat 64 P.length * (8 : BitVec 64)).toNat) = 8 * P.length := by
          rw [hmul8]; split <;> omega
        have hal : (((if (BitVec.ofNat 64 P.length * (8 : BitVec 64)).toNat = 0 then 8
            else (BitVec.ofNat 64 P.length * (8 : BitVec 64)).toNat) + 7) / 8) * 8 =
            8 * P.length := by
          rw [hreq]; omega
        rw [hal] at hres
        rcases hres with ⟨rfl, hm1⟩ | ⟨_, hnbNe, _, har1Wf, har1Ext, hm1⟩
        · sym =>
            fsteps_nogrp
            ftactic =>
              apply (hQ 0#64 stDst arDst m1 (Or.inl rfl) hDstWf (poolExt_refl stDst)
                hArWf (arenaExt_refl arDst)).2 rfl
              apply hPackCtxSrc
              have hEm : ∀ m0, (cell64 dstP dstC0 ⋆ cell64 (dstP + 8#64) 0#64 ⋆
                  cell64 (dstP + 16#64) 0#64) m0 → FmpzPolyEmptySlot dstP m0 :=
                fun _ hm0 => ⟨dstC0, hm0⟩
              apply sep_apply_p (P := FmpzPolyEmptySlot dstP ⋆
                (cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) (BitVec.ofNat 64 P.length) ⋆
                 cell64 (srcP + 16#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
                 array64 scPtr (shs ++ stail) ⋆ cell64 dstCtx poolPtr ⋆
                 cell64 (dstCtx + 8#64) arenaPtr ⋆ BiPool.At poolPtr stDst ⋆
                 FlintArenaAt arenaPtr arDst ⋆ BiPool.At srcPool stSrc ⋆ R))
                (fun h => by fperm h)
              apply sep_lift_l hEm; fperm hm1
        · let ar1 := arDst.bump (8 * P.length)
          have hm1' : (region nbuf (8 * P.length) ⋆
              (FlintArenaAt arenaPtr ar1 ⋆
               cell64 dstP dstC0 ⋆ cell64 (dstP + 8#64) 0#64 ⋆ cell64 (dstP + 16#64) 0#64 ⋆
               cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) (BitVec.ofNat 64 P.length) ⋆
               cell64 (srcP + 16#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
               array64 scPtr (shs ++ stail) ⋆
               cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
               BiPool.At poolPtr stDst ⋆ BiPool.At srcPool stSrc ⋆ R)) m1 := by fperm hm1
          obtain ⟨ws0, hws0Len, hmWs0⟩ := region_to_array64_sep_mp (by omega) hm1'
          have hldPool : loadVal m1 i64 dstCtx = some poolPtr := by
            have h0 : (cell64 dstCtx poolPtr ⋆ (array64 nbuf ws0 ⋆ FlintArenaAt arenaPtr ar1 ⋆
                cell64 dstP dstC0 ⋆ cell64 (dstP + 8#64) 0#64 ⋆ cell64 (dstP + 16#64) 0#64 ⋆
                cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) (BitVec.ofNat 64 P.length) ⋆
                cell64 (srcP + 16#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
                array64 scPtr (shs ++ stail) ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
                BiPool.At poolPtr stDst ⋆ BiPool.At srcPool stSrc ⋆ R)) m1 := by fperm hmWs0
            exact loadVal_cell64 h0
          have hldSc : loadVal m1 i64 srcP = some scPtr := by
            have h0 : (cell64 srcP scPtr ⋆ (array64 nbuf ws0 ⋆ FlintArenaAt arenaPtr ar1 ⋆
                cell64 dstP dstC0 ⋆ cell64 (dstP + 8#64) 0#64 ⋆ cell64 (dstP + 16#64) 0#64 ⋆
                cell64 (srcP + 8#64) (BitVec.ofNat 64 P.length) ⋆
                cell64 (srcP + 16#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
                array64 scPtr (shs ++ stail) ⋆ cell64 dstCtx poolPtr ⋆
                cell64 (dstCtx + 8#64) arenaPtr ⋆ BiPool.At poolPtr stDst ⋆
                BiPool.At srcPool stSrc ⋆ R)) m1 := by fperm hmWs0
            exact loadVal_cell64 h0
          wp_unfold
          refine ⟨fun h0 => absurd h0 hnbNe, fun _ => ⟨poolPtr, hldPool, scPtr, hldSc, ?_⟩⟩
          sym =>
            ftactic =>
              floop_inv
                (inv := fun (i, ()) ml =>
                  i.toNat ≤ P.length ∧
                  ∃ (stCur : PoolState) (ws : List (BitVec 64)),
                    stCur.Wf ∧ stDst.Extends stCur ∧ ws.length = P.length ∧
                    (∀ (j : Nat), j < i.toNat → ∀ (hw : j < ws.length) (hp : j < P.length),
                      BigInt.Denotes stCur (ws[j]'hw) (P[j]'hp)) ∧
                    (array64 nbuf ws ⋆ FlintArenaAt arenaPtr ar1 ⋆
                     cell64 dstP dstC0 ⋆ cell64 (dstP + 8#64) 0#64 ⋆ cell64 (dstP + 16#64) 0#64 ⋆
                     cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) (BitVec.ofNat 64 P.length) ⋆
                     cell64 (srcP + 16#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
                     array64 scPtr (shs ++ stail) ⋆
                     cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
                     BiPool.At poolPtr stCur ⋆ BiPool.At srcPool stSrc ⋆ R) ml)
                (μ := fun (i, ()) => P.length - i.toNat)
              · fjump
                exact ⟨Nat.zero_le _, stDst, ws0, hDstWf, poolExt_refl stDst, hws0Len,
                  fun j hj _ _ => by change j < 0 at hj; omega, by fperm hmWs0⟩
              · rename_i J ih hiLe stCur ws hstCurWf hextCur hwsLen hDenCur hmL
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hiLt : i.toNat < P.length := by
                        have hlt := hc
                        rw [Nat.mod_eq_of_lt (by omega)] at hlt
                        exact hlt
                      have hiShs : i.toNat < shs.length := by omega
                      have hscElem : (shs ++ stail)[(i * 8#64).toNat / 8]'(by
                          have : (i * 8#64).toNat / 8 = i.toNat := by c0_grind
                          rw [this, List.length_append]; omega) = shs[i.toNat]'hiShs := by
                        have hdiv : (i * 8#64).toNat / 8 = i.toNat := by c0_grind
                        simp only [hdiv, List.getElem_append_left hiShs]
                      have hBiDenI : BigInt.Denotes stSrc
                          ((shs ++ stail)[(i * 8#64).toNat / 8]'(by
                            have : (i * 8#64).toNat / 8 = i.toNat := by c0_grind
                            rw [this, List.length_append]; omega)) (P[i.toNat]'hiLt) := by
                        rw [hscElem]
                        exact biListDen_getElem hiShs hiLt hshsDen
                      apply wp_call_of_spec; apply hBi; dsimp only [vals, Arg.val]
                      refine ⟨stCur, stSrc, P[i.toNat]'hiLt,
                        array64 nbuf ws ⋆ FlintArenaAt arenaPtr ar1 ⋆
                        cell64 dstP dstC0 ⋆ cell64 (dstP + 8#64) 0#64 ⋆ cell64 (dstP + 16#64) 0#64 ⋆
                        cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) (BitVec.ofNat 64 P.length) ⋆
                        cell64 (srcP + 16#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
                        array64 scPtr (shs ++ stail) ⋆
                        cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆ R,
                        hstCurWf, hSrcWf, hBiDenI, by fperm hmL, ?_⟩
                      intro ch stNxt m2 hstNxtWf hextStep hChDen hm2
                      have hextTot := poolExt_trans hextCur hextStep
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            -- OOM mid-loop: retire `nbuf` into `ar1` and return `0#64`!
                            let arRet := ar1.retire (inRange nbuf (8 * ws.length))
                            have harRetWf : arRet.Wf := ArenaState.Wf.retire har1Wf
                            have harRetExt : arDst.Extends arRet :=
                              arenaExt_trans har1Ext (ArenaState.Extends.retire ar1 _)
                            have hm2Rearr : (FlintArenaAt arenaPtr ar1 ⋆ array64 nbuf ws ⋆
                                (cell64 dstP dstC0 ⋆ cell64 (dstP + 8#64) 0#64 ⋆
                                 cell64 (dstP + 16#64) 0#64 ⋆ cell64 srcP scPtr ⋆
                                 cell64 (srcP + 8#64) (BitVec.ofNat 64 P.length) ⋆
                                 cell64 (srcP + 16#64)
                                   (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
                                 array64 scPtr (shs ++ stail) ⋆ cell64 dstCtx poolPtr ⋆
                                 cell64 (dstCtx + 8#64) arenaPtr ⋆ BiPool.At poolPtr stNxt ⋆
                                 BiPool.At srcPool stSrc ⋆ R)) m2 := by fperm hm2
                            have hmRet := flintArena_retire_array64 (by omega) hm2Rearr
                            apply (hQ 0#64 stNxt arRet m2 (Or.inl rfl) hstNxtWf hextTot
                              harRetWf harRetExt).2 rfl
                            apply hPackCtxSrc
                            have hEm : ∀ m0, (cell64 dstP dstC0 ⋆ cell64 (dstP + 8#64) 0#64 ⋆
                                cell64 (dstP + 16#64) 0#64) m0 → FmpzPolyEmptySlot dstP m0 :=
                              fun _ hm0 => ⟨dstC0, hm0⟩
                            apply sep_apply_p (P := FmpzPolyEmptySlot dstP ⋆
                              (cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) (BitVec.ofNat 64 P.length) ⋆
                               cell64 (srcP + 16#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
                               array64 scPtr (shs ++ stail) ⋆ cell64 dstCtx poolPtr ⋆
                               cell64 (dstCtx + 8#64) arenaPtr ⋆ BiPool.At poolPtr stNxt ⋆
                               FlintArenaAt arenaPtr arRet ⋆ BiPool.At srcPool stSrc ⋆ R))
                              (fun h => by fperm h)
                            apply sep_lift_l hEm; fperm hmRet
                        · ftactic =>
                            have hi1 : (i + 1).toNat = i.toNat + 1 := by
                              change (i + 1#64).toNat = i.toNat + 1
                              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                            rw [hi1]; omega
                        · ftactic =>
                            rename_i pk pk_h hpk _hmPost
                            have hi1 : (i + 1).toNat = i.toNat + 1 := by
                              change (i + 1#64).toNat = i.toNat + 1
                              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                            have hdivI : (i * 8#64).toNat / 8 = i.toNat := by c0_grind
                            have hChDen' : BigInt.Denotes stNxt ch (P[i.toNat]'hiLt) :=
                              hChDen (by assumption)
                            have hpkEq : pk = ws.set i.toNat ch := by
                              rw [pk_h]; simp only [hdivI]
                            refine ⟨by rw [hi1]; omega, stNxt, pk, hstNxtWf, hextTot,
                              hpk.trans hwsLen, fun j hj hw hp => ?_, by fperm⟩
                            rw [hi1] at hj
                            simp only [hpkEq]
                            by_cases hjEq : j = i.toNat
                            · subst hjEq
                              simp only [List.getElem_set_self]
                              exact hChDen'
                            · simp only [List.getElem_set_ne (Ne.symm hjEq)]
                              exact biDen_mono hextStep (hDenCur j (by omega) (by omega) hp)
                  · ftactic =>
                      have hiEq : i.toNat = P.length := by
                        have hge := hc
                        rw [Nat.mod_eq_of_lt (by omega)] at hge
                        omega
                      sym =>
                        fsteps
                        tactic =>
                          apply (hQ 1#64 stCur ar1 _ (Or.inr rfl) hstCurWf hextCur
                            har1Wf har1Ext).1 rfl
                          apply hPackCtxSrc
                          have hDenAll : BigIntListDenotes stCur ws P :=
                            biListDen_of_getElem hwsLen fun j hj1 hj2 =>
                              hDenCur j (by omega) hj1 hj2
                          have hPack : ∀ m0, (cell64 dstP nbuf ⋆
                              cell64 (dstP + 8#64) (BitVec.ofNat 64 P.length) ⋆
                              cell64 (dstP + 16#64) (BitVec.ofNat 64 P.length) ⋆
                              array64 nbuf ws) m0 → FmpzPolyAt stCur dstP P m0 := by
                            intro m0 hm0
                            refine ⟨hPnorm, nbuf, ws, [], hwsLen, by simp [hwsLen]; omega,
                              hDenAll, ?_⟩
                            simpa [hwsLen] using hm0
                          apply sep_apply_p (P := FmpzPolyAt stCur dstP P ⋆
                            (cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) (BitVec.ofNat 64 P.length) ⋆
                             cell64 (srcP + 16#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
                             array64 scPtr (shs ++ stail) ⋆ cell64 dstCtx poolPtr ⋆
                             cell64 (dstCtx + 8#64) arenaPtr ⋆ BiPool.At poolPtr stCur ⋆
                             FlintArenaAt arenaPtr ar1 ⋆ BiPool.At srcPool stSrc ⋆ R))
                            (fun h => by fperm h)
                          apply sep_lift_l hPack; fperm

/-! ## 2. `brep_qqbar_transfer_wp` (`9`) -/

public theorem brep_qqbar_transfer_wp (Γ : Env)
    (hZpoly : Γ.Has "brep_zpoly_transfer" brepZpolyTransferSpec)
    (hAcb : Γ.Has "brep_acb_transfer" brepAcbTransferSpec) :
    ∀ xs m Q X, brepQqbarTransferSpec xs m Q X → Func.wp Γ brep_qqbar_transfer.body xs m Q X := by
  dsimp [brep_qqbar_transfer]
  rintro ⟨dstCtx, dstQ, srcPool, srcQ, ⟨⟩⟩ m Q X
    ⟨stDst, stSrc, arDst, P, z, R, hDstWf, hSrcWf, hArWf, hm, hQ⟩
  have hmQ0 : (QqbarIsoAt stSrc srcQ P z ⋆ (FlintPolyCtxAt dstCtx stDst arDst ⋆
      QqbarEmptySlot dstQ ⋆ BiPool.At srcPool stSrc ⋆ R)) m := by fperm hm
  rcases sep_iff.mp hmQ0 with ⟨ms, mrest, hus, hds, ⟨enc, hPne, hPz, hEncZ, hUniq, hms⟩, hmrest⟩
  have hm1 : (FlintPolyCtxAt dstCtx stDst arDst ⋆ FmpzPolyEmptySlot dstQ ⋆
      BiPool.At srcPool stSrc ⋆ FmpzPolyAt stSrc srcQ P ⋆
      (AcbSlot (dstQ + 24#64) ⋆ AcbAt stSrc (srcQ + 24#64) enc ⋆ R)) m := by
    have h0 : ((FmpzPolyAt stSrc srcQ P ⋆ AcbAt stSrc (srcQ + 24#64) enc) ⋆
        (FlintPolyCtxAt dstCtx stDst arDst ⋆ (FmpzPolyEmptySlot dstQ ⋆ AcbSlot (dstQ + 24#64)) ⋆
         BiPool.At srcPool stSrc ⋆ R)) m := sep_iff.mpr ⟨ms, mrest, hus, hds, hms, hmrest⟩
    fperm h0
  unfold Func.wp brep_qqbar_transfer_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hZpoly; dsimp only [vals, Arg.val]
      refine ⟨stDst, stSrc, arDst, P, AcbSlot (dstQ + 24#64) ⋆ AcbAt stSrc (srcQ + 24#64) enc ⋆ R,
        hDstWf, hSrcWf, hArWf, hm1, ?_⟩
      intro rc1 st1 ar1 m1 _ hst1Wf hext1 har1Wf har1Ext
      constructor
      · intro hok1 hm1'
        subst hok1
        sym =>
          fsteps_nogrp
          ftactic =>
            have hmCtx1 : (FlintPolyCtxAt dstCtx st1 ar1 ⋆ (FmpzPolyAt st1 dstQ P ⋆
                BiPool.At srcPool stSrc ⋆ FmpzPolyAt stSrc srcQ P ⋆
                AcbSlot (dstQ + 24#64) ⋆ AcbAt stSrc (srcQ + 24#64) enc ⋆ R)) m1 := by fperm hm1'
            rcases sep_iff.mp hmCtx1 with ⟨mC, mR, huC, hdC, ⟨poolPtr, arenaPtr, hmC⟩, hmR⟩
            have hm1u : (cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
                BiPool.At poolPtr st1 ⋆ FlintArenaAt arenaPtr ar1 ⋆
                FmpzPolyAt st1 dstQ P ⋆ BiPool.At srcPool stSrc ⋆ FmpzPolyAt stSrc srcQ P ⋆
                AcbSlot (dstQ + 24#64) ⋆ AcbAt stSrc (srcQ + 24#64) enc ⋆ R) m1 := by
              have h0 := sep_iff.mpr ⟨mC, mR, huC, hdC, hmC, hmR⟩
              fperm h0
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hAcb; dsimp only [vals, Arg.val]
                refine ⟨st1, stSrc, enc, cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
                  FlintArenaAt arenaPtr ar1 ⋆ FmpzPolyAt st1 dstQ P ⋆ FmpzPolyAt stSrc srcQ P ⋆ R,
                  hst1Wf, hSrcWf, by fperm hm1u, ?_⟩
                intro rc2 st2 m2 _ hst2Wf hext2
                have hext12 := poolExt_trans hext1 hext2
                constructor
                · intro hok2 hm2
                  subst hok2
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply (hQ 1#64 st2 ar1 m2 (Or.inr rfl) hst2Wf hext12 har1Wf har1Ext).1 rfl
                      have h0 : ((cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
                          BiPool.At poolPtr st2 ⋆ FlintArenaAt arenaPtr ar1) ⋆
                          ((FmpzPolyAt st1 dstQ P ⋆ AcbAt st2 (dstQ + 24#64) enc) ⋆
                           (BiPool.At srcPool stSrc ⋆
                            ((FmpzPolyAt stSrc srcQ P ⋆
                              AcbAt stSrc (srcQ + 24#64) enc) ⋆ R)))) m2 := by
                        fperm hm2
                      rcases sep_iff.mp h0 with ⟨ma, mb, hua, hda, hma, hmb⟩
                      rcases sep_iff.mp hmb with ⟨mc, md, huc, hdc, hmc, hmd⟩
                      rcases sep_iff.mp hmc with ⟨mc1, mc2, huc12, hdc12, hmc1, hmc2⟩
                      rcases sep_iff.mp hmd with ⟨me, mf, hue, hde, hme, hmf⟩
                      rcases sep_iff.mp hmf with ⟨mg, mh, hug, hdg, hmg, hmh⟩
                      have hIsoD : QqbarIsoAt st2 dstQ P z mc :=
                        ⟨enc, hPne, hPz, hEncZ, hUniq,
                          sep_iff.mpr ⟨mc1, mc2, huc12, hdc12,
                            fmpzPolyAt_of_extends hext2 hmc1, hmc2⟩⟩
                      have hIsoS : QqbarIsoAt stSrc srcQ P z mg :=
                        ⟨enc, hPne, hPz, hEncZ, hUniq, hmg⟩
                      have hCtxA : FlintPolyCtxAt dstCtx st2 ar1 ma := ⟨poolPtr, arenaPtr, hma⟩
                      have hOut := sep_iff.mpr ⟨ma, mb, hua, hda, hCtxA,
                        sep_iff.mpr ⟨mc, md, huc, hdc, hIsoD,
                          sep_iff.mpr ⟨me, mf, hue, hde, hme,
                            sep_iff.mpr ⟨mg, mh, hug, hdg, hIsoS, hmh⟩⟩⟩⟩
                      fperm hOut
                · intro hoom2 hm2
                  subst hoom2
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply (hQ 0#64 st2 ar1 m2 (Or.inl rfl) hst2Wf hext12 har1Wf har1Ext).2 rfl
                      have h0 : ((cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
                          BiPool.At poolPtr st2 ⋆ FlintArenaAt arenaPtr ar1) ⋆
                          ((FmpzPolyAt st1 dstQ P ⋆ AcbSlot (dstQ + 24#64)) ⋆
                           (BiPool.At srcPool stSrc ⋆
                            ((FmpzPolyAt stSrc srcQ P ⋆
                              AcbAt stSrc (srcQ + 24#64) enc) ⋆ R)))) m2 := by
                        fperm hm2
                      rcases sep_iff.mp h0 with ⟨ma, mb, hua, hda, hma, hmb⟩
                      rcases sep_iff.mp hmb with ⟨mc, md, huc, hdc, hmc, hmd⟩
                      rcases sep_iff.mp hmc with ⟨mc1, mc2, huc12, hdc12, hmc1, hmc2⟩
                      rcases sep_iff.mp hmd with ⟨me, mf, hue, hde, hme, hmf⟩
                      rcases sep_iff.mp hmf with ⟨mg, mh, hug, hdg, hmg, hmh⟩
                      have hSlD : QqbarSlot dstQ mc :=
                        sep_iff.mpr ⟨mc1, mc2, huc12, hdc12, fmpzPolyAt_to_slot hmc1, hmc2⟩
                      have hIsoS : QqbarIsoAt stSrc srcQ P z mg :=
                        ⟨enc, hPne, hPz, hEncZ, hUniq, hmg⟩
                      have hCtxA : FlintPolyCtxAt dstCtx st2 ar1 ma := ⟨poolPtr, arenaPtr, hma⟩
                      have hOut := sep_iff.mpr ⟨ma, mb, hua, hda, hCtxA,
                        sep_iff.mpr ⟨mc, md, huc, hdc, hSlD,
                          sep_iff.mpr ⟨me, mf, hue, hde, hme,
                            sep_iff.mpr ⟨mg, mh, hug, hdg, hIsoS, hmh⟩⟩⟩⟩
                      fperm hOut
      · intro hoom1 hm1'
        subst hoom1
        sym =>
          fsteps_nogrp
          ftactic =>
            apply (hQ 0#64 st1 ar1 m1 (Or.inl rfl) hst1Wf hext1 har1Wf har1Ext).2 rfl
            have h0 : (FlintPolyCtxAt dstCtx st1 ar1 ⋆
                ((FmpzPolyEmptySlot dstQ ⋆ AcbSlot (dstQ + 24#64)) ⋆
                 (BiPool.At srcPool stSrc ⋆
                  ((FmpzPolyAt stSrc srcQ P ⋆ AcbAt stSrc (srcQ + 24#64) enc) ⋆ R)))) m1 := by
              fperm hm1'
            rcases sep_iff.mp h0 with ⟨ma, mb, hua, hda, hma, hmb⟩
            rcases sep_iff.mp hmb with ⟨mc, md, huc, hdc, hmc, hmd⟩
            rcases sep_iff.mp hmc with ⟨mc1, mc2, huc12, hdc12, hmc1, hmc2⟩
            rcases sep_iff.mp hmd with ⟨me, mf, hue, hde, hme, hmf⟩
            rcases sep_iff.mp hmf with ⟨mg, mh, hug, hdg, hmg, hmh⟩
            have hSlD : QqbarSlot dstQ mc :=
              sep_iff.mpr ⟨mc1, mc2, huc12, hdc12, fmpzPolyEmptySlot_to_slot hmc1, hmc2⟩
            have hIsoS : QqbarIsoAt stSrc srcQ P z mg :=
              ⟨enc, hPne, hPz, hEncZ, hUniq, hmg⟩
            have hOut := sep_iff.mpr ⟨ma, mb, hua, hda, hma,
              sep_iff.mpr ⟨mc, md, huc, hdc, hSlD,
                sep_iff.mpr ⟨me, mf, hue, hde, hme,
                  sep_iff.mpr ⟨mg, mh, hug, hdg, hIsoS, hmh⟩⟩⟩⟩
            fperm hOut

#assert_std3 brep_zpoly_transfer_wp
#assert_std3 brep_qqbar_transfer_wp

end LeanQbe.T.Examples.BRep.Proofs
