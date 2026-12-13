/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.PoolTransfer
public import LeanQbe.T.Examples.BRep.Spec.PoolTransfer
import LeanQbe.T.Examples.BRep.Proofs.PoolTransferBiWp
import LeanQbe.T.Examples.BRep.Proofs.PoolTransferScalarWp
import LeanQbe.T.Examples.BRep.Proofs.PoolTransferPolyWp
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
# FrameCalc V2 WP Proofs — `fmpq_poly_t`, `fmpz_mpoly_t`, & Full `PoolTransfer` `SegCert`
  (`BRep/Proofs/PoolTransferMpolyWp.lean`)

Completes all `10` functions of `BRep/Src/PoolTransfer.lean` (`<= std3`, `0 sorry`):
* `brep_qpoly_transfer_wp` (`7`)
* `brep_mpoly_transfer_wp` (`8`)
* `brepPoolTransferSegCert` (all `10` cross-pool transfer + `brep_scr_reset` functions!)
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

private theorem sep_apply_m {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m → Q m) (hp : P m) : Q m :=
  h hp

private theorem sep_lift_lm {P P' R : Mem 64 → Prop} {m : Mem 64}
    (h : ∀ m0, P m0 → P' m0) (hm : (P ⋆ R) m) : (P' ⋆ R) m :=
  sep_mono h hm

private theorem poolExt_refl_m (st : PoolState) : st.Extends st :=
  ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, rfl⟩

private theorem poolExt_trans_m {s1 s2 s3 : PoolState}
    (h12 : s1.Extends s2) (h23 : s2.Extends s3) : s1.Extends s3 := by
  refine ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, h23.2.2.1.trans h12.2.2.1,
    h23.2.2.2.1.trans h12.2.2.2.1, Nat.le_trans h12.2.2.2.2.1 h23.2.2.2.2.1, ?_⟩
  have h1 := congrArg (List.take s1.len) h23.2.2.2.2.2
  rw [List.take_take, Nat.min_eq_left h12.2.2.2.2.1, List.take_take,
    Nat.min_eq_left h12.2.2.2.2.1] at h1
  exact h1.trans h12.2.2.2.2.2

private theorem arenaExt_refl_m (ar : ArenaState) : ar.Extends ar :=
  ⟨rfl, rfl, Nat.le_refl _, fun _ h => h⟩

private theorem arenaExt_trans_m {a1 a2 a3 : ArenaState}
    (h12 : a1.Extends a2) (h23 : a2.Extends a3) : a1.Extends a3 :=
  ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, Nat.le_trans h12.2.2.1 h23.2.2.1,
    fun k hk => h23.2.2.2 k (h12.2.2.2 k hk)⟩

private theorem biDen_mono_m {s1 s2 : PoolState} {h : BitVec 64} {z : Int}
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

private theorem biListDen_getElem_m {st : PoolState} :
    ∀ {hs : List (BitVec 64)} {zs : List Int} {i : Nat}
      (hh : i < hs.length) (hz : i < zs.length),
      BigIntListDenotes st hs zs → BigInt.Denotes st (hs[i]'hh) (zs[i]'hz)
  | _ :: _, _ :: _, 0, _, _, ⟨h, _⟩ => h
  | _ :: _, _ :: _, _ + 1, hh, hz, ⟨_, t⟩ =>
      biListDen_getElem_m (Nat.lt_of_succ_lt_succ hh) (Nat.lt_of_succ_lt_succ hz) t

private theorem biListDen_of_getElem_m {st : PoolState} :
    ∀ {hs : List (BitVec 64)} {zs : List Int},
      hs.length = zs.length →
      (∀ (i : Nat) (hh : i < hs.length) (hz : i < zs.length),
        BigInt.Denotes st (hs[i]'hh) (zs[i]'hz)) →
      BigIntListDenotes st hs zs
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, hlen, hall =>
      ⟨hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _),
       biListDen_of_getElem_m (Nat.succ.inj hlen) fun i hh hz =>
         hall (i + 1) (Nat.succ_lt_succ hh) (Nat.succ_lt_succ hz)⟩

private theorem flintArena_retire_region_m {arPtr a : BitVec 64} {n : Nat} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : n ≤ 2 ^ 64)
    (hm : (FlintArenaAt arPtr ar ⋆ region a n ⋆ R) m) :
    (FlintArenaAt arPtr (ar.retire (inRange a n)) ⋆ R) m := by
  have h1 : (region a n ⋆ (FlintArenaAt arPtr ar ⋆ R)) m := by fperm hm
  have h2 : (MemDom (inRange a n) ⋆ (FlintArenaAt arPtr ar ⋆ R)) m :=
    sep_mono (fun _ ha => region_to_memDom hfit ha) h1
  unfold FlintArenaAt at h2 ⊢
  unfold ArenaState.retire
  have h3 : ((MemDom ar.retired ⋆ MemDom (inRange a n)) ⋆
      (cell64 arPtr ar.bufPtr ⋆ cell64 (arPtr + 8#64) (BitVec.ofNat 64 ar.top) ⋆
       cell64 (arPtr + 16#64) (BitVec.ofNat 64 ar.cap) ⋆
       region (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar.cap - ar.top) ⋆ R)) m := by fperm h2
  have h4 : (MemDom (fun k => ar.retired k ∨ inRange a n k) ⋆
      (cell64 arPtr ar.bufPtr ⋆ cell64 (arPtr + 8#64) (BitVec.ofNat 64 ar.top) ⋆
       cell64 (arPtr + 16#64) (BitVec.ofNat 64 ar.cap) ⋆
       region (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar.cap - ar.top) ⋆ R)) m :=
    sep_mono (fun _ hu => by
      rcases sep_iff.mp hu with ⟨m1, m2, rfl, _, hm1, hm2⟩
      intro k; rw [union_eq, mem_union_iff, hm1 k, hm2 k]) h3
  fperm h4

private theorem flintArena_retire_array64_m {arPtr a : BitVec 64} {ar : ArenaState}
    {ws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : 8 * ws.length ≤ 2 ^ 64)
    (hm : (FlintArenaAt arPtr ar ⋆ array64 a ws ⋆ R) m) :
    (FlintArenaAt arPtr (ar.retire (inRange a (8 * ws.length))) ⋆ R) m := by
  have h1 : (array64 a ws ⋆ (FlintArenaAt arPtr ar ⋆ R)) m := by fperm hm
  have h2 : (region a (8 * ws.length) ⋆ (FlintArenaAt arPtr ar ⋆ R)) m :=
    sep_mono (fun _ ha => array64_to_region hfit ha) h1
  exact flintArena_retire_region_m hfit (by fperm h2)

private theorem array32_to_region_m {a : BitVec 64} :
    ∀ {xs : List (BitVec 32)} {m : Mem 64},
      4 * xs.length ≤ 2 ^ 64 → array (t := i32) a xs m → region a (4 * xs.length) m
  | [], m, _, hm => by simpa [array, region_zero] using hm
  | x :: rest, m, hfit, hm => by
      obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
      have hr1 : region a 4 m1 := cell_to_region (b := 4) h1
      have hfit' : 4 * rest.length ≤ 2 ^ 64 := by simp at hfit; omega
      have h2' : array (t := i32) (a + 4#64) rest m2 := by simpa [Ty.bytes, Ty.size, i32] using h2
      have hr2 : region (a + 4#64) (4 * rest.length) m2 := array32_to_region_m hfit' h2'
      have hsum : 4 + 4 * rest.length = 4 * (x :: rest).length := by simp; omega
      rw [← region_merge_eq (a := a) hsum hfit]
      exact sep_iff.mpr ⟨m1, m2, hu, hd, hr1, hr2⟩

private theorem flintArena_retire_array32_m {arPtr a : BitVec 64} {ar : ArenaState}
    {es : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : 4 * es.length ≤ 2 ^ 64)
    (hm : (FlintArenaAt arPtr ar ⋆ array (t := i32) a es ⋆ R) m) :
    (FlintArenaAt arPtr (ar.retire (inRange a (4 * es.length))) ⋆ R) m := by
  have h1 : (array (t := i32) a es ⋆ (FlintArenaAt arPtr ar ⋆ R)) m := by fperm hm
  have h2 : (region a (4 * es.length) ⋆ (FlintArenaAt arPtr ar ⋆ R)) m :=
    sep_mono (fun _ ha => array32_to_region_m hfit ha) h1
  exact flintArena_retire_region_m hfit (by fperm h2)

/-! ## 1. `brep_qpoly_transfer_wp` (`7`) -/

public theorem brep_qpoly_transfer_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hBi : Γ.Has "brep_bi_transfer" brepBiTransferSpec) :
    ∀ xs m Q X, brepQpolyTransferSpec xs m Q X → Func.wp Γ brep_qpoly_transfer.body xs m Q X := by
  dsimp [brep_qpoly_transfer]
  rintro ⟨dstCtx, dstP, srcPool, srcP, ⟨⟩⟩ m Q X
    ⟨stDst, stSrc, arDst, P, R, hDstWf, hSrcWf, hArWf, hm, hQ⟩
  have hmCtx : (FlintPolyCtxAt dstCtx stDst arDst ⋆ (FmpqPolyEmptySlot dstP ⋆
      BiPool.At srcPool stSrc ⋆ FmpqPolyAt stSrc srcP P ⋆ R)) m := by fperm hm
  rcases sep_iff.mp hmCtx with ⟨mC, mR1, huC, hdC, ⟨poolPtr, arenaPtr, hmC⟩, hmR1⟩
  have hmUnp0 : (FmpqPolyEmptySlot dstP ⋆ (FmpqPolyAt stSrc srcP P ⋆
      (cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
       BiPool.At poolPtr stDst ⋆ FlintArenaAt arenaPtr arDst ⋆
       BiPool.At srcPool stSrc ⋆ R))) m := by
    have h0 := sep_iff.mpr ⟨mC, mR1, huC, hdC, hmC, hmR1⟩
    fperm h0
  rcases sep_iff.mp hmUnp0 with ⟨mE, mR2, huE, hdE, ⟨dstC0, dstD0, hmE⟩, hmR2⟩
  rcases sep_iff.mp hmR2 with ⟨mS, mR3, huS, hdS,
    ⟨cs, denNat, hdenPos, hcsNorm, hcsNil, hcsGcd, hPeq,
     scPtr, shd, shs, stail, hdenNe0, hshsLen, hshsAlloc, hshsDen, hshdDen, hmS⟩, hmR3⟩
  have hflat : (cell64 dstP dstC0 ⋆ cell64 (dstP + 8#64) dstD0 ⋆
      cell64 (dstP + 16#64) 0#64 ⋆ cell64 (dstP + 24#64) 0#64 ⋆
      cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) shd ⋆
      cell64 (srcP + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (srcP + 24#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
      array64 scPtr (shs ++ stail) ⋆
      cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
      BiPool.At poolPtr stDst ⋆ FlintArenaAt arenaPtr arDst ⋆
      BiPool.At srcPool stSrc ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨mE, mR2, huE, hdE, hmE, sep_iff.mpr ⟨mS, mR3, huS, hdS, hmS, hmR3⟩⟩
    fperm h0
  have hPackCtxSrc : ∀ {st1 ar1 m1} {Pdst : Mem 64 → Prop},
      (Pdst ⋆ cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) shd ⋆
       cell64 (srcP + 16#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (srcP + 24#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
       array64 scPtr (shs ++ stail) ⋆
       cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
       BiPool.At poolPtr st1 ⋆ FlintArenaAt arenaPtr ar1 ⋆
       BiPool.At srcPool stSrc ⋆ R) m1 →
      (FlintPolyCtxAt dstCtx st1 ar1 ⋆ Pdst ⋆ BiPool.At srcPool stSrc ⋆
       FmpqPolyAt stSrc srcP P ⋆ R) m1 := by
    intro st1 ar1 m1 Pdst hm1
    have h1 : ((cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
        BiPool.At poolPtr st1 ⋆ FlintArenaAt arenaPtr ar1) ⋆
      (Pdst ⋆ (BiPool.At srcPool stSrc ⋆
        ((cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) shd ⋆
          cell64 (srcP + 16#64) (BitVec.ofNat 64 cs.length) ⋆
          cell64 (srcP + 24#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
          array64 scPtr (shs ++ stail)) ⋆ R)))) m1 := by fperm hm1
    rcases sep_iff.mp h1 with ⟨ma, mb, hua, hda, hma, hmb⟩
    rcases sep_iff.mp hmb with ⟨mc, md, huc, hdc, hmc, hmd⟩
    rcases sep_iff.mp hmd with ⟨me, mf, hue, hde, hme, hmf⟩
    rcases sep_iff.mp hmf with ⟨mg, mh, hug, hdg, hmg, hmh⟩
    have hCtx : FlintPolyCtxAt dstCtx st1 ar1 ma := ⟨poolPtr, arenaPtr, hma⟩
    have hSrc : FmpqPolyAt stSrc srcP P mg :=
      ⟨cs, denNat, hdenPos, hcsNorm, hcsNil, hcsGcd, hPeq,
       scPtr, shd, shs, stail, hdenNe0, hshsLen, hshsAlloc, hshsDen, hshdDen, hmg⟩
    have h2 := sep_iff.mpr ⟨ma, mb, hua, hda, hCtx,
      sep_iff.mpr ⟨mc, md, huc, hdc, hmc,
        sep_iff.mpr ⟨me, mf, hue, hde, hme,
          sep_iff.mpr ⟨mg, mh, hug, hdg, hSrc, hmh⟩⟩⟩⟩
    fperm h2
  unfold Func.wp brep_qpoly_transfer_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        -- len == 0: empty fmpq_poly_t!
        have hcsEmpty : cs = [] := by
          have h0 : BitVec.ofNat 64 cs.length = 0#64 := by assumption
          have h1 := congrArg BitVec.toNat h0
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
          exact List.eq_nil_of_length_eq_zero h1
        have hden1 : denNat = 1 := hcsNil hcsEmpty
        apply (hQ 1#64 stDst arDst _ (Or.inr rfl) hDstWf (poolExt_refl_m stDst)
          hArWf (arenaExt_refl_m arDst)).1 rfl
        apply hPackCtxSrc (Pdst := FmpqPolyAt stDst dstP P)
        have hnil : ∀ m0, (cell64 dstP 0#64 ⋆ cell64 (dstP + 8#64) 3#64 ⋆
            cell64 (dstP + 16#64) 0#64 ⋆ cell64 (dstP + 24#64) 0#64) m0 →
            FmpqPolyAt stDst dstP P m0 := by
          intro m0 hm0
          refine ⟨[], 1, Nat.zero_lt_one, by subst hcsEmpty; exact hcsNorm,
            fun _ => rfl, fun h => absurd rfl h, by subst hcsEmpty; subst hden1; exact hPeq,
            0#64, 3#64, [], [], by decide, rfl, by decide, trivial,
            BigInt.Denotes.one stDst, ?_⟩
          simp only [List.append_nil, array64, List.length_nil]
          fperm hm0
        apply sep_apply_m (P := FmpqPolyAt stDst dstP P ⋆
          (cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) shd ⋆
           cell64 (srcP + 16#64) (BitVec.ofNat 64 cs.length) ⋆
           cell64 (srcP + 24#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
           array64 scPtr (shs ++ stail) ⋆ cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
           BiPool.At poolPtr stDst ⋆ FlintArenaAt arenaPtr arDst ⋆ BiPool.At srcPool stSrc ⋆ R))
          (fun h => by fperm h)
        apply sep_lift_lm hnil; fperm
    · ftactic =>
        have hcsPos : 0 < cs.length := Classical.byContradiction fun h0 => by
          have hne : BitVec.ofNat 64 cs.length ≠ 0#64 := by assumption
          have hz : cs.length = 0 := by omega
          exact hne (by simp [hz])
        have hmul8 : (BitVec.ofNat 64 cs.length * (8 : BitVec 64)).toNat = 8 * cs.length := by
          c0_grind
        have hldArena : loadVal m i64 (dstCtx + 8#64) = some arenaPtr :=
          loadVal_cell64 (R := cell64 dstP dstC0 ⋆ cell64 (dstP + 8#64) dstD0 ⋆
            cell64 (dstP + 16#64) 0#64 ⋆ cell64 (dstP + 24#64) 0#64 ⋆
            cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) shd ⋆
            cell64 (srcP + 16#64) (BitVec.ofNat 64 cs.length) ⋆
            cell64 (srcP + 24#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
            array64 scPtr (shs ++ stail) ⋆ cell64 dstCtx poolPtr ⋆
            BiPool.At poolPtr stDst ⋆ FlintArenaAt arenaPtr arDst ⋆
            BiPool.At srcPool stSrc ⋆ R) (by fperm hflat)
        wp_unfold
        refine ⟨arenaPtr, hldArena, ?_⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
            refine ⟨arDst, cell64 dstP dstC0 ⋆ cell64 (dstP + 8#64) dstD0 ⋆
              cell64 (dstP + 16#64) 0#64 ⋆ cell64 (dstP + 24#64) 0#64 ⋆
              cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) shd ⋆
              cell64 (srcP + 16#64) (BitVec.ofNat 64 cs.length) ⋆
              cell64 (srcP + 24#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
              array64 scPtr (shs ++ stail) ⋆ cell64 dstCtx poolPtr ⋆
              cell64 (dstCtx + 8#64) arenaPtr ⋆
              BiPool.At poolPtr stDst ⋆ BiPool.At srcPool stSrc ⋆ R, hArWf, by fperm hflat, ?_⟩
            dsimp only
            intro nbuf m1 hres
            have hreq : (if (BitVec.ofNat 64 cs.length * (8 : BitVec 64)).toNat = 0 then 8
                else (BitVec.ofNat 64 cs.length * (8 : BitVec 64)).toNat) = 8 * cs.length := by
              rw [hmul8]; split <;> omega
            have hal : (((if (BitVec.ofNat 64 cs.length * (8 : BitVec 64)).toNat = 0 then 8
                else (BitVec.ofNat 64 cs.length * (8 : BitVec 64)).toNat) + 7) / 8) * 8 =
                8 * cs.length := by
              rw [hreq]; omega
            rw [hal] at hres
            rcases hres with ⟨rfl, hm1⟩ | ⟨_, hnbNe, _, har1Wf, har1Ext, hm1⟩
            · sym =>
                fsteps_nogrp
                ftactic =>
                  apply (hQ 0#64 stDst arDst m1 (Or.inl rfl) hDstWf (poolExt_refl_m stDst)
                    hArWf (arenaExt_refl_m arDst)).2 rfl
                  apply hPackCtxSrc
                  have hEm : ∀ m0, (cell64 dstP dstC0 ⋆ cell64 (dstP + 8#64) dstD0 ⋆
                      cell64 (dstP + 16#64) 0#64 ⋆ cell64 (dstP + 24#64) 0#64) m0 →
                      FmpqPolyEmptySlot dstP m0 := fun _ hm0 => ⟨dstC0, dstD0, hm0⟩
                  apply sep_apply_m (P := FmpqPolyEmptySlot dstP ⋆
                    (cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) shd ⋆
                     cell64 (srcP + 16#64) (BitVec.ofNat 64 cs.length) ⋆
                     cell64 (srcP + 24#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
                     array64 scPtr (shs ++ stail) ⋆ cell64 dstCtx poolPtr ⋆
                     cell64 (dstCtx + 8#64) arenaPtr ⋆ BiPool.At poolPtr stDst ⋆
                     FlintArenaAt arenaPtr arDst ⋆ BiPool.At srcPool stSrc ⋆ R))
                    (fun h => by fperm h)
                  apply sep_lift_lm hEm; fperm hm1
            · let ar1 := arDst.bump (8 * cs.length)
              have hm1' : (region nbuf (8 * cs.length) ⋆
                  (FlintArenaAt arenaPtr ar1 ⋆
                   cell64 dstP dstC0 ⋆ cell64 (dstP + 8#64) dstD0 ⋆
                   cell64 (dstP + 16#64) 0#64 ⋆ cell64 (dstP + 24#64) 0#64 ⋆
                   cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) shd ⋆
                   cell64 (srcP + 16#64) (BitVec.ofNat 64 cs.length) ⋆
                   cell64 (srcP + 24#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
                   array64 scPtr (shs ++ stail) ⋆ cell64 dstCtx poolPtr ⋆
                   cell64 (dstCtx + 8#64) arenaPtr ⋆
                   BiPool.At poolPtr stDst ⋆ BiPool.At srcPool stSrc ⋆ R)) m1 := by fperm hm1
              obtain ⟨ws0, hws0Len, hmWs0⟩ := region_to_array64_sep_mp (by omega) hm1'
              have hldPool : loadVal m1 i64 dstCtx = some poolPtr :=
                loadVal_cell64 (R := array64 nbuf ws0 ⋆ FlintArenaAt arenaPtr ar1 ⋆
                  cell64 dstP dstC0 ⋆ cell64 (dstP + 8#64) dstD0 ⋆
                  cell64 (dstP + 16#64) 0#64 ⋆ cell64 (dstP + 24#64) 0#64 ⋆
                  cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) shd ⋆
                  cell64 (srcP + 16#64) (BitVec.ofNat 64 cs.length) ⋆
                  cell64 (srcP + 24#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
                  array64 scPtr (shs ++ stail) ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
                  BiPool.At poolPtr stDst ⋆ BiPool.At srcPool stSrc ⋆ R) (by fperm hmWs0)
              have hldDen : loadVal m1 i64 (srcP + 8#64) = some shd :=
                loadVal_cell64 (R := array64 nbuf ws0 ⋆ FlintArenaAt arenaPtr ar1 ⋆
                  cell64 dstP dstC0 ⋆ cell64 (dstP + 8#64) dstD0 ⋆
                  cell64 (dstP + 16#64) 0#64 ⋆ cell64 (dstP + 24#64) 0#64 ⋆
                  cell64 srcP scPtr ⋆
                  cell64 (srcP + 16#64) (BitVec.ofNat 64 cs.length) ⋆
                  cell64 (srcP + 24#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
                  array64 scPtr (shs ++ stail) ⋆ cell64 dstCtx poolPtr ⋆
                  cell64 (dstCtx + 8#64) arenaPtr ⋆
                  BiPool.At poolPtr stDst ⋆ BiPool.At srcPool stSrc ⋆ R) (by fperm hmWs0)
              wp_unfold
              refine ⟨fun h0 => absurd h0 hnbNe, fun _ => ⟨poolPtr, hldPool, shd, hldDen, ?_⟩⟩
              apply wp_call_of_spec; apply hBi; dsimp only [vals, Arg.val]
              refine ⟨stDst, stSrc, (denNat : Int),
                array64 nbuf ws0 ⋆ FlintArenaAt arenaPtr ar1 ⋆
                cell64 dstP dstC0 ⋆ cell64 (dstP + 8#64) dstD0 ⋆
                cell64 (dstP + 16#64) 0#64 ⋆ cell64 (dstP + 24#64) 0#64 ⋆
                cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) shd ⋆
                cell64 (srcP + 16#64) (BitVec.ofNat 64 cs.length) ⋆
                cell64 (srcP + 24#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
                array64 scPtr (shs ++ stail) ⋆ cell64 dstCtx poolPtr ⋆
                cell64 (dstCtx + 8#64) arenaPtr ⋆ R,
                hDstWf, hSrcWf, hshdDen, by fperm hmWs0, ?_⟩
              intro denH st1 m2 hst1Wf hext1 hdenHDen hm2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    -- den == BI_OOM: retire nbuf and return 0
                    let arRet := ar1.retire (inRange nbuf (8 * ws0.length))
                    have harRetWf : arRet.Wf := ArenaState.Wf.retire har1Wf
                    have harRetExt : arDst.Extends arRet :=
                      arenaExt_trans_m har1Ext (ArenaState.Extends.retire ar1 _)
                    have hm2Rearr : (FlintArenaAt arenaPtr ar1 ⋆ array64 nbuf ws0 ⋆
                        (cell64 dstP dstC0 ⋆ cell64 (dstP + 8#64) dstD0 ⋆
                         cell64 (dstP + 16#64) 0#64 ⋆ cell64 (dstP + 24#64) 0#64 ⋆
                         cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) shd ⋆
                         cell64 (srcP + 16#64) (BitVec.ofNat 64 cs.length) ⋆
                         cell64 (srcP + 24#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
                         array64 scPtr (shs ++ stail) ⋆ cell64 dstCtx poolPtr ⋆
                         cell64 (dstCtx + 8#64) arenaPtr ⋆ BiPool.At poolPtr st1 ⋆
                         BiPool.At srcPool stSrc ⋆ R)) m2 := by fperm hm2
                    have hmRet := flintArena_retire_array64_m (by omega) hm2Rearr
                    apply (hQ 0#64 st1 arRet m2 (Or.inl rfl) hst1Wf hext1 harRetWf harRetExt).2 rfl
                    apply hPackCtxSrc
                    have hEm : ∀ m0, (cell64 dstP dstC0 ⋆ cell64 (dstP + 8#64) dstD0 ⋆
                        cell64 (dstP + 16#64) 0#64 ⋆ cell64 (dstP + 24#64) 0#64) m0 →
                        FmpqPolyEmptySlot dstP m0 := fun _ hm0 => ⟨dstC0, dstD0, hm0⟩
                    apply sep_apply_m (P := FmpqPolyEmptySlot dstP ⋆
                      (cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) shd ⋆
                       cell64 (srcP + 16#64) (BitVec.ofNat 64 cs.length) ⋆
                       cell64 (srcP + 24#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
                       array64 scPtr (shs ++ stail) ⋆ cell64 dstCtx poolPtr ⋆
                       cell64 (dstCtx + 8#64) arenaPtr ⋆ BiPool.At poolPtr st1 ⋆
                       FlintArenaAt arenaPtr arRet ⋆ BiPool.At srcPool stSrc ⋆ R))
                      (fun h => by fperm h)
                    apply sep_lift_lm hEm; fperm hmRet
                · ftactic =>
                    have hdenHDen' : BigInt.Denotes st1 denH (denNat : Int) :=
                      hdenHDen (by assumption)
                    floop_inv
                      (inv := fun (i, ()) ml =>
                        i.toNat ≤ cs.length ∧
                        ∃ (stCur : PoolState) (ws : List (BitVec 64)),
                          stCur.Wf ∧ st1.Extends stCur ∧ ws.length = cs.length ∧
                          (∀ (j : Nat), j < i.toNat → ∀ (hw : j < ws.length) (hp : j < cs.length),
                            BigInt.Denotes stCur (ws[j]'hw) (cs[j]'hp)) ∧
                          (array64 nbuf ws ⋆ FlintArenaAt arenaPtr ar1 ⋆
                           cell64 dstP dstC0 ⋆ cell64 (dstP + 8#64) dstD0 ⋆
                           cell64 (dstP + 16#64) 0#64 ⋆ cell64 (dstP + 24#64) 0#64 ⋆
                           cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) shd ⋆
                           cell64 (srcP + 16#64) (BitVec.ofNat 64 cs.length) ⋆
                           cell64 (srcP + 24#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
                           array64 scPtr (shs ++ stail) ⋆
                           cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
                           BiPool.At poolPtr stCur ⋆ BiPool.At srcPool stSrc ⋆ R) ml)
                      (μ := fun (i, ()) => cs.length - i.toNat)
                    · fjump
                      exact ⟨Nat.zero_le _, st1, ws0, hst1Wf, poolExt_refl_m st1, hws0Len,
                        fun j hj _ _ => by change j < 0 at hj; omega, by fperm hm2⟩
                    · rename_i J ih hiLe stCur ws hstCurWf hextCur hwsLen hDenCur hmL
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hiLt : i.toNat < cs.length := by
                              have hlt := hc
                              rw [Nat.mod_eq_of_lt (by omega)] at hlt
                              exact hlt
                            have hiShs : i.toNat < shs.length := by omega
                            have hdivI : (i * 8#64).toNat / 8 = i.toNat := by c0_grind
                            have hscElem : (shs ++ stail)[(i * 8#64).toNat / 8]'(by
                                rw [hdivI, List.length_append]; omega) = shs[i.toNat]'hiShs := by
                              simp only [hdivI, List.getElem_append_left hiShs]
                            have hBiDenI : BigInt.Denotes stSrc
                                ((shs ++ stail)[(i * 8#64).toNat / 8]'(by
                                  rw [hdivI, List.length_append]; omega)) (cs[i.toNat]'hiLt) := by
                              rw [hscElem]; exact biListDen_getElem_m hiShs hiLt hshsDen
                            apply wp_call_of_spec; apply hBi; dsimp only [vals, Arg.val]
                            refine ⟨stCur, stSrc, cs[i.toNat]'hiLt,
                              array64 nbuf ws ⋆ FlintArenaAt arenaPtr ar1 ⋆
                              cell64 dstP dstC0 ⋆ cell64 (dstP + 8#64) dstD0 ⋆
                              cell64 (dstP + 16#64) 0#64 ⋆ cell64 (dstP + 24#64) 0#64 ⋆
                              cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) shd ⋆
                              cell64 (srcP + 16#64) (BitVec.ofNat 64 cs.length) ⋆
                              cell64 (srcP + 24#64) (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
                              array64 scPtr (shs ++ stail) ⋆
                              cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆ R,
                              hstCurWf, hSrcWf, hBiDenI, by fperm hmL, ?_⟩
                            intro ch stNxt m3 hstNxtWf hextStep hChDen hm3
                            have hext1Nxt := poolExt_trans_m hextCur hextStep
                            have hextTot := poolExt_trans_m hext1 hext1Nxt
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  let arRet := ar1.retire (inRange nbuf (8 * ws.length))
                                  have harRetWf : arRet.Wf := ArenaState.Wf.retire har1Wf
                                  have harRetExt : arDst.Extends arRet :=
                                    arenaExt_trans_m har1Ext (ArenaState.Extends.retire ar1 _)
                                  have hm3Rearr : (FlintArenaAt arenaPtr ar1 ⋆ array64 nbuf ws ⋆
                                      (cell64 dstP dstC0 ⋆ cell64 (dstP + 8#64) dstD0 ⋆
                                       cell64 (dstP + 16#64) 0#64 ⋆ cell64 (dstP + 24#64) 0#64 ⋆
                                       cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) shd ⋆
                                       cell64 (srcP + 16#64) (BitVec.ofNat 64 cs.length) ⋆
                                       cell64 (srcP + 24#64)
                                         (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
                                       array64 scPtr (shs ++ stail) ⋆ cell64 dstCtx poolPtr ⋆
                                       cell64 (dstCtx + 8#64) arenaPtr ⋆ BiPool.At poolPtr stNxt ⋆
                                       BiPool.At srcPool stSrc ⋆ R)) m3 := by fperm hm3
                                  have hmRet := flintArena_retire_array64_m (by omega) hm3Rearr
                                  apply (hQ 0#64 stNxt arRet m3 (Or.inl rfl) hstNxtWf hextTot
                                    harRetWf harRetExt).2 rfl
                                  apply hPackCtxSrc
                                  have hEm : ∀ m0, (cell64 dstP dstC0 ⋆ cell64 (dstP + 8#64) dstD0 ⋆
                                      cell64 (dstP + 16#64) 0#64 ⋆ cell64 (dstP + 24#64) 0#64) m0 →
                                      FmpqPolyEmptySlot dstP m0 := fun _ hm0 => ⟨dstC0, dstD0, hm0⟩
                                  apply sep_apply_m (P := FmpqPolyEmptySlot dstP ⋆
                                    (cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) shd ⋆
                                     cell64 (srcP + 16#64) (BitVec.ofNat 64 cs.length) ⋆
                                     cell64 (srcP + 24#64)
                                       (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
                                     array64 scPtr (shs ++ stail) ⋆ cell64 dstCtx poolPtr ⋆
                                     cell64 (dstCtx + 8#64) arenaPtr ⋆ BiPool.At poolPtr stNxt ⋆
                                     FlintArenaAt arenaPtr arRet ⋆ BiPool.At srcPool stSrc ⋆ R))
                                    (fun h => by fperm h)
                                  apply sep_lift_lm hEm; fperm hmRet
                              · ftactic =>
                                  have hi1 : (i + 1).toNat = i.toNat + 1 := by
                                    change (i + 1#64).toNat = i.toNat + 1
                                    rw [BitVec.toNat_add,
                                      show (1#64 : BitVec 64).toNat = 1 from rfl,
                                      Nat.mod_eq_of_lt (by omega)]
                                  rw [hi1]; omega
                              · ftactic =>
                                  rename_i pk pk_h hpk _hmPost
                                  have hi1 : (i + 1).toNat = i.toNat + 1 := by
                                    change (i + 1#64).toNat = i.toNat + 1
                                    rw [BitVec.toNat_add,
                                      show (1#64 : BitVec 64).toNat = 1 from rfl,
                                      Nat.mod_eq_of_lt (by omega)]
                                  have hChDen' : BigInt.Denotes stNxt ch (cs[i.toNat]'hiLt) :=
                                    hChDen (by assumption)
                                  have hpkEq : pk = ws.set i.toNat ch := by
                                    rw [pk_h]; simp only [hdivI]
                                  refine ⟨by rw [hi1]; omega, stNxt, pk, hstNxtWf, hext1Nxt,
                                    hpk.trans hwsLen, fun j hj hw hp => ?_, by fperm⟩
                                  rw [hi1] at hj
                                  simp only [hpkEq]
                                  by_cases hjEq : j = i.toNat
                                  · subst hjEq; simp only [List.getElem_set_self]; exact hChDen'
                                  · simp only [List.getElem_set_ne (Ne.symm hjEq)]
                                    exact biDen_mono_m hextStep (hDenCur j (by omega) (by omega) hp)
                        · ftactic =>
                            have hiEq : i.toNat = cs.length := by
                              have hge := hc
                              rw [Nat.mod_eq_of_lt (by omega)] at hge
                              omega
                            sym =>
                              fsteps
                              tactic =>
                                apply (hQ 1#64 stCur ar1 _ (Or.inr rfl) hstCurWf
                                  (poolExt_trans_m hext1 hextCur) har1Wf har1Ext).1 rfl
                                apply hPackCtxSrc
                                have hDenAll : BigIntListDenotes stCur ws cs :=
                                  biListDen_of_getElem_m hwsLen fun j hj1 hj2 =>
                                    hDenCur j (by omega) hj1 hj2
                                have hPack : ∀ m0, (cell64 dstP nbuf ⋆
                                    cell64 (dstP + 8#64) denH ⋆
                                    cell64 (dstP + 16#64) (BitVec.ofNat 64 cs.length) ⋆
                                    cell64 (dstP + 24#64) (BitVec.ofNat 64 cs.length) ⋆
                                    array64 nbuf ws) m0 → FmpqPolyAt stCur dstP P m0 := by
                                  intro m0 hm0
                                  refine ⟨cs, denNat, hdenPos, hcsNorm, hcsNil, hcsGcd, hPeq,
                                    nbuf, denH, ws, [], hdenNe0, hwsLen, by simp [hwsLen]; omega,
                                    hDenAll, biDen_mono_m hextCur hdenHDen', ?_⟩
                                  simpa [hwsLen] using hm0
                                apply sep_apply_m (P := FmpqPolyAt stCur dstP P ⋆
                                  (cell64 srcP scPtr ⋆ cell64 (srcP + 8#64) shd ⋆
                                   cell64 (srcP + 16#64) (BitVec.ofNat 64 cs.length) ⋆
                                   cell64 (srcP + 24#64)
                                     (BitVec.ofNat 64 (shs.length + stail.length)) ⋆
                                   array64 scPtr (shs ++ stail) ⋆ cell64 dstCtx poolPtr ⋆
                                   cell64 (dstCtx + 8#64) arenaPtr ⋆ BiPool.At poolPtr stCur ⋆
                                   FlintArenaAt arenaPtr ar1 ⋆ BiPool.At srcPool stSrc ⋆ R))
                                  (fun h => by fperm h)
                                apply sep_lift_lm hPack; fperm

#assert_std3 brep_qpoly_transfer_wp

/-! ## 2. `brep_mpoly_transfer_wp` (`8`) -/

private theorem mpoly_nvars_lt_264_of_pos {ePtr : BitVec 64} {P : FmpzMpoly}
    {eTail : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hcanon : mpolyIsCanonical P) (hpos : 0 < P.terms.length)
    (hm : (array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ R) m) :
    P.nvars < 2 ^ 64 := by
  rcases sep_iff.mp hm with ⟨m1, _, _, _, h1, _⟩
  have hle := array32_len_le h1
  have hlen : (mpolyEncodeExps P.terms).length = P.terms.length * P.nvars :=
    mpolyEncodeExps_length fun t ht => (hcanon.1 t ht).2
  rw [List.length_append, hlen] at hle
  have h1mul : P.nvars ≤ P.terms.length * P.nvars := Nat.le_mul_of_pos_left _ hpos
  omega

private theorem list_eq_of_getElem_u32 {xs ys : List (BitVec 32)}
    (hlen : xs.length = ys.length)
    (heq : ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), xs[i]'hx = ys[i]'hy) :
    xs = ys :=
  List.ext_getElem hlen fun i hx hy => heq i hx hy

private theorem mpoly_pack_ctx_src
    {dstCtx poolPtr arenaPtr srcPool srcM scPtr sePtr : BitVec 64}
    {st1 stSrc : PoolState} {ar1 : ArenaState} {P : FmpzMpoly}
    {shs scTail : List (BitVec 64)} {seTail : List (BitVec 32)}
    {Pdst R : Mem 64 → Prop} {m1 : Mem 64}
    (hPcanon : mpolyIsCanonical P)
    (hPu32 : ∀ t ∈ P.terms, ∀ e ∈ t.exp, e < 2 ^ 32)
    (hshsLen : shs.length = P.terms.length)
    (hAlloc56 : shs.length + scTail.length < 2 ^ 56)
    (heTailLen : seTail.length = scTail.length * P.nvars)
    (hshsDen : BigIntListDenotes stSrc shs (P.terms.map fun t => t.coeff))
    (hm1 : (Pdst ⋆ cell64 srcM scPtr ⋆ cell64 (srcM + 8#64) sePtr ⋆
      cell64 (srcM + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (srcM + 24#64) (BitVec.ofNat 64 (shs.length + scTail.length)) ⋆
      cell64 (srcM + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 scPtr (shs ++ scTail) ⋆
      array (t := i32) sePtr (mpolyEncodeExps P.terms ++ seTail) ⋆
      cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
      BiPool.At poolPtr st1 ⋆ FlintArenaAt arenaPtr ar1 ⋆
      BiPool.At srcPool stSrc ⋆ R) m1) :
    (FlintPolyCtxAt dstCtx st1 ar1 ⋆ Pdst ⋆ BiPool.At srcPool stSrc ⋆
      FmpzMpolyAt stSrc srcM P ⋆ R) m1 := by
  have h1 : ((cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
      BiPool.At poolPtr st1 ⋆ FlintArenaAt arenaPtr ar1) ⋆
    (Pdst ⋆ (BiPool.At srcPool stSrc ⋆
      ((cell64 srcM scPtr ⋆ cell64 (srcM + 8#64) sePtr ⋆
        cell64 (srcM + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
        cell64 (srcM + 24#64) (BitVec.ofNat 64 (shs.length + scTail.length)) ⋆
        cell64 (srcM + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
        array64 scPtr (shs ++ scTail) ⋆
        array (t := i32) sePtr (mpolyEncodeExps P.terms ++ seTail)) ⋆ R)))) m1 := by fperm hm1
  rcases sep_iff.mp h1 with ⟨ma, mb, hua, hda, hma, hmb⟩
  rcases sep_iff.mp hmb with ⟨mc, md, huc, hdc, hmc, hmd⟩
  rcases sep_iff.mp hmd with ⟨me, mf, hue, hde, hme, hmf⟩
  rcases sep_iff.mp hmf with ⟨mg, mh, hug, hdg, hmg, hmh⟩
  have hCtx : FlintPolyCtxAt dstCtx st1 ar1 ma := ⟨poolPtr, arenaPtr, hma⟩
  have hSrc : FmpzMpolyAt stSrc srcM P mg :=
    ⟨scPtr, sePtr, shs, scTail, seTail, hPcanon, hPu32, hshsLen, hAlloc56, heTailLen,
     hshsDen, hmg⟩
  have h2 := sep_iff.mpr ⟨ma, mb, hua, hda, hCtx,
    sep_iff.mpr ⟨mc, md, huc, hdc, hmc,
      sep_iff.mpr ⟨me, mf, hue, hde, hme,
        sep_iff.mpr ⟨mg, mh, hug, hdg, hSrc, hmh⟩⟩⟩⟩
  fperm h2

private theorem mpoly_pack_empty_slot {dstM dstC0 dstE0 dstNv0 : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 dstM dstC0 ⋆ cell64 (dstM + 8#64) dstE0 ⋆
      cell64 (dstM + 16#64) 0#64 ⋆ cell64 (dstM + 24#64) 0#64 ⋆
      cell64 (dstM + 32#64) dstNv0 ⋆ R) m) :
    (FmpzMpolyEmptySlot dstM ⋆ R) m := by
  have h0 : ((cell64 dstM dstC0 ⋆ cell64 (dstM + 8#64) dstE0 ⋆
      cell64 (dstM + 16#64) 0#64 ⋆ cell64 (dstM + 24#64) 0#64 ⋆
      cell64 (dstM + 32#64) dstNv0) ⋆ R) m := by fperm hm
  exact sep_lift_lm (fun _ hm0 => ⟨dstC0, dstE0, dstNv0, hm0⟩) h0

private theorem mpoly_pack_dst_nil {st : PoolState} {dstM : BitVec 64} {P : FmpzMpoly}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hPcanon : mpolyIsCanonical P)
    (hPu32 : ∀ t ∈ P.terms, ∀ e ∈ t.exp, e < 2 ^ 32)
    (hPnil : P.terms = [])
    (hm : (cell64 dstM 0#64 ⋆ cell64 (dstM + 8#64) 0#64 ⋆
      cell64 (dstM + 16#64) 0#64 ⋆ cell64 (dstM + 24#64) 0#64 ⋆
      cell64 (dstM + 32#64) (BitVec.ofNat 64 P.nvars) ⋆ R) m) :
    (FmpzMpolyAt st dstM P ⋆ R) m := by
  have h0 : ((cell64 dstM 0#64 ⋆ cell64 (dstM + 8#64) 0#64 ⋆
      cell64 (dstM + 16#64) 0#64 ⋆ cell64 (dstM + 24#64) 0#64 ⋆
      cell64 (dstM + 32#64) (BitVec.ofNat 64 P.nvars)) ⋆ R) m := by fperm hm
  refine sep_lift_lm (fun m0 hm0 => ?_) h0
  refine ⟨0#64, 0#64, [], [], [], hPcanon, hPu32, by simp [hPnil], by decide, by simp,
    by simp [hPnil]; trivial, ?_⟩
  simp only [hPnil, List.length_nil, List.append_nil, mpolyEncodeExps, List.flatMap_nil,
    array64, array]
  fperm hm0

private theorem mpoly_pack_dst_done {st : PoolState} {dstM cbuf ebuf : BitVec 64}
    {P : FmpzMpoly} {ws : List (BitVec 64)} {es : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hPcanon : mpolyIsCanonical P)
    (hPu32 : ∀ t ∈ P.terms, ∀ e ∈ t.exp, e < 2 ^ 32)
    (hwsLen : ws.length = P.terms.length) (hLen56 : P.terms.length < 2 ^ 56)
    (hDenAll : BigIntListDenotes st ws (P.terms.map fun t => t.coeff))
    (hEsEq : es = mpolyEncodeExps P.terms)
    (hm : (cell64 dstM cbuf ⋆ cell64 (dstM + 8#64) ebuf ⋆
      cell64 (dstM + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (dstM + 24#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (dstM + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cbuf ws ⋆ array (t := i32) ebuf es ⋆ R) m) :
    (FmpzMpolyAt st dstM P ⋆ R) m := by
  have h0 : ((cell64 dstM cbuf ⋆ cell64 (dstM + 8#64) ebuf ⋆
      cell64 (dstM + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (dstM + 24#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (dstM + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cbuf ws ⋆ array (t := i32) ebuf es) ⋆ R) m := by fperm hm
  refine sep_lift_lm (fun m0 hm0 => ?_) h0
  refine ⟨cbuf, ebuf, ws, [], [], hPcanon, hPu32, hwsLen, by simp [hwsLen]; omega, by simp,
    hDenAll, ?_⟩
  simpa [hwsLen, hEsEq] using hm0

private theorem mpoly_bv_add1_toNat {i : BitVec 64} {n : Nat}
    (hlt : i.toNat < n) (hn : n < 2 ^ 64) : (i + 1#64).toNat = i.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 800000 in
public theorem brep_mpoly_transfer_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hBi : Γ.Has "brep_bi_transfer" brepBiTransferSpec) :
    ∀ xs m Q X, brepMpolyTransferSpec xs m Q X →
      Func.wp Γ brep_mpoly_transfer.body xs m Q X := by
  dsimp [brep_mpoly_transfer]
  rintro ⟨dstCtx, dstM, srcPool, srcM, ⟨⟩⟩ m Q X
    ⟨stDst, stSrc, arDst, P, R, hDstWf, hSrcWf, hArWf, hm, hQ⟩
  have hmCtx : (FlintPolyCtxAt dstCtx stDst arDst ⋆ (FmpzMpolyEmptySlot dstM ⋆
      BiPool.At srcPool stSrc ⋆ FmpzMpolyAt stSrc srcM P ⋆ R)) m := by fperm hm
  rcases sep_iff.mp hmCtx with ⟨mC, mR1, huC, hdC, ⟨poolPtr, arenaPtr, hmC⟩, hmR1⟩
  have hmUnp0 : (FmpzMpolyEmptySlot dstM ⋆ (FmpzMpolyAt stSrc srcM P ⋆
      (cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
       BiPool.At poolPtr stDst ⋆ FlintArenaAt arenaPtr arDst ⋆
       BiPool.At srcPool stSrc ⋆ R))) m := by
    have h0 := sep_iff.mpr ⟨mC, mR1, huC, hdC, hmC, hmR1⟩; fperm h0
  rcases sep_iff.mp hmUnp0 with ⟨mE, mR2, huE, hdE, ⟨dstC0, dstE0, dstNv0, hmE⟩, hmR2⟩
  rcases sep_iff.mp hmR2 with ⟨mS, mR3, huS, hdS,
    ⟨scPtr, sePtr, shs, scTail, seTail, hPcanon, hPu32, hshsLen, hAlloc56, heTailLen,
     hshsDen, hmS⟩, hmR3⟩
  have hEncLen : (mpolyEncodeExps P.terms).length = P.terms.length * P.nvars :=
    mpolyEncodeExps_length fun t ht => (hPcanon.1 t ht).2
  let SrcCells : Mem 64 → Prop :=
    cell64 srcM scPtr ⋆ cell64 (srcM + 8#64) sePtr ⋆
    cell64 (srcM + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
    cell64 (srcM + 24#64) (BitVec.ofNat 64 (shs.length + scTail.length)) ⋆
    cell64 (srcM + 32#64) (BitVec.ofNat 64 P.nvars) ⋆ array64 scPtr (shs ++ scTail) ⋆
    array (t := i32) sePtr (mpolyEncodeExps P.terms ++ seTail)
  let DstEmpty : Mem 64 → Prop :=
    cell64 dstM dstC0 ⋆ cell64 (dstM + 8#64) dstE0 ⋆ cell64 (dstM + 16#64) 0#64 ⋆
    cell64 (dstM + 24#64) 0#64 ⋆ cell64 (dstM + 32#64) dstNv0
  have hflat : (cell64 dstM dstC0 ⋆ cell64 (dstM + 8#64) dstE0 ⋆ cell64 (dstM + 16#64) 0#64 ⋆
      cell64 (dstM + 24#64) 0#64 ⋆ cell64 (dstM + 32#64) dstNv0 ⋆ cell64 srcM scPtr ⋆
      cell64 (srcM + 8#64) sePtr ⋆ cell64 (srcM + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (srcM + 24#64) (BitVec.ofNat 64 (shs.length + scTail.length)) ⋆
      cell64 (srcM + 32#64) (BitVec.ofNat 64 P.nvars) ⋆ array64 scPtr (shs ++ scTail) ⋆
      array (t := i32) sePtr (mpolyEncodeExps P.terms ++ seTail) ⋆ cell64 dstCtx poolPtr ⋆
      cell64 (dstCtx + 8#64) arenaPtr ⋆ BiPool.At poolPtr stDst ⋆ FlintArenaAt arenaPtr arDst ⋆
      BiPool.At srcPool stSrc ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨mE, mR2, huE, hdE, hmE, sep_iff.mpr ⟨mS, mR3, huS, hdS, hmS, hmR3⟩⟩
    fperm h0
  have hPack : ∀ {st1 ar1 m1} {Pdst : Mem 64 → Prop},
      (Pdst ⋆ SrcCells ⋆ cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
       BiPool.At poolPtr st1 ⋆ FlintArenaAt arenaPtr ar1 ⋆ BiPool.At srcPool stSrc ⋆ R) m1 →
      (FlintPolyCtxAt dstCtx st1 ar1 ⋆ Pdst ⋆ BiPool.At srcPool stSrc ⋆
       FmpzMpolyAt stSrc srcM P ⋆ R) m1 := fun hm1 =>
    mpoly_pack_ctx_src hPcanon hPu32 hshsLen hAlloc56 heTailLen hshsDen
      (by dsimp only [SrcCells] at hm1; fperm hm1)
  have hFailEmpty : ∀ {st1 ar1 m1}, st1.Wf → stDst.Extends st1 → ar1.Wf → arDst.Extends ar1 →
      (DstEmpty ⋆ SrcCells ⋆ cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
       BiPool.At poolPtr st1 ⋆ FlintArenaAt arenaPtr ar1 ⋆ BiPool.At srcPool stSrc ⋆ R) m1 →
      Q (0#64, ()) m1 := fun h1 h2 h3 h4 hm1 =>
    (hQ 0#64 _ _ _ (Or.inl rfl) h1 h2 h3 h4).2 rfl (hPack (by
      have hEm := mpoly_pack_empty_slot (dstM := dstM) (m := _) (R := SrcCells ⋆
        cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆ BiPool.At poolPtr _ ⋆
        FlintArenaAt arenaPtr _ ⋆ BiPool.At srcPool stSrc ⋆ R)
        (by dsimp only [DstEmpty] at hm1; fperm hm1)
      fperm hEm))
  unfold Func.wp brep_mpoly_transfer_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hPnil : P.terms = [] := by
          have h0 : BitVec.ofNat 64 P.terms.length = 0#64 := by assumption
          have h1 := congrArg BitVec.toNat h0
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
          exact List.eq_nil_of_length_eq_zero h1
        apply (hQ 1#64 stDst arDst _ (Or.inr rfl) hDstWf (poolExt_refl_m stDst)
          hArWf (arenaExt_refl_m arDst)).1 rfl
        apply hPack
        apply sep_apply_m (P := FmpzMpolyAt stDst dstM P ⋆
          (SrcCells ⋆ cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
           BiPool.At poolPtr stDst ⋆ FlintArenaAt arenaPtr arDst ⋆
           BiPool.At srcPool stSrc ⋆ R)) (fun h => by fperm h)
        apply mpoly_pack_dst_nil (st := stDst) (dstM := dstM) hPcanon hPu32 hPnil
        dsimp only [SrcCells]; fperm
    · ftactic =>
        exact (hQ 0#64 stDst arDst m (Or.inl rfl) hDstWf (poolExt_refl_m stDst)
          hArWf (arenaExt_refl_m arDst)).2 rfl hm
    · ftactic =>
        exact (hQ 0#64 stDst arDst m (Or.inl rfl) hDstWf (poolExt_refl_m stDst)
          hArWf (arenaExt_refl_m arDst)).2 rfl hm
    · ftactic =>
        have hLenPos : 0 < P.terms.length := Classical.byContradiction fun h0 => by
          have hne : BitVec.ofNat 64 P.terms.length ≠ 0#64 := by assumption
          have hz : P.terms.length = 0 := by omega
          exact hne (by simp [hz])
        have hNv64 : P.nvars < 2 ^ 64 :=
          mpoly_nvars_lt_264_of_pos (ePtr := sePtr) (eTail := seTail) (m := mS) hPcanon hLenPos
            (R := cell64 srcM scPtr ⋆ cell64 (srcM + 8#64) sePtr ⋆
              cell64 (srcM + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
              cell64 (srcM + 24#64) (BitVec.ofNat 64 (shs.length + scTail.length)) ⋆
              cell64 (srcM + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
              array64 scPtr (shs ++ scTail)) (by fperm hmS)
        have hLenCap : P.terms.length ≤ 0x0FFFFFFF := by
          have hc1 : ¬ (268435455 : BitVec 64).toNat < P.terms.length % 2 ^ 64 := by assumption
          have h268 : (268435455 : BitVec 64).toNat = 268435455 := rfl
          rw [Nat.mod_eq_of_lt (by omega)] at hc1; omega
        have hNvCap : P.nvars ≤ 0x0FFFFFFF := by
          have hc2 : ¬ (268435455 : BitVec 64).toNat < P.nvars % 2 ^ 64 := by assumption
          have h268 : (268435455 : BitVec 64).toNat = 268435455 := rfl
          rw [Nat.mod_eq_of_lt hNv64] at hc2; omega
        let ec := P.terms.length * P.nvars
        have hEcountBound : ec ≤ 0x0FFFFFFF * 0x0FFFFFFF := Nat.mul_le_mul hLenCap hNvCap
        have hmul8 : (BitVec.ofNat 64 P.terms.length * (8 : BitVec 64)).toNat =
            8 * P.terms.length := by c0_grind
        have hldArena : loadVal m i64 (dstCtx + 8#64) = some arenaPtr :=
          loadVal_cell64 (R := DstEmpty ⋆ SrcCells ⋆ cell64 dstCtx poolPtr ⋆
            BiPool.At poolPtr stDst ⋆ FlintArenaAt arenaPtr arDst ⋆
            BiPool.At srcPool stSrc ⋆ R) (by dsimp only [DstEmpty, SrcCells]; fperm hflat)
        wp_unfold
        refine ⟨arenaPtr, hldArena, ?_⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
            refine ⟨arDst, DstEmpty ⋆ SrcCells ⋆ cell64 dstCtx poolPtr ⋆
              cell64 (dstCtx + 8#64) arenaPtr ⋆ BiPool.At poolPtr stDst ⋆
              BiPool.At srcPool stSrc ⋆ R, hArWf,
              by dsimp only [DstEmpty, SrcCells]; fperm hflat, ?_⟩
            dsimp only
            intro cbuf m1 hres1
            have hreq1 : (if (BitVec.ofNat 64 P.terms.length * (8 : BitVec 64)).toNat = 0 then 8
                else (BitVec.ofNat 64 P.terms.length * (8 : BitVec 64)).toNat) =
                8 * P.terms.length := by rw [hmul8]; split <;> omega
            have hal1 : (((if (BitVec.ofNat 64 P.terms.length * (8 : BitVec 64)).toNat = 0 then 8
                else (BitVec.ofNat 64 P.terms.length * (8 : BitVec 64)).toNat) + 7) / 8) * 8 =
                8 * P.terms.length := by rw [hreq1]; omega
            rw [hal1] at hres1
            rcases hres1 with ⟨rfl, hm1⟩ | ⟨_, hcbNe, _, har1Wf, har1Ext, hm1⟩
            · sym =>
                fsteps_nogrp
                ftactic =>
                  exact hFailEmpty hDstWf (poolExt_refl_m stDst) hArWf (arenaExt_refl_m arDst)
                    (by fperm hm1)
            · let ar1 := arDst.bump (8 * P.terms.length)
              have hm1' : (region cbuf (8 * P.terms.length) ⋆ (FlintArenaAt arenaPtr ar1 ⋆
                  DstEmpty ⋆ SrcCells ⋆ cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
                  BiPool.At poolPtr stDst ⋆ BiPool.At srcPool stSrc ⋆ R)) m1 := by fperm hm1
              obtain ⟨ws0, hws0Len, hmWs0⟩ := region_to_array64_sep_mp (by omega) hm1'
              have hEcBv : BitVec.ofNat 64 P.terms.length * BitVec.ofNat 64 P.nvars =
                  BitVec.ofNat 64 ec := by apply BitVec.eq_of_toNat_eq; c0_grind
              have hEcToNat :
                  (BitVec.ofNat 64 P.terms.length * BitVec.ofNat 64 P.nvars).toNat = ec := by
                rw [hEcBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hEcMod : P.terms.length % 2 ^ 64 * (P.nvars % 2 ^ 64) % 2 ^ 64 = ec := by
                rw [Nat.mod_eq_of_lt (show P.terms.length < 2 ^ 64 by omega),
                  Nat.mod_eq_of_lt (show P.nvars < 2 ^ 64 by omega)]
                exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hEcountBound
                  (by decide : 0x0FFFFFFF * 0x0FFFFFFF < 2 ^ 64))
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_join_group (ts := [i64])
                    (P := fun (ebuf, ()) ml =>
                      ∃ (arCur : ArenaState) (es0 : List (BitVec 32)),
                        arCur.Wf ∧ arDst.Extends arCur ∧ es0.length = ec ∧
                        (array64 cbuf ws0 ⋆ array (t := i32) ebuf es0 ⋆
                         FlintArenaAt arenaPtr arCur ⋆ DstEmpty ⋆ SrcCells ⋆
                         cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
                         BiPool.At poolPtr stDst ⋆ BiPool.At srcPool stSrc ⋆ R) ml)
                  · rintro _ ⟨ebuf, ⟨⟩⟩ m2 ⟨arCur, es0, harCurWf, harCurExt, hes0Len, hm2⟩
                    dsimp only [Blocks.get]
                    have hldPool : loadVal m2 i64 dstCtx = some poolPtr :=
                      loadVal_cell64 (R := array64 cbuf ws0 ⋆ array (t := i32) ebuf es0 ⋆
                        FlintArenaAt arenaPtr arCur ⋆ DstEmpty ⋆ SrcCells ⋆
                        cell64 (dstCtx + 8#64) arenaPtr ⋆ BiPool.At poolPtr stDst ⋆
                        BiPool.At srcPool stSrc ⋆ R) (by fperm hm2)
                    have hldSc : loadVal m2 i64 srcM = some scPtr :=
                      loadVal_cell64 (R := array64 cbuf ws0 ⋆ array (t := i32) ebuf es0 ⋆
                        FlintArenaAt arenaPtr arCur ⋆ DstEmpty ⋆
                        cell64 (srcM + 8#64) sePtr ⋆
                        cell64 (srcM + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
                        cell64 (srcM + 24#64) (BitVec.ofNat 64 (shs.length + scTail.length)) ⋆
                        cell64 (srcM + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
                        array64 scPtr (shs ++ scTail) ⋆
                        array (t := i32) sePtr (mpolyEncodeExps P.terms ++ seTail) ⋆
                        cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
                        BiPool.At poolPtr stDst ⋆ BiPool.At srcPool stSrc ⋆ R)
                        (by dsimp only [SrcCells] at hm2; fperm hm2)
                    wp_unfold
                    refine ⟨poolPtr, hldPool, scPtr, hldSc, ?_⟩
                    floop_inv
                      (inv := fun (i, ()) ml =>
                        i.toNat ≤ P.terms.length ∧
                        ∃ (stCur : PoolState) (ws : List (BitVec 64)),
                          stCur.Wf ∧ stDst.Extends stCur ∧ ws.length = P.terms.length ∧
                          (∀ (k : Nat), k < i.toNat →
                            ∀ (hw : k < ws.length) (hp : k < P.terms.length),
                              BigInt.Denotes stCur (ws[k]'hw) ((P.terms[k]'hp).coeff)) ∧
                          (array64 cbuf ws ⋆ array (t := i32) ebuf es0 ⋆
                           FlintArenaAt arenaPtr arCur ⋆ DstEmpty ⋆ SrcCells ⋆
                           cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
                           BiPool.At poolPtr stCur ⋆ BiPool.At srcPool stSrc ⋆ R) ml)
                      (μ := fun (i, ()) => P.terms.length - i.toNat)
                    · fjump
                      exact ⟨Nat.zero_le _, stDst, ws0, hDstWf, poolExt_refl_m stDst, hws0Len,
                        fun k hk _ _ => by change k < 0 at hk; omega, hm2⟩
                    · rename_i J ih hiLe stCur ws hstCurWf hextCur hwsLen hDenCur hmL
                      dsimp only [SrcCells] at hmL
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hiLt : i.toNat < P.terms.length := by
                              have hlt := hc
                              rw [Nat.mod_eq_of_lt (by omega)] at hlt; exact hlt
                            have hiShs : i.toNat < shs.length := by omega
                            have hdivI : (i * 8#64).toNat / 8 = i.toNat := by c0_grind
                            have hBiDenI : BigInt.Denotes stSrc
                                ((shs ++ scTail)[(i * 8#64).toNat / 8]'(by
                                  rw [hdivI, List.length_append]; omega))
                                ((P.terms[i.toNat]'hiLt).coeff) := by
                              have hscElem : (shs ++ scTail)[(i * 8#64).toNat / 8]'(by
                                  rw [hdivI, List.length_append]; omega) = shs[i.toNat]'hiShs := by
                                simp only [hdivI, List.getElem_append_left hiShs]
                              rw [hscElem]
                              have h1 := biListDen_getElem_m hiShs (by simp [hiLt]) hshsDen
                              simpa using h1
                            apply wp_call_of_spec; apply hBi; dsimp only [vals, Arg.val]
                            refine ⟨stCur, stSrc, (P.terms[i.toNat]'hiLt).coeff,
                              array64 cbuf ws ⋆ array (t := i32) ebuf es0 ⋆
                              FlintArenaAt arenaPtr arCur ⋆ DstEmpty ⋆ SrcCells ⋆
                              cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆ R,
                              hstCurWf, hSrcWf, hBiDenI,
                              by dsimp only [SrcCells]; fperm hmL, ?_⟩
                            intro ch stNxt m3 hstNxtWf hextStep hChDen hm3
                            have hextTot := poolExt_trans_m hextCur hextStep
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  let arRet1 := arCur.retire (inRange cbuf (8 * ws.length))
                                  let arRet2 := arRet1.retire (inRange ebuf (4 * es0.length))
                                  have hm3b := flintArena_retire_array64_m (ws := ws) (by omega)
                                    (R := array (t := i32) ebuf es0 ⋆ DstEmpty ⋆ SrcCells ⋆
                                      cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
                                      BiPool.At poolPtr stNxt ⋆ BiPool.At srcPool stSrc ⋆ R)
                                    (by fperm hm3)
                                  have hmRet := flintArena_retire_array32_m (es := es0) (by omega)
                                    (R := DstEmpty ⋆ SrcCells ⋆ cell64 dstCtx poolPtr ⋆
                                      cell64 (dstCtx + 8#64) arenaPtr ⋆
                                      BiPool.At poolPtr stNxt ⋆ BiPool.At srcPool stSrc ⋆ R)
                                    (by fperm hm3b)
                                  exact hFailEmpty hstNxtWf hextTot
                                    (ArenaState.Wf.retire (ArenaState.Wf.retire harCurWf))
                                    (arenaExt_trans_m harCurExt (arenaExt_trans_m
                                      (ArenaState.Extends.retire arCur _)
                                      (ArenaState.Extends.retire arRet1 _)))
                                    (by fperm hmRet)
                              · ftactic =>
                                  have hi1 := mpoly_bv_add1_toNat hiLt (by omega)
                                  change P.terms.length - (i + 1#64).toNat < _; rw [hi1]; omega
                              · ftactic =>
                                  rename_i pk pk_h hpk _hmPost
                                  have hi1 := mpoly_bv_add1_toNat hiLt (by omega)
                                  have hChDen' : BigInt.Denotes stNxt ch
                                      ((P.terms[i.toNat]'hiLt).coeff) := hChDen (by assumption)
                                  have hpkEq : pk = ws.set i.toNat ch := by
                                    rw [pk_h]; simp only [hdivI]
                                  refine ⟨by change (i + 1#64).toNat ≤ _; rw [hi1]; omega,
                                    stNxt, pk, hstNxtWf, hextTot, hpk.trans hwsLen,
                                    fun k hk hw hp => ?_, by dsimp only [SrcCells]; fperm⟩
                                  change k < (i + 1#64).toNat at hk; rw [hi1] at hk
                                  simp only [hpkEq]
                                  by_cases hkEq : k = i.toNat
                                  · subst hkEq; simp only [List.getElem_set_self]; exact hChDen'
                                  · simp only [List.getElem_set_ne (Ne.symm hkEq)]
                                    exact biDen_mono_m hextStep
                                      (hDenCur k (by omega) (by omega) hp)
                        · ftactic =>
                            have hiEq : i.toNat = P.terms.length := by
                              have hge := hc
                              rw [Nat.mod_eq_of_lt (by omega)] at hge; omega
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                floop_inv
                                  (inv := fun (j, ()) ml =>
                                    j.toNat ≤ ec ∧
                                    ∃ (es : List (BitVec 32)),
                                      es.length = ec ∧
                                      (∀ (k : Nat), k < j.toNat →
                                        ∀ (he : k < es.length)
                                          (hs : k < (mpolyEncodeExps P.terms).length),
                                          es[k]'he = (mpolyEncodeExps P.terms)[k]'hs) ∧
                                      (array (t := i32) ebuf es ⋆ array64 cbuf ws ⋆
                                       FlintArenaAt arenaPtr arCur ⋆ DstEmpty ⋆ SrcCells ⋆
                                       cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
                                       BiPool.At poolPtr stCur ⋆ BiPool.At srcPool stSrc ⋆ R) ml)
                                  (μ := fun (j, ()) => ec - j.toNat)
                                · fjump
                                  exact ⟨Nat.zero_le _, es0, hes0Len,
                                    fun k hk _ _ => by change k < 0 at hk; omega,
                                    by dsimp only [SrcCells]; fperm hmL⟩
                                · rename_i J2 ih2 hjLe es hesLen hEqEs hmL2
                                  dsimp only [DstEmpty, SrcCells] at hmL2
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hjLt : j.toNat < ec := by
                                          have hlt := hc; rw [hEcMod] at hlt; exact hlt
                                        have hj1 := mpoly_bv_add1_toNat hjLt
                                          (Nat.lt_of_le_of_lt hEcountBound (by decide))
                                        change ec - (j + 1#64).toNat < _; rw [hj1]; omega
                                    · ftactic =>
                                        rename_i pke pke_h hpke _hmPost2
                                        have hjLt : j.toNat < ec := by
                                          have hlt := hc; rw [hEcMod] at hlt; exact hlt
                                        have hj1 := mpoly_bv_add1_toNat hjLt
                                          (Nat.lt_of_le_of_lt hEcountBound (by decide))
                                        have hdivJ : (j * 4#64).toNat / 4 = j.toNat := by c0_grind
                                        have hpkeEq : pke = es.set j.toNat
                                            ((mpolyEncodeExps P.terms)[j.toNat]'(by omega)) := by
                                          calc
                                            pke = es.set ((j * 4#64).toNat / 4)
                                                ((mpolyEncodeExps P.terms ++ seTail)[
                                                  (j * 4#64).toNat / 4]'(by
                                                  rw [hdivJ, List.length_append, hEncLen]; omega))
                                                := pke_h
                                            _ = es.set j.toNat
                                                ((mpolyEncodeExps P.terms)[j.toNat]'(by omega)) :=
                                              by simp only [hdivJ]
                                                 rw [List.getElem_append_left (by omega)]
                                        refine ⟨by change (j + 1#64).toNat ≤ _; rw [hj1]; omega,
                                          pke, hpke.trans hesLen, fun k hk he hs => ?_,
                                          by dsimp only [DstEmpty, SrcCells]; fperm⟩
                                        change k < (j + 1#64).toNat at hk; rw [hj1] at hk
                                        simp only [hpkeEq]
                                        by_cases hkEq : k = j.toNat
                                        · subst hkEq; simp only [List.getElem_set_self]
                                        · simp only [List.getElem_set_ne (Ne.symm hkEq)]
                                          exact hEqEs k (by omega) (by omega) hs
                                    · ftactic =>
                                        have hjEq : j.toNat = ec := by
                                          have hge := hc; rw [hEcMod] at hge; omega
                                        have hEsEq : es = mpolyEncodeExps P.terms :=
                                          list_eq_of_getElem_u32 (by omega) fun k hk1 hk2 =>
                                            hEqEs k (by omega) hk1 hk2
                                        sym =>
                                          fsteps
                                          tactic =>
                                            apply (hQ 1#64 stCur arCur _ (Or.inr rfl) hstCurWf
                                              hextCur harCurWf harCurExt).1 rfl
                                            apply hPack
                                            have hDenAll : BigIntListDenotes stCur ws
                                                (P.terms.map fun t => t.coeff) :=
                                              biListDen_of_getElem_m (by simp [hwsLen])
                                                fun k hk1 hk2 => by
                                                  simpa using hDenCur k (by omega) hk1
                                                    (by simp at hk2; exact hk2)
                                            apply sep_apply_m (P := FmpzMpolyAt stCur dstM P ⋆
                                              (SrcCells ⋆ cell64 dstCtx poolPtr ⋆
                                               cell64 (dstCtx + 8#64) arenaPtr ⋆
                                               BiPool.At poolPtr stCur ⋆
                                               FlintArenaAt arenaPtr arCur ⋆
                                               BiPool.At srcPool stSrc ⋆ R)) (fun h => by fperm h)
                                            apply mpoly_pack_dst_done (st := stCur)
                                              (dstM := dstM) hPcanon hPu32 hwsLen (by omega)
                                              hDenAll hEsEq
                                            dsimp only [SrcCells]; fperm
                  · intro J hJ
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hEcPos : 0 < ec := by
                            have hgt : (0 : BitVec 64).toNat <
                                (BitVec.ofNat 64 P.terms.length *
                                  BitVec.ofNat 64 P.nvars).toNat := by assumption
                            rw [hEcToNat] at hgt; exact hgt
                          have hmul4 : ((BitVec.ofNat 64 P.terms.length *
                              BitVec.ofNat 64 P.nvars) * (4 : BitVec 64)).toNat = 4 * ec := by
                            rw [hEcBv]; c0_grind
                          have hldArena1 : loadVal m1 i64 (dstCtx + 8#64) = some arenaPtr :=
                            loadVal_cell64 (R := array64 cbuf ws0 ⋆ FlintArenaAt arenaPtr ar1 ⋆
                              DstEmpty ⋆ SrcCells ⋆ cell64 dstCtx poolPtr ⋆
                              BiPool.At poolPtr stDst ⋆ BiPool.At srcPool stSrc ⋆ R)
                              (by fperm hmWs0)
                          wp_unfold
                          refine ⟨arenaPtr, hldArena1, ?_⟩
                          apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
                          refine ⟨ar1, array64 cbuf ws0 ⋆ DstEmpty ⋆ SrcCells ⋆
                            cell64 dstCtx poolPtr ⋆ cell64 (dstCtx + 8#64) arenaPtr ⋆
                            BiPool.At poolPtr stDst ⋆ BiPool.At srcPool stSrc ⋆ R,
                            har1Wf, by fperm hmWs0, ?_⟩
                          dsimp only
                          intro ebuf m2 hres2
                          have hreq2 : (if ((BitVec.ofNat 64 P.terms.length *
                              BitVec.ofNat 64 P.nvars) * (4 : BitVec 64)).toNat = 0 then 8
                              else ((BitVec.ofNat 64 P.terms.length *
                              BitVec.ofNat 64 P.nvars) * (4 : BitVec 64)).toNat) = 4 * ec := by
                            rw [hmul4]; split <;> omega
                          let al2 := ((4 * ec + 7) / 8) * 8
                          have hal2 : (((if ((BitVec.ofNat 64 P.terms.length *
                              BitVec.ofNat 64 P.nvars) * (4 : BitVec 64)).toNat = 0 then 8
                              else ((BitVec.ofNat 64 P.terms.length *
                              BitVec.ofNat 64 P.nvars) * (4 : BitVec 64)).toNat) + 7) / 8) * 8 =
                              al2 := by rw [hreq2]
                          rw [hal2] at hres2
                          rcases hres2 with ⟨rfl, hm2⟩ | ⟨_, hebNe, _, har2Wf, har2Ext, hm2⟩
                          · sym =>
                              fsteps_nogrp
                              ftactic =>
                                have hmRet := flintArena_retire_array64_m (ws := ws0) (by omega)
                                  (R := DstEmpty ⋆ SrcCells ⋆ cell64 dstCtx poolPtr ⋆
                                    cell64 (dstCtx + 8#64) arenaPtr ⋆ BiPool.At poolPtr stDst ⋆
                                    BiPool.At srcPool stSrc ⋆ R) (by fperm hm2)
                                exact hFailEmpty hDstWf (poolExt_refl_m stDst)
                                  (ArenaState.Wf.retire har1Wf)
                                  (arenaExt_trans_m har1Ext (ArenaState.Extends.retire ar1 _))
                                  (by fperm hmRet)
                          · let ar2 := ar1.bump al2
                            let pad := al2 - 4 * ec
                            have hal2Eq : al2 = 4 * ec + pad := by dsimp [al2, pad]; omega
                            have hSplitReg : region ebuf al2 = (region ebuf (4 * ec) ⋆
                                region (ebuf + BitVec.ofNat 64 (4 * ec)) pad) := by
                              rw [hal2Eq]; exact region_split (by omega)
                            let ar2b := ar2.retire (inRange (ebuf + BitVec.ofNat 64 (4 * ec)) pad)
                            have hm2PadRet := flintArena_retire_region_m (n := pad) (m := m2)
                              (by omega)
                              (R := region ebuf (4 * ec) ⋆ array64 cbuf ws0 ⋆ DstEmpty ⋆
                                SrcCells ⋆ cell64 dstCtx poolPtr ⋆
                                cell64 (dstCtx + 8#64) arenaPtr ⋆ BiPool.At poolPtr stDst ⋆
                                BiPool.At srcPool stSrc ⋆ R)
                              (by rw [hSplitReg] at hm2; fperm hm2)
                            obtain ⟨es0, hes0Len, hmEs0⟩ := region_to_array32_sep (n := ec)
                              (by omega)
                              (R := FlintArenaAt arenaPtr ar2b ⋆ array64 cbuf ws0 ⋆ DstEmpty ⋆
                                SrcCells ⋆ cell64 dstCtx poolPtr ⋆
                                cell64 (dstCtx + 8#64) arenaPtr ⋆ BiPool.At poolPtr stDst ⋆
                                BiPool.At srcPool stSrc ⋆ R) (by fperm hm2PadRet)
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact ⟨ar2b, es0, ArenaState.Wf.retire har2Wf,
                                  arenaExt_trans_m (arenaExt_trans_m har1Ext har2Ext)
                                    (ArenaState.Extends.retire ar2 _),
                                  hes0Len, by fperm hmEs0⟩
                      · ftactic =>
                          have hEcZero : ec = 0 := by
                            have hle : ¬ (0 : BitVec 64).toNat <
                                (BitVec.ofNat 64 P.terms.length *
                                  BitVec.ofNat 64 P.nvars).toNat := by assumption
                            have h0 : (0 : BitVec 64).toNat = 0 := rfl
                            rw [hEcToNat, h0] at hle; omega
                          exact ⟨ar1, [], har1Wf, har1Ext, by simp [hEcZero],
                            by simp only [array]; fperm hmWs0⟩

#assert_std3 brep_mpoly_transfer_wp

/-! ## 3. Full `SegCert` for All `10` Cross-Pool Deep Transfer Functions -/

public theorem brepPoolTransferSegCert :
    SegCert [⟨"fmpz_poly_arena_alloc", [i64, i64], [i64], fmpzPolyArenaAllocSpec, false⟩]
      brepPoolTransfer_fns brepPoolTransferSpecs := by
  intro Γ hDeps hOwn
  have hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec :=
    hDeps.has (e := ⟨"fmpz_poly_arena_alloc", [i64, i64], [i64], fmpzPolyArenaAllocSpec, false⟩)
      (by simp) (by xfree)
  have hBi : Γ.Has "brep_bi_transfer" brepBiTransferSpec :=
    hOwn.has (e := ⟨"brep_bi_transfer", [i64, i64, i64], [i64], brepBiTransferSpec, false⟩)
      (by simp [brepPoolTransferSpecs]) (by xfree)
  have hArf : Γ.Has "brep_arf_transfer" brepArfTransferSpec :=
    hOwn.has (e := ⟨"brep_arf_transfer", [i64, i64, i64, i64], [i64],
      brepArfTransferSpec, false⟩) (by simp [brepPoolTransferSpecs]) (by xfree)
  have hArb : Γ.Has "brep_arb_transfer" brepArbTransferSpec :=
    hOwn.has (e := ⟨"brep_arb_transfer", [i64, i64, i64, i64], [i64],
      brepArbTransferSpec, false⟩) (by simp [brepPoolTransferSpecs]) (by xfree)
  have hAcb : Γ.Has "brep_acb_transfer" brepAcbTransferSpec :=
    hOwn.has (e := ⟨"brep_acb_transfer", [i64, i64, i64, i64], [i64],
      brepAcbTransferSpec, false⟩) (by simp [brepPoolTransferSpecs]) (by xfree)
  have hZpoly : Γ.Has "brep_zpoly_transfer" brepZpolyTransferSpec :=
    hOwn.has (e := ⟨"brep_zpoly_transfer", [i64, i64, i64, i64], [i64],
      brepZpolyTransferSpec, false⟩) (by simp [brepPoolTransferSpecs]) (by xfree)
  exact ⟨⟨⟨rfl, rfl, rfl⟩, brep_bi_transfer_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_br_transfer_wp Γ hBi⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_arf_transfer_wp Γ hBi⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_arb_transfer_wp Γ hArf⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_acb_transfer_wp Γ hArb⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_zpoly_transfer_wp Γ hAlloc hBi⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_qpoly_transfer_wp Γ hAlloc hBi⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_mpoly_transfer_wp Γ hAlloc hBi⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_qqbar_transfer_wp Γ hZpoly hAcb⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_scr_reset_wp Γ⟩,
         trivial⟩

#assert_std3 brepPoolTransferSegCert

end LeanQbe.T.Examples.BRep.Proofs
