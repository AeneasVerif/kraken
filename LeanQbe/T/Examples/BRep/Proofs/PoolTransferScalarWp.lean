/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.PoolTransfer
public import LeanQbe.T.Examples.BRep.Spec.PoolTransfer
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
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
import LeanQbe.T.Examples.BRep.Proofs.Tier0BaseWp
import LeanQbe.T.Examples.BRep.Proofs.BivPolyWallWp

/-!
# FrameCalc V2 WP Proofs — Cross-Pool Scalar/Ball Transfer & Scratch Reset
  (`BRep/Proofs/PoolTransferScalarWp.lean`)

`Γ`-parametric `FrameCalc` V2 (`sym => fsteps`, `fperm`, `set_option framecalc.check true`,
`set_option framecalc.foldPk true`, `<= std3`, `0 sorry`) WP proofs for:
* `brep_scr_reset_wp`
* `brep_br_transfer_wp`
* `brep_arf_transfer_wp`
* `brep_arb_transfer_wp`
* `brep_acb_transfer_wp`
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
open LeanQbe.T.Examples.BRep.Proofs.BivPolyWallKit (nfp_arbAt_to_slot nfp_arfAt_mono
  wall_arbAt_mono)

namespace PoolTransferKit

open LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Std.BigNum LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref LeanQbe.T.Examples.Flint.Spec LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs.Tier0BaseKit
open LeanQbe.T.Examples.BRep.Proofs.BivPolyWallKit
open scoped LeanQbe.T.FC

public theorem arenaExt_refl_m (ar : ArenaState) : ar.Extends ar :=
  ⟨rfl, rfl, Nat.le_refl _, fun _ h => h⟩
public theorem arenaExt_trans_m {a1 a2 a3 : ArenaState}
    (h12 : a1.Extends a2) (h23 : a2.Extends a3) : a1.Extends a3 :=
  ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, Nat.le_trans h12.2.2.1 h23.2.2.1,
    fun k hk => h23.2.2.2 k (h12.2.2.2 k hk)⟩
public theorem biDen_mono_m {s1 s2 : PoolState} {h : BitVec 64} {z : Int}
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
public theorem poolExt_trans_m {s1 s2 s3 : PoolState}
    (h12 : s1.Extends s2) (h23 : s2.Extends s3) : s1.Extends s3 := by
  refine ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, h23.2.2.1.trans h12.2.2.1,
    h23.2.2.2.1.trans h12.2.2.2.1, Nat.le_trans h12.2.2.2.2.1 h23.2.2.2.2.1, ?_⟩
  have h1 := congrArg (List.take s1.len) h23.2.2.2.2.2
  rw [List.take_take, Nat.min_eq_left h12.2.2.2.2.1, List.take_take,
    Nat.min_eq_left h12.2.2.2.2.1] at h1
  exact h1.trans h12.2.2.2.2.2
public theorem poolState_extends_refl_bi (st : PoolState) : st.Extends st :=
  ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, rfl⟩
public theorem sep_apply_m {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m → Q m) (hp : P m) : Q m :=
  h hp

end PoolTransferKit

open LeanQbe.T.Examples.BRep.Proofs.PoolTransferKit (biDen_mono_m poolExt_trans_m
  poolState_extends_refl_bi sep_apply_m)

/-! ## Private Monotonicity, Slot, & Arena-Reset Helpers -/

private theorem arfWord_wf_of_extends {s1 s2 : PoolState} {mant exp spec : BitVec 64} {v : ArfVal}
    (hext : s1.Extends s2) (hwf : ArfWord.Wf s1 mant exp spec v) :
    ArfWord.Wf s2 mant exp spec v := by
  cases v with
  | finite q =>
    rcases hwf with ⟨hs, z, hz, hze, hlo, hhi, hq⟩
    exact ⟨hs, z, biDen_mono_m hext hz, hze, hlo, hhi, hq⟩
  | posInf => exact hwf
  | negInf => exact hwf
  | nan => exact hwf

/-! ## 1. `brep_scr_reset_wp` (`10`) -/

public theorem brep_scr_reset_wp (Γ : Env) :
    ∀ xs m Q X, brepScrResetSpec xs m Q X → Func.wp Γ brep_scr_reset.body xs m Q X := by
  dsimp [brep_scr_reset]
  rintro ⟨scrPool, scrArena, ⟨⟩⟩ m Q X ⟨stScr, arScr, R, _hstWf, harWf, hret, hm, hQ⟩
  unfold BiPool.At BiPool.LimbsAt FlintArenaAt at hm
  unfold Func.wp brep_scr_reset_body
  sym =>
    fsteps
    tactic =>
      have hret_eq : arScr.retired = inRange arScr.bufPtr arScr.top :=
        funext fun k => propext (hret k)
      have hreg_top : MemDom arScr.retired = region arScr.bufPtr arScr.top := by
        rw [hret_eq, ← region_eq_memDom (by have := harWf.1; have := harWf.2.1; omega)]
      have hreg_full : region arScr.bufPtr arScr.top ⋆
          region (arScr.bufPtr + BitVec.ofNat 64 arScr.top) (arScr.cap - arScr.top) =
          region arScr.bufPtr arScr.cap := by
        have hsum : arScr.top + (arScr.cap - arScr.top) = arScr.cap := Nat.add_sub_of_le harWf.1
        have hsp := region_split (a := arScr.bufPtr) (n1 := arScr.top)
          (n2 := arScr.cap - arScr.top) (by have := harWf.1; have := harWf.2.1; omega)
        rw [hsum] at hsp
        exact hsp.symm
      unfold BiPool.At BiPool.LimbsAt FlintArenaAt ArenaState.empty
      simp only [Nat.sub_zero, BitVec.add_zero, memDom_empty]
      rw [← hreg_full, ← hreg_top]
      fperm

/-! ## 2. `brep_br_transfer_wp` (`2`) -/

private theorem bigRatSlot_unpack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.Slot p ⋆ R) m) :
    ∃ w0 w1 : BitVec 64, (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨w0, w1, hm1⟩, hm2⟩
  exact ⟨w0, w1, by
    have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1) ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
    fperm h0⟩

private theorem bigRatAt_unpack {st : PoolState} {p : BitVec 64} {q : BigRat} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (BigRat.At st p q ⋆ R) m) :
    ∃ hn hd : BitVec 64, BigInt.Denotes st hn q.num ∧ BigInt.Denotes st hd (q.den : Int) ∧
      (cell64 p hn ⋆ cell64 (p + 8#64) hd ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hn, hden, hm1, h1, h2⟩, hm2⟩
  exact ⟨hn, hden, h1, h2, by
    have h0 : ((cell64 p hn ⋆ cell64 (p + 8#64) hden) ⋆ R) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
    fperm h0⟩

private theorem bigRatSlot_pack {p w0 w1 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ R) m) : (BigRat.Slot p ⋆ R) m := by
  have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1) ⋆ R) m := by fperm hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w0, w1, hm1⟩, hm2⟩

private theorem bigRatAt_pack {st : PoolState} {p hn hd : BitVec 64} {q : BigRat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : BigInt.Denotes st hn q.num) (h2 : BigInt.Denotes st hd (q.den : Int))
    (hm : (cell64 p hn ⋆ cell64 (p + 8#64) hd ⋆ R) m) : (BigRat.At st p q ⋆ R) m := by
  have h0 : ((cell64 p hn ⋆ cell64 (p + 8#64) hd) ⋆ R) m := by fperm hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd', hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd', ⟨hn, hd, hm1, h1, h2⟩, hm2⟩

public theorem brep_br_transfer_wp (Γ : Env)
    (hBi : Γ.Has "brep_bi_transfer" brepBiTransferSpec) :
    ∀ xs m Q X, brepBrTransferSpec xs m Q X → Func.wp Γ brep_br_transfer.body xs m Q X := by
  dsimp [brep_br_transfer]
  rintro ⟨dstR, dstP, srcR, srcP, ⟨⟩⟩ m Q X ⟨stDst, stSrc, q, R, hDstWf, hSrcWf, hm, hQ⟩
  have hm0 : (BigRat.Slot dstR ⋆ (BiPool.At dstP stDst ⋆ BigRat.At stSrc srcR q ⋆
      BiPool.At srcP stSrc ⋆ R)) m := by fperm hm
  obtain ⟨w0, w1, hm1⟩ := bigRatSlot_unpack hm0
  have hm2 : (BigRat.At stSrc srcR q ⋆ (cell64 dstR w0 ⋆ cell64 (dstR + 8#64) w1 ⋆
      BiPool.At dstP stDst ⋆ BiPool.At srcP stSrc ⋆ R)) m := by fperm hm1
  obtain ⟨hn, hden, hNumDen, hDenDen, hflat⟩ := bigRatAt_unpack hm2
  unfold Func.wp brep_br_transfer_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hBi; dsimp only [vals, Arg.val]
      refine ⟨stDst, stSrc, q.num, cell64 srcR hn ⋆ cell64 (srcR + 8#64) hden ⋆
        cell64 dstR w0 ⋆ cell64 (dstR + 8#64) w1 ⋆ R, hDstWf, hSrcWf, hNumDen,
        by fperm hflat, ?_⟩
      intro num' st1 m1 hst1Wf hext1 hNum1 hm1'
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hA := bigRatSlot_pack (p := dstR) (w0 := w0) (w1 := w1) (m := m1)
              (R := BiPool.At dstP st1 ⋆ cell64 srcR hn ⋆ cell64 (srcR + 8#64) hden ⋆
                BiPool.At srcP stSrc ⋆ R) (by fperm hm1')
            have hB := bigRatAt_pack (st := stSrc) (p := srcR) (m := m1)
              (R := BigRat.Slot dstR ⋆ BiPool.At dstP st1 ⋆ BiPool.At srcP stSrc ⋆ R)
              hNumDen hDenDen (by fperm hA)
            exact (hQ 0#64 st1 m1 (Or.inl rfl) hst1Wf hext1).2 rfl (by fperm hB)
        · ftactic =>
            apply wp_call_of_spec; apply hBi; dsimp only [vals, Arg.val]
            refine ⟨st1, stSrc, (q.den : Int), cell64 srcR hn ⋆ cell64 (srcR + 8#64) hden ⋆
              cell64 dstR w0 ⋆ cell64 (dstR + 8#64) w1 ⋆ R, hst1Wf, hSrcWf, hDenDen,
              by fperm hm1', ?_⟩
            intro den' st2 m2 hst2Wf hext2 hDen2 hm2'
            have hext12 := poolExt_trans_m hext1 hext2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hA := bigRatSlot_pack (p := dstR) (w0 := w0) (w1 := w1) (m := m2)
                    (R := BiPool.At dstP st2 ⋆ cell64 srcR hn ⋆ cell64 (srcR + 8#64) hden ⋆
                      BiPool.At srcP stSrc ⋆ R) (by fperm hm2')
                  have hB := bigRatAt_pack (st := stSrc) (p := srcR) (m := m2)
                    (R := BigRat.Slot dstR ⋆ BiPool.At dstP st2 ⋆ BiPool.At srcP stSrc ⋆ R)
                    hNumDen hDenDen (by fperm hA)
                  exact (hQ 0#64 st2 m2 (Or.inl rfl) hst2Wf hext12).2 rfl (by fperm hB)
              · fsteps
                tactic =>
                  apply (hQ 1#64 st2 _ (Or.inr rfl) hst2Wf hext12).1 rfl
                  have hNum2 := biDen_mono_m hext2 (hNum1 (by assumption))
                  have hDen2' := hDen2 (by assumption)
                  apply sep_apply_m (P := BigRat.At st2 dstR q ⋆ (BigRat.At stSrc srcR q ⋆
                    (BiPool.At dstP st2 ⋆ BiPool.At srcP stSrc ⋆ R))) (fun hS => by fperm hS)
                  apply bigRatAt_pack (st := st2) (p := dstR) hNum2 hDen2'
                  apply sep_apply_m (P := BigRat.At stSrc srcR q ⋆
                    (cell64 dstR num' ⋆ cell64 (dstR + 8#64) den' ⋆
                     BiPool.At dstP st2 ⋆ BiPool.At srcP stSrc ⋆ R)) (fun hS2 => by fperm hS2)
                  apply bigRatAt_pack (st := stSrc) (p := srcR) hNumDen hDenDen
                  fperm

/-! ## 3. `brep_arf_transfer_wp`, `brep_arb_transfer_wp`, `brep_acb_transfer_wp` (`3`–`5`) -/

private theorem arfSlot_unpack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArfSlot p ⋆ R) m) :
    ∃ w0 w1 w2 : BitVec 64, (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨w0, w1, w2, hm1⟩, hm2⟩
  exact ⟨w0, w1, w2, by
    have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) ⋆ R) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
    fperm h0⟩

private theorem arfAt_unpack {st : PoolState} {p : BitVec 64} {v : ArfVal} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (ArfAt st p v ⋆ R) m) :
    ∃ mant exp spec : BitVec 64, ArfWord.Wf st mant exp spec v ∧
      (cell64 p mant ⋆ cell64 (p + 8#64) exp ⋆ cell64 (p + 16#64) spec ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨mant, exp, spec, hwf, hm1⟩, hm2⟩
  exact ⟨mant, exp, spec, hwf, by
    have h0 : ((cell64 p mant ⋆ cell64 (p + 8#64) exp ⋆ cell64 (p + 16#64) spec) ⋆ R) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
    fperm h0⟩

private theorem arfSlot_pack {p w0 w1 w2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ R) m) :
    (ArfSlot p ⋆ R) m := by
  have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) ⋆ R) m := by fperm hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w0, w1, w2, hm1⟩, hm2⟩

private theorem arfAt_pack {st : PoolState} {p mant exp spec : BitVec 64} {v : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hwf : ArfWord.Wf st mant exp spec v)
    (hm : (cell64 p mant ⋆ cell64 (p + 8#64) exp ⋆ cell64 (p + 16#64) spec ⋆ R) m) :
    (ArfAt st p v ⋆ R) m := by
  have h0 : ((cell64 p mant ⋆ cell64 (p + 8#64) exp ⋆ cell64 (p + 16#64) spec) ⋆ R) m := by fperm hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨mant, exp, spec, hwf, hm1⟩, hm2⟩

public theorem brep_arf_transfer_wp (Γ : Env)
    (hBi : Γ.Has "brep_bi_transfer" brepBiTransferSpec) :
    ∀ xs m Q X, brepArfTransferSpec xs m Q X → Func.wp Γ brep_arf_transfer.body xs m Q X := by
  dsimp [brep_arf_transfer]
  rintro ⟨dstA, dstP, srcA, srcP, ⟨⟩⟩ m Q X ⟨stDst, stSrc, v, R, hDstWf, hSrcWf, hm, hQ⟩
  have hm0 : (ArfSlot dstA ⋆ (BiPool.At dstP stDst ⋆ ArfAt stSrc srcA v ⋆
      BiPool.At srcP stSrc ⋆ R)) m := by fperm hm
  obtain ⟨w0, w1, w2, hm1⟩ := arfSlot_unpack hm0
  have hm2 : (ArfAt stSrc srcA v ⋆ (cell64 dstA w0 ⋆ cell64 (dstA + 8#64) w1 ⋆
      cell64 (dstA + 16#64) w2 ⋆ BiPool.At dstP stDst ⋆ BiPool.At srcP stSrc ⋆ R)) m := by
    fperm hm1
  obtain ⟨mant, exp, spec, hwfSrc, hflat⟩ := arfAt_unpack hm2
  unfold Func.wp brep_arf_transfer_body
  sym =>
    fsteps_nogrp
    · fsteps
      tactic =>
        apply (hQ 1#64 stDst _ (Or.inr rfl) hDstWf (poolState_extends_refl_bi stDst)).1 rfl
        have hwfDst : ArfWord.Wf stDst 1#64 exp spec v := by
          cases v with
          | finite q => exact absurd hwfSrc.1 (by assumption)
          | posInf => exact ⟨hwfSrc.1, rfl, hwfSrc.2.2⟩
          | negInf => exact ⟨hwfSrc.1, rfl, hwfSrc.2.2⟩
          | nan => exact ⟨hwfSrc.1, rfl, hwfSrc.2.2⟩
        apply sep_apply_m (P := ArfAt stDst dstA v ⋆ (ArfAt stSrc srcA v ⋆
          (BiPool.At dstP stDst ⋆ BiPool.At srcP stSrc ⋆ R))) (fun hS => by fperm hS)
        apply arfAt_pack (st := stDst) (p := dstA) (v := v) hwfDst
        apply sep_apply_m (P := ArfAt stSrc srcA v ⋆
          (cell64 dstA 1#64 ⋆ cell64 (dstA + 8#64) exp ⋆ cell64 (dstA + 16#64) spec ⋆
           BiPool.At dstP stDst ⋆ BiPool.At srcP stSrc ⋆ R)) (fun hS2 => by fperm hS2)
        apply arfAt_pack (st := stSrc) (p := srcA) (v := v) hwfSrc
        fperm
    · ftactic =>
        have hfin : ∃ q : Rat, v = .finite q := by
          cases v with
          | finite q => exact ⟨q, rfl⟩
          | posInf => exact absurd (hwfSrc.1.symm.trans hc) (by decide)
          | negInf => exact absurd (hwfSrc.1.symm.trans hc) (by decide)
          | nan => exact absurd (hwfSrc.1.symm.trans hc) (by decide)
        obtain ⟨q, rfl⟩ := hfin
        rcases hwfSrc with ⟨hsp0, z, hzDen, hze, hlo, hhi, hq⟩
        have hwfSrc' : ArfWord.Wf stSrc mant exp spec (.finite q) :=
          ⟨hsp0, z, hzDen, hze, hlo, hhi, hq⟩
        apply wp_call_of_spec; apply hBi; dsimp only [vals, Arg.val]
        refine ⟨stDst, stSrc, z, cell64 srcA mant ⋆ cell64 (srcA + 8#64) exp ⋆
          cell64 (srcA + 16#64) spec ⋆ cell64 dstA w0 ⋆ cell64 (dstA + 8#64) w1 ⋆
          cell64 (dstA + 16#64) w2 ⋆ R, hDstWf, hSrcWf, hzDen, by fperm hflat, ?_⟩
        intro m' st1 m1 hst1Wf hext1 hmDen1 hm1'
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hA := arfSlot_pack (p := dstA) (w0 := w0) (w1 := w1) (w2 := w2) (m := m1)
                (R := BiPool.At dstP st1 ⋆ cell64 srcA mant ⋆ cell64 (srcA + 8#64) exp ⋆
                  cell64 (srcA + 16#64) spec ⋆ BiPool.At srcP stSrc ⋆ R) (by fperm hm1')
              have hB := arfAt_pack (st := stSrc) (p := srcA) (v := .finite q) (m := m1)
                (R := ArfSlot dstA ⋆ BiPool.At dstP st1 ⋆ BiPool.At srcP stSrc ⋆ R)
                hwfSrc' (by fperm hA)
              exact (hQ 0#64 st1 m1 (Or.inl rfl) hst1Wf hext1).2 rfl (by fperm hB)
          · fsteps
            tactic =>
              apply (hQ 1#64 st1 _ (Or.inr rfl) hst1Wf hext1).1 rfl
              have hwfDst : ArfWord.Wf st1 m' exp 0#64 (.finite q) :=
                ⟨rfl, z, hmDen1 (by assumption), hze, hlo, hhi, hq⟩
              apply sep_apply_m (P := ArfAt st1 dstA (.finite q) ⋆
                (ArfAt stSrc srcA (.finite q) ⋆ (BiPool.At dstP st1 ⋆ BiPool.At srcP stSrc ⋆ R)))
                (fun hS => by fperm hS)
              apply arfAt_pack (st := st1) (p := dstA) (v := .finite q) hwfDst
              apply sep_apply_m (P := ArfAt stSrc srcA (.finite q) ⋆
                (cell64 dstA m' ⋆ cell64 (dstA + 8#64) exp ⋆ cell64 (dstA + 16#64) 0#64 ⋆
                 BiPool.At dstP st1 ⋆ BiPool.At srcP stSrc ⋆ R)) (fun hS2 => by fperm hS2)
              apply arfAt_pack (st := stSrc) (p := srcA) (v := .finite q) hwfSrc'
              fperm

public theorem brep_arb_transfer_wp (Γ : Env)
    (hArf : Γ.Has "brep_arf_transfer" brepArfTransferSpec) :
    ∀ xs m Q X, brepArbTransferSpec xs m Q X → Func.wp Γ brep_arb_transfer.body xs m Q X := by
  dsimp [brep_arb_transfer]
  rintro ⟨dstA, dstP, srcA, srcP, ⟨⟩⟩ m Q X ⟨stDst, stSrc, v, R, hDstWf, hSrcWf, hm, hQ⟩
  have hmS0 : (ArbAt stSrc srcA v ⋆ (ArbSlot dstA ⋆ BiPool.At dstP stDst ⋆
      BiPool.At srcP stSrc ⋆ R)) m := by fperm hm
  rcases sep_iff.mp hmS0 with ⟨ms, mrest, hus, hds, ⟨mv, rv, hrel, hms⟩, hmrest⟩
  have h1 : (ArfSlot dstA ⋆ MagSlot (dstA + 24#64) ⋆ ArfAt stSrc srcA mv ⋆
      MagAt (srcA + 24#64) rv ⋆ BiPool.At dstP stDst ⋆ BiPool.At srcP stSrc ⋆ R) m := by
    have h0 : ((ArfAt stSrc srcA mv ⋆ MagAt (srcA + 24#64) rv) ⋆
        ((ArfSlot dstA ⋆ MagSlot (dstA + 24#64)) ⋆
         BiPool.At dstP stDst ⋆ BiPool.At srcP stSrc ⋆ R)) m :=
      sep_iff.mpr ⟨ms, mrest, hus, hds, hms, hmrest⟩
    fperm h0
  unfold Func.wp brep_arb_transfer_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hArf; dsimp only [vals, Arg.val]
      refine ⟨stDst, stSrc, mv, MagSlot (dstA + 24#64) ⋆ MagAt (srcA + 24#64) rv ⋆ R,
        hDstWf, hSrcWf, by fperm h1, ?_⟩
      intro rc st1 m1 _ hst1Wf hext1
      constructor
      · intro hok hm1
        subst hok
        sym =>
          fsteps_nogrp
          ftactic =>
            have hmD0 : (MagSlot (dstA + 24#64) ⋆ (MagAt (srcA + 24#64) rv ⋆
                (ArfAt st1 dstA mv ⋆ BiPool.At dstP st1 ⋆ ArfAt stSrc srcA mv ⋆
                 BiPool.At srcP stSrc ⋆ R))) m1 := by fperm hm1
            rcases sep_iff.mp hmD0 with ⟨md, mrd, hud, hdd, ⟨w0, w1, hmd⟩, hmrd⟩
            rcases sep_iff.mp hmrd with ⟨mr, mrr, hur, hdr, ⟨man, exp, hwfM, hvalM, hmr⟩, hmrr⟩
            have hflat : (cell64 (dstA + 24#64) w0 ⋆ cell64 (dstA + 32#64) w1 ⋆
                cell64 (srcA + 24#64) man ⋆ cell64 (srcA + 32#64) exp ⋆
                ArfAt st1 dstA mv ⋆ BiPool.At dstP st1 ⋆ ArfAt stSrc srcA mv ⋆
                BiPool.At srcP stSrc ⋆ R) m1 := by
              have ha : ((cell64 (dstA + 24#64) w0 ⋆ cell64 (dstA + 24#64 + 8#64) w1) ⋆
                  ((cell64 (srcA + 24#64) man ⋆ cell64 (srcA + 24#64 + 8#64) exp) ⋆
                   (ArfAt st1 dstA mv ⋆ BiPool.At dstP st1 ⋆ ArfAt stSrc srcA mv ⋆
                    BiPool.At srcP stSrc ⋆ R))) m1 :=
                sep_iff.mpr ⟨md, mrd, hud, hdd, hmd, sep_iff.mpr ⟨mr, mrr, hur, hdr, hmr, hmrr⟩⟩
              have hadd1 : dstA + 24#64 + 8#64 = dstA + 32#64 := by bv_omega
              have hadd2 : srcA + 24#64 + 8#64 = srcA + 32#64 := by bv_omega
              rw [hadd1, hadd2] at ha
              fperm ha
            sym =>
              fsteps
              tactic =>
                apply (hQ 1#64 st1 _ (Or.inr rfl) hst1Wf hext1).1 rfl
                have hadd1 : dstA + 24#64 + 8#64 = dstA + 32#64 := by bv_omega
                have hadd2 : srcA + 24#64 + 8#64 = srcA + 32#64 := by bv_omega
                apply sep_apply_m (P := (ArfAt st1 dstA mv ⋆ (cell64 (dstA + 24#64) man ⋆
                    cell64 (dstA + 24#64 + 8#64) exp)) ⋆ (BiPool.At dstP st1 ⋆
                    ((ArfAt stSrc srcA mv ⋆ (cell64 (srcA + 24#64) man ⋆
                    cell64 (srcA + 24#64 + 8#64) exp)) ⋆ (BiPool.At srcP stSrc ⋆ R))))
                  (fun h0 => by
                    rcases sep_iff.mp h0 with ⟨mD, mRest1, hu1, hd1, hmD, hmRest1⟩
                    rcases sep_iff.mp hmD with ⟨mD1, mD2, huD, hdD, hmD1, hmD2⟩
                    rcases sep_iff.mp hmRest1 with ⟨mP1, mRest2, hu2, hd2, hmP1, hmRest2⟩
                    rcases sep_iff.mp hmRest2 with ⟨mS, mRest3, hu3, hd3, hmS, hmRest3⟩
                    rcases sep_iff.mp hmS with ⟨mS1, mS2, huS, hdS, hmS1, hmS2⟩
                    have hArbD : ArbAt st1 dstA v mD :=
                      ⟨mv, rv, hrel,
                        sep_iff.mpr ⟨mD1, mD2, huD, hdD, hmD1, ⟨man, exp, hwfM, hvalM, hmD2⟩⟩⟩
                    have hArbS : ArbAt stSrc srcA v mS :=
                      ⟨mv, rv, hrel,
                        sep_iff.mpr ⟨mS1, mS2, huS, hdS, hmS1, ⟨man, exp, hwfM, hvalM, hmS2⟩⟩⟩
                    have hOut := sep_iff.mpr ⟨mD, mRest1, hu1, hd1, hArbD,
                      sep_iff.mpr ⟨mP1, mRest2, hu2, hd2, hmP1,
                        sep_iff.mpr ⟨mS, mRest3, hu3, hd3, hArbS, hmRest3⟩⟩⟩
                    fperm hOut)
                rw [hadd1, hadd2]; fperm
      · intro hoom hm1
        subst hoom
        sym =>
          fsteps_nogrp
          ftactic =>
            have h0 : ((ArfSlot dstA ⋆ MagSlot (dstA + 24#64)) ⋆ (BiPool.At dstP st1 ⋆
                ((ArfAt stSrc srcA mv ⋆ MagAt (srcA + 24#64) rv) ⋆
                 (BiPool.At srcP stSrc ⋆ R)))) m1 := by fperm hm1
            rcases sep_iff.mp h0 with ⟨mD, mRest1, hu1, hd1, hmD, hmRest1⟩
            rcases sep_iff.mp hmRest1 with ⟨mP1, mRest2, hu2, hd2, hmP1, hmRest2⟩
            rcases sep_iff.mp hmRest2 with ⟨mS, mRest3, hu3, hd3, hmS, hmRest3⟩
            have hOut : (ArbSlot dstA ⋆ (BiPool.At dstP st1 ⋆
                (ArbAt stSrc srcA v ⋆ (BiPool.At srcP stSrc ⋆ R)))) m1 :=
              sep_iff.mpr ⟨mD, mRest1, hu1, hd1, hmD,
                sep_iff.mpr ⟨mP1, mRest2, hu2, hd2, hmP1,
                  sep_iff.mpr ⟨mS, mRest3, hu3, hd3, ⟨mv, rv, hrel, hmS⟩, hmRest3⟩⟩⟩
            exact (hQ 0#64 st1 m1 (Or.inl rfl) hst1Wf hext1).2 rfl (by fperm hOut)

private theorem acbSlot_eq (p : BitVec 64) : AcbSlot p = (ArbSlot p ⋆ ArbSlot (p + 40#64)) := rfl
private theorem acbAt_eq (st : PoolState) (p : BitVec 64) (v : AcbVal) :
    AcbAt st p v = (ArbAt st p v.1 ⋆ ArbAt st (p + 40#64) v.2) := rfl

public theorem brep_acb_transfer_wp (Γ : Env)
    (hArb : Γ.Has "brep_arb_transfer" brepArbTransferSpec) :
    ∀ xs m Q X, brepAcbTransferSpec xs m Q X → Func.wp Γ brep_acb_transfer.body xs m Q X := by
  dsimp [brep_acb_transfer]
  rintro ⟨dstC, dstP, srcC, srcP, ⟨⟩⟩ m Q X ⟨stDst, stSrc, v, R, hDstWf, hSrcWf, hm, hQ⟩
  rw [acbSlot_eq, acbAt_eq] at hm
  unfold Func.wp brep_acb_transfer_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hArb; dsimp only [vals, Arg.val]
      refine ⟨stDst, stSrc, v.1, ArbSlot (dstC + 40#64) ⋆ ArbAt stSrc (srcC + 40#64) v.2 ⋆ R,
        hDstWf, hSrcWf, by fperm hm, ?_⟩
      intro rc1 st1 m1 _ hst1Wf hext1
      constructor
      · intro hok1 hm1
        subst hok1
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hArb; dsimp only [vals, Arg.val]
            refine ⟨st1, stSrc, v.2, ArbAt st1 dstC v.1 ⋆ ArbAt stSrc srcC v.1 ⋆ R,
              hst1Wf, hSrcWf, by fperm hm1, ?_⟩
            intro rc2 st2 m2 _ hst2Wf hext2
            have hext12 := poolExt_trans_m hext1 hext2
            constructor
            · intro hok2 hm2
              subst hok2
              sym =>
                fsteps_nogrp
                ftactic =>
                  have h0 : (ArbAt st1 dstC v.1 ⋆ (ArbAt st2 (dstC + 40#64) v.2 ⋆
                      BiPool.At dstP st2 ⋆ ArbAt stSrc srcC v.1 ⋆ ArbAt stSrc (srcC + 40#64) v.2 ⋆
                      BiPool.At srcP stSrc ⋆ R)) m2 := by fperm hm2
                  rcases sep_iff.mp h0 with ⟨mA, mB, hu, hd, hmA, hmB⟩
                  have hExt := sep_iff.mpr ⟨mA, mB, hu, hd, wall_arbAt_mono hext2 hmA, hmB⟩
                  exact (hQ 1#64 st2 m2 (Or.inr rfl) hst2Wf hext12).1 rfl (by
                    rw [acbAt_eq, acbAt_eq]; fperm hExt)
            · intro hoom2 hm2
              subst hoom2
              sym =>
                fsteps_nogrp
                ftactic =>
                  have h0 : (ArbAt st1 dstC v.1 ⋆ (ArbSlot (dstC + 40#64) ⋆
                      BiPool.At dstP st2 ⋆ ArbAt stSrc srcC v.1 ⋆ ArbAt stSrc (srcC + 40#64) v.2 ⋆
                      BiPool.At srcP stSrc ⋆ R)) m2 := by fperm hm2
                  rcases sep_iff.mp h0 with ⟨mA, mB, hu, hd, hmA, hmB⟩
                  have hSl := sep_iff.mpr ⟨mA, mB, hu, hd, nfp_arbAt_to_slot hmA, hmB⟩
                  exact (hQ 0#64 st2 m2 (Or.inl rfl) hst2Wf hext12).2 rfl (by
                    rw [acbSlot_eq, acbAt_eq]; fperm hSl)
      · intro hoom1 hm1
        subst hoom1
        sym =>
          fsteps_nogrp
          ftactic =>
            exact (hQ 0#64 st1 m1 (Or.inl rfl) hst1Wf hext1).2 rfl (by
              rw [acbSlot_eq, acbAt_eq]; fperm hm1)

#assert_std3 brep_scr_reset_wp
#assert_std3 brep_br_transfer_wp
#assert_std3 brep_arf_transfer_wp
#assert_std3 brep_arb_transfer_wp
#assert_std3 brep_acb_transfer_wp

end LeanQbe.T.Examples.BRep.Proofs
