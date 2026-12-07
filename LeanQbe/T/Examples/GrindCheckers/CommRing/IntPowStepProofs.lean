/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntMulLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `GrindCheckers.CommRing.IntPowStepProofs`: Profile B Pow-Step WP Proof

Proves `crp_int_pow_step_wp` (`<= std3`, `0` sorry).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

private def IntPowStepQ (work unit e : BitVec 64)
    (hdr pool tmon tcoef bnPool : List (BitVec 64)) (R : Mem 64 → Prop)
    (Q : Tup Val [i64] → Mem 64 → Prop) : Prop :=
  ∀ (r : BitVec 64)
    (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' :
      List (BitVec 64)) (mem' : Mem 64),
    (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
      bnB' bnOut' ⋆ R) mem' →
    (r ≠ 0#64 →
      IntStateWf unit.toNat hdr' pool' tmon' tcoef' bnPool' ∧
      IntIdealSound hdr' pool' tmon' tcoef' bnPool' ∧
      IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' ∧
      hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧
      hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
      (∀ s < (hdr.getD 2 0#64).toNat,
        hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
        hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
        hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
      (hdr'.getD 10 0#64).toNat + (hdr'.getD 11 0#64).toNat ≤ (hdr'.getD 1 0#64).toNat ∧
      (hdr'.getD 12 0#64).toNat + (hdr'.getD 13 0#64).toNat ≤ (hdr'.getD 1 0#64).toNat ∧
      (∀ {α : Type} [CommRing α] (ctx : Context α),
        polyDenB ctx pool' bnPool' (polySlice tmon' tcoef' (hdr'.getD 10 0#64).toNat
          (hdr'.getD 11 0#64).toNat) *
        (polyDenB ctx pool' bnPool' (polySlice tmon' tcoef' (hdr'.getD 12 0#64).toNat
          (hdr'.getD 13 0#64).toNat)) ^ (e.toNat / 2) =
        polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 10 0#64).toNat
          (hdr.getD 11 0#64).toNat) *
        (polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 12 0#64).toNat
          (hdr.getD 13 0#64).toNat)) ^ e.toNat)) →
    Q (r, ()) mem'

private def IntPowJoin1 (work unit e : BitVec 64)
    (hdr pool tmon tcoef bnPool : List (BitVec 64)) (R : Mem 64 → Prop) :
    Unit → Mem 64 → Prop :=
  fun () mJ =>
    ∃ (hdrJ poolJ tmJ tcJ tmpMJ tmpCJ ixJ ix2J bnPoolJ bnAJ bnBJ bnOutJ : List (BitVec 64)),
      (IntWorkMem work unit.toNat hdrJ poolJ tmJ tcJ tmpMJ tmpCJ ixJ ix2J bnPoolJ bnAJ bnBJ
        bnOutJ ⋆ R) mJ ∧
      IntStateWf unit.toNat hdrJ poolJ tmJ tcJ bnPoolJ ∧
      IntIdealSound hdrJ poolJ tmJ tcJ bnPoolJ ∧
      IntExtends hdr pool tmon tcoef bnPool hdrJ poolJ tmJ tcJ bnPoolJ ∧
      hdrJ.getD 2 0#64 = hdr.getD 2 0#64 ∧
      hdrJ.getD 4 0#64 = hdr.getD 4 0#64 ∧
      (∀ s < (hdr.getD 2 0#64).toNat,
        hdrJ.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
        hdrJ.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
        hdrJ.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
      (hdrJ.getD 10 0#64).toNat + (hdrJ.getD 11 0#64).toNat ≤ (hdrJ.getD 1 0#64).toNat ∧
      (hdrJ.getD 12 0#64).toNat + (hdrJ.getD 13 0#64).toNat ≤ (hdrJ.getD 1 0#64).toNat ∧
      (∀ {α : Type} [CommRing α] (ctx : Context α),
        polyDenB ctx poolJ bnPoolJ (polySlice tmJ tcJ (hdrJ.getD 10 0#64).toNat
          (hdrJ.getD 11 0#64).toNat) =
          (if e.toNat % 2 = 1 then
            polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 10 0#64).toNat
              (hdr.getD 11 0#64).toNat) *
            polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 12 0#64).toNat
              (hdr.getD 13 0#64).toNat)
           else
            polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 10 0#64).toNat
              (hdr.getD 11 0#64).toNat)) ∧
        polyDenB ctx poolJ bnPoolJ (polySlice tmJ tcJ (hdrJ.getD 12 0#64).toNat
          (hdrJ.getD 13 0#64).toNat) =
          polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 12 0#64).toNat
            (hdr.getD 13 0#64).toNat))

private def IntPowJoin2 (work unit e : BitVec 64)
    (hdr pool tmon tcoef bnPool : List (BitVec 64)) (R : Mem 64 → Prop) :
    Unit → Mem 64 → Prop :=
  fun () mF =>
    ∃ (hdrF poolF tmF tcF tmpMF tmpCF ixF ix2F bnPoolF bnAF bnBF bnOutF : List (BitVec 64)),
      (IntWorkMem work unit.toNat hdrF poolF tmF tcF tmpMF tmpCF ixF ix2F bnPoolF bnAF bnBF
        bnOutF ⋆ R) mF ∧
      IntStateWf unit.toNat hdrF poolF tmF tcF bnPoolF ∧
      IntIdealSound hdrF poolF tmF tcF bnPoolF ∧
      IntExtends hdr pool tmon tcoef bnPool hdrF poolF tmF tcF bnPoolF ∧
      hdrF.getD 2 0#64 = hdr.getD 2 0#64 ∧
      hdrF.getD 4 0#64 = hdr.getD 4 0#64 ∧
      (∀ s < (hdr.getD 2 0#64).toNat,
        hdrF.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
        hdrF.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
        hdrF.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
      (hdrF.getD 10 0#64).toNat + (hdrF.getD 11 0#64).toNat ≤ (hdrF.getD 1 0#64).toNat ∧
      (hdrF.getD 12 0#64).toNat + (hdrF.getD 13 0#64).toNat ≤ (hdrF.getD 1 0#64).toNat ∧
      (∀ {α : Type} [CommRing α] (ctx : Context α),
        polyDenB ctx poolF bnPoolF (polySlice tmF tcF (hdrF.getD 10 0#64).toNat
          (hdrF.getD 11 0#64).toNat) *
        (polyDenB ctx poolF bnPoolF (polySlice tmF tcF (hdrF.getD 12 0#64).toNat
          (hdrF.getD 13 0#64).toNat)) ^ (e.toNat / 2) =
        polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 10 0#64).toNat
          (hdr.getD 11 0#64).toNat) *
        (polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 12 0#64).toNat
          (hdr.getD 13 0#64).toNat)) ^ e.toNat)

private structure PowStepEntryCtx (work unit e : BitVec 64)
    (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
    (R Rhdr : Mem 64 → Prop) (Q : Tup Val [i64] → Mem 64 → Prop) : Prop where
  hpL : pool.length = 3 * unit.toNat
  htmL : tmon.length = unit.toNat
  htcL : tcoef.length = unit.toNat
  hbpL : bnPool.length = 4 * unit.toNat
  hwf : IntStateWf unit.toNat hdr pool tmon tcoef bnPool
  hideal : IntIdealSound hdr pool tmon tcoef bnPool
  hePos : 0 < e.toNat
  hrBnd : (hdr.getD 10 0#64).toNat + (hdr.getD 11 0#64).toNat ≤ (hdr.getD 1 0#64).toNat
  hcBnd : (hdr.getD 12 0#64).toNat + (hdr.getD 13 0#64).toNat ≤ (hdr.getD 1 0#64).toNat
  hreH : ∀ hdr' m', hdr'.length = 2048 → (array64 work hdr' ⋆ Rhdr) m' →
    (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB
      bnOut ⋆ R) m'
  hQ : IntPowStepQ work unit e hdr pool tmon tcoef bnPool R Q

private structure PowStepMul1Ctx (work unit e : BitVec 64)
    (hdr pool tmon tcoef bnPool
      hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 bnPool1 bnA1 bnB1 bnOut1 : List (BitVec 64))
    (R Rh1 : Mem 64 → Prop) : Prop where
  hpL : pool.length = 3 * unit.toNat
  htmL : tmon.length = unit.toNat
  htcL : tcoef.length = unit.toNat
  hbpL : bnPool.length = 4 * unit.toNat
  hp1L : pool1.length = 3 * unit.toNat
  htm1L : tm1.length = unit.toNat
  htc1L : tc1.length = unit.toNat
  hbp1L : bnPool1.length = 4 * unit.toNat
  hwf : IntStateWf unit.toNat hdr pool tmon tcoef bnPool
  hcBnd : (hdr.getD 12 0#64).toNat + (hdr.getD 13 0#64).toNat ≤ (hdr.getD 1 0#64).toNat
  hodd : e.toNat % 2 = 1
  hwf1 : IntStateWf unit.toNat hdr1 pool1 tm1 tc1 bnPool1
  hideal1 : IntIdealSound hdr1 pool1 tm1 tc1 bnPool1
  hext1 : IntExtends hdr pool tmon tcoef bnPool hdr1 pool1 tm1 tc1 bnPool1
  hsp1 : hdr1.getD 2 0#64 = hdr.getD 2 0#64
  hns1 : hdr1.getD 4 0#64 = hdr.getD 4 0#64
  hstk1 : ∀ s < (hdr.getD 2 0#64).toNat,
    hdr1.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
    hdr1.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
    hdr1.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64
  h10_13_1 : ∀ u, 10 ≤ u → u ≤ 13 → hdr1.getD u 0#64 = hdr.getD u 0#64
  h56_1 : (hdr1.getD 5 0#64).toNat + (hdr1.getD 6 0#64).toNat ≤ (hdr1.getD 1 0#64).toNat
  hden1 : ∀ {α : Type} [CommRing α] (ctx : Context α),
    polyDenB ctx pool1 bnPool1 (polySlice tm1 tc1 (hdr1.getD 5 0#64).toNat
      (hdr1.getD 6 0#64).toNat) =
    polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 10 0#64).toNat
      (hdr.getD 11 0#64).toNat) *
    polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 12 0#64).toNat
      (hdr.getD 13 0#64).toNat)
  hre1 : ∀ hdr' m', hdr'.length = 2048 → (array64 work hdr' ⋆ Rh1) m' →
    (IntWorkMem work unit.toNat hdr' pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 bnPool1 bnA1 bnB1
      bnOut1 ⋆ R) m'

private structure PowStepJ1Ctx (work unit e : BitVec 64)
    (hdr pool tmon tcoef bnPool
      hdrJ poolJ tmJ tcJ tmpMJ tmpCJ ixJ ix2J bnPoolJ bnAJ bnBJ bnOutJ : List (BitVec 64))
    (R RhJ : Mem 64 → Prop) (Q : Tup Val [i64] → Mem 64 → Prop) : Prop where
  hpJL : poolJ.length = 3 * unit.toNat
  htmJL : tmJ.length = unit.toNat
  htcJL : tcJ.length = unit.toNat
  hbpJL : bnPoolJ.length = 4 * unit.toNat
  hePos : 0 < e.toNat
  hwfJ : IntStateWf unit.toNat hdrJ poolJ tmJ tcJ bnPoolJ
  hidealJ : IntIdealSound hdrJ poolJ tmJ tcJ bnPoolJ
  hextJ : IntExtends hdr pool tmon tcoef bnPool hdrJ poolJ tmJ tcJ bnPoolJ
  hspJ : hdrJ.getD 2 0#64 = hdr.getD 2 0#64
  hnsJ : hdrJ.getD 4 0#64 = hdr.getD 4 0#64
  hstkJ : ∀ s < (hdr.getD 2 0#64).toNat,
    hdrJ.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
    hdrJ.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
    hdrJ.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64
  hrBndJ : (hdrJ.getD 10 0#64).toNat + (hdrJ.getD 11 0#64).toNat ≤ (hdrJ.getD 1 0#64).toNat
  hcBndJ : (hdrJ.getD 12 0#64).toNat + (hdrJ.getD 13 0#64).toNat ≤ (hdrJ.getD 1 0#64).toNat
  hdenJ : ∀ {α : Type} [CommRing α] (ctx : Context α),
    polyDenB ctx poolJ bnPoolJ (polySlice tmJ tcJ (hdrJ.getD 10 0#64).toNat
      (hdrJ.getD 11 0#64).toNat) =
      (if e.toNat % 2 = 1 then
        polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 10 0#64).toNat
          (hdr.getD 11 0#64).toNat) *
        polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 12 0#64).toNat
          (hdr.getD 13 0#64).toNat)
       else
        polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 10 0#64).toNat
          (hdr.getD 11 0#64).toNat)) ∧
    polyDenB ctx poolJ bnPoolJ (polySlice tmJ tcJ (hdrJ.getD 12 0#64).toNat
      (hdrJ.getD 13 0#64).toNat) =
      polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 12 0#64).toNat
        (hdr.getD 13 0#64).toNat)
  hreJ : ∀ hdr' m', hdr'.length = 2048 → (array64 work hdr' ⋆ RhJ) m' →
    (IntWorkMem work unit.toNat hdr' poolJ tmJ tcJ tmpMJ tmpCJ ixJ ix2J bnPoolJ bnAJ bnBJ
      bnOutJ ⋆ R) m'
  hQ : IntPowStepQ work unit e hdr pool tmon tcoef bnPool R Q

private structure PowStepMul2Ctx (work unit e : BitVec 64)
    (hdr pool tmon tcoef bnPool
      hdrJ poolJ tmJ tcJ bnPoolJ
      hdr3 pool3 tm3 tc3 tmpM3 tmpC3 ix3 ix2_3 bnPool3 bnA3 bnB3 bnOut3 : List (BitVec 64))
    (R Rh3 : Mem 64 → Prop) : Prop where
  hpJL : poolJ.length = 3 * unit.toNat
  htmJL : tmJ.length = unit.toNat
  htcJL : tcJ.length = unit.toNat
  hbpJL : bnPoolJ.length = 4 * unit.toNat
  hp3L : pool3.length = 3 * unit.toNat
  htm3L : tm3.length = unit.toNat
  htc3L : tc3.length = unit.toNat
  hbp3L : bnPool3.length = 4 * unit.toNat
  hwfJ : IntStateWf unit.toNat hdrJ poolJ tmJ tcJ bnPoolJ
  hextJ : IntExtends hdr pool tmon tcoef bnPool hdrJ poolJ tmJ tcJ bnPoolJ
  hspJ : hdrJ.getD 2 0#64 = hdr.getD 2 0#64
  hnsJ : hdrJ.getD 4 0#64 = hdr.getD 4 0#64
  hstkJ : ∀ s < (hdr.getD 2 0#64).toNat,
    hdrJ.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
    hdrJ.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
    hdrJ.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64
  hrBndJ : (hdrJ.getD 10 0#64).toNat + (hdrJ.getD 11 0#64).toNat ≤ (hdrJ.getD 1 0#64).toNat
  hdenJ : ∀ {α : Type} [CommRing α] (ctx : Context α),
    polyDenB ctx poolJ bnPoolJ (polySlice tmJ tcJ (hdrJ.getD 10 0#64).toNat
      (hdrJ.getD 11 0#64).toNat) =
      (if e.toNat % 2 = 1 then
        polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 10 0#64).toNat
          (hdr.getD 11 0#64).toNat) *
        polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 12 0#64).toNat
          (hdr.getD 13 0#64).toNat)
       else
        polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 10 0#64).toNat
          (hdr.getD 11 0#64).toNat)) ∧
    polyDenB ctx poolJ bnPoolJ (polySlice tmJ tcJ (hdrJ.getD 12 0#64).toNat
      (hdrJ.getD 13 0#64).toNat) =
      polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 12 0#64).toNat
        (hdr.getD 13 0#64).toNat)
  hwf3 : IntStateWf unit.toNat hdr3 pool3 tm3 tc3 bnPool3
  hideal3 : IntIdealSound hdr3 pool3 tm3 tc3 bnPool3
  hext3 : IntExtends hdrJ poolJ tmJ tcJ bnPoolJ hdr3 pool3 tm3 tc3 bnPool3
  hsp3 : hdr3.getD 2 0#64 = hdrJ.getD 2 0#64
  hns3 : hdr3.getD 4 0#64 = hdrJ.getD 4 0#64
  hstk3 : ∀ s < (hdrJ.getD 2 0#64).toNat,
    hdr3.getD (64 + s) 0#64 = hdrJ.getD (64 + s) 0#64 ∧
    hdr3.getD (128 + s) 0#64 = hdrJ.getD (128 + s) 0#64 ∧
    hdr3.getD (192 + s) 0#64 = hdrJ.getD (192 + s) 0#64
  h10_13_3 : ∀ u, 10 ≤ u → u ≤ 13 → hdr3.getD u 0#64 = hdrJ.getD u 0#64
  h56_3 : (hdr3.getD 5 0#64).toNat + (hdr3.getD 6 0#64).toNat ≤ (hdr3.getD 1 0#64).toNat
  hden3 : ∀ {α : Type} [CommRing α] (ctx : Context α),
    polyDenB ctx pool3 bnPool3 (polySlice tm3 tc3 (hdr3.getD 5 0#64).toNat
      (hdr3.getD 6 0#64).toNat) =
    polyDenB ctx poolJ bnPoolJ (polySlice tmJ tcJ (hdrJ.getD 12 0#64).toNat
      (hdrJ.getD 13 0#64).toNat) *
    polyDenB ctx poolJ bnPoolJ (polySlice tmJ tcJ (hdrJ.getD 12 0#64).toNat
      (hdrJ.getD 13 0#64).toNat)
  hre3 : ∀ hdr' m', hdr'.length = 2048 → (array64 work hdr' ⋆ Rh3) m' →
    (IntWorkMem work unit.toNat hdr' pool3 tm3 tc3 tmpM3 tmpC3 ix3 ix2_3 bnPool3 bnA3 bnB3
      bnOut3 ⋆ R) m'

/-- `crp_int_pow_step` satisfies `intPowStepSpec`. -/
public theorem crp_int_pow_step_wp (Γ : Env)
    (hMul : Γ.Has "crp_int_mul_slices" intMulSlicesSpec) :
    ∀ xs m Q X, intPowStepSpec xs m Q X → Func.wp Γ crp_int_pow_step_body xs m Q X := by
  rintro ⟨work, unit, e, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut, R,
      hm, hwf, hideal, hePos, hrBnd, hcBnd, hQ⟩
  obtain ⟨hhL, hpL, htmL, htcL, hbpL, _, _, Rhdr, hsepH, hreH⟩ := intWorkMem_split_hdr hm
  clear hm
  have hctx : PowStepEntryCtx work unit e hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB
      bnOut R Rhdr Q :=
    ⟨hpL, htmL, htcL, hbpL, hwf, hideal, hePos, hrBnd, hcBnd, hreH, hQ⟩
  clear hpL htmL htcL hbpL hwf hideal hePos hrBnd hcBnd hreH hQ
  unfold Func.wp crp_int_pow_step_body
  sym =>
    ftactic =>
      refine wp_join_group (ts := []) (IntPowJoin1 work unit e hdr pool tmon tcoef bnPool R)
        (fun _ () mJ hJ => ?_) (fun J1 hJ1 => ?_)
      · -- Join block: if (e > 1) { cur = cur * cur } return 1
        rcases hJ with ⟨hdrJ, poolJ, tmJ, tcJ, tmpMJ, tmpCJ, ixJ, ix2J, bnPoolJ, bnAJ, bnBJ,
          bnOutJ, hwmJ, hwfJ, hidealJ, hextJ, hspJ, hnsJ, hstkJ, hrBndJ, hcBndJ, hdenJ⟩
        obtain ⟨hhJL, hpJL, htmJL, htcJL, hbpJL, _, _, RhJ, hsepHJ, hreJ⟩ :=
          intWorkMem_split_hdr hwmJ
        have hctxJ : PowStepJ1Ctx work unit e hdr pool tmon tcoef bnPool hdrJ poolJ tmJ tcJ tmpMJ
            tmpCJ ixJ ix2J bnPoolJ bnAJ bnBJ bnOutJ R RhJ Q :=
          ⟨hpJL, htmJL, htcJL, hbpJL, hctx.hePos, hwfJ, hidealJ, hextJ, hspJ, hnsJ, hstkJ,
            hrBndJ, hcBndJ, hdenJ, hreJ, hctx.hQ⟩
        clear hctx hsepH hhL hwmJ hpJL htmJL htcJL hbpJL hwfJ hidealJ hextJ hspJ hnsJ hstkJ
          hrBndJ hcBndJ hdenJ hreJ
        sym =>
          ftactic =>
            refine wp_join_group (ts := []) (IntPowJoin2 work unit e hdr pool tmon tcoef bnPool R)
              (fun _ () mF hF => ?_) (fun J2 hJ2 => ?_)
            · rcases hF with ⟨hdrF, poolF, tmF, tcF, tmpMF, tmpCF, ixF, ix2F, bnPoolF, bnAF, bnBF,
                bnOutF, hwmF, hpost⟩
              sym =>
                fsteps
                tactic =>
                  exact hctxJ.hQ 1#64 hdrF poolF tmF tcF tmpMF tmpCF ixF ix2F bnPoolF bnAF bnBF
                    bnOutF mF hwmF fun _ => hpost
            · sym =>
                fsteps_nogrp
                · -- e > 1: square cur
                  ftactic =>
                    have hwmJ := hctxJ.hreJ hdrJ mJ hhJL hsepHJ
                    have hwfJ := hctxJ.hwfJ
                    have hidealJ : IntIdealSound hdrJ poolJ tmJ tcJ bnPoolJ := hctxJ.hidealJ
                    have hcBndJ' : (hdrJ[96 / 8]'(by omega)).toNat +
                        (hdrJ[104 / 8]'(by omega)).toNat ≤ (hdrJ.getD 1 0#64).toNat := by
                      rw [bv64_getElem_getD0 hdrJ (by omega) rfl,
                        bv64_getElem_getD0 hdrJ (by omega) rfl]; exact hctxJ.hcBndJ
                    clear hsepHJ
                  fcall hMul using hwmJ
                  rename_i r2 hdr3 pool3 tm3 tc3 tmpM3 tmpC3 ix3 ix2_3 bnPool3 bnA3 bnB3 bnOut3
                    mem3 hmul2
                  fsteps_nogrp
                  · tactic =>
                      exact hctxJ.hQ 0#64 hdr3 pool3 tm3 tc3 tmpM3 tmpC3 ix3 ix2_3 bnPool3 bnA3 bnB3
                        bnOut3 mem3 hm (fun h => absurd rfl h)
                  · ftactic =>
                      obtain ⟨hwf3, hideal3, hext3, hsp3, hns3, hstk3, h10_13_3, h56_3, hden3⟩ :=
                        hmul2 hc
                      obtain ⟨hh3L, hp3L, htm3L, htc3L, hbp3L, _, _, Rh3, hsep3, hre3⟩ :=
                        intWorkMem_split_hdr hm
                      have hden3' : ∀ {α : Type} [CommRing α] (ctx : Context α),
                          polyDenB ctx pool3 bnPool3 (polySlice tm3 tc3 (hdr3.getD 5 0#64).toNat
                            (hdr3.getD 6 0#64).toNat) =
                          polyDenB ctx poolJ bnPoolJ (polySlice tmJ tcJ (hdrJ.getD 12 0#64).toNat
                            (hdrJ.getD 13 0#64).toNat) *
                          polyDenB ctx poolJ bnPoolJ (polySlice tmJ tcJ (hdrJ.getD 12 0#64).toNat
                            (hdrJ.getD 13 0#64).toNat) := fun ctx => by
                        rw [hden3 ctx, bv64_getElem_getD0 hdrJ (by omega) rfl,
                          bv64_getElem_getD0 hdrJ (by omega) rfl]
                      have hctx3 : PowStepMul2Ctx work unit e hdr pool tmon tcoef bnPool
                          hdrJ poolJ tmJ tcJ bnPoolJ hdr3 pool3 tm3 tc3 tmpM3 tmpC3 ix3 ix2_3
                          bnPool3 bnA3 bnB3 bnOut3 R Rh3 :=
                        ⟨hctxJ.hpJL, hctxJ.htmJL, hctxJ.htcJL, hctxJ.hbpJL, hp3L, htm3L, htc3L,
                          hbp3L, hctxJ.hwfJ, hctxJ.hextJ, hctxJ.hspJ, hctxJ.hnsJ, hctxJ.hstkJ,
                          hctxJ.hrBndJ, hctxJ.hdenJ, hwf3, hideal3, hext3, hsp3, hns3, hstk3,
                          h10_13_3, h56_3, hden3', hre3⟩
                      clear hm hwmJ hwfJ hidealJ hcBndJ' hmul2 hwf3 hideal3 hext3 hsp3 hns3 hstk3
                        h10_13_3 h56_3 hden3 hden3' hp3L htm3L htc3L hbp3L hre3 hctxJ hhJL
                    fsteps_nogrp
                    tactic =>
                      rename_i _ pk3 hpk3 _ _ m4 pk4 hpk4 _ hm4
                      obtain ⟨hpJL, htmJL, htcJL, hbpJL, hp3L, htm3L, htc3L, hbp3L, hwfJ, hextJ,
                        hspJ, hnsJ, hstkJ, hrBndJ, hdenJ, hwf3, hideal3, hext3, hsp3, hns3, hstk3,
                        h10_13_3, h56_3, hden3, hre3⟩ := hctx3
                      have hpk3' : pk3 = hdr3.set 12 (hdr3.getD 5 0#64) := by
                        rw [hpk3, bv64_getElem_getD0 hdr3 (by omega) rfl]
                      have hg6_pk3 : pk3[6]'(by rw [hpk3']; simp [hh3L]) = hdr3.getD 6 0#64 := by
                        rw [bv64_getElem_getD0 pk3 (by rw [hpk3']; simp [hh3L]) rfl, hpk3',
                          bv64_getD_set_ne _ _ _ _ (by omega)]
                      have hpk4' : pk4 = (hdr3.set 12 (hdr3.getD 5 0#64)).set 13
                          (hdr3.getD 6 0#64) := by rw [hpk4, hg6_pk3, hpk3']
                      have hwm4 := hre3 pk4 m4 (by rw [hpk4']; simp [hh3L]) hm4
                      obtain ⟨hwf4, hideal4, hext4, hg12, hg13, hgOth4⟩ :=
                        int_pow_update_pair hh3L hp3L htm3L htc3L hbp3L hwf3 hideal3 (Or.inr rfl)
                          rfl h56_3 hpk4'
                      refine ⟨pk4, pool3, tm3, tc3, tmpM3, tmpC3, ix3, ix2_3, bnPool3, bnA3, bnB3,
                        bnOut3, hwm4, hwf4, hideal4,
                        intExtends_trans (intExtends_trans hextJ hext3) hext4,
                        by rw [hgOth4 2 (by omega) (by omega), hsp3, hspJ],
                        by rw [hgOth4 4 (by omega) (by omega), hns3, hnsJ],
                        fun s hs => by
                          have hsJ : s < (hdrJ.getD 2 0#64).toNat := by rw [hspJ]; exact hs
                          exact ⟨by
                              rw [hgOth4 (64 + s) (by omega) (by omega), (hstk3 s hsJ).1,
                              (hstkJ s hs).1],
                            by
                              rw [hgOth4 (128 + s) (by omega) (by omega), (hstk3 s hsJ).2.1,
                              (hstkJ s hs).2.1],
                            by
                              rw [hgOth4 (192 + s) (by omega) (by omega), (hstk3 s hsJ).2.2,
                              (hstkJ s hs).2.2]⟩,
                        by rw [hgOth4 10 (by omega) (by omega), hgOth4 11 (by omega) (by omega),
                            hgOth4 1 (by omega) (by omega), h10_13_3 10 (by omega) (by omega),
                            h10_13_3 11 (by omega) (by omega)]
                           have := hext3.2.1; omega,
                        by rw [hg12, hg13, hgOth4 1 (by omega) (by omega)]; exact h56_3,
                        fun {α} _ ctx => ?_⟩
                      rw [hgOth4 10 (by omega) (by omega), hgOth4 11 (by omega) (by omega),
                        h10_13_3 10 (by omega) (by omega), h10_13_3 11 (by omega) (by omega),
                        intExtends_polyDenB hwfJ hpJL hp3L htmJL htm3L htcJL htc3L hbpJL hbp3L
                          hext3 hwf3 hrBndJ ctx,
                        (hdenJ ctx).1, hg12, hg13, hden3 ctx, (hdenJ ctx).2]
                      exact pow_sq_mul_step
                        (polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 10 0#64).toNat
                          (hdr.getD 11 0#64).toNat))
                        (polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 12 0#64).toNat
                          (hdr.getD 13 0#64).toNat)) e.toNat
                · -- e <= 1 (so e == 1 since e > 0)
                  tactic =>
                    have he1 : e.toNat = 1 := by
                      change ¬(1#64 : BitVec 64).toNat < e.toNat at hc; simp at hc
                      have := hctxJ.hePos; omega
                    refine ⟨hdrJ, poolJ, tmJ, tcJ, tmpMJ, tmpCJ, ixJ, ix2J, bnPoolJ, bnAJ, bnBJ,
                      bnOutJ, hctxJ.hreJ hdrJ mJ hhJL hsepHJ, hctxJ.hwfJ, hctxJ.hidealJ,
                      hctxJ.hextJ, hctxJ.hspJ, hctxJ.hnsJ, hctxJ.hstkJ, hctxJ.hrBndJ, hctxJ.hcBndJ,
                      fun {α} _ ctx => ?_⟩
                    have h1 := (hctxJ.hdenJ ctx).1
                    rw [he1] at h1 ⊢
                    simp only [Nat.reduceMod, ↓reduceIte] at h1
                    simp only [Nat.reduceDiv, Semiring.pow_zero, Semiring.mul_one,
                      Semiring.pow_one]
                    exact h1
      · -- Entry: if ((e & 1) != 0) { res = res * cur } -> J1
        sym =>
          fsteps_nogrp
          · -- (e & 1) != 0
            ftactic =>
              have hodd : e.toNat % 2 = 1 := by
                have handMod : (e &&& 1#64).toNat = e.toNat % 2 := by
                  rw [BitVec.toNat_and]
                  change e.toNat &&& (2 ^ 1 - 1) = e.toNat % 2
                  exact Nat.and_two_pow_sub_one_eq_mod e.toNat 1
                have : (e &&& 1#64).toNat ≠ 0 := fun hz => hc (BitVec.eq_of_toNat_eq hz)
                omega
              have hwm := hctx.hreH hdr mem hhL hsepH
              have hwf := hctx.hwf
              have hideal : IntIdealSound hdr pool tmon tcoef bnPool := hctx.hideal
              have hrBnd' : (hdr[80 / 8]'(by omega)).toNat + (hdr[88 / 8]'(by omega)).toNat ≤
                  (hdr.getD 1 0#64).toNat := by
                rw [bv64_getElem_getD0 hdr (by omega) rfl, bv64_getElem_getD0 hdr (by omega) rfl]
                exact hctx.hrBnd
              have hcBnd' : (hdr[96 / 8]'(by omega)).toNat + (hdr[104 / 8]'(by omega)).toNat ≤
                  (hdr.getD 1 0#64).toNat := by
                rw [bv64_getElem_getD0 hdr (by omega) rfl, bv64_getElem_getD0 hdr (by omega) rfl]
                exact hctx.hcBnd
              clear hsepH
            fcall hMul using hwm
            rename_i r1 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 bnPool1 bnA1 bnB1 bnOut1 mem1
              hmul1
            fsteps_nogrp
            · tactic =>
                exact hctx.hQ 0#64 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 bnPool1 bnA1 bnB1 bnOut1
                  mem1 hm (fun h => absurd rfl h)
            · ftactic =>
                obtain ⟨hwf1, hideal1, hext1, hsp1, hns1, hstk1, h10_13_1, h56_1, hden1⟩ := hmul1 hc
                obtain ⟨hh1L, hp1L, htm1L, htc1L, hbp1L, _, _, Rh1, hsep1, hre1⟩ :=
                  intWorkMem_split_hdr hm
                have hden1' : ∀ {α : Type} [CommRing α] (ctx : Context α),
                    polyDenB ctx pool1 bnPool1 (polySlice tm1 tc1 (hdr1.getD 5 0#64).toNat
                      (hdr1.getD 6 0#64).toNat) =
                    polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 10 0#64).toNat
                      (hdr.getD 11 0#64).toNat) *
                    polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 12 0#64).toNat
                      (hdr.getD 13 0#64).toNat) := fun ctx => by
                  rw [hden1 ctx, bv64_getElem_getD0 hdr (by omega) rfl,
                    bv64_getElem_getD0 hdr (by omega) rfl, bv64_getElem_getD0 hdr (by omega) rfl,
                    bv64_getElem_getD0 hdr (by omega) rfl]
                have hctx1 : PowStepMul1Ctx work unit e hdr pool tmon tcoef bnPool hdr1 pool1 tm1
                    tc1 tmpM1 tmpC1 ix1 ix2_1 bnPool1 bnA1 bnB1 bnOut1 R Rh1 :=
                  ⟨hctx.hpL, hctx.htmL, hctx.htcL, hctx.hbpL, hp1L, htm1L, htc1L, hbp1L, hctx.hwf,
                    hctx.hcBnd, hodd, hwf1, hideal1, hext1, hsp1, hns1, hstk1, h10_13_1, h56_1,
                    hden1', hre1⟩
                clear hm hwm hwf hideal hrBnd' hcBnd' hmul1 hwf1 hideal1 hext1 hsp1 hns1 hstk1
                  h10_13_1 h56_1 hden1 hden1' hp1L htm1L htc1L hbp1L hre1 hctx hhL hodd
              fsteps_nogrp
              tactic =>
                rename_i _ pk1 hpk1 _ _ m2 pk2 hpk2 _ hm2
                obtain ⟨hpL, htmL, htcL, hbpL, hp1L, htm1L, htc1L, hbp1L, hwf, hcBnd, hodd,
                  hwf1, hideal1, hext1, hsp1, hns1, hstk1, h10_13_1, h56_1, hden1, hre1⟩ := hctx1
                have hpk1' : pk1 = hdr1.set 10 (hdr1.getD 5 0#64) := by
                  rw [hpk1, bv64_getElem_getD0 hdr1 (by omega) rfl]
                have hg6_pk1 : pk1[6]'(by rw [hpk1']; simp [hh1L]) = hdr1.getD 6 0#64 := by
                  rw [bv64_getElem_getD0 pk1 (by rw [hpk1']; simp [hh1L]) rfl, hpk1',
                    bv64_getD_set_ne _ _ _ _ (by omega)]
                have hpk2' : pk2 = (hdr1.set 10 (hdr1.getD 5 0#64)).set 11 (hdr1.getD 6 0#64) := by
                  rw [hpk2, hg6_pk1, hpk1']
                have hwm2 := hre1 pk2 m2 (by rw [hpk2']; simp [hh1L]) hm2
                obtain ⟨hwf2, hideal2, hext2, hg10, hg11, hgOth2⟩ :=
                  int_pow_update_pair hh1L hp1L htm1L htc1L hbp1L hwf1 hideal1 (Or.inl rfl) rfl
                    h56_1 hpk2'
                refine ⟨pk2, pool1, tm1, tc1, tmpM1, tmpC1, ix1, ix2_1, bnPool1, bnA1, bnB1,
                  bnOut1, hwm2, hwf2, hideal2, intExtends_trans hext1 hext2,
                  by rw [hgOth2 2 (by omega) (by omega), hsp1],
                  by rw [hgOth2 4 (by omega) (by omega), hns1],
                  fun s hs => ⟨by rw [hgOth2 (64 + s) (by omega) (by omega), (hstk1 s hs).1],
                    by rw [hgOth2 (128 + s) (by omega) (by omega), (hstk1 s hs).2.1],
                    by rw [hgOth2 (192 + s) (by omega) (by omega), (hstk1 s hs).2.2]⟩,
                  by rw [hg10, hg11, hgOth2 1 (by omega) (by omega)]; exact h56_1,
                  by rw [hgOth2 12 (by omega) (by omega), hgOth2 13 (by omega) (by omega),
                      hgOth2 1 (by omega) (by omega), h10_13_1 12 (by omega) (by omega),
                      h10_13_1 13 (by omega) (by omega)]
                     have := hext1.2.1; omega,
                  fun {α} _ ctx => ⟨?_, ?_⟩⟩
                · simp only [hodd, ↓reduceIte]; rw [hg10, hg11, hden1 ctx]
                · rw [hgOth2 12 (by omega) (by omega), hgOth2 13 (by omega) (by omega),
                    h10_13_1 12 (by omega) (by omega), h10_13_1 13 (by omega) (by omega),
                    intExtends_polyDenB hwf hpL hp1L htmL htm1L htcL htc1L hbpL hbp1L hext1 hwf1
                      hcBnd ctx]
          · -- (e & 1) == 0
            tactic =>
              have heven : e.toNat % 2 = 0 := by
                have handMod : (e &&& 1#64).toNat = e.toNat % 2 := by
                  rw [BitVec.toNat_and]
                  change e.toNat &&& (2 ^ 1 - 1) = e.toNat % 2
                  exact Nat.and_two_pow_sub_one_eq_mod e.toNat 1
                have : (e &&& 1#64).toNat = 0 := by
                  rw [show (e &&& 1#64) = (e &&& 1) from rfl, hc]; rfl
                omega
              refine ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut,
                hctx.hreH hdr mem hhL hsepH, hctx.hwf, hctx.hideal,
                intExtends_refl hdr pool tmon tcoef bnPool, rfl, rfl,
                fun _ _ => ⟨rfl, rfl, rfl⟩, hctx.hrBnd, hctx.hcBnd, fun {α} _ ctx => ?_⟩
              simp [heven]

end LeanQbe.T.Examples.GrindCheckers.CommRing
