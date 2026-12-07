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
# `GrindCheckers.CommRing.IntMulRowProofs`: Profile B Row Multiplication WP Proof

Defines `intMulRowSpec15` (incorporating `crp_int_mul`'s scratch slot `15` allowance) and proves
`crp_int_mul_row_wp` (`<= std3`, `0` sorry).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

/-- Contract for `crp_int_mul_row(work, unit, ma, ca, bbase, blen)` allowing scratch slot `15`. -/
@[expose] public def intMulRowSpec15 : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, ma, ca, bbase, blen, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      let mtop := (hdr.getD 0 0#64).toNat
      let ttop := (hdr.getD 1 0#64).toNat
      let btop := (hdr.getD 7 0#64).toNat
      let cnt := (hdr.getD 14 0#64).toNat
      1 ≤ mtop ∧ mtop ≤ 3 * unit.toNat ∧ pool.getD 0 0#64 = 0#64 ∧
      1 ≤ btop ∧ btop ≤ 4 * unit.toNat ∧
      ttop + cnt ≤ unit.toNat ∧
      bbase.toNat + blen.toNat ≤ ttop ∧
      MonValid pool mtop ma.toNat ∧ CoefValid bnPool btop ca ∧
      (∀ k < ttop + cnt, MonValid pool mtop (tmon.getD k 0#64).toNat ∧
        CoefValid bnPool btop (tcoef.getD k 0#64)) ∧
      ∀ (r : BitVec 64)
        (hdr' pool' tmon' tcoef' bnPool' bnA' bnB' bnOut' : List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon tmpCoef ix ix2 bnPool' bnA' bnB'
          bnOut' ⋆ R) mem' →
        (r ≠ 0#64 →
          let mtop' := (hdr'.getD 0 0#64).toNat
          let btop' := (hdr'.getD 7 0#64).toNat
          let cnt' := (hdr'.getD 14 0#64).toNat
          (∀ u, u ≠ 0 → u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 →
            hdr'.getD u 0#64 = hdr.getD u 0#64) ∧
          mtop ≤ mtop' ∧ mtop' ≤ 3 * unit.toNat ∧ pool'.take mtop = pool.take mtop ∧
          btop ≤ btop' ∧ btop' ≤ 4 * unit.toNat ∧ bnPool'.take btop = bnPool.take btop ∧
          cnt ≤ cnt' ∧ ttop + cnt' ≤ unit.toNat ∧
          tmon'.take (ttop + cnt) = tmon.take (ttop + cnt) ∧
          tcoef'.take (ttop + cnt) = tcoef.take (ttop + cnt) ∧
          (∀ k < ttop + cnt', MonValid pool' mtop' (tmon'.getD k 0#64).toNat ∧
            CoefValid bnPool' btop' (tcoef'.getD k 0#64)) ∧
          (∀ {α : Type} [CommRing α] (ctx : Context α),
            polyDenB ctx pool' bnPool' (polySlice tmon' tcoef' ttop cnt') =
              polyDenB ctx pool bnPool (polySlice tmon tcoef ttop cnt) +
                (coefVal bnPool ca • monWordsDen ctx (monSlice pool ma.toNat)) *
                  polyDenB ctx pool bnPool (polySlice tmon tcoef bbase.toNat blen.toNat))) →
        Q (r, ()) mem'

private abbrev MulRowCont (work unit ma ca bbase blen : BitVec 64)
    (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool : List (BitVec 64))
    (R : Mem 64 → Prop) (Q : Tup Val [i64] → Mem 64 → Prop) : Prop :=
  ∀ (r : BitVec 64)
    (hdr' pool' tmon' tcoef' bnPool' bnA' bnB' bnOut' : List (BitVec 64)) (mem' : Mem 64),
    (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon tmpCoef ix ix2 bnPool' bnA' bnB'
      bnOut' ⋆ R) mem' →
    (r ≠ 0#64 →
      (∀ u, u ≠ 0 → u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 →
        hdr'.getD u 0#64 = hdr.getD u 0#64) ∧
      (hdr.getD 0 0#64).toNat ≤ (hdr'.getD 0 0#64).toNat ∧
      (hdr'.getD 0 0#64).toNat ≤ 3 * unit.toNat ∧
      pool'.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat ∧
      (hdr.getD 7 0#64).toNat ≤ (hdr'.getD 7 0#64).toNat ∧
      (hdr'.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
      bnPool'.take (hdr.getD 7 0#64).toNat = bnPool.take (hdr.getD 7 0#64).toNat ∧
      (hdr.getD 14 0#64).toNat ≤ (hdr'.getD 14 0#64).toNat ∧
      (hdr.getD 1 0#64).toNat + (hdr'.getD 14 0#64).toNat ≤ unit.toNat ∧
      tmon'.take ((hdr.getD 1 0#64).toNat + (hdr.getD 14 0#64).toNat) =
        tmon.take ((hdr.getD 1 0#64).toNat + (hdr.getD 14 0#64).toNat) ∧
      tcoef'.take ((hdr.getD 1 0#64).toNat + (hdr.getD 14 0#64).toNat) =
        tcoef.take ((hdr.getD 1 0#64).toNat + (hdr.getD 14 0#64).toNat) ∧
      (∀ k < (hdr.getD 1 0#64).toNat + (hdr'.getD 14 0#64).toNat,
        MonValid pool' (hdr'.getD 0 0#64).toNat (tmon'.getD k 0#64).toNat ∧
        CoefValid bnPool' (hdr'.getD 7 0#64).toNat (tcoef'.getD k 0#64)) ∧
      (∀ {α : Type} [CommRing α] (ctx : Context α),
        polyDenB ctx pool' bnPool' (polySlice tmon' tcoef' (hdr.getD 1 0#64).toNat
          (hdr'.getD 14 0#64).toNat) =
          polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 1 0#64).toNat
            (hdr.getD 14 0#64).toNat) +
            (coefVal bnPool ca • monWordsDen ctx (monSlice pool ma.toNat)) *
              polyDenB ctx pool bnPool (polySlice tmon tcoef bbase.toNat blen.toNat))) →
    Q (r, ()) mem'

private structure MulRowCtx (work unit ma ca bbase blen : BitVec 64)
    (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
    (R Rhdr : Mem 64 → Prop) (Q : Tup Val [i64] → Mem 64 → Prop) : Prop where
  hpL : pool.length = 3 * unit.toNat
  htmL : tmon.length = unit.toNat
  htcL : tcoef.length = unit.toNat
  hbpL : bnPool.length = 4 * unit.toNat
  hu64 : 64 ≤ unit.toNat
  hu58 : 2048 + 16 * unit.toNat < 2 ^ 58
  hmtop1 : 1 ≤ (hdr.getD 0 0#64).toNat
  hmtopLe : (hdr.getD 0 0#64).toNat ≤ 3 * unit.toNat
  hp0 : pool.getD 0 0#64 = 0#64
  hb1 : 1 ≤ (hdr.getD 7 0#64).toNat
  hbLe : (hdr.getD 7 0#64).toNat ≤ 4 * unit.toNat
  hfit0 : (hdr.getD 1 0#64).toNat + (hdr.getD 14 0#64).toNat ≤ unit.toNat
  hbbnd : bbase.toNat + blen.toNat ≤ (hdr.getD 1 0#64).toNat
  hmaV : MonValid pool (hdr.getD 0 0#64).toNat ma.toNat
  hcaV : CoefValid bnPool (hdr.getD 7 0#64).toNat ca
  hv0 : ∀ k < (hdr.getD 1 0#64).toNat + (hdr.getD 14 0#64).toNat,
    MonValid pool (hdr.getD 0 0#64).toNat (tmon.getD k 0#64).toNat ∧
    CoefValid bnPool (hdr.getD 7 0#64).toNat (tcoef.getD k 0#64)
  hreH : ∀ hdr' m', hdr'.length = 2048 → (array64 work hdr' ⋆ Rhdr) m' →
    (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m'
  hQ : MulRowCont work unit ma ca bbase blen hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool R Q

private structure MulRowIterCtx (ma ca bbase mtop0 ttop cnt0 mtop cnt j : BitVec 64)
    (unit : Nat) (hdr pool tmon tcoef bnPool hdr1 pool1 tm1 tc1 bnPool1 : List (BitVec 64)) :
    Prop where
  hh1Oth : ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 → hdr1.getD u 0#64 = hdr.getD u 0#64
  hmLe : mtop0.toNat ≤ mtop.toNat
  hmU : mtop.toNat ≤ 3 * unit
  hp1Pref : pool1.take mtop0.toNat = pool.take mtop0.toNat
  hbLe1 : (hdr.getD 7 0#64).toNat ≤ (hdr1.getD 7 0#64).toNat
  hbU1 : (hdr1.getD 7 0#64).toNat ≤ 4 * unit
  hbp1Pref : bnPool1.take (hdr.getD 7 0#64).toNat = bnPool.take (hdr.getD 7 0#64).toNat
  hcntLe : cnt0.toNat ≤ cnt.toNat
  hfit : ttop.toNat + cnt.toNat ≤ unit
  htm1Pref : tm1.take (ttop.toNat + cnt0.toNat) = tmon.take (ttop.toNat + cnt0.toNat)
  htc1Pref : tc1.take (ttop.toNat + cnt0.toNat) = tcoef.take (ttop.toNat + cnt0.toNat)
  hv1 : ∀ k < ttop.toNat + cnt.toNat, MonValid pool1 mtop.toNat (tm1.getD k 0#64).toNat ∧
    CoefValid bnPool1 (hdr1.getD 7 0#64).toNat (tc1.getD k 0#64)
  hden1 : ∀ {α : Type} [CommRing α] (ctx : Context α),
    polyDenB ctx pool1 bnPool1 (polySlice tm1 tc1 ttop.toNat cnt.toNat) =
      polyDenB ctx pool bnPool (polySlice tmon tcoef ttop.toNat cnt0.toNat) +
        (coefVal bnPool ca • monWordsDen ctx (monSlice pool ma.toNat)) *
          polyDenB ctx pool bnPool (polySlice tmon tcoef bbase.toNat j.toNat)

private structure MulRowPostMulCtx (ca bbase j : BitVec 64) (unit : Nat)
    (tcoef hdr1 bnPool1 hdr2 bnPool2 : List (BitVec 64)) (c : BitVec 64) : Prop where
  hh2Oth : ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 → hdr2.getD u 0#64 = hdr1.getD u 0#64
  hbLe2 : (hdr1.getD 7 0#64).toNat ≤ (hdr2.getD 7 0#64).toNat
  hbU2 : (hdr2.getD 7 0#64).toNat ≤ 4 * unit
  hbp2Pref : bnPool2.take (hdr1.getD 7 0#64).toNat = bnPool1.take (hdr1.getD 7 0#64).toNat
  hcV : CoefValid bnPool2 (hdr2.getD 7 0#64).toNat c
  hcVal : coefVal bnPool2 c =
    coefVal bnPool1 ca * coefVal bnPool1 (tcoef.getD (bbase.toNat + j.toNat) 0#64)

/-- `crp_int_mul_row` satisfies `intMulRowSpec15`. -/
public theorem crp_int_mul_row_wp (Γ : Env)
    (hIntMul : Γ.Has "crp_int_mul" intMulSpec)
    (hMonMul : Γ.Has "crp_mon_mul" monMulSpec) :
    ∀ xs m Q X, intMulRowSpec15 xs m Q X → Func.wp Γ crp_int_mul_row_body xs m Q X := by
  rintro ⟨work, unit, ma, ca, bbase, blen, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut, R, hm,
     hmtop1, hmtopLe, hp0, hb1, hbLe, hfit0, hbbnd, hmaV, hcaV, hv0, hQ⟩
  obtain ⟨hhL, hpL, htmL, htcL, hbpL, hu64, hu58, Rhdr, hsepH, hreH⟩ := intWorkMem_split_hdr hm
  have hctx : MulRowCtx work unit ma ca bbase blen hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut R Rhdr Q :=
    ⟨hpL, htmL, htcL, hbpL, hu64, hu58, hmtop1, hmtopLe, hp0, hb1, hbLe, hfit0, hbbnd,
     hmaV, hcaV, hv0, hreH, hQ⟩
  clear hm hpL htmL htcL hbpL hu64 hu58 hmtop1 hmtopLe hp0 hb1 hbLe hfit0 hbbnd hmaV hcaV hv0
    hreH hQ
  unfold Func.wp crp_int_mul_row_body
  sym =>
    fsteps_nogrp
    ftactic =>
      generalize hmtopV : hdr[0 / 8]'(by omega) = mtop0 at *
      generalize httopV : hdr[8 / 8]'(by omega) = ttop at *
      generalize hcntV : hdr[112 / 8]'(by omega) = cnt0 at *
      have hmtopEq : mtop0 = hdr.getD 0 0#64 :=
        hmtopV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
      have httopEq : ttop = hdr.getD 1 0#64 :=
        httopV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
      have hcntEq : cnt0 = hdr.getD 14 0#64 :=
        hcntV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
      have hwm0 := hctx.hreH hdr mem hhL hsepH
      have hremEq : (unit - ttop).toNat = unit.toNat - ttop.toNat := by
        have := hctx.hfit0
        rw [BitVec.toNat_sub_of_le (by rw [httopEq]; exact BitVec.le_def.mpr (by omega))]
      have hmcapEq : (3 * unit).toNat = 3 * unit.toNat := by
        have := hctx.hu58
        rw [BitVec.toNat_mul, show (3 : BitVec 64).toNat = 3 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      clear hsepH hmtopV httopV hcntV hhL
      refine wp_loop_inv (ts := [i64, i64, i64])
        (fun (mtop, cnt, j, ()) ml =>
          ∃ (hdr1 pool1 tm1 tc1 bnPool1 bnA1 bnB1 bnOut1 : List (BitVec 64)),
            (IntWorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpMon tmpCoef ix ix2
              bnPool1 bnA1 bnB1 bnOut1 ⋆ R) ml ∧
            j.toNat ≤ blen.toNat ∧
            MulRowIterCtx ma ca bbase mtop0 ttop cnt0 mtop cnt j unit.toNat
              hdr pool tmon tcoef bnPool hdr1 pool1 tm1 tc1 bnPool1)
        (fun (_, _, j, ()) _ => blen.toNat - j.toNat)
        (fun J hJ => ?_) (fun J (mtop, cnt, j, ()) ml hinv ih => ?_)
      · sym =>
          fsteps_nogrp
          tactic =>
            refine ⟨hdr, pool, tmon, tcoef, bnPool, bnA, bnB, bnOut, hwm0, Nat.zero_le _,
              ⟨fun _ _ _ _ _ _ => rfl, Nat.le_refl _, by rw [hmtopEq]; exact hctx.hmtopLe,
               rfl, Nat.le_refl _, hctx.hbLe, rfl, Nat.le_refl _,
               by rw [httopEq, hcntEq]; exact hctx.hfit0, rfl, rfl,
               by rw [hmtopEq, httopEq, hcntEq]; exact hctx.hv0, fun ctx => by
                 simp [polySlice_zero, polyDenB, Semiring.mul_zero, AddCommMonoid.add_zero]⟩⟩
      · rcases hinv with ⟨hdr1, pool1, tm1, tc1, bnPool1, bnA1, bnB1, bnOut1, hwm1, hjle, hictx⟩
        clear hwm0
        sym =>
          fstep; fstep
          · -- `j < blen`
            ftactic =>
              have hjlt : j.toNat < blen.toNat := hc
              obtain ⟨htm1L, htc1L, hu64, hu58, Rtc, hsepTC, hreTC⟩ := intWorkMem_split_tmc hwm1
              have hsrc : ((bbase + j) * 8#64).toNat / 8 = bbase.toNat + j.toNat :=
                bv64_add_mul8_div8 bbase j (by have := hctx.hbbnd; have := hctx.hfit0; omega)
              have hbjLt : bbase.toNat + j.toNat < ttop.toNat + cnt0.toNat := by
                have := hctx.hbbnd; rw [← httopEq] at this; omega
              have hsrcLtC : ((bbase + j) * 8#64).toNat / 8 < tc1.length := by
                have := hctx.hfit0; rw [← httopEq, ← hcntEq] at this; omega
              rw [intPtrTmon_eq_c0, intPtrTcoef_eq_c0] at hsepTC
              clear hwm1
            fsteps_nogrp
            ftactic =>
              rw [← intPtrTcoef_eq_c0, ← intPtrTmon_eq_c0] at hsepTC
              have hwm1' := hreTC tm1 tc1 ml htm1L htc1L hsepTC
              have hbp1L : bnPool1.length = 4 * unit.toNat :=
                (intWorkMem_to_sep hwm1').2.2.2.2.2.2.2.2.1
              have hsrcC : tc1[((bbase + j) * 8#64).toNat / 8]'hsrcLtC =
                  tcoef.getD (bbase.toNat + j.toNat) 0#64 := by
                rw [bv64_getElem_getD0 tc1 hsrcLtC hsrc]
                have hf := hctx.hfit0; rw [← httopEq, ← hcntEq] at hf
                exact list_getD_prefix 0#64 hictx.htc1Pref hbjLt
                  (by rw [hctx.htcL]; omega) (by omega)
              have hb1Ge1 : 1 ≤ (hdr1.getD 7 0#64).toNat := by
                have := hctx.hb1; have := hictx.hbLe1; omega
              have hb1U : (hdr1.getD 7 0#64).toNat ≤ 4 * unit.toNat := hictx.hbU1
              have hcaV1 : CoefValid bnPool1 (hdr1.getD 7 0#64).toNat ca :=
                (coefValid_prefix hictx.hbp1Pref hictx.hbLe1 (by omega) hctx.hcaV).1
              have hcbV0 := (hctx.hv0 (bbase.toNat + j.toNat)
                (by rw [← httopEq, ← hcntEq]; exact hbjLt)).2
              have hcbV1 : CoefValid bnPool1 (hdr1.getD 7 0#64).toNat
                  (tc1[((bbase + j) * 8#64).toNat / 8]'hsrcLtC) := by
                rw [hsrcC]
                exact (coefValid_prefix hictx.hbp1Pref hictx.hbLe1 (by omega) hcbV0).1
              clear hsepTC hreTC hcbV0
            fcall hIntMul using hwm1'
            rename_i c hdr2 bnPool2 bnA2 bnB2 bnOut2 m2 hh2Oth hbLe2 hbU2 hbp2Pref hmulP
            fsteps_nogrp
            · tactic =>
                exact hctx.hQ 0#64 hdr2 pool1 tm1 tc1 bnPool2 bnA2 bnB2 bnOut2 m2 hm
                  (fun h => absurd rfl h)
            · tactic =>
                have : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by
                  have := hctx.hbbnd; have := hctx.hfit0; omega)
                omega
            · tactic =>
                obtain ⟨_, hcVal⟩ := hmulP (by rw [hc]; decide)
                rw [hsrcC] at hcVal
                have hbp2L : bnPool2.length = 4 * unit.toNat :=
                  (intWorkMem_to_sep hm).2.2.2.2.2.2.2.2.1
                have hp1L : pool1.length = 3 * unit.toNat := (intWorkMem_to_sep hm).2.1
                have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by
                  have := hctx.hbbnd; have := hctx.hfit0; omega)
                have hbp2p0 : bnPool2.take (hdr.getD 7 0#64).toNat =
                    bnPool.take (hdr.getD 7 0#64).toNat := by
                  have h := congrArg (List.take (hdr.getD 7 0#64).toNat) hbp2Pref
                  rw [List.take_take, List.take_take, Nat.min_eq_left hictx.hbLe1] at h
                  exact h.trans hictx.hbp1Pref
                have hz : coefVal bnPool ca *
                    coefVal bnPool (tcoef.getD (bbase.toNat + j.toNat) 0#64) = 0 := by
                  have hcaE := (coefValid_prefix hictx.hbp1Pref hictx.hbLe1
                    (by have := hictx.hbU1; omega) hctx.hcaV).2
                  have hcbV0 := (hctx.hv0 (bbase.toNat + j.toNat)
                    (by rw [← httopEq, ← hcntEq]; exact hbjLt)).2
                  have hcbE := (coefValid_prefix hictx.hbp1Pref hictx.hbLe1
                    (by have := hictx.hbU1; omega) hcbV0).2
                  rw [← hcaE, ← hcbE, ← hcVal, hc]; rfl
                refine ⟨hdr2, pool1, tm1, tc1, bnPool2, bnA2, bnB2, bnOut2, hm, by omega,
                  ⟨fun u h7 h8 h9 h14 h15 => (hh2Oth u h7 h8 h9 h14 h15).trans
                    (hictx.hh1Oth u h7 h8 h9 h14 h15),
                   hictx.hmLe, hictx.hmU, hictx.hp1Pref,
                   Nat.le_trans hictx.hbLe1 hbLe2, hbU2, hbp2p0,
                   hictx.hcntLe, hictx.hfit, hictx.htm1Pref, hictx.htc1Pref,
                   fun k hk => ⟨(hictx.hv1 k hk).1,
                     (coefValid_prefix hbp2Pref hbLe2 (by omega) (hictx.hv1 k hk).2).1⟩,
                   fun ctx => ?_⟩⟩
                have htv : TermsValidB pool1 mtop.toNat bnPool1 (hdr1.getD 7 0#64).toNat
                    (polySlice tm1 tc1 ttop.toNat cnt.toNat) := by
                  intro t ht; rw [List.mem_iff_getElem] at ht; rcases ht with ⟨u, hu, rfl⟩
                  have hlen := polySlice_length tm1 tc1 ttop.toNat cnt.toNat
                    (by have := hictx.hfit; omega) (by have := hictx.hfit; omega)
                  rw [polySlice_getElem _ _ _ _ u (by omega) (by have := hictx.hfit; omega)
                    (by have := hictx.hfit; omega),
                    bv64_getElem_getD0 tm1 (by have := hictx.hfit; omega) rfl,
                    bv64_getElem_getD0 tc1 (by have := hictx.hfit; omega) rfl]
                  exact hictx.hv1 (ttop.toNat + u) (by omega)
                rw [(polyDenB_prefix ctx rfl (Nat.le_refl _) (by have := hictx.hmU; omega)
                  hbp2Pref hbLe2 (by omega) htv).2, hictx.hden1 ctx, hj1,
                  int_mul_row_zero_den ctx pool tmon tcoef bnPool ma ca bbase.toNat j.toNat
                    (by rw [hctx.htmL]; have := hctx.hbbnd; have := hctx.hfit0; omega)
                    (by rw [hctx.htcL]; have := hctx.hbbnd; have := hctx.hfit0; omega) hz]
            · tactic =>
                exact hctx.hQ 0#64 hdr2 pool1 tm1 tc1 bnPool2 bnA2 bnB2 bnOut2 m2 hm
                  (fun h => absurd rfl h)
            · ftactic =>
                rename_i hcnz hcn1
                have hcntLt : cnt.toNat < unit.toNat - ttop.toNat := by
                  change ¬(unit - ttop).toNat ≤ cnt.toNat at hc
                  rw [hremEq] at hc; omega
                obtain ⟨hcV, hcVal⟩ := hmulP hcnz
                rw [hsrcC] at hcVal
                have hpmctx : MulRowPostMulCtx ca bbase j unit.toNat tcoef hdr1 bnPool1 hdr2
                    bnPool2 c := ⟨hh2Oth, hbLe2, hbU2, hbp2Pref, hcV, hcVal⟩
                obtain ⟨hh2L, hp1L, htm1L', htc1L', hbp2L, _, _, Rrest, hsep, hre⟩ :=
                  intWorkMem_split_hptc hm
                have hsrcLtM : ((bbase + j) * 8#64).toNat / 8 < tm1.length := by
                  have := hctx.hfit0; rw [← httopEq, ← hcntEq] at this; omega
                rw [intPtrPool_eq_c0, intPtrTmon_eq_c0, intPtrTcoef_eq_c0] at hsep
                clear hm hh2Oth hbLe2 hbU2 hbp2Pref hmulP hcV hcVal hwm1' hsrcC hsrcLtC hb1Ge1 hb1U
                  hcaV1 hcbV1 hcnz hcn1 hc
              fsteps_nogrp
              ftactic =>
                have hsrcM : tm1[((bbase + j) * 8#64).toNat / 8]'hsrcLtM =
                    tmon.getD (bbase.toNat + j.toNat) 0#64 := by
                  rw [bv64_getElem_getD0 tm1 hsrcLtM hsrc]
                  have hf := hctx.hfit0; rw [← httopEq, ← hcntEq] at hf
                  exact list_getD_prefix 0#64 hictx.htm1Pref hbjLt
                    (by rw [hctx.htmL]; omega) (by omega)
                have hmaV1 : MonValid pool1 mtop.toNat ma.toNat :=
                  (monValid_prefix hictx.hp1Pref hictx.hmLe (by have := hictx.hmU; omega)
                    (by rw [hmtopEq]; exact hctx.hmaV)).1
                have hmbV0 := (hctx.hv0 (bbase.toNat + j.toNat)
                  (by rw [← httopEq, ← hcntEq]; exact hbjLt)).1
                have hmbV1 : MonValid pool1 mtop.toNat
                    (tm1[((bbase + j) * 8#64).toNat / 8]'hsrcLtM).toNat := by
                  rw [hsrcM]
                  exact (monValid_prefix hictx.hp1Pref hictx.hmLe
                    (by have := hictx.hmU; omega) (by rw [hmtopEq]; exact hmbV0)).1
                have hmcapLe : (3 * unit).toNat ≤ pool1.length := by
                  rw [hmcapEq, hp1L]; exact Nat.le_refl _
                have hmtopLeC : mtop.toNat ≤ (3 * unit).toNat := by
                  rw [hmcapEq]; exact hictx.hmU
                have hsepM : (array64 (work + 16384#64) pool1 ⋆
                    (array64 work hdr2 ⋆ array64 (work + 16384#64 + 3#64 * unit * 8#64) tm1 ⋆
                     array64 (work + 16384#64 + 3#64 * unit * 8#64 + unit * 8#64) tc1 ⋆ Rrest))
                    m2 := by framecalc using hsep
                have hp1Lt59 : pool1.length < 2 ^ 59 := by omega
                clear hsep hmbV0
              fcall hMonMul using hsepM
              rename_i nm pool2 m3 hp2L hp2Pref hnmPost
              ftactic =>
                have hdst : ((ttop + cnt) * 8#64).toNat / 8 = ttop.toNat + cnt.toNat :=
                  bv64_add_mul8_div8 ttop cnt (by omega)
                have hdstLtM : ((ttop + cnt) * 8#64).toNat / 8 < tm1.length := by omega
                have hdstLtC : ((ttop + cnt) * 8#64).toNat / 8 < tc1.length := by omega
                clear hsepM hmcapLe hmtopLeC hmaV1 hmbV1 hp1Lt59
              fsteps_nogrp
              · tactic =>
                  rw [← intPtrTcoef_eq_c0, ← intPtrTmon_eq_c0, ← intPtrPool_eq_c0] at hm
                  have hwm3 := hre hdr2 pool2 tm1 tc1 m3 hh2L (hp2L.trans hp1L) htm1L' htc1L'
                    (by framecalc using hm)
                  exact hctx.hQ 0#64 hdr2 pool2 tm1 tc1 bnPool2 bnA2 bnB2 bnOut2 m3 hwm3
                    (fun h => absurd rfl h)
              · tactic =>
                  have : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by
                    have := hctx.hbbnd; have := hctx.hfit0; omega)
                  omega
              · tactic =>
                  rename_i _ pk1 hpk1 _ _ m4 pk2 hpk2 _ hm4
                  obtain ⟨hnmGt, hnmLe, hnmV, hmonMulDen⟩ := hnmPost hc
                  have hp2L' : pool2.length = 3 * unit.toNat := hp2L.trans hp1L
                  have hpk1' : pk1 = tm1.set (ttop.toNat + cnt.toNat) mtop :=
                    hpk1.trans (by rw [hdst])
                  have hpk2' : pk2 = tc1.set (ttop.toNat + cnt.toNat) c :=
                    hpk2.trans (by rw [hdst])
                  have hcnt1 : (cnt + 1).toNat = cnt.toNat + 1 := bv64_add1_toNat cnt (by omega)
                  have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by
                    have := hctx.hbbnd; have := hctx.hfit0; omega)
                  have hp2p0 : pool2.take mtop0.toNat = pool.take mtop0.toNat := by
                    have h := congrArg (List.take mtop0.toNat) hp2Pref
                    rw [List.take_take, List.take_take, Nat.min_eq_left hictx.hmLe] at h
                    exact h.trans hictx.hp1Pref
                  have hbp2p0 : bnPool2.take (hdr.getD 7 0#64).toNat =
                      bnPool.take (hdr.getD 7 0#64).toNat := by
                    have h := congrArg (List.take (hdr.getD 7 0#64).toNat) hpmctx.hbp2Pref
                    rw [List.take_take, List.take_take, Nat.min_eq_left hictx.hbLe1] at h
                    exact h.trans hictx.hbp1Pref
                  have hnmU : nm.toNat ≤ 3 * unit.toNat := by rw [hmcapEq] at hnmLe; exact hnmLe
                  rw [← intPtrTcoef_eq_c0, ← intPtrTmon_eq_c0, ← intPtrPool_eq_c0] at hm4
                  have hwm4 := hre hdr2 pool2 pk1 pk2 m4 hh2L hp2L'
                    (by rw [hpk1']; simp [htm1L']) (by rw [hpk2']; simp [htc1L'])
                    (by framecalc using hm4)
                  refine ⟨hdr2, pool2, pk1, pk2, bnPool2, bnA2, bnB2, bnOut2, hwm4, by omega,
                    ⟨fun u h7 h8 h9 h14 h15 => (hpmctx.hh2Oth u h7 h8 h9 h14 h15).trans
                      (hictx.hh1Oth u h7 h8 h9 h14 h15),
                     by have := hictx.hmLe; omega, hnmU, hp2p0,
                     Nat.le_trans hictx.hbLe1 hpmctx.hbLe2, hpmctx.hbU2, hbp2p0,
                     by have := hictx.hcntLe; omega, by omega,
                     by rw [hpk1', bv64_take_set_ge _ _ _ _ (by have := hictx.hcntLe; omega)]
                        exact hictx.htm1Pref,
                     by rw [hpk2', bv64_take_set_ge _ _ _ _ (by have := hictx.hcntLe; omega)]
                        exact hictx.htc1Pref,
                     ?_, fun ctx => ?_⟩⟩
                  · intro k hk; rw [hcnt1] at hk; rw [hpk1', hpk2']
                    by_cases hlt : k < ttop.toNat + cnt.toNat
                    · rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)]
                      exact ⟨(monValid_prefix hp2Pref (by omega) (by omega) (hictx.hv1 k hlt).1).1,
                        (coefValid_prefix hpmctx.hbp2Pref hpmctx.hbLe2
                          (by have := hpmctx.hbU2; omega) (hictx.hv1 k hlt).2).1⟩
                    · have hke : k = ttop.toNat + cnt.toNat := by omega
                      subst hke
                      rw [bv64_getD_set_self _ _ _ (by omega), bv64_getD_set_self _ _ _ (by omega)]
                      exact ⟨hnmV, hpmctx.hcV⟩
                  · rw [hcnt1, hj1]
                    have hpk1'' : pk1 = tm1.set (ttop.toNat + cnt.toNat)
                        (BitVec.ofNat 64 mtop.toNat) := by simpa [BitVec.ofNat_toNat] using hpk1'
                    have hmonEq : monWordsDen ctx (monSlice pool2 mtop.toNat) =
                        monWordsDen ctx (monSlice pool1 ma.toNat) *
                          monWordsDen ctx (monSlice pool1
                            (tmon.getD (bbase.toNat + j.toNat) 0#64).toNat) := by
                      have hm := hmonMulDen ctx; rw [hsrcM] at hm; exact hm
                    have hbv0 := hctx.hv0 (bbase.toNat + j.toNat)
                      (by rw [← httopEq, ← hcntEq]; exact hbjLt)
                    exact int_mul_row_nz_den ctx hctx.hpL hp1L hp2L' hctx.htmL hctx.htcL
                      htm1L' htc1L' hctx.hbpL hbp1L hbp2L hu58
                      hictx.hmLe (by omega) hnmU hictx.hbLe1 hpmctx.hbLe2 hpmctx.hbU2
                      hictx.hp1Pref hp2Pref hictx.hbp1Pref hpmctx.hbp2Pref
                      (by omega) (by have := hctx.hbbnd; rw [← httopEq] at this; omega)
                      (by rw [hmtopEq]; exact hctx.hmaV)
                      (by rw [hmtopEq]; exact hbv0.1) hctx.hcaV hbv0.2 hictx.hv1
                      hpk1'' hpk2' hpmctx.hcVal hmonEq (hictx.hden1 ctx)
          · -- `j == blen`: write `work[0] = mtop; work[14] = cnt; return 1;`
            ftactic =>
              obtain ⟨hh1L, _, _, _, _, _, _, Rhdr1, hsepH1, hreH1⟩ := intWorkMem_split_hdr hwm1
              clear hwm1
            fsteps_nogrp
            tactic =>
              rename_i _ pk1 hpk1 _ _ m2 pk2 hpk2 _ hm2
              have hjeq : j.toNat = blen.toNat := by omega
              have hpk2' : pk2 = (hdr1.set 0 mtop).set 14 cnt := by rw [hpk2, hpk1]
              have hwm2 := hreH1 pk2 m2 (by rw [hpk2']; simp [hh1L]) hm2
              refine hctx.hQ 1#64 pk2 pool1 tm1 tc1 bnPool1 bnA1 bnB1 bnOut1 m2 hwm2 fun _ => ?_
              have hg0 : pk2.getD 0 0#64 = mtop := by
                rw [hpk2', bv64_getD_set_ne _ _ _ _ (by omega),
                  bv64_getD_set_self _ _ _ (by omega)]
              have hg7 : pk2.getD 7 0#64 = hdr1.getD 7 0#64 := by
                rw [hpk2', bv64_getD_set_ne _ _ _ _ (by omega),
                  bv64_getD_set_ne _ _ _ _ (by omega)]
              have hg14 : pk2.getD 14 0#64 = cnt := by
                rw [hpk2', bv64_getD_set_self _ _ _ (by simp [hh1L])]
              refine ⟨fun u h0 h7 h8 h9 h14 h15 => ?_,
                by rw [hg0, ← hmtopEq]; exact hictx.hmLe, by rw [hg0]; exact hictx.hmU,
                by rw [← hmtopEq]; exact hictx.hp1Pref,
                by rw [hg7]; exact hictx.hbLe1, by rw [hg7]; exact hictx.hbU1, hictx.hbp1Pref,
                by rw [hg14, ← hcntEq]; exact hictx.hcntLe,
                by rw [hg14, ← httopEq]; exact hictx.hfit,
                by rw [← httopEq, ← hcntEq]; exact hictx.htm1Pref,
                by rw [← httopEq, ← hcntEq]; exact hictx.htc1Pref,
                by rw [hg0, hg7, hg14, ← httopEq]; exact hictx.hv1,
                fun ctx => by rw [hg14, ← httopEq, ← hcntEq, ← hjeq]; exact hictx.hden1 ctx⟩
              rw [hpk2', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)]
              exact hictx.hh1Oth u h7 h8 h9 h14 h15

end LeanQbe.T.Examples.GrindCheckers.CommRing
