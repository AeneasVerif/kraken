/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntPowStepProofs
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `GrindCheckers.CommRing.IntPowProofs`: Profile B Exponentiation WP Proof

Proves `crp_int_op_pow_wp` (`<= std3`, `0` sorry).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

private theorem int_hdr_scratch_pres {unit : Nat}
    {hdr pool tmon tcoef bnPool hdr' : List (BitVec 64)}
    (hpL : pool.length = 3 * unit) (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (hbpL : bnPool.length = 4 * unit) (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hideal : IntIdealSound hdr pool tmon tcoef bnPool)
    (hpres : ∀ u, u < 5 ∨ u = 7 ∨ 64 ≤ u → hdr'.getD u 0#64 = hdr.getD u 0#64) :
    IntStateWf unit hdr' pool tmon tcoef bnPool ∧ IntIdealSound hdr' pool tmon tcoef bnPool ∧
    IntExtends hdr pool tmon tcoef bnPool hdr' pool tmon tcoef bnPool := by
  have ⟨hm1, hmU, hp0, hb1, hbU, httU, hspU, hnhU, hnsU, htWf, hsWf, hhWf, hstWf⟩ := hwf
  have h0 := hpres 0 (by omega); have h1 := hpres 1 (by omega); have h2 := hpres 2 (by omega)
  have h3 := hpres 3 (by omega); have h4 := hpres 4 (by omega); have h7 := hpres 7 (by omega)
  have hwf' : IntStateWf unit hdr' pool tmon tcoef bnPool :=
    ⟨by rw [h0]; exact hm1, by rw [h0]; exact hmU, hp0, by rw [h7]; exact hb1,
      by rw [h7]; exact hbU, by rw [h1]; exact httU, by rw [h2]; exact hspU,
      by rw [h3]; exact hnhU, by rw [h4]; exact hnsU,
      fun k hk => by rw [h0, h7]; rw [h1] at hk; exact htWf k hk,
      fun s hs => by
        rw [h2] at hs; rw [h1, hpres (64 + s) (by omega), hpres (128 + s) (by omega),
          hpres (192 + s) (by omega)]; exact hsWf s hs,
      fun h hh => by
        rw [h3] at hh; rw [h1, hpres (256 + h) (by omega), hpres (512 + h) (by omega)]
        exact hhWf h hh,
      fun t ht => by
        rw [h4] at ht; rw [h1, hpres (768 + t) (by omega), hpres (1280 + t) (by omega)]
        exact hstWf t ht⟩
  have hext : IntExtends hdr pool tmon tcoef bnPool hdr' pool tmon tcoef bnPool :=
    ⟨by rw [h0]; exact Nat.le_refl _, by rw [h1]; exact Nat.le_refl _,
      by rw [h7]; exact Nat.le_refl _, rfl, rfl, rfl, rfl, h3, by rw [h4]; exact Nat.le_refl _,
      fun h _ => ⟨hpres (256 + h) (by omega), hpres (512 + h) (by omega)⟩,
      fun t _ => ⟨hpres (768 + t) (by omega), hpres (1280 + t) (by omega)⟩⟩
  refine ⟨hwf', fun ctx hhyps => ?_, hext⟩
  have hb := hideal ctx fun h hh => by
    rw [← intExtends_hypDen hwf hpL hpL htmL htmL htcL htcL hbpL hbpL hext hwf' hh ctx]
    exact hhyps h (by rw [h3]; exact hh)
  exact ⟨fun s hs hid => by
      rw [h2] at hs; rw [hpres (192 + s) (by omega)] at hid
      rw [intExtends_stkDen hwf hpL hpL htmL htmL htcL htcL hbpL hbpL hext hwf' hs
        (hpres (64 + s) (by omega)) (hpres (128 + s) (by omega)) ctx]
      exact hb.1 s hs hid,
    fun t ht => by
      rw [h4] at ht
      rw [intExtends_stepDen hwf hpL hpL htmL htmL htcL htcL hbpL hbpL hext hwf' ht ctx]
      exact hb.2 t ht⟩

private def IntOpPowQ (work unit exp : BitVec 64)
    (hdr pool tmon tcoef bnPool : List (BitVec 64)) (R : Mem 64 → Prop)
    (Q : Tup Val [i64] → Mem 64 → Prop) : Prop :=
  ∀ (r : BitVec 64)
    (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' :
      List (BitVec 64)) (mem' : Mem 64),
    (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
      bnB' bnOut' ⋆ R) mem' →
    (r ≠ 0#64 →
      1 ≤ (hdr.getD 2 0#64).toNat ∧
      IntStateWf unit.toNat hdr' pool' tmon' tcoef' bnPool' ∧
      IntIdealSound hdr' pool' tmon' tcoef' bnPool' ∧
      IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' ∧
      hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧
      hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
      (∀ s < (hdr.getD 2 0#64).toNat - 1,
        hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
        hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
        hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
      (∀ {α : Type} [CommRing α] (ctx : Context α),
        intStkDen ctx hdr' pool' tmon' tcoef' bnPool' ((hdr.getD 2 0#64).toNat - 1) =
          (intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 1)) ^
            exp.toNat)) →
    Q (r, ()) mem'

private def IntOpPowInv (work unit exp : BitVec 64)
    (hdr pool tmon tcoef bnPool : List (BitVec 64)) (R : Mem 64 → Prop) :
    Tup Val [i64] → Mem 64 → Prop :=
  fun (e, ()) ml =>
    ∃ (hdrL poolL tmL tcL tmpML tmpCL ixL ix2L bnPoolL bnAL bnBL bnOutL : List (BitVec 64)),
      (IntWorkMem work unit.toNat hdrL poolL tmL tcL tmpML tmpCL ixL ix2L bnPoolL bnAL bnBL
        bnOutL ⋆ R) ml ∧
      IntStateWf unit.toNat hdrL poolL tmL tcL bnPoolL ∧
      IntIdealSound hdrL poolL tmL tcL bnPoolL ∧
      IntExtends hdr pool tmon tcoef bnPool hdrL poolL tmL tcL bnPoolL ∧
      hdrL.getD 2 0#64 = hdr.getD 2 0#64 ∧
      hdrL.getD 4 0#64 = hdr.getD 4 0#64 ∧
      (∀ s < (hdr.getD 2 0#64).toNat,
        hdrL.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
        hdrL.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
        hdrL.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
      (hdrL.getD 10 0#64).toNat + (hdrL.getD 11 0#64).toNat ≤ (hdrL.getD 1 0#64).toNat ∧
      (hdrL.getD 12 0#64).toNat + (hdrL.getD 13 0#64).toNat ≤ (hdrL.getD 1 0#64).toNat ∧
      (∀ {α : Type} [CommRing α] (ctx : Context α),
        polyDenB ctx poolL bnPoolL (polySlice tmL tcL (hdrL.getD 10 0#64).toNat
          (hdrL.getD 11 0#64).toNat) *
        (polyDenB ctx poolL bnPoolL (polySlice tmL tcL (hdrL.getD 12 0#64).toNat
          (hdrL.getD 13 0#64).toNat)) ^ e.toNat =
        (intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 1)) ^ exp.toNat)

private structure OpPowEntryCtx (work unit exp : BitVec 64)
    (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
    (R Rhdr : Mem 64 → Prop) (Q : Tup Val [i64] → Mem 64 → Prop) : Prop where
  hpL : pool.length = 3 * unit.toNat
  htmL : tmon.length = unit.toNat
  htcL : tcoef.length = unit.toNat
  hbpL : bnPool.length = 4 * unit.toNat
  hu64 : 64 ≤ unit.toNat
  hu58 : 2048 + 16 * unit.toNat < 2 ^ 58
  hwf : IntStateWf unit.toNat hdr pool tmon tcoef bnPool
  hideal : IntIdealSound hdr pool tmon tcoef bnPool
  hreH : ∀ hdr' m', hdr'.length = 2048 → (array64 work hdr' ⋆ Rhdr) m' →
    (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB
      bnOut ⋆ R) m'
  hQ : IntOpPowQ work unit exp hdr pool tmon tcoef bnPool R Q

private structure OpPowInitCtx (work unit exp ttop pTM pTC : BitVec 64)
    (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
    (R Rhtmc : Mem 64 → Prop) (Q : Tup Val [i64] → Mem 64 → Prop) : Prop where
  hpL : pool.length = 3 * unit.toNat
  hbpL : bnPool.length = 4 * unit.toNat
  hu58 : 2048 + 16 * unit.toNat < 2 ^ 58
  hwf : IntStateWf unit.toNat hdr pool tmon tcoef bnPool
  hideal : IntIdealSound hdr pool tmon tcoef bnPool
  hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat
  hspLe : (hdr.getD 2 0#64).toNat ≤ 64
  httEq : ttop = hdr.getD 1 0#64
  httLt : (hdr.getD 1 0#64).toNat < unit.toNat
  htmIdx0 : (ttop * 8#64).toNat / 8 = (hdr.getD 1 0#64).toNat
  hreHTMC : ∀ hdr' tmon' tcoef' m', hdr'.length = 2048 → tmon'.length = unit.toNat →
    tcoef'.length = unit.toNat →
    (array64 work hdr' ⋆ array64 pTM tmon' ⋆ array64 pTC tcoef' ⋆ Rhtmc) m' →
    (IntWorkMem work unit.toNat hdr' pool tmon' tcoef' tmpMon tmpCoef ix ix2 bnPool bnA bnB
      bnOut ⋆ R) m'
  hQ : IntOpPowQ work unit exp hdr pool tmon tcoef bnPool R Q

private structure OpPowExitCtx (work unit exp aid : BitVec 64)
    (hdr pool tmon tcoef bnPool
      hdrL poolL tmL tcL tmpML tmpCL ixL ix2L bnPoolL bnAL bnBL bnOutL : List (BitVec 64))
    (R RhL : Mem 64 → Prop) (Q : Tup Val [i64] → Mem 64 → Prop) : Prop where
  hpL : pool.length = 3 * unit.toNat
  htmL : tmon.length = unit.toNat
  htcL : tcoef.length = unit.toNat
  hbpL : bnPool.length = 4 * unit.toNat
  hpLL : poolL.length = 3 * unit.toNat
  htmLL : tmL.length = unit.toNat
  htcLL : tcL.length = unit.toNat
  hbpLL : bnPoolL.length = 4 * unit.toNat
  hwf : IntStateWf unit.toNat hdr pool tmon tcoef bnPool
  hideal : IntIdealSound hdr pool tmon tcoef bnPool
  hwfL : IntStateWf unit.toNat hdrL poolL tmL tcL bnPoolL
  hidealL : IntIdealSound hdrL poolL tmL tcL bnPoolL
  hextL : IntExtends hdr pool tmon tcoef bnPool hdrL poolL tmL tcL bnPoolL
  hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat
  hspL : hdrL.getD 2 0#64 = hdr.getD 2 0#64
  hnsL : hdrL.getD 4 0#64 = hdr.getD 4 0#64
  hstkL : ∀ s < (hdr.getD 2 0#64).toNat,
    hdrL.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
    hdrL.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
    hdrL.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64
  hrBndL : (hdrL.getD 10 0#64).toNat + (hdrL.getD 11 0#64).toNat ≤ (hdrL.getD 1 0#64).toNat
  haidEq : aid = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64
  hexpPos : 0 < exp.toNat
  hden0 : ∀ {α : Type} [CommRing α] (ctx : Context α),
    polyDenB ctx poolL bnPoolL (polySlice tmL tcL (hdrL.getD 10 0#64).toNat
      (hdrL.getD 11 0#64).toNat) =
    (intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 1)) ^ exp.toNat
  hreL : ∀ hdr' m', hdr'.length = 2048 → (array64 work hdr' ⋆ RhL) m' →
    (IntWorkMem work unit.toNat hdr' poolL tmL tcL tmpML tmpCL ixL ix2L bnPoolL bnAL bnBL
      bnOutL ⋆ R) m'
  hQ : IntOpPowQ work unit exp hdr pool tmon tcoef bnPool R Q

/-- `crp_int_op_pow` satisfies `intOpPowSpec`. -/
public theorem crp_int_op_pow_wp (Γ : Env)
    (hPowStep : Γ.Has "crp_int_pow_step" intPowStepSpec) :
    ∀ xs m Q X, intOpPowSpec xs m Q X → Func.wp Γ crp_int_op_pow_body xs m Q X := by
  rintro ⟨work, unit, exp, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut, R,
      hm, hwf, hideal, hQ⟩
  obtain ⟨hhL, hpL, htmL, htcL, hbpL, hu64, hu58, Rhdr, hsepH, hreH⟩ := intWorkMem_split_hdr hm
  clear hm
  have hspLe0 : (hdr[2]'(by omega)).toNat ≤ 64 := by
    rw [bv64_getElem_getD0 hdr (by omega) rfl]; exact hwf.2.2.2.2.2.2.1
  have hctx : OpPowEntryCtx work unit exp hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB
      bnOut R Rhdr Q :=
    ⟨hpL, htmL, htcL, hbpL, hu64, hu58, hwf, hideal, hreH, hQ⟩
  clear hpL htmL htcL hbpL hu64 hu58 hwf hideal hreH hQ
  unfold Func.wp crp_int_op_pow_body
  sym =>
    fsteps_nogrp
    · tactic =>
        exact hctx.hQ 0#64 hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut mem
          (hctx.hreH hdr mem hhL hsepH) (fun h => absurd rfl h)
    · tactic =>
        exact hctx.hQ 0#64 hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut mem
          (hctx.hreH hdr mem hhL hsepH) (fun h => absurd rfl h)
    · tactic =>
        rename_i hcSp
        have hcFit := hc
        obtain ⟨hpL, htmL, htcL, hbpL, hu64, hu58, hwf, hideal, hreH, hQ⟩ := hctx
        have hwm0 := hreH hdr mem hhL hsepH
        clear hsepH hreH
        have hspEq0 : hdr[2]'(by omega) = hdr.getD 2 0#64 := bv64_getElem_getD0 hdr (by omega) rfl
        have hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat := by
          have h1 : hdr[16 / 8]'(by omega) = hdr.getD 2 0#64 :=
            bv64_getElem_getD0 hdr (by omega) rfl
          rw [h1] at hcSp; change ¬(hdr.getD 2 0#64).toNat < 1 at hcSp; omega
        have hspLe : (hdr.getD 2 0#64).toNat ≤ 64 := hwf.2.2.2.2.2.2.1
        have hidxB0 : ((64#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8 =
            64 + ((hdr.getD 2 0#64).toNat - 1) := by
          rw [hspEq0]; exact bv64_slot_idx 64 1 _ (by omega) hsp1 hspLe
        have hidxL0 : ((128#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8 =
            128 + ((hdr.getD 2 0#64).toNat - 1) := by
          rw [hspEq0]; exact bv64_slot_idx 128 1 _ (by omega) hsp1 hspLe
        have hidxI0 : ((192#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8 =
            192 + ((hdr.getD 2 0#64).toNat - 1) := by
          rw [hspEq0]; exact bv64_slot_idx 192 1 _ (by omega) hsp1 hspLe
        have httEq0 : hdr[8 / 8]'(by omega) = hdr.getD 1 0#64 :=
          bv64_getElem_getD0 hdr (by omega) rfl
        have httLt : (hdr.getD 1 0#64).toNat < unit.toNat := by
          rw [httEq0] at hcFit; change ¬unit.toNat ≤ (hdr.getD 1 0#64).toNat at hcFit; omega
        have htmIdx0 : (hdr[8 / 8]'(by omega) * 8#64).toNat / 8 = (hdr.getD 1 0#64).toNat := by
          rw [httEq0]; exact bv64_mul8_div8 _ (by have := hwf.2.2.2.2.2.1; omega)
        generalize httV : hdr[8 / 8]'(by omega) = ttop at httEq0 htmIdx0 ⊢
        have htmIdxT : (ttop * 8#64).toNat / 8 < tmon.length := by rw [htmIdx0]; omega
        have htcIdxT : (ttop * 8#64).toNat / 8 < tcoef.length := by rw [htmIdx0]; omega
        obtain ⟨_, _, _, _, _, _, _, Rhtmc, hsepHTMC, hreHTMC⟩ := intWorkMem_split_htmc hwm0
        dsimp only [intPtrTmon, intPtrTcoef, intPtrPool] at hsepHTMC
        dsimp only
        generalize hpTC : work + 2048 * 8 + 3 * unit * 8 + unit * 8 = pTC at hsepHTMC ⊢
        generalize hpTM : work + 2048 * 8 + 3 * unit * 8 = pTM at hsepHTMC ⊢
        have hreHTMC' : ∀ hdr' tmon' tcoef' m', hdr'.length = 2048 → tmon'.length = unit.toNat →
            tcoef'.length = unit.toNat →
            (array64 work hdr' ⋆ array64 pTM tmon' ⋆ array64 pTC tcoef' ⋆ Rhtmc) m' →
            (IntWorkMem work unit.toNat hdr' pool tmon' tcoef' tmpMon tmpCoef ix ix2 bnPool bnA
              bnB bnOut ⋆ R) m' := fun h' tm' tc' m' hh' ht' hc' hm' =>
          hreHTMC h' tm' tc' m' hh' ht' hc' (by
            dsimp only [intPtrTmon, intPtrTcoef, intPtrPool]; rw [hpTC, hpTM]; exact hm')
        have hictx : OpPowInitCtx work unit exp ttop pTM pTC hdr pool tmon tcoef tmpMon tmpCoef
            ix ix2 bnPool bnA bnB bnOut R Rhtmc Q :=
          ⟨hpL, hbpL, hu58, hwf, hideal, hsp1, hspLe, httEq0, httLt, htmIdx0, hreHTMC', hQ⟩
        clear hwm0 hpL hbpL hu64 hu58 hwf hideal hsp1 hspLe httEq0 httLt htmIdx0 hreHTMC hreHTMC'
          hQ hcFit hc hspEq0 httV hpTM hpTC
        sym =>
          fsteps_nogrp
          · -- exp == 0
            tactic =>
              rename_i _ pkM hpkM _ _ _ pkC hpkC _ _ _ pkH1 hpkH1 _ _
                _ pkH2 hpkH2 _ _ _ pkH3 hpkH3 _ _ m4 pkH4 hpkH4 _ hm4
              obtain ⟨hpL, hbpL, hu58, hwf, hideal, hsp1, hspLe, httEq0, httLt, htmIdx0,
                hreHTMC, hQ⟩ := hictx
              have hpkM' : pkM = tmon.set (hdr.getD 1 0#64).toNat 0#64 :=
                hpkM.trans (by rw [htmIdx0])
              have hpkC' : pkC = tcoef.set (hdr.getD 1 0#64).toNat 3#64 :=
                hpkC.trans (by rw [htmIdx0])
              have hpkH1' : pkH1 = hdr.set 1 (hdr.getD 1 0#64 + 1#64) := by rw [hpkH1, httEq0]
              have hpkH4' : pkH4 = ((pkH1.set (64 + ((hdr.getD 2 0#64).toNat - 1))
                  (hdr.getD 1 0#64)).set (128 + ((hdr.getD 2 0#64).toNat - 1)) 1#64).set
                  (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 := by
                rw [hpkH4, hpkH3, hpkH2, hidxB0, hidxL0, hidxI0, httEq0]
              obtain ⟨hwf1, hideal1, hext1, h1Bnd, honeDen⟩ :=
                int_op_pow_init_one hhL hpL htmL htcL hbpL hwf hideal rfl httLt hu58
                  hpkM' hpkC' hpkH1'
              have hwm4 := hreHTMC pkH4 pkM pkC m4 (by rw [hpkH4', hpkH1']; simp [hhL])
                (by rw [hpkM']; simp [htmL]) (by rw [hpkC']; simp [htcL])
                (by framecalc using hm4)
              have hexp0 : exp.toNat = 0 := by rw [hc]; rfl
              have hpost := int_op_pow_finish (exp := exp.toNat) (by rw [hpkH1']; simp [hhL])
                hpL hpL htmL htcL (by rw [hpkM']; simp [htmL]) (by rw [hpkC']; simp [htcL])
                hbpL hbpL hwf hideal hwf1 hideal1 hext1 hsp1
                (by rw [hpkH1', bv64_getD_set_ne _ _ _ _ (by omega)])
                (by rw [hpkH1', bv64_getD_set_ne _ _ _ _ (by omega)])
                (fun s _ => ⟨by rw [hpkH1', bv64_getD_set_ne _ _ _ _ (by omega)],
                  by rw [hpkH1', bv64_getD_set_ne _ _ _ _ (by omega)],
                  by rw [hpkH1', bv64_getD_set_ne _ _ _ _ (by omega)]⟩)
                (by simpa using h1Bnd) (Or.inl rfl)
                (fun {α} _ ctx => by rw [hexp0, Semiring.pow_zero]; exact honeDen ctx) hpkH4'
              exact hQ 1#64 pkH4 pool pkM pkC tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut m4
                hwm4 fun _ => hpost
          · -- exp > 0: loop while (e > 0) calling crp_int_pow_step
            tactic =>
              rename_i _ pkM hpkM _ _ _ pkC hpkC _ _ _ pkH1 hpkH1 _ _
                _ pkH2 hpkH2 _ _ _ pkH3 hpkH3 _ _ _ pkH4 hpkH4 _ _ m5 pkH5 hpkH5 _ hm5
              obtain ⟨hpL, hbpL, hu58, hwf, hideal, hsp1, hspLe, httEq, httLt, htmIdx0,
                hreHTMC, hQ⟩ := hictx
              have hcExp := hc
              have hexpPos : 0 < exp.toNat := by
                have : exp.toNat ≠ 0 := fun hz => hcExp (BitVec.eq_of_toNat_eq hz); omega
              generalize hcbV : hdr[((64#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8]'(by
                  rw [hidxB0]; omega) = curB at ⊢
              generalize hclV : hdr[((128#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8]'(by
                  rw [hidxL0]; omega) = curL at ⊢
              generalize haidV : hdr[((192#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8]'(by
                  rw [hidxI0]; omega) = aid at ⊢
              generalize hspV : hdr[16 / 8]'(by omega) = sp at ⊢
              have hspEq : sp = hdr.getD 2 0#64 :=
                hspV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
              have hcbEq : curB = hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
                hcbV.symm.trans (bv64_getElem_getD0 hdr (by rw [hidxB0]; omega) hidxB0)
              have hclEq : curL = hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
                hclV.symm.trans (bv64_getElem_getD0 hdr (by rw [hidxL0]; omega) hidxL0)
              have haidEq : aid = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
                haidV.symm.trans (bv64_getElem_getD0 hdr (by rw [hidxI0]; omega) hidxI0)
              have hidxB : ((64#64 + sp - 1#64) * 8#64).toNat / 8 =
                  64 + ((hdr.getD 2 0#64).toNat - 1) := by
                rw [hspEq]; exact bv64_slot_idx 64 1 _ (by omega) hsp1 hspLe
              have hidxL : ((128#64 + sp - 1#64) * 8#64).toNat / 8 =
                  128 + ((hdr.getD 2 0#64).toNat - 1) := by
                rw [hspEq]; exact bv64_slot_idx 128 1 _ (by omega) hsp1 hspLe
              have hidxI : ((192#64 + sp - 1#64) * 8#64).toNat / 8 =
                  192 + ((hdr.getD 2 0#64).toNat - 1) := by
                rw [hspEq]; exact bv64_slot_idx 192 1 _ (by omega) hsp1 hspLe
              have htmIdx : (ttop * 8#64).toNat / 8 = ttop.toNat := by rw [htmIdx0, ← httEq]
              have hpkM' : pkM = tmon.set ttop.toNat 0#64 := hpkM.trans (by rw [htmIdx])
              have hpkC' : pkC = tcoef.set ttop.toNat 3#64 := hpkC.trans (by rw [htmIdx])
              have hpkH1' : pkH1 = hdr.set 1 (ttop + 1#64) := by rw [hpkH1]
              have hpkH5' : pkH5 = (((pkH1.set 10 ttop).set 11 1#64).set 12 curB).set 13 curL := by
                rw [hpkH5, hpkH4, hpkH3, hpkH2, hcbV, hclV]
              obtain ⟨hwf1, hideal1, hext1, h1Bnd, honeDen⟩ :=
                int_op_pow_init_one hhL hpL htmL htcL hbpL hwf hideal httEq
                  (by rw [httEq]; exact httLt) hu58 hpkM' hpkC' hpkH1'
              have hpkH5L : pkH5.length = 2048 := by rw [hpkH5', hpkH1']; simp [hhL]
              have hpkML : pkM.length = unit.toNat := by rw [hpkM']; simp [htmL]
              have hpkCL : pkC.length = unit.toNat := by rw [hpkC']; simp [htcL]
              have hwm5 := hreHTMC pkH5 pkM pkC m5 hpkH5L hpkML hpkCL
                (by framecalc using hm5)
              have h5Oth : ∀ u, u ≠ 10 → u ≠ 11 → u ≠ 12 → u ≠ 13 →
                  pkH5.getD u 0#64 = pkH1.getD u 0#64 := fun u h10 h11 h12 h13 => by
                rw [hpkH5', bv64_getD_set_ne _ _ _ _ (by omega),
                  bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
                  bv64_getD_set_ne _ _ _ _ (by omega)]
              obtain ⟨hwf5, hideal5, hext15⟩ := int_hdr_scratch_pres hpL hpkML hpkCL hbpL hwf1
                hideal1 fun u hu => h5Oth u (by omega) (by omega) (by omega) (by omega)
              have hext05 := intExtends_trans hext1 hext15
              clear hsepHTMC hm5 hreHTMC hcExp hc hcbV hclV haidV hspV hpkM hpkC hpkH1 hpkH2
                hpkH3 hpkH4 hpkH5 htmIdx htmIdx0 htmIdxT htcIdxT hidxB0 hidxL0 hidxI0
              refine wp_loop_inv (ts := [i64])
                (IntOpPowInv work unit exp hdr pool tmon tcoef bnPool R)
                (fun (e, ()) _ => e.toNat)
                (fun J hJ => ?_) (fun J (e, ()) ml hinv ih => ?_)
              · sym =>
                  fsteps_nogrp
                  tactic =>
                    have hg10 : pkH5.getD 10 0#64 = ttop := by
                      rw [hpkH5', bv64_getD_set_ne _ _ _ _ (by omega),
                        bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
                        bv64_getD_set_self _ _ _ (by simp [hpkH1', hhL])]
                    have hg11 : pkH5.getD 11 0#64 = 1#64 := by
                      rw [hpkH5', bv64_getD_set_ne _ _ _ _ (by omega),
                        bv64_getD_set_ne _ _ _ _ (by omega),
                        bv64_getD_set_self _ _ _ (by simp [hpkH1', hhL])]
                    have hg12 : pkH5.getD 12 0#64 = curB := by
                      rw [hpkH5', bv64_getD_set_ne _ _ _ _ (by omega),
                        bv64_getD_set_self _ _ _ (by simp [hpkH1', hhL])]
                    have hg13 : pkH5.getD 13 0#64 = curL := by
                      rw [hpkH5', bv64_getD_set_self _ _ _ (by simp [hpkH1', hhL])]
                    have hcurBnd : curB.toNat + curL.toNat ≤ (hdr.getD 1 0#64).toNat := by
                      rw [hcbEq, hclEq]
                      exact (hwf.2.2.2.2.2.2.2.2.2.2.1 ((hdr.getD 2 0#64).toNat - 1) (by omega)).1
                    refine ⟨pkH5, pool, pkM, pkC, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut,
                      hwm5, hwf5, hideal5, hext05,
                      by rw [h5Oth 2 (by omega) (by omega) (by omega) (by omega), hpkH1',
                          bv64_getD_set_ne _ _ _ _ (by omega)],
                      by rw [h5Oth 4 (by omega) (by omega) (by omega) (by omega), hpkH1',
                          bv64_getD_set_ne _ _ _ _ (by omega)],
                      fun s _ => ⟨by
                          rw [h5Oth (64 + s) (by omega) (by omega) (by omega) (by omega),
                          hpkH1', bv64_getD_set_ne _ _ _ _ (by omega)],
                        by
                          rw [h5Oth (128 + s) (by omega) (by omega) (by omega) (by omega),
                          hpkH1', bv64_getD_set_ne _ _ _ _ (by omega)],
                        by
                          rw [h5Oth (192 + s) (by omega) (by omega) (by omega) (by omega),
                          hpkH1', bv64_getD_set_ne _ _ _ _ (by omega)]⟩,
                      by rw [hg10, hg11, h5Oth 1 (by omega) (by omega) (by omega) (by omega)]
                         simpa using h1Bnd,
                      by rw [hg12, hg13, h5Oth 1 (by omega) (by omega) (by omega) (by omega)]
                         have := hext1.2.1; omega,
                      fun {α} _ ctx => ?_⟩
                    rw [hg10, hg11, hg12, hg13, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      honeDen ctx, Semiring.one_mul,
                      intExtends_polyDenB hwf hpL hpL htmL hpkML htcL hpkCL hbpL hbpL hext1 hwf1
                        hcurBnd ctx,
                      hcbEq, hclEq]
                    rfl
              · rcases hinv with ⟨hdrL, poolL, tmL, tcL, tmpML, tmpCL, ixL, ix2L, bnPoolL, bnAL,
                  bnBL, bnOutL, hwmL, hwfL, hidealL, hextL, hspL, hnsL, hstkL, hrBndL, hcBndL,
                  hdenL⟩
                sym =>
                  fstep; fstep
                  · -- loop body: e > 0
                    ftactic =>
                      have hePosL : 0 < e.toNat := by
                        change (0#64 : BitVec 64).toNat < e.toNat at hc; simpa using hc
                    fcall hPowStep using hwmL
                    rename_i r hdrL2 poolL2 tmL2 tcL2 tmpML2 tmpCL2 ixL2 ix2L2 bnPoolL2 bnAL2 bnBL2
                      bnOutL2 memL2 hstepPost
                    fsteps_nogrp
                    · tactic =>
                        exact hQ 0#64 hdrL2 poolL2 tmL2 tcL2 tmpML2 tmpCL2 ixL2 ix2L2 bnPoolL2 bnAL2
                          bnBL2 bnOutL2 memL2 hm (fun h => absurd rfl h)
                    · tactic =>
                        have hshr : (e >>> (1 : Nat)).toNat = e.toNat / 2 := by
                          rw [BitVec.toNat_ushiftRight]; change e.toNat >>> 1 = e.toNat / 2
                          exact Nat.shiftRight_eq_div_pow e.toNat 1
                        rw [hshr]; omega
                    · tactic =>
                        obtain ⟨hwfL2, hidealL2, hextL2, hspL2, hnsL2, hstkL2, hrBndL2, hcBndL2,
                          hstepDen⟩ := hstepPost hc
                        have hshr : (e >>> (1 : Nat)).toNat = e.toNat / 2 := by
                          rw [BitVec.toNat_ushiftRight]; change e.toNat >>> 1 = e.toNat / 2
                          exact Nat.shiftRight_eq_div_pow e.toNat 1
                        refine ⟨hdrL2, poolL2, tmL2, tcL2, tmpML2, tmpCL2, ixL2, ix2L2, bnPoolL2,
                          bnAL2, bnBL2, bnOutL2, hm, hwfL2, hidealL2, intExtends_trans hextL hextL2,
                          hspL2.trans hspL, hnsL2.trans hnsL,
                          fun s hs => by
                            have hsL : s < (hdrL.getD 2 0#64).toNat := by rw [hspL]; exact hs
                            exact ⟨(hstkL2 s hsL).1.trans (hstkL s hs).1,
                              (hstkL2 s hsL).2.1.trans (hstkL s hs).2.1,
                              (hstkL2 s hsL).2.2.trans (hstkL s hs).2.2⟩,
                          hrBndL2, hcBndL2, fun {α} _ ctx => ?_⟩
                        rw [hshr, hstepDen ctx, hdenL ctx]
                  · -- loop exit: e == 0
                    ftactic =>
                      have he0 : e.toNat = 0 := by
                        change ¬(0#64 : BitVec 64).toNat < e.toNat at hc; simp at hc; omega
                      have hden0 : ∀ {α : Type} [CommRing α] (ctx : Context α),
                          polyDenB ctx poolL bnPoolL (polySlice tmL tcL (hdrL.getD 10 0#64).toNat
                            (hdrL.getD 11 0#64).toNat) =
                          (intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 1)) ^
                            exp.toNat := fun ctx => by
                        have hd := hdenL ctx
                        rw [he0, Semiring.pow_zero, Semiring.mul_one] at hd; exact hd
                      obtain ⟨hhLL, hpLL, htmLL, htcLL, hbpLL, _, _, RhL, hsepHL, hreL⟩ :=
                        intWorkMem_split_hdr hwmL
                      have hidxBLt : ((64#64 + sp - 1#64) * 8#64).toNat / 8 < hdrL.length := by
                        rw [hidxB]; omega
                      have hidxLLt : ((128#64 + sp - 1#64) * 8#64).toNat / 8 < hdrL.length := by
                        rw [hidxL]; omega
                      have hidxILt : ((192#64 + sp - 1#64) * 8#64).toNat / 8 < hdrL.length := by
                        rw [hidxI]; omega
                      have hexctx : OpPowExitCtx work unit exp aid hdr pool tmon tcoef bnPool
                          hdrL poolL tmL tcL tmpML tmpCL ixL ix2L bnPoolL bnAL bnBL bnOutL
                          R RhL Q :=
                        ⟨hpL, htmL, htcL, hbpL, hpLL, htmLL, htcLL, hbpLL, hwf, hideal, hwfL,
                          hidealL, hextL, hsp1, hspL, hnsL, hstkL, hrBndL, haidEq, hexpPos,
                          hden0, hreL, hQ⟩
                      clear hwmL hwfL hidealL hextL hspL hnsL hstkL hrBndL hcBndL hdenL hden0
                        hpLL htmLL htcLL hbpLL hreL ih hwm5 hwf5 hideal5 hext15 hext05 h5Oth
                        hwf1 hideal1 hext1 h1Bnd honeDen hwf hideal hQ hpL htmL htcL hbpL hu58
                        hsp1 hspLe httEq httLt hspEq hcbEq hclEq haidEq hexpPos hpkM' hpkC'
                        hpkH1' hpkH5' hpkH5L hpkML hpkCL he0 hc
                    fsteps_nogrp
                    tactic =>
                      rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ mF pk3 hpk3 _ hmF
                      obtain ⟨hpL, htmL, htcL, hbpL, hpLL, htmLL, htcLL, hbpLL, hwf, hideal, hwfL,
                        hidealL, hextL, hsp1, hspL, hnsL, hstkL, hrBndL, haidEq, hexpPos, hden0,
                        hreL, hQ⟩ := hexctx
                      have hpk1' : pk1 = hdrL.set (64 + ((hdr.getD 2 0#64).toNat - 1))
                          (hdrL.getD 10 0#64) := by
                        rw [hpk1, hidxB, bv64_getElem_getD0 hdrL (by omega) rfl]
                      have hg11_pk1 : pk1[11]'(by rw [hpk1']; simp [hhLL]) =
                          hdrL.getD 11 0#64 := by
                        rw [bv64_getElem_getD0 pk1 (by rw [hpk1']; simp [hhLL]) rfl, hpk1',
                          bv64_getD_set_ne _ _ _ _ (by omega)]
                      have hpk3' : pk3 = ((hdrL.set (64 + ((hdr.getD 2 0#64).toNat - 1))
                          (hdrL.getD 10 0#64)).set (128 + ((hdr.getD 2 0#64).toNat - 1))
                          (hdrL.getD 11 0#64)).set (192 + ((hdr.getD 2 0#64).toNat - 1)) aid := by
                        rw [hpk3, hpk2, hidxL, hidxI, hg11_pk1, hpk1']
                      have hwmF := hreL pk3 mF (by rw [hpk3']; simp [hhLL]) hmF
                      have hpost := int_op_pow_finish hhLL hpL hpLL htmL htcL htmLL htcLL hbpL hbpLL
                        hwf hideal hwfL hidealL hextL hsp1 hspL hnsL hstkL hrBndL
                        (Or.inr ⟨haidEq, hexpPos⟩) hden0 hpk3'
                      exact hQ 1#64 pk3 poolL tmL tcL tmpML tmpCL ixL ix2L bnPoolL bnAL bnBL bnOutL
                        mF hwmF fun _ => hpost

end LeanQbe.T.Examples.GrindCheckers.CommRing
