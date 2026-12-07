/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntMulRowProofs
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `GrindCheckers.CommRing.IntMulProofs`: Profile B Slice Multiplication WP Proof

Proves `crp_int_mul_slices_wp` (`<= std3`, `0` sorry).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

private structure MulSlicesCtx (work unit abase alen bbase blen : BitVec 64)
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
  habnd : abase.toNat + alen.toNat ≤ (hdr.getD 1 0#64).toNat
  hbbnd : bbase.toNat + blen.toNat ≤ (hdr.getD 1 0#64).toNat
  hreH : ∀ hdr' m', hdr'.length = 2048 → (array64 work hdr' ⋆ Rhdr) m' →
    (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m'
  hQ : ∀ (r : BitVec 64)
    (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' : List (BitVec 64))
    (mem' : Mem 64),
    (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
      bnB' bnOut' ⋆ R) mem' →
    (r ≠ 0#64 →
      IntStateWf unit.toNat hdr' pool' tmon' tcoef' bnPool' ∧
      IntIdealSound hdr' pool' tmon' tcoef' bnPool' ∧
      IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' ∧
      hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧ hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
      (∀ s < (hdr.getD 2 0#64).toNat,
        hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
        hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
        hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
      (∀ u, 10 ≤ u → u ≤ 13 → hdr'.getD u 0#64 = hdr.getD u 0#64) ∧
      (hdr'.getD 5 0#64).toNat + (hdr'.getD 6 0#64).toNat ≤ (hdr'.getD 1 0#64).toNat ∧
      (∀ {α : Type} [CommRing α] (ctx : Context α),
        polyDenB ctx pool' bnPool' (polySlice tmon' tcoef' (hdr'.getD 5 0#64).toNat
          (hdr'.getD 6 0#64).toNat) =
        polyDenB ctx pool bnPool (polySlice tmon tcoef abase.toNat alen.toNat) *
          polyDenB ctx pool bnPool (polySlice tmon tcoef bbase.toNat blen.toNat))) →
    Q (r, ()) mem'

private structure MulSlicesIterCtx (abase bbase blen ttop i : BitVec 64) (unit : Nat)
    (hdr pool tmon tcoef bnPool hdr1 pool1 tm1 tc1 bnPool1 : List (BitVec 64)) : Prop where
  hh1Oth : ∀ u, u ≠ 0 → u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 →
    hdr1.getD u 0#64 = hdr.getD u 0#64
  hmLe : (hdr.getD 0 0#64).toNat ≤ (hdr1.getD 0 0#64).toNat
  hmU : (hdr1.getD 0 0#64).toNat ≤ 3 * unit
  hp1Pref : pool1.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat
  hbLe1 : (hdr.getD 7 0#64).toNat ≤ (hdr1.getD 7 0#64).toNat
  hbU1 : (hdr1.getD 7 0#64).toNat ≤ 4 * unit
  hbp1Pref : bnPool1.take (hdr.getD 7 0#64).toNat = bnPool.take (hdr.getD 7 0#64).toNat
  hfit : ttop.toNat + (hdr1.getD 14 0#64).toNat ≤ unit
  htm1Pref : tm1.take ttop.toNat = tmon.take ttop.toNat
  htc1Pref : tc1.take ttop.toNat = tcoef.take ttop.toNat
  hv1 : ∀ k < ttop.toNat + (hdr1.getD 14 0#64).toNat,
    MonValid pool1 (hdr1.getD 0 0#64).toNat (tm1.getD k 0#64).toNat ∧
    CoefValid bnPool1 (hdr1.getD 7 0#64).toNat (tc1.getD k 0#64)
  hden1 : ∀ {α : Type} [CommRing α] (ctx : Context α),
    polyDenB ctx pool1 bnPool1 (polySlice tm1 tc1 ttop.toNat (hdr1.getD 14 0#64).toNat) =
      polyDenB ctx pool bnPool (polySlice tmon tcoef abase.toNat i.toNat) *
        polyDenB ctx pool bnPool (polySlice tmon tcoef bbase.toNat blen.toNat)

/-- `crp_int_mul_slices` satisfies `intMulSlicesSpec`. -/
public theorem crp_int_mul_slices_wp (Γ : Env)
    (hRow : Γ.Has "crp_int_mul_row" intMulRowSpec15)
    (hComb : Γ.Has "crp_int_combine" intCombineSpec) :
    ∀ xs m Q X, intMulSlicesSpec xs m Q X → Func.wp Γ crp_int_mul_slices_body xs m Q X := by
  rintro ⟨work, unit, abase, alen, bbase, blen, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut, R,
     hm, hwf, hideal, habnd, hbbnd, hQ⟩
  obtain ⟨hhL, hpL, htmL, htcL, hbpL, hu64, hu58, Rhdr, hsepH, hreH⟩ := intWorkMem_split_hdr hm
  have hctx : MulSlicesCtx work unit abase alen bbase blen hdr pool tmon tcoef tmpMon tmpCoef
      ix ix2 bnPool bnA bnB bnOut R Rhdr Q :=
    ⟨hpL, htmL, htcL, hbpL, hu64, hu58, hwf, hideal, habnd, hbbnd, hreH, hQ⟩
  clear hm hpL htmL htcL hbpL hu64 hu58 hwf hideal habnd hbbnd hreH hQ
  unfold Func.wp crp_int_mul_slices_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_join_group (ts := [])
        (fun () ml => ml = mem ∧ (alen = 0#64 ∨ blen = 0#64))
        (fun _ () ml ⟨rfl, h0⟩ => ?_) (fun J0 hJ0 => ?_)
      · sym =>
          fsteps_nogrp
          tactic =>
            rename_i _ pk1 hpk1 _ _ m2 pk2 hpk2 _ hm2
            have httEq : hdr[8 / 8]'(by omega) = hdr.getD 1 0#64 :=
              bv64_getElem_getD0 hdr (by omega) rfl
            have hpk2' : pk2 = (hdr.set 5 (hdr.getD 1 0#64)).set 6 0#64 := by
              rw [hpk2, hpk1, httEq]
            have hwm2 := hctx.hreH pk2 m2 (by rw [hpk2']; simp [hhL]) hm2
            exact hctx.hQ 1#64 pk2 pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut m2
              hwm2 fun _ => int_mul_slices_zero_post hhL hctx.hpL hctx.htmL hctx.htcL hctx.hbpL
                hctx.hwf hctx.hideal h0 hpk2'
      · sym =>
          fsteps_nogrp
          · tactic => exact ⟨rfl, Or.inl hc⟩
          · tactic => exact ⟨rfl, Or.inr hc⟩
          · tactic =>
              rename_i m0 pk0 hpk0 _ hm0
              generalize httV : hdr[8 / 8]'(by omega) = ttop at *
              have httEq : ttop = hdr.getD 1 0#64 :=
                httV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
              have hpk0' : pk0 = hdr.set 14 0#64 := by rw [hpk0]
              have hwm0 := hctx.hreH pk0 m0 (by rw [hpk0']; simp [hhL]) hm0
              clear hsepH hm0 httV hpk0 hJ0
              refine wp_loop_inv (ts := [i64])
                (fun (i, ()) ml =>
                  ∃ (hdr1 pool1 tm1 tc1 bnPool1 bnA1 bnB1 bnOut1 : List (BitVec 64)),
                    (IntWorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpMon tmpCoef ix ix2
                      bnPool1 bnA1 bnB1 bnOut1 ⋆ R) ml ∧
                    i.toNat ≤ alen.toNat ∧
                    MulSlicesIterCtx abase bbase blen ttop i unit.toNat
                      hdr pool tmon tcoef bnPool hdr1 pool1 tm1 tc1 bnPool1)
                (fun (i, ()) _ => alen.toNat - i.toNat)
                (fun J hJ => ?_) (fun J (i, ()) ml hinv ih => ?_)
              · sym =>
                  fsteps_nogrp
                  tactic =>
                    have hg0 : pk0.getD 0 0#64 = hdr.getD 0 0#64 := by
                      rw [hpk0', bv64_getD_set_ne _ _ _ _ (by omega)]
                    have hg7 : pk0.getD 7 0#64 = hdr.getD 7 0#64 := by
                      rw [hpk0', bv64_getD_set_ne _ _ _ _ (by omega)]
                    have hg14 : pk0.getD 14 0#64 = 0#64 := by
                      rw [hpk0', bv64_getD_set_self _ _ _ (by omega)]
                    refine ⟨pk0, pool, tmon, tcoef, bnPool, bnA, bnB, bnOut, hwm0, Nat.zero_le _,
                      ⟨fun u _ _ _ _ h14 _ => by rw [hpk0', bv64_getD_set_ne _ _ _ _ (by omega)],
                       by rw [hg0]; exact Nat.le_refl _, by rw [hg0]; exact hctx.hwf.2.1, rfl,
                       by rw [hg7]; exact Nat.le_refl _, by rw [hg7]; exact hctx.hwf.2.2.2.2.1,
                       rfl, by rw [hg14, httEq]; simpa using hctx.hwf.2.2.2.2.2.1, rfl, rfl,
                       fun k hk => by
                         rw [hg0, hg7]; rw [hg14, httEq] at hk
                         exact hctx.hwf.2.2.2.2.2.2.2.2.2.1 k (by simpa using hk),
                       fun ctx => by
                         rw [hg14]; simp [polySlice_zero, polyDenB, Semiring.zero_mul]⟩⟩
              · rcases hinv with ⟨hdr1, pool1, tm1, tc1, bnPool1, bnA1, bnB1, bnOut1,
                  hwm1, hile, hictx⟩
                clear hwm0 hpk0'
                sym =>
                  fstep; fstep
                  · -- `i < alen`: load `ma, ca` and call `crp_int_mul_row`
                    ftactic =>
                      have hilt : i.toNat < alen.toNat := hc
                      obtain ⟨htm1L, htc1L, hu64, hu58, Rtc, hsepTC, hreTC⟩ :=
                        intWorkMem_split_tmc hwm1
                      have hsrc : ((abase + i) * 8#64).toNat / 8 = abase.toNat + i.toNat :=
                        bv64_add_mul8_div8 abase i
                          (by have := hctx.habnd; have := hctx.hwf.2.2.2.2.2.1; omega)
                      have haiLt : abase.toNat + i.toNat < ttop.toNat := by
                        have := hctx.habnd; rw [← httEq] at this; omega
                      have hsrcLtM : ((abase + i) * 8#64).toNat / 8 < tm1.length := by
                        have := hctx.hwf.2.2.2.2.2.1; rw [← httEq] at this; omega
                      have hsrcLtC : ((abase + i) * 8#64).toNat / 8 < tc1.length := by
                        have := hctx.hwf.2.2.2.2.2.1; rw [← httEq] at this; omega
                      rw [intPtrTmon_eq_c0, intPtrTcoef_eq_c0] at hsepTC
                      clear hwm1
                    fsteps_nogrp
                    ftactic =>
                      rw [← intPtrTcoef_eq_c0, ← intPtrTmon_eq_c0] at hsepTC
                      have hwm1' := hreTC tm1 tc1 ml htm1L htc1L hsepTC
                      have hp1L : pool1.length = 3 * unit.toNat := (intWorkMem_to_sep hwm1').2.1
                      have hbp1L : bnPool1.length = 4 * unit.toNat :=
                        (intWorkMem_to_sep hwm1').2.2.2.2.2.2.2.2.1
                      have httU : ttop.toNat ≤ unit.toNat := by
                        rw [httEq]; exact hctx.hwf.2.2.2.2.2.1
                      have hsrcM : tm1[((abase + i) * 8#64).toNat / 8]'hsrcLtM =
                          tmon.getD (abase.toNat + i.toNat) 0#64 := by
                        rw [bv64_getElem_getD0 tm1 hsrcLtM hsrc]
                        exact list_getD_prefix 0#64 hictx.htm1Pref haiLt
                          (by rw [hctx.htmL]; omega) (by omega)
                      have hsrcC : tc1[((abase + i) * 8#64).toNat / 8]'hsrcLtC =
                          tcoef.getD (abase.toNat + i.toNat) 0#64 := by
                        rw [bv64_getElem_getD0 tc1 hsrcLtC hsrc]
                        exact list_getD_prefix 0#64 hictx.htc1Pref haiLt
                          (by rw [hctx.htcL]; omega) (by omega)
                      have hm1Ge1 : 1 ≤ (hdr1.getD 0 0#64).toNat := by
                        have := hctx.hwf.1; have := hictx.hmLe; omega
                      have hp1_0 : pool1.getD 0 0#64 = 0#64 := by
                        rw [list_getD_prefix 0#64 hictx.hp1Pref hctx.hwf.1
                          (by rw [hctx.hpL]; exact hctx.hwf.2.1)
                          (by have := hictx.hmLe; have := hictx.hmU; omega)]
                        exact hctx.hwf.2.2.1
                      have hb1Ge1 : 1 ≤ (hdr1.getD 7 0#64).toNat := by
                        have := hctx.hwf.2.2.2.1; have := hictx.hbLe1; omega
                      have hh1_1 : hdr1.getD 1 0#64 = ttop := by
                        rw [hictx.hh1Oth 1 (by omega) (by omega) (by omega) (by omega)
                          (by omega) (by omega), httEq]
                      have haiV := hctx.hwf.2.2.2.2.2.2.2.2.2.1 (abase.toNat + i.toNat)
                        (by rw [← httEq]; exact haiLt)
                      have hmaV1 : MonValid pool1 (hdr1.getD 0 0#64).toNat
                          (tm1[((abase + i) * 8#64).toNat / 8]'hsrcLtM).toNat := by
                        rw [hsrcM]
                        exact (monValid_prefix hictx.hp1Pref hictx.hmLe
                          (by have := hictx.hmU; omega) haiV.1).1
                      have hcaV1 : CoefValid bnPool1 (hdr1.getD 7 0#64).toNat
                          (tc1[((abase + i) * 8#64).toNat / 8]'hsrcLtC) := by
                        rw [hsrcC]
                        exact (coefValid_prefix hictx.hbp1Pref hictx.hbLe1
                          (by have := hictx.hbU1; omega) haiV.2).1
                      have hfit1 : (hdr1.getD 1 0#64).toNat + (hdr1.getD 14 0#64).toNat ≤
                          unit.toNat := by rw [hh1_1]; exact hictx.hfit
                      have hbbnd1 : bbase.toNat + blen.toNat ≤ (hdr1.getD 1 0#64).toNat := by
                        rw [hh1_1, httEq]; exact hctx.hbbnd
                      have hmU1 : (hdr1.getD 0 0#64).toNat ≤ 3 * unit.toNat := hictx.hmU
                      have hbU1 : (hdr1.getD 7 0#64).toNat ≤ 4 * unit.toNat := hictx.hbU1
                      have hv1' : ∀ k < (hdr1.getD 1 0#64).toNat + (hdr1.getD 14 0#64).toNat,
                          MonValid pool1 (hdr1.getD 0 0#64).toNat (tm1.getD k 0#64).toNat ∧
                          CoefValid bnPool1 (hdr1.getD 7 0#64).toNat (tc1.getD k 0#64) := by
                        rw [hh1_1]; exact hictx.hv1
                      clear hsepTC hreTC haiV httU
                    fcall hRow using hwm1'
                    rename_i r hdr2 pool2 tm2 tc2 bnPool2 bnA2 bnB2 bnOut2 m2 hrowPost
                    fsteps_nogrp
                    · tactic =>
                        exact hctx.hQ 0#64 hdr2 pool2 tm2 tc2 tmpMon tmpCoef ix ix2
                          bnPool2 bnA2 bnB2 bnOut2 m2 hm (fun h => absurd rfl h)
                    · tactic =>
                        have : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by
                          have := hctx.habnd; have := hctx.hwf.2.2.2.2.2.1; omega)
                        omega
                    · tactic =>
                        obtain ⟨hh2Oth, hm2Le, hm2U, hp2Pref, hb2Le, hb2U, hbp2Pref,
                          _, hfit2, htm2Pref, htc2Pref, hv2, hrowDen⟩ := hrowPost hc
                        have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by
                          have := hctx.habnd; have := hctx.hwf.2.2.2.2.2.1; omega)
                        have hp2p0 : pool2.take (hdr.getD 0 0#64).toNat =
                            pool.take (hdr.getD 0 0#64).toNat := by
                          have h := congrArg (List.take (hdr.getD 0 0#64).toNat) hp2Pref
                          rw [List.take_take, List.take_take, Nat.min_eq_left hictx.hmLe] at h
                          exact h.trans hictx.hp1Pref
                        have hbp2p0 : bnPool2.take (hdr.getD 7 0#64).toNat =
                            bnPool.take (hdr.getD 7 0#64).toNat := by
                          have h := congrArg (List.take (hdr.getD 7 0#64).toNat) hbp2Pref
                          rw [List.take_take, List.take_take, Nat.min_eq_left hictx.hbLe1] at h
                          exact h.trans hictx.hbp1Pref
                        have htm2p0 : tm2.take ttop.toNat = tmon.take ttop.toNat := by
                          have h := congrArg (List.take ttop.toNat) htm2Pref
                          rw [hh1_1, List.take_take, List.take_take,
                            Nat.min_eq_left (Nat.le_add_right _ _)] at h
                          exact h.trans hictx.htm1Pref
                        have htc2p0 : tc2.take ttop.toNat = tcoef.take ttop.toNat := by
                          have h := congrArg (List.take ttop.toNat) htc2Pref
                          rw [hh1_1, List.take_take, List.take_take,
                            Nat.min_eq_left (Nat.le_add_right _ _)] at h
                          exact h.trans hictx.htc1Pref
                        refine ⟨hdr2, pool2, tm2, tc2, bnPool2, bnA2, bnB2, bnOut2, hm, by omega,
                          ⟨fun u h0 h7 h8 h9 h14 h15 => (hh2Oth u h0 h7 h8 h9 h14 h15).trans
                            (hictx.hh1Oth u h0 h7 h8 h9 h14 h15),
                           Nat.le_trans hictx.hmLe hm2Le, hm2U, hp2p0,
                           Nat.le_trans hictx.hbLe1 hb2Le, hb2U, hbp2p0,
                           by rw [← hh1_1]; exact hfit2, htm2p0, htc2p0,
                           by rw [← hh1_1]; exact hv2, ?_⟩⟩
                        exact int_mul_slices_step_den hp1L hctx.htmL hctx.htcL htm1L htc1L hbp1L
                          hctx.hwf httEq hctx.habnd hctx.hbbnd hilt hh1_1 hictx.hmLe hictx.hmU
                          hictx.hbLe1 hictx.hbU1 hictx.hp1Pref hictx.hbp1Pref hictx.htm1Pref
                          hictx.htc1Pref hu58 hictx.hden1
                          (fun ctx => by have h := hrowDen ctx; rw [hsrcM, hsrcC] at h; exact h)
                  · -- `i == alen`: load `cnt = work[14]`, call `crp_int_combine`, update `work[1,5,
                    ftactic =>
                      obtain ⟨hh1L, hp1L, htm1L, htc1L, hbp1L, hu64, hu58, Rhdr1, hsepH1, hreH1⟩ :=
                        intWorkMem_split_hdr hwm1
                      clear hwm1
                    fsteps_nogrp
                    ftactic =>
                      have hieq : i.toNat = alen.toNat := by omega
                      have hwm1' := hreH1 hdr1 ml hh1L hsepH1
                      generalize hcntV : hdr1[112 / 8]'(by omega) = cnt at *
                      have hcntEq : cnt = hdr1.getD 14 0#64 :=
                        hcntV.symm.trans (bv64_getElem_getD0 hdr1 (by omega) rfl)
                      have hmtopLe1 : (hdr1.getD 0 0#64).toNat ≤ pool1.length := by
                        rw [hp1L]; exact hictx.hmU
                      have hb1Ge1 : 1 ≤ (hdr1.getD 7 0#64).toNat := by
                        have := hctx.hwf.2.2.2.1; have := hictx.hbLe1; omega
                      have hb1U : (hdr1.getD 7 0#64).toNat ≤ 4 * unit.toNat := hictx.hbU1
                      have hfitC : ttop.toNat + cnt.toNat ≤ unit.toNat := by
                        rw [hcntEq]; exact hictx.hfit
                      have hvC : ∀ j < cnt.toNat,
                          MonValid pool1 (hdr1.getD 0 0#64).toNat
                            (tm1.getD (ttop.toNat + j) 0#64).toNat ∧
                          CoefValid bnPool1 (hdr1.getD 7 0#64).toNat
                            (tc1.getD (ttop.toNat + j) 0#64) :=
                        fun j hj => by
                          rw [hcntEq] at hj; exact hictx.hv1 (ttop.toNat + j) (by omega)
                      clear hsepH1 hreH1 hcntV
                    fcall hComb using hwm1'
                    rename_i kp1 hdr2 tm2 tc2 tmpMon2 tmpCoef2 ix2_1 ix2_2 bnPool2 bnA2 bnB2 bnOut2
                      m3 hh2Oth hbLe2 hbU2 hbp2Pref htm2Pref htc2Pref hcombP
                    fsteps_nogrp
                    · tactic =>
                        exact hctx.hQ 0#64 hdr2 pool1 tm2 tc2 tmpMon2 tmpCoef2 ix2_1 ix2_2
                          bnPool2 bnA2 bnB2 bnOut2 m3 hm (fun h => absurd rfl h)
                    · ftactic =>
                        obtain ⟨hkp1Ge1, hkLe, hv2, hcombDen⟩ := hcombP hc
                        obtain ⟨hh2L, _, htm2L, htc2L, hbp2L, _, _, Rhdr2, hsepH2, hreH2⟩ :=
                          intWorkMem_split_hdr hm
                        clear hm hwm1' hcombP hc
                      fsteps_nogrp
                      tactic =>
                        rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ m4 pk3 hpk3 _ hm4
                        have hkp1Sub : (kp1 - 1#64).toNat = kp1.toNat - 1 := by
                          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa using hkp1Ge1))]
                          rfl
                        have hpk3' : pk3 = ((hdr2.set 1 (ttop + (kp1 - 1#64))).set 5 ttop).set
                            6 (kp1 - 1#64) := by rw [hpk3, hpk2, hpk1]
                        have hwm4 := hreH2 pk3 m4 (by rw [hpk3']; simp [hh2L]) hm4
                        let hdr1F := hdr1.set 15 (hdr.getD 15 0#64)
                        have hg1F0 : hdr1F.getD 0 0#64 = hdr1.getD 0 0#64 :=
                          bv64_getD_set_ne _ _ _ _ (by omega)
                        have hg1F7 : hdr1F.getD 7 0#64 = hdr1.getD 7 0#64 :=
                          bv64_getD_set_ne _ _ _ _ (by omega)
                        have hh1FOth : ∀ u, u ≠ 0 → u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 →
                            hdr1F.getD u 0#64 = hdr.getD u 0#64 := fun u h0 h7 h8 h9 h14 => by
                          by_cases h15 : u = 15
                          · subst h15; exact bv64_getD_set_self hdr1 15 _ (by omega)
                          · rw [bv64_getD_set_ne _ _ _ _ (by omega)]
                            exact hictx.hh1Oth u h0 h7 h8 h9 h14 h15
                        have hh2FOth : ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 →
                            hdr2.getD u 0#64 = hdr1F.getD u 0#64 := fun u h7 h8 h9 h14 h15 => by
                          rw [bv64_getD_set_ne _ _ _ _ (by omega)]
                          exact hh2Oth u h7 h8 h9 h14 h15
                        have hden1' : ∀ {α : Type} [CommRing α] (ctx : Context α),
                            polyDenB ctx pool1 bnPool1 (polySlice tm1 tc1 ttop.toNat cnt.toNat) =
                              polyDenB ctx pool bnPool
                                  (polySlice tmon tcoef abase.toNat alen.toNat) *
                                polyDenB ctx pool bnPool
                                  (polySlice tmon tcoef bbase.toNat blen.toNat) :=
                          fun ctx => by rw [hcntEq, ← hieq]; exact hictx.hden1 ctx
                        have hcombDen' : ∀ {α : Type} [CommRing α] (ctx : Context α),
                            polyDenB ctx pool1 bnPool2
                                (polySlice tm2 tc2 ttop.toNat (kp1 - 1#64).toNat) =
                              polyDenB ctx pool1 bnPool1
                                (polySlice tm1 tc1 ttop.toNat cnt.toNat) :=
                          fun ctx => by rw [hkp1Sub]; exact hcombDen ctx
                        have hv2' : ∀ u < (kp1 - 1#64).toNat,
                            MonValid pool1 (hdr1F.getD 0 0#64).toNat
                              (tm2.getD (ttop.toNat + u) 0#64).toNat ∧
                            CoefValid bnPool2 (hdr2.getD 7 0#64).toNat
                              (tc2.getD (ttop.toNat + u) 0#64) := by
                          rw [hkp1Sub, hg1F0]; exact hv2
                        exact hctx.hQ 1#64 pk3 pool1 tm2 tc2 tmpMon2 tmpCoef2 ix2_1 ix2_2
                          bnPool2 bnA2 bnB2 bnOut2 m4 hwm4 fun _ =>
                          int_mul_slices_post (hdr1 := hdr1F) hhL hctx.hpL hp1L hctx.htmL hctx.htcL
                            htm1L htc1L htm2L htc2L hctx.hbpL hbp1L hbp2L hctx.hwf hctx.hideal
                            httEq (by rw [hg1F0]; exact hictx.hmLe)
                            (by rw [hg1F0]; exact hictx.hmU) (by rw [hg1F7]; exact hictx.hbLe1)
                            (by rw [hg1F7]; exact hbLe2) hbU2 hictx.hp1Pref hictx.hbp1Pref
                            (by rw [hg1F7]; exact hbp2Pref) hfitC (by rw [hkp1Sub]; exact hkLe)
                            hh1FOth hh2FOth hh2L hictx.htm1Pref hictx.htc1Pref htm2Pref htc2Pref
                            (by rw [hg1F0, hg1F7, hcntEq]; exact hictx.hv1) hv2'
                            hden1' hcombDen' hpk3' hu58

end LeanQbe.T.Examples.GrindCheckers.CommRing
