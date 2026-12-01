/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Definition.M7bDefSolve
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.M7bDefBranches
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof for `kissat_find_definition_fallback`
(`Proofs.Definition.kissat_find_definition_fallback`)

Zero `Src.*` (except `Src.Definition`), zero `Proof.*`, zero `FullMem`, zero `public section`,
`set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

private theorem du_eid_and_1023 (side idx : BitVec 32) (hidx : idx.toNat < 512) :
    (((side <<< 10#32) ||| idx) &&& 0x3FF#32).toNat < 512 := by
  have heq : ((side <<< 10#32) ||| idx) &&& 0x3FF#32 = idx := by
    apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq
    intro i
    rw [BitVec.toNat_and, Nat.testBit_and, BitVec.toNat_or, Nat.testBit_or,
      show (side <<< 10#32).toNat = (side.toNat <<< 10) % 2 ^ 32 by simp [BitVec.toNat_ofNat],
      show (0x3FF#32 : BitVec 32).toNat = 2 ^ 10 - 1 by decide]
    by_cases hi : i < 10
    · have ht1 : ((side.toNat <<< 10) % 2 ^ 32).testBit i = false := by
        rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and,
          Nat.testBit_shiftLeft]
        simp [show ¬(10 ≤ i) by omega]
      have ht2 : (2 ^ 10 - 1 : Nat).testBit i = true := by
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
      rw [ht1, Bool.false_or, ht2, Bool.and_true]
    · have ht2 : (2 ^ 10 - 1 : Nat).testBit i = false := by
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false hi
      have h2 : idx.toNat < 2 ^ i :=
        Nat.lt_of_lt_of_le (show idx.toNat < 2 ^ 9 by omega)
          (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
      have hidx_i : idx.toNat.testBit i = false := Nat.testBit_lt_two_pow h2
      rw [ht2, Bool.and_false, hidx_i]
  rw [heq]; exact hidx

/-- Framed WP soundness proof for `kissat_find_definition_fallback`. -/
public theorem kissat_find_definition_fallback_wp_framed (Γ : Env)
    (Entry : List (List Nat) → FullHdr → ArrVals → Nat → BitVec 32 → Prop)
    (hE : DefEntryOps Entry)
    (Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop)
    (hPost : DefUnitPostOps Post)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop)
    (hF : DefUnitFrameOps F)
    (h_watch : Γ.Has "kissat_def_kitten_watch_fallback" defKittenWatchFallbackSpec)
    (h_solve : Γ.Has "kissat_def_kitten_solve_fallback" defKittenSolveFallbackSpec)
    (h_core : Γ.Has "kissat_def_kitten_core_fallback" defKittenCoreFallbackSpec)
    (h_cert : Γ.Has "kissat_def_certify_unit" (defCertifyUnitSpecWith Entry Post F)) :
    ∀ a m Q X, findDefinitionFallbackSpecWith Entry Post F a m Q X →
      Func.wp Γ kissat_find_definition_fallback_body a m Q X := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m0 Q X
    ⟨h, F_cur, vs0, R, hb0, hlen0, hv0, htmk0, hcap0, hv_lt, hnp, hnn, hpos0, hneg0, hm0, hQ⟩
  unfold Func.wp kissat_find_definition_fallback_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ h vs0 m0 (hPost.refl _ _) htmk0 (fun _ _ => rfl) (fun _ _ => rfl) hm0
    · ftactic => exact hQ h vs0 m0 (hPost.refl _ _) htmk0 (fun _ _ => rfl) (fun _ _ => rfl) hm0
    · ftactic => exact hQ h vs0 m0 (hPost.refl _ _) htmk0 (fun _ _ => rfl) (fun _ _ => rfl) hm0
    · ftactic => exact hQ h vs0 m0 (hPost.refl _ _) htmk0 (fun _ _ => rfl) (fun _ _ => rfl) hm0
    · ftactic => exact hQ h vs0 m0 (hPost.refl _ _) htmk0 (fun _ _ => rfl) (fun _ _ => rfl) hm0
    · ftactic =>
        have hscr_lt : h.scratch_cap.toNat < dimacsBound := hb0.scratch_cap_lt
        have hmv_lt : h.max_vars.toNat < 2 * dimacsBound := hb0.max_vars_lt
        have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb0.cur_vars_le
        have hcap_def : m7DefMinCap ≤ h.scratch_cap.toNat := by
          have hnc : ¬h.scratch_cap.toNat < (8192#64).toNat := by assumption
          unfold m7DefMinCap; simp only [BitVec.toNat_ofNat] at hnc; omega
        have hd : dimacsBound = 2 ^ 28 := rfl
        have hmv_pos : 1 ≤ h.max_vars.toNat := by omega
        refine wp_join_state1 (t := i32) (fun mc : BitVec 32 => mc)
          (fun mc m' => m' = m0 ∧ 1 ≤ mc.toNat ∧ mc.toNat ≤ 100 ∧ mc.toNat ≤ h.max_vars.toNat)
          ?_ ?_
        · intro _ mc m' ⟨hm', hmc_pos, hmc_le, hmc_mv⟩
          subst hm'
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            ftactic =>
              let OuterSt := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 ×
                Bool × BitVec 32 × List (BitVec 32) × List (BitVec 32) ×
                List (BitVec 32) × List (BitVec 32)
              let proj : OuterSt → Tup Val [i32, i32, i32, i32, i32, .bool, i32] :=
                fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1,
                  st.2.2.2.2.2.2.1, ())
              let OuterInv : OuterSt → Mem 64 → Prop :=
                fun (nv, nc, alen, nunits, teid, ab, side, tmp, exp, tmk, scr) m =>
                  side.toNat ≤ 2 ∧
                  (teid = 0xFFFFFFFF#32 ∨ (teid &&& 0x3FF#32).toNat < 512) ∧
                  M7bScanInv Post F F_cur hp h vs0 R nv nc alen nunits tmp exp tmk scr m
              refine wp_while_state proj (fun st => 2 - st.2.2.2.2.2.2.1.toNat) OuterInv ?_ ?_
              · intro J hJ
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hJ (0#32, 0#32, 0#32, 0#32, 0xFFFFFFFF#32, false, 0#32,
                      vs0.tmp_lits, vs0.wsort, vs0.tarjan_mark, vs0.scratch_buf) m'
                      ⟨Nat.zero_le _, Or.inl rfl,
                        m7bScanInv_init hPost hb0 hlen0 htmk0 hcap_def hm0⟩
              · rintro J ⟨nv, nc, alen, nunits, teid, ab, side, tmp, exp, tmk, scr⟩ m
                  ⟨hside_le, hteid_ok, hscan⟩ hLoop
                rw [Blocks.get_here]; dsimp only
                refine wp_join0 (fun m1 => m1 = m) ?_ ?_
                · intro _ m1 hm1; subst m1; rw [Blocks.get_here]; dsimp only [proj]
                  have ⟨htmk_s, hk6_s, htmp_s, _hpost_s, hpres_s, hm_s⟩ := hscan
                  have hv29 : v.toNat < 2 ^ 29 := by omega
                  have hpl : (v <<< 1) = BitVec.ofNat 32 (2 * v.toNat) := by bv_omega
                  have hnl : ((v <<< 1) ||| 1#32) = BitVec.ofNat 32 (2 * v.toNat + 1) := by
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    apply Nat.eq_of_testBit_eq; intro i
                    rw [BitVec.toNat_or, Nat.testBit_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
                      Nat.pow_one, Nat.mod_eq_of_lt (by omega : v.toNat * 2 < 2 ^ 32),
                      show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mul_comm]
                    cases i with
                    | zero => simp [Nat.testBit_zero]
                    | succ j =>
                      simp only [Nat.testBit_succ, show (1 : Nat) / 2 = 0 from rfl,
                        Nat.zero_testBit, Bool.or_false,
                        show (2 * v.toNat) / 2 = v.toNat by omega,
                        show (2 * v.toNat + 1) / 2 = v.toNat by omega]
                  have hm_s' :
                      (Eq (h.At hp) ⋆ array (t := i8) h.values vs0.values ⋆
                        array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.arena vs0.arena ⋆
                        array (t := i32) h.wsort exp ⋆ array (t := i32) h.tarjan_mark tmk ⋆
                        array (t := i32) h.scratch_buf scr ⋆
                        ArrSet h (defUnitArrs.filter (· ∉ defExtractArrs))
                          { vs0 with tmp_lits := tmp, wsort := exp,
                                     tarjan_mark := tmk, scratch_buf := scr } ⋆
                        F hp h { vs0 with tmp_lits := tmp, wsort := exp,
                                          tarjan_mark := tmk, scratch_buf := scr } ⋆
                        R) m := by
                    simpa only [sep_assoc] using hm_s
                  have h4008 : BitVec.setWidth 64 (1096#64 + 2912#64) = 4008#64 := by decide
                  have hle4008 : 4008#64 ≤ h.scratch_cap := by
                    have hscr_ge := hk6_s.2.1
                    unfold m7DefMinCap at hscr_ge
                    rw [BitVec.le_def]; change 4008 ≤ h.scratch_cap.toNat; omega
                  let acap_v : BitVec 32 :=
                    BitVec.setWidth 32 (h.scratch_cap - BitVec.setWidth 64 (1096#64 + 2912#64))
                  have hk6_s' : K6ScanInv scr h.scratch_cap.toNat nc.toNat alen.toNat nunits.toNat
                      acap_v.toNat := by
                    have hacap_eq : acap_v.toNat = h.scratch_cap.toNat - 4008 := by
                      dsimp only [acap_v]
                      rw [h4008, BitVec.toNat_setWidth, BitVec.toNat_sub_of_le hle4008,
                        show (4008#64 : BitVec 64).toNat = 4008 from rfl,
                        Nat.mod_eq_of_lt (by have := hb0.scratch_cap_lt
                                             have : dimacsBound = 2 ^ 28 := rfl; omega)]
                    rwa [hacap_eq]
                  exact m7b_solve_core_wp hE hPost hF Γ h_watch h_solve h_core h_cert
                    (acap := acap_v) (ab := ab) (pl := v <<< 1) (nl := (v <<< 1) ||| 1#32)
                    hb0 hlen0 hv0 hcap_def hv_lt hnp hnn hpl hnl hpos0 hneg0
                    htmp_s htmk_s hk6_s' hpres_s hm_s' hQ
                · intro J_exit hExit
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact rfl
                    · ftactic =>
                        have hside_lt : side.toNat < 2 := by assumption
                        have hab_f : ab = false := by
                          cases ab
                          · rfl
                          · simp only [proj] at *; contradiction
                        have hteid_eq : teid = 0xFFFFFFFF#32 := by assumption
                        refine wp_join_state1 (t := i32) (fun c : BitVec 32 => c)
                          (fun c m1 => m1 = m ∧ c = if side = 0#32 then np else nn) ?_ ?_
                        · intro _ cnt m1 ⟨hm1, hcnt⟩
                          rw [hm1] at *; rw [Blocks.get_here]; dsimp only
                          refine wp_join_state1 (t := i32) (fun o : BitVec 32 => o)
                            (fun o m2 =>
                              m2 = m ∧ o = if side = 0#32 then 0#32 else 512#32) ?_ ?_
                          · intro _ off_s m2 ⟨hm2, hoff⟩; rw [hm2] at *; rw [Blocks.get_here]
                            dsimp only
                            refine wp_join_state1 (t := i32) (fun ex : BitVec 32 => ex)
                              (fun ex m3 => m3 = m ∧
                                ex = if side = 0#32 then (v <<< 1) else ((v <<< 1) ||| 1#32)) ?_ ?_
                            · intro _ except m3 ⟨hm3, hex⟩; rw [hm3] at *; rw [Blocks.get_here]
                              dsimp only
                              let BrkSt := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 ×
                                BitVec 32 × Bool × BitVec 32 × List (BitVec 32) × List (BitVec 32) ×
                                List (BitVec 32) × List (BitVec 32)
                              let projBrk : BrkSt →
                                  Tup Val [i32, i32, i32, i32, i32, .bool, i32] :=
                                fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1,
                                  st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, ())
                              let BrkInv : BrkSt → Mem 64 → Prop :=
                                fun (nv1, nc1, alen1, nunits1, teid1, ab1, _idx1,
                                     tmp1, exp1, tmk1, scr1) mb =>
                                  (teid1 = 0xFFFFFFFF#32 ∨ (teid1 &&& 0x3FF#32).toNat < 512) ∧
                                  M7bScanInv Post F F_cur hp h vs0 R nv1 nc1 alen1 nunits1
                                    tmp1 exp1 tmk1 scr1 mb
                              refine wp_join_state projBrk BrkInv ?_ ?_
                              · rintro _ ⟨nv1, nc1, alen1, nunits1, teid1, ab1, idx1,
                                    tmp1, exp1, tmk1, scr1⟩ mb hbrk
                                rw [Blocks.get_here]
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    dsimp only [projBrk]
                                    apply hLoop (nv1, nc1, alen1, nunits1, teid1, ab1,
                                      side + 1#32, tmp1, exp1, tmk1, scr1) mb
                                      (by bv_omega)
                                      ⟨by bv_omega, hbrk.1, hbrk.2⟩
                              · intro Jb hJb
                                let InnerSt := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 ×
                                  Bool × BitVec 32 × List (BitVec 32) × List (BitVec 32) ×
                                  List (BitVec 32) × List (BitVec 32)
                                let projIn : InnerSt →
                                    Tup Val [i32, i32, i32, i32, .bool, i32] :=
                                  fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1,
                                    st.2.2.2.2.2.1, ())
                                let InnerInv : InnerSt → Mem 64 → Prop :=
                                  fun (nv1, nc1, alen1, nunits1, ab1, idx1,
                                       tmp1, exp1, tmk1, scr1) mi =>
                                    idx1.toNat ≤ cnt.toNat ∧
                                    M7bScanInv Post F F_cur hp h vs0 R nv1 nc1 alen1 nunits1
                                      tmp1 exp1 tmk1 scr1 mi
                                refine wp_while_state projIn
                                  (fun st => cnt.toNat - st.2.2.2.2.2.1.toNat) InnerInv ?_ ?_
                                · intro Jin hJin
                                  dsimp only [proj]
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      exact hJin (nv, nc, alen, nunits, ab, 0#32,
                                        tmp, exp, tmk, scr) m ⟨Nat.zero_le _, hscan⟩
                                · rintro Jin ⟨nv1, nc1, alen1, nunits1, ab1, idx1,
                                      tmp1, exp1, tmk1, scr1⟩ mi ⟨hidx_le, hscan1⟩ hInLoop
                                  rw [Blocks.get_here]
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        dsimp only [proj, projIn]
                                        exact hJb (nv1, nc1, alen1, nunits1, teid, ab1, idx1,
                                          tmp1, exp1, tmk1, scr1) mi ⟨hteid_ok, hscan1⟩
                                    · ftactic =>
                                        dsimp only [proj, projIn] at *
                                        have hscan1_orig := hscan1
                                        rcases hscan1 with
                                          ⟨htmk1, hk6_1, htmp1, hpost1, hpres1, hm1⟩
                                        have hab1_f : ab1 = false := by
                                          cases ab1
                                          · rfl
                                          · contradiction
                                        have hidx_lt : idx1.toNat < cnt.toNat := by assumption
                                        have hcnt_le : cnt.toNat ≤ 512 := by
                                          by_cases h0 : side = 0#32
                                          · simp only [h0, ↓reduceIte] at hcnt; rw [hcnt]
                                            exact hnp
                                          · simp only [h0, ↓reduceIte] at hcnt; rw [hcnt]
                                            exact hnn
                                        have hoff_bd : off_s.toNat + idx1.toNat < 1024 := by
                                          by_cases h0 : side = 0#32
                                          · simp only [h0, ↓reduceIte] at hcnt hoff
                                            rw [hcnt] at hidx_lt; rw [hoff]; change 0 + _ < _; omega
                                          · simp only [h0, ↓reduceIte] at hcnt hoff
                                            rw [hcnt] at hidx_lt; rw [hoff]
                                            change (512#32).toNat + _ < _; bv_omega
                                        have hw_off :
                                            (BitVec.setWidth 64 (off_s + idx1) * 4#64).toNat / 4 =
                                              off_s.toNat + idx1.toNat :=
                                          du_idx_add_zext_mul4 off_s idx1 (by omega)
                                        have hw_mod :
                                            (BitVec.setWidth 64 (off_s + idx1) * 4#64).toNat % 4 =
                                              0 := by
                                          have hsum : (off_s + idx1).toNat =
                                              off_s.toNat + idx1.toNat := by bv_omega
                                          bv_omega
                                        have hw_scr : off_s.toNat + idx1.toNat < scr1.length := by
                                          have := hk6_1.2.1; unfold m7DefMinCap at this
                                          rw [hk6_1.1]; omega
                                        have hsum_idx : (off_s + idx1).toNat =
                                            off_s.toNat + idx1.toNat := by bv_omega
                                        have hw_eq : scr1[(off_s + idx1).toNat] =
                                            scr1[off_s.toNat + idx1.toNat]?.getD 0#32 := by
                                          simp only [hsum_idx, List.getElem?_eq_getElem hw_scr,
                                            Option.getD_some]
                                        have hw_entry : Entry F_cur h vs0
                                            (if side = 0#32 then 2 * v.toNat else 2 * v.toNat + 1)
                                            (scr1[off_s.toNat + idx1.toNat]?.getD 0#32) := by
                                          rw [hpres1 _ hoff_bd]
                                          by_cases h0 : side = 0#32
                                          · simp only [h0, ↓reduceIte] at hcnt hoff ⊢
                                            rw [hoff, show (0#32 : BitVec 32).toNat = 0 from rfl,
                                              Nat.zero_add]
                                            exact hpos0 idx1.toNat (by rwa [hcnt] at hidx_lt)
                                          · simp only [h0, ↓reduceIte] at hcnt hoff ⊢
                                            rw [hoff, show (512#32 : BitVec 32).toNat = m7NegOff
                                              from rfl]
                                            exact hneg0 idx1.toNat (by rwa [hcnt] at hidx_lt)
                                        have hw_gate : GateEntryOk vs0.arena h.cur_vars.toNat
                                            (scr1[off_s.toNat + idx1.toNat]?.getD 0#32) :=
                                          (hE.to_def hw_entry).1
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            let IdxSt := BitVec 32 × BitVec 32 × BitVec 32 ×
                                              BitVec 32 × BitVec 32 × Bool × List (BitVec 32) ×
                                              List (BitVec 32) × List (BitVec 32) × List (BitVec 32)
                                            let projI : IdxSt →
                                                Tup Val [i32, i32, i32, i32, i32, .bool] :=
                                              fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1,
                                                st.2.2.2.2.1, st.2.2.2.2.2.1, ())
                                            let IdxInv : IdxSt → Mem 64 → Prop :=
                                              fun (nv2, nc2, alen2, nunits2, teid2, ab2,
                                                   tmp2, exp2, tmk2, scr2) mx =>
                                                (teid2 = 0xFFFFFFFF#32 ∨
                                                  (teid2 &&& 0x3FF#32).toNat < 512) ∧
                                                M7bScanInv Post F F_cur hp h vs0 R nv2 nc2 alen2
                                                  nunits2 tmp2 exp2 tmk2 scr2 mx
                                            refine wp_join_state projI IdxInv ?_ ?_
                                            · rintro _ ⟨nv2, nc2, alen2, nunits2, teid2, ab2,
                                                  tmp2, exp2, tmk2, scr2⟩ mx hix
                                              rw [Blocks.get_here]
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  dsimp only [projI]
                                                  exact hInLoop (nv2, nc2, alen2, nunits2, ab2,
                                                    idx1 + 1#32, tmp2, exp2, tmk2, scr2) mx
                                                    (by bv_omega) ⟨by bv_omega, hix.2⟩
                                            · intro Ji hJi
                                              have h4008 : BitVec.setWidth 64 (1096#64 + 2912#64) =
                                                  4008#64 := by decide
                                              have hle4008 : 4008#64 ≤ h.scratch_cap := by
                                                have hscr_ge := hk6_1.2.1
                                                unfold m7DefMinCap at hscr_ge
                                                rw [BitVec.le_def]
                                                change 4008 ≤ h.scratch_cap.toNat; omega
                                              have hacap : (BitVec.setWidth 32 (h.scratch_cap -
                                                  BitVec.setWidth 64 (1096#64 + 2912#64))).toNat =
                                                  h.scratch_cap.toNat - 4008 := by
                                                rw [h4008, BitVec.toNat_setWidth,
                                                  BitVec.toNat_sub_of_le hle4008,
                                                  show (4008#64 : BitVec 64).toNat = 4008 from rfl,
                                                  Nat.mod_eq_of_lt (by omega)]
                                              dsimp only
                                              sym =>
                                                fstep
                                                fstep
                                                fstep
                                                · ftactic =>
                                                    have hflag :
                                                        (scr1[(off_s + idx1).toNat] &&&
                                                          0x80000000#32) ≠ 0#32 := by assumption
                                                    rw [hw_eq] at hflag
                                                    have hl_lt :
                                                        (scr1[off_s.toNat + idx1.toNat]?.getD
                                                          0#32 &&& 0x7FFFFFFF#32).toNat <
                                                          2 * h.cur_vars.toNat := by
                                                      simpa only [GateEntryOk, ite_eq_left hflag]
                                                        using hw_gate
                                                    have hbin_lt :
                                                        (scr1[(off_s + idx1).toNat] &&&
                                                          0x7FFFFFFF#32).toNat <
                                                          2 * h.cur_vars.toNat := by
                                                      rwa [hw_eq]
                                                    refine m7b_bin_wp hPost hF
                                                      (acap := BitVec.setWidth 32 (h.scratch_cap -
                                                        BitVec.setWidth 64 (1096#64 + 2912#64)))
                                                      hb0 hlen0 hbin_lt hacap hscan1_orig ?_ ?_
                                                    · intro nv' nc' alen' nunits' teid' ab'
                                                        tmp' exp' tmk' scr' m' hteid' hsc'
                                                      refine hJb (nv', nc', alen', nunits',
                                                        teid', ab', idx1, tmp', exp', tmk', scr')
                                                        m' ⟨?_, hsc'⟩
                                                      rcases hteid' with rfl | rfl
                                                      · exact hteid_ok
                                                      · exact Or.inr (du_eid_and_1023 side idx1
                                                          (by omega))
                                                    · intro nv' nc' alen' nunits' tmp' exp' tmk'
                                                        scr' m' hsc'
                                                      exact hJi (nv', nc', alen', nunits', teid,
                                                        ab1, tmp', exp', tmk', scr') m'
                                                        ⟨hteid_ok, hsc'⟩
                                                · ftactic =>
                                                    have hnflag :
                                                        (scr1[off_s.toNat + idx1.toNat]?.getD
                                                          0#32 &&& 0x80000000#32) = 0#32 := by
                                                      have hmod :
                                                          (off_s.toNat + idx1.toNat) % 2 ^ 32 =
                                                            off_s.toNat + idx1.toNat :=
                                                        Nat.mod_eq_of_lt (by omega)
                                                      have hget := List.getElem?_eq_getElem
                                                        (l := scr1)
                                                        (i := (off_s.toNat + idx1.toNat) % 2 ^ 32)
                                                        (by rw [hmod]; exact hw_scr)
                                                      have h1 :
                                                          scr1[(off_s.toNat + idx1.toNat) %
                                                            2 ^ 32] &&& 0x80000000#32 = 0#32 := by
                                                        assumption
                                                      have h2 :
                                                          scr1[off_s.toNat + idx1.toNat]?.getD
                                                            0#32 =
                                                            scr1[(off_s.toNat + idx1.toNat) %
                                                              2 ^ 32] := by
                                                        rw [← @Option.getD_some (BitVec 32)
                                                          (scr1[(off_s.toNat + idx1.toNat) %
                                                            2 ^ 32]) 0#32, ← hget, hmod]
                                                      rw [h2]; exact h1
                                                    have hclause : GateClauseOk vs0.arena
                                                        h.cur_vars.toNat
                                                        (scr1[(off_s + idx1).toNat]).toNat := by
                                                      have h1 : GateClauseOk vs0.arena
                                                          h.cur_vars.toNat
                                                          (scr1[off_s.toNat + idx1.toNat]?.getD
                                                            0#32).toNat := by
                                                        simpa only [GateEntryOk,
                                                          ite_eq_right (Classical.not_not.mpr
                                                            hnflag)] using hw_gate
                                                      rwa [hw_eq]
                                                    refine m7b_clause_wp hPost hF
                                                      (acap := BitVec.setWidth 32 (h.scratch_cap -
                                                        BitVec.setWidth 64 (1096#64 + 2912#64)))
                                                      hb0 hlen0 hclause hmc_pos hmc_le hmc_mv
                                                      hacap hab1_f hscan1_orig ?_ ?_
                                                    · intro nv' nc' alen' nunits' teid' ab'
                                                        tmp' exp' tmk' scr' m' hteid' hsc'
                                                      refine hJb (nv', nc', alen', nunits',
                                                        teid', ab', idx1, tmp', exp', tmk', scr')
                                                        m' ⟨?_, hsc'⟩
                                                      rcases hteid' with rfl | rfl
                                                      · exact hteid_ok
                                                      · exact Or.inr (du_eid_and_1023 side idx1
                                                          (by omega))
                                                    · intro nv' nc' alen' nunits' tmp' exp' tmk'
                                                        scr' m' hsc'
                                                      exact hJi (nv', nc', alen', nunits', teid,
                                                        ab1, tmp', exp', tmk', scr') m'
                                                        ⟨hteid_ok, hsc'⟩
                                    · ftactic =>
                                        dsimp only [proj]
                                        exact hJb (nv1, nc1, alen1, nunits1, teid, ab1, idx1,
                                          tmp1, exp1, tmk1, scr1) mi ⟨hteid_ok, hscan1⟩
                            · intro Jex hJex
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact ⟨rfl, by simp_all [proj]⟩
                                · ftactic => exact ⟨rfl, by simp_all [proj]⟩
                          · intro Jo hJo
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact ⟨rfl, by simp_all [proj]⟩
                              · ftactic => exact ⟨rfl, by simp_all [proj]⟩
                        · intro Jc hJc
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact ⟨rfl, by simp_all [proj]⟩
                            · ftactic => exact ⟨rfl, by simp_all [proj]⟩
                    · ftactic => exact rfl
                    · ftactic => exact rfl
        · intro J hJ
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hlt : h.max_vars.toNat < 100 := by assumption
                have hm32 : (BitVec.setWidth 32 h.max_vars).toNat = h.max_vars.toNat := by
                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                exact ⟨rfl, by omega, by omega, by omega⟩
            · ftactic =>
                have hge : 100 ≤ h.max_vars.toNat := by
                  have hlt : ¬(h.max_vars < 100#64) := by assumption
                  rw [BitVec.lt_def, show (100#64 : BitVec 64).toNat = 100 from rfl] at hlt
                  omega
                exact ⟨rfl, by decide, by decide, hge⟩

/-- Unframed small-footprint WP soundness proof for `kissat_find_definition_fallback`. -/
public theorem kissat_find_definition_fallback_wp (Γ : Env)
    (h_watch : Γ.Has "kissat_def_kitten_watch_fallback" defKittenWatchFallbackSpec)
    (h_solve : Γ.Has "kissat_def_kitten_solve_fallback" defKittenSolveFallbackSpec)
    (h_core : Γ.Has "kissat_def_kitten_core_fallback" defKittenCoreFallbackSpec)
    (h_cert : Γ.Has "kissat_def_certify_unit" defCertifyUnitSpec) :
    ∀ a m Q X, findDefinitionFallbackSpec a m Q X →
      Func.wp Γ kissat_find_definition_fallback_body a m Q X :=
  fun a m Q X hs =>
    kissat_find_definition_fallback_wp_framed Γ
      (fun F h vs lit w => DefEntryOk F vs.arena h.cur_vars.toNat lit w) defEntryOk_ops
      (fun F st1 st2 => DefUnitExt F false st1 st2) (defUnitExt_postOps false)
      (fun _ _ _ => emp) defUnitEmpFrame_ops
      h_watch h_solve h_core
      (fun a' m' Q' X' hs' => h_cert a' m' Q' X' (defCertifyUnitSpecWith_le_spec a' m' Q' X' hs'))
      a m Q X (findDefinitionFallbackSpec_le_framed a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
