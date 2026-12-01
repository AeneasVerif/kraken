/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Decide
public import LeanQbe.T.Examples.Kissat.Spec.Decide.kissat_next_random_decision_level
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mode_state_init
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_get64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_set64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_lcg_next
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_log10_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_mul
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_to_u64
public import LeanQbe.T.Examples.Kissat.Proofs.Decide.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Decide.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_next_random_decision_level`
(`Proofs.Decide.kissat_next_random_decision_level`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Decide

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Decide
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Decide

private theorem guPres_refl (gu : List (BitVec 32)) : GuPrefixPres gu gu :=
  fun _ _ => rfl

private theorem guPres_trans {a b c : List (BitVec 32)}
    (hab : GuPrefixPres a b) (hbc : GuPrefixPres b c) : GuPrefixPres a c :=
  fun j hj => (hbc j hj).trans (hab j hj)

private theorem guPres_extSet64 {gu : List (BitVec 32)} {idx : Nat} {val : BitVec 64}
    (hge : 36 ≤ idx) : GuPrefixPres gu (extSet64List gu idx val) := fun j hj => by
  unfold extSet64List
  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

private theorem extSet64_len {gu : List (BitVec 32)} (hl : gu.length = 64)
    {idx : Nat} {val : BitVec 64} : (extSet64List gu idx val).length = 64 := by
  simp only [extSet64List, List.length_set, hl]

private theorem gu_set64_upd {gu0 gu1 : List (BitVec 32)} {idx : Nat} (val : BitVec 64)
    (hlen : gu1.length = 64) (hpre : GuPrefixPres gu0 gu1)
    (hge : 36 ≤ idx) (hlt : idx < 63) :
    (if idx < 63 then extSet64List gu1 idx val else gu1).length = 64 ∧
    GuPrefixPres gu0 (if idx < 63 then extSet64List gu1 idx val else gu1) := by
  simp only [hlt, ↓reduceIte]
  exact ⟨extSet64_len hlen, guPres_trans hpre (guPres_extSet64 hge)⟩

private abbrev GuOk (gu0 gu : List (BitVec 32)) : Prop :=
  gu.length = 64 ∧ GuPrefixPres gu0 gu

private theorem randecArrs_unfold (h : FullHdr) (vs : ArrVals) :
    ArrSet h randecArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.glue_used vs.glue_used) := by
  simp only [randecArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

private theorem randecArrs_unfold_sep (h : FullHdr) (vs : ArrVals) (P Q : Mem 64 → Prop) :
    (P ⋆ ArrSet h randecArrs vs ⋆ Q) =
      (P ⋆ array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.glue_used vs.glue_used ⋆ Q) := by
  simp only [randecArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

private theorem set_rng_state_self (h : FullHdr) : h.set_rng_state h.rng_state = h := by
  cases h; rfl

private theorem set_rng_state_idem (h : FullHdr) (a b : BitVec 64) :
    (h.set_rng_state a).set_rng_state b = h.set_rng_state b := by
  cases h; rfl

private theorem cfgEq_set_rng (h : FullHdr) (rng : BitVec 64) :
    h.CfgEq (h.set_rng_state rng) := rfl

private theorem randecOk_set_rng {h : FullHdr} {vs : ArrVals} (r : BitVec 64)
    (hok : RandecOk h vs) : RandecOk (h.set_rng_state r) vs :=
  ⟨hok.cur_vars_lt, hok.values_le, hok.flags_le, hok.glue_used_len⟩

private theorem set_rng_values (h : FullHdr) (r : BitVec 64) :
    (h.set_rng_state r).values = h.values := rfl

private theorem set_rng_flags (h : FullHdr) (r : BitVec 64) :
    (h.set_rng_state r).flags = h.flags := rfl

private theorem set_rng_glue_used (h : FullHdr) (r : BitVec 64) :
    (h.set_rng_state r).glue_used = h.glue_used := rfl

private abbrev rdU := @randecArrs_unfold_sep

private theorem randecLvl_retNeg1 {PHdr : FullHdr → FullHdr → Prop}
    {HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]}
    (hQ : ∀ (h' : FullHdr) (gu' : List (BitVec 32)) (r : BitVec 64) (F' : Mem 64 → Prop)
      (m' : Mem 64), CoreHdrEq h h' → PHdr h h' → gu'.length = 64 →
      GuPrefixPres vs.glue_used gu' → RandecVarOk h vs.flags vs.values r →
      HInv hp h' { vs with glue_used := gu' } F' →
      (Eq (h'.At hp) ⋆ ArrSet h' randecArrs { vs with glue_used := gu' } ⋆ F' ⋆ R) m' →
      Q (r, ()) m')
    (h' : FullHdr) (gu' : List (BitVec 32)) (F' : Mem 64 → Prop) (m' : Mem 64)
    (hcore : CoreHdrEq h h') (hph : PHdr h h') (hlen : gu'.length = 64)
    (hpre : GuPrefixPres vs.glue_used gu') (hInv' : HInv hp h' { vs with glue_used := gu' } F')
    (hm' : (Eq (h'.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.glue_used gu' ⋆ F' ⋆ R) m') :
    Q (0xFFFFFFFFFFFFFFFF#64, ()) m' :=
  hQ h' gu' 0xFFFFFFFFFFFFFFFF#64 F' m' hcore hph hlen hpre (.inl rfl) hInv'
    (by rw [← ArrSet.congr_hdr hcore.cfg, randecArrs_unfold_sep]; exact hm')

private theorem randecLvl_idx_props (rng' cv : BitVec 64)
    (fl : List (BitVec 32)) (vals : List (BitVec 8))
    (hcv_lt : cv.toNat < 2 ^ 32) (hfl_le : cv.toNat ≤ fl.length)
    (hvals_le : 2 * cv.toNat ≤ vals.length)
    (hidx_lt : ((rng' >>> 32) % cv).toNat < cv.toNat) :
    ((rng' >>> 32 % cv) * 4#64).toNat / 4 < fl.length ∧
    ((rng' >>> 32 % cv) * 4#64).toNat % 4 = 0 ∧
    (((rng' >>> 32 % cv) <<< (1 : Nat)).toNat / 1) < vals.length := by
  have hfl : ((rng' >>> 32) % cv).toNat < fl.length := Nat.lt_of_lt_of_le hidx_lt hfl_le
  have hv2 : 2 * ((rng' >>> 32) % cv).toNat < vals.length :=
    Nat.le_trans (Nat.mul_lt_mul_left (by decide) |>.mpr hidx_lt) hvals_le
  have hmul4 : (((rng' >>> 32) % cv) * 4#64).toNat = ((rng' >>> 32) % cv).toNat * 4 := by
    rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hsh1 : (((rng' >>> 32) % cv) <<< (1 : Nat)).toNat = 2 * ((rng' >>> 32) % cv).toNat :=
    bv64_shl1_toNat_lt (by omega)
  exact ⟨by rw [hmul4, Nat.mul_div_cancel _ (by decide)]; exact hfl,
    by rw [hmul4]; exact Nat.mul_mod_left _ 4,
    by rw [Nat.div_one, hsh1]; exact hv2⟩

private theorem randecLvl_fl_getElem (rng' cv : BitVec 64) (fl : List (BitVec 32))
    (hcv_lt : cv.toNat < 2 ^ 32) (hidx_lt : ((rng' >>> 32) % cv).toNat < cv.toNat)
    (hfl_b : ((rng' >>> 32 % cv).toNat * (4 % 2 ^ 64) % 2 ^ 64) / 4 < fl.length) :
    fl[((rng' >>> 32) % cv).toNat]?.getD 0#32 =
      fl[((rng' >>> 32 % cv).toNat * (4 % 2 ^ 64) % 2 ^ 64) / 4] := by
  have hmul4' : ((rng' >>> 32 % cv).toNat * (4 % 2 ^ 64) % 2 ^ 64) / 4 =
      ((rng' >>> 32) % cv).toNat := by
    rw [show (4 % 2 ^ 64 : Nat) = 4 by decide, Nat.mod_eq_of_lt (by omega),
      Nat.mul_div_cancel _ (by decide)]
  rw [List.getElem?_eq_getElem (by rw [← hmul4']; exact hfl_b), Option.getD_some]
  congr 1; exact hmul4'.symm

private theorem randecLvl_val_getElem (rng' cv : BitVec 64) (vals : List (BitVec 8))
    (hcv_lt : cv.toNat < 2 ^ 32) (hidx_lt : ((rng' >>> 32) % cv).toNat < cv.toNat)
    (hv_b : (((rng' >>> 32 % cv) <<< (1 : Nat)).toNat / 1) < vals.length) :
    vals[2 * ((rng' >>> 32) % cv).toNat]?.getD 0#8 =
      vals[((rng' >>> 32 % cv) <<< (1 : Nat)).toNat / 1] := by
  have hsh1 : (((rng' >>> 32) % cv) <<< (1 : Nat)).toNat / 1 =
      2 * ((rng' >>> 32) % cv).toNat := by
    rw [Nat.div_one, bv64_shl1_toNat_lt (by omega)]
  rw [List.getElem?_eq_getElem (by rw [← hsh1]; exact hv_b), Option.getD_some]
  congr 1; exact hsh1.symm

/-- Framed soundness proof of `kissat_next_random_decision_level` against
`randecVarLvlSpecWith`. -/
public theorem kissat_next_random_decision_level_wp_framed
    (PHdrM PHdr : FullHdr → FullHdr → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) (Γ : Env)
    (hPHdr_refl : ∀ h, PHdr h h)
    (hPHdr_step : ∀ h h1 rng', CoreHdrEq h h1 → PHdrM h h1 → PHdr h (h1.set_rng_state rng'))
    (hMode : Γ.Has "kissat_mode_state_init" (rdModeSpecWith PHdrM HInv))
    (hGet64 : Γ.Has "kissat_ext_get64" (rdGet64SpecWith HInv))
    (hSet64 : Γ.Has "kissat_ext_set64" (rdSet64SpecWith HInv))
    (hLog10 : Γ.Has "f64u_log10_u64" f64uLog10U64Spec)
    (hToU64 : Γ.Has "f64u_to_u64" f64uToU64Spec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hLcg : Γ.Has "kissat_lcg_next" (rdLcgSpecWith HInv)) :
    ∀ xs m Q X, randecVarLvlSpecWith PHdr HInv xs m Q X →
      Func.wp Γ kissat_next_random_decision_level_body xs m Q X := by
  rintro ⟨hp, max_lvl, ⟨⟩⟩ m Q X ⟨h, vs, F, R, hok, hInv, hm, hQ⟩
  rw [randecArrs_unfold_sep] at hm
  let retNeg1 := randecLvl_retNeg1 hQ
  let GOk := GuOk vs.glue_used
  let maxT : BitVec 64 :=
    if h.cur_vars < 4096#64 then h.cur_vars * 4#64 + 16#64 else 16384#64
  have hmaxT_lt : maxT.toNat ≤ 16400 := by dsimp only [maxT]; split <;> bv_omega
  unfold Func.wp kissat_next_random_decision_level_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact retNeg1 h vs.glue_used F m (CoreHdrEq.refl h) (hPHdr_refl h)
          hok.glue_used_len (guPres_refl _) hInv hm
    · ftactic =>
        exact retNeg1 h vs.glue_used F m (CoreHdrEq.refl h) (hPHdr_refl h)
          hok.glue_used_len (guPres_refl _) hInv hm
    · ftactic =>
        exact retNeg1 h vs.glue_used F m (CoreHdrEq.refl h) (hPHdr_refl h)
          hok.glue_used_len (guPres_refl _) hInv hm
    · ftactic => (
        have hcv_pos : 0 < h.cur_vars.toNat := by
          have hnz : h.cur_vars ≠ 0#64 := by assumption
          bv_omega
        have hcv_lt : h.cur_vars.toNat < 2 ^ 32 := hok.cur_vars_lt
        have hvals_le : 2 * h.cur_vars.toNat ≤ vs.values.length := hok.values_le
        have hfl_le : h.cur_vars.toNat ≤ vs.flags.length := hok.flags_le
        c0_hcall hMode
        refine ⟨h, vs, F, R, hok, hInv, by rw [randecArrs_unfold_sep]; framecalc, ?_⟩
        intro h1 gu1 F1 m1 h1_core h1_ph hpre1 hok1 hInv1 hm1
        have h1_cfg := h1_core.cfg
        have h1_cv := h1_core.cur_vars
        have h1_v : h1.values = h.values := congrArg FullHdrCfg.values h1_cfg
        have h1_f : h1.flags = h.flags := congrArg FullHdrCfg.flags h1_cfg
        have h1_gu : h1.glue_used = h.glue_used := congrArg FullHdrCfg.glue_used h1_cfg
        have h1_ok : ∀ gu, gu.length = 64 →
            RandecOk h1 { vs with glue_used := gu } := fun gu hgl =>
          ⟨h1_cv ▸ hok.cur_vars_lt, h1_cv ▸ hok.values_le, h1_cv ▸ hok.flags_le, hgl⟩
        let RemInv : BitVec 64 → Mem 64 → Prop := fun _ m_r =>
          ∃ gu_r : List (BitVec 32), gu_r.length = 64 ∧ GuPrefixPres vs.glue_used gu_r ∧
            HInv hp h1 { vs with glue_used := gu_r } F1 ∧
            (Eq (h1.At hp) ⋆ array (t := i8) h.values vs.values ⋆
              array (t := i32) h.flags vs.flags ⋆
              array (t := i32) h.glue_used gu_r ⋆ F1 ⋆ R) m_r
        rw [randecArrs_unfold_sep, h1_v, h1_f, h1_gu] at hm1
        sym =>
          fsteps_nogrp
          ftactic => (
            c0_hcall hGet64
            refine ⟨h1, { vs with glue_used := gu1 }, F1, R, h1_ok gu1 hok1.1, hInv1,
              by rw [randecArrs_unfold_sep, h1_v, h1_f, h1_gu]; framecalc, ?_⟩
            sym =>
              fsteps_nogrp
              ftactic => (
                c0_hcall hGet64
                refine ⟨h1, { vs with glue_used := gu1 }, F1, R, h1_ok gu1 hok1.1, hInv1,
                  by rw [randecArrs_unfold_sep, h1_v, h1_f, h1_gu]; framecalc, ?_⟩
                sym =>
                  fsteps_nogrp
                  ftactic => (
                    refine wp_join_state (fun rem => (rem, ())) RemInv ?_ ?_
                    · intro J rem m2 ⟨gu2, hlen2, hpre2, hInv2, hm2⟩
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        ftactic => (
                          refine wp_join_state (fun rem => (rem, ())) RemInv ?_ ?_
                          · intro J2 _ m3 ⟨gu3, hlen3, hpre3, hInv3, hm3⟩
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              ftactic => (
                                refine wp_join_state
                                  (fun mt : BitVec 64 => (mt, ()))
                                  (fun mt m3' => mt = maxT ∧ m3' = m3) ?_ ?_
                                · intro Jmt max_tr m3' ⟨hmt, hm3'⟩
                                  rcases hm3' with rfl
                                  subst hmt
                                  rw [Blocks.get_here]
                                  sym =>
                                    fsteps_nogrp
                                    ftactic => (
                                      refine wp_while_state
                                        (fun st : BitVec 64 × BitVec 64 => (st.1, ()))
                                        (fun st => maxT.toNat - st.1.toNat)
                                        (fun (tries, rng) m4 => tries.toNat ≤ maxT.toNat ∧
                                          ∃ gu4 : List (BitVec 32), gu4.length = 64 ∧
                                            GuPrefixPres vs.glue_used gu4 ∧
                                            HInv hp (h1.set_rng_state rng)
                                              { vs with glue_used := gu4 } F1 ∧
                                            (Eq ((h1.set_rng_state rng).At hp) ⋆
                                              array (t := i8) h.values vs.values ⋆
                                              array (t := i32) h.flags vs.flags ⋆
                                              array (t := i32) h.glue_used gu4 ⋆ F1 ⋆ R) m4)
                                        ?_ ?_
                                      · intro Jw hJw
                                        exact hJw (0#64, h1.rng_state) m3' ⟨by simp, gu3, hlen3,
                                          hpre3, by rw [set_rng_state_self]; exact hInv3,
                                          by rw [set_rng_state_self]; exact hm3⟩
                                      · intro Jw ⟨tries, rng⟩ m4
                                            ⟨htries, gu4, hlen4, hpre4, hInv4, hm4⟩ ih
                                        rw [Blocks.get_here]
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => (
                                              have htries_lt : tries.toNat < maxT.toNat := by
                                                assumption
                                              c0_hcall hLcg
                                              refine ⟨h1.set_rng_state rng,
                                                { vs with glue_used := gu4 }, F1, R,
                                                randecOk_set_rng rng (h1_ok gu4 hlen4), hInv4, by
                                                  rw [rdU, set_rng_values, set_rng_flags,
                                                    set_rng_glue_used, h1_v, h1_f, h1_gu]
                                                  exact hm4,
                                                ?_⟩
                                              intro m4a rng' hInv4a hm4a
                                              rw [set_rng_state_idem] at hInv4a hm4a
                                              rw [rdU, set_rng_values, set_rng_flags,
                                                set_rng_glue_used, h1_v, h1_f, h1_gu] at hm4a
                                              dsimp only at hm4a
                                              clear_value rng'
                                              let idx := (rng' >>> 32) % h.cur_vars
                                              have hidx_lt : idx.toNat < h.cur_vars.toNat := by
                                                dsimp only [idx]
                                                rw [BitVec.toNat_umod]
                                                exact Nat.mod_lt _ hcv_pos
                                              have hm4a' := hm4a
                                              sym =>
                                                fsteps_nogrp
                                                ftactic => (
                                                  refine wp_join0 (fun m5 => m5 = m4a) ?_ ?_
                                                  · rintro Jnext m5 hm5
                                                    subst m5
                                                    rw [Blocks.get_here]
                                                    sym =>
                                                      fsteps_nogrp
                                                      ftactic => (
                                                        have ht1 : (tries + 1#64).toNat =
                                                            tries.toNat + 1 :=
                                                          bv64_add1_toNat (by omega)
                                                        have hlt_t1 : maxT.toNat -
                                                            (tries + 1#64).toNat <
                                                            maxT.toNat - tries.toNat := by
                                                          dsimp only [maxT] at *; rw [ht1]; omega
                                                        have hle_t1 : (tries + 1#64).toNat ≤
                                                            maxT.toNat := by
                                                          rw [ht1]; omega
                                                        exact ih (tries + 1#64, rng') m4a hlt_t1
                                                          ⟨hle_t1, gu4, hlen4, hpre4,
                                                            hInv4a, hm4a'⟩)
                                                  · intro Jnext hJnext
                                                    clear hm4a
                                                    have ⟨hfl_b, hfl_m4, hv_b⟩ :=
                                                      randecLvl_idx_props rng' h.cur_vars
                                                        vs.flags vs.values hcv_lt hfl_le
                                                        hvals_le hidx_lt
                                                    have hget_fl :
                                                        vs.flags[idx.toNat]?.getD 0#32 = _ :=
                                                      randecLvl_fl_getElem rng' h.cur_vars
                                                        vs.flags hcv_lt hidx_lt hfl_b
                                                    have hget_v :
                                                        vs.values[2 * idx.toNat]?.getD 0#8 =
                                                        _ :=
                                                      randecLvl_val_getElem rng' h.cur_vars
                                                        vs.values hcv_lt hidx_lt hv_b
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic => (
                                                          have hfl_nz :
                                                              (vs.flags[idx.toNat]?.getD 0#32 &&&
                                                                1#32) ≠ 0#32 := by
                                                            rw [hget_fl]
                                                            simpa using (by assumption : _)
                                                          have hval0 : vs.values[2 *
                                                              idx.toNat]?.getD 0#8 = 0#8 := by
                                                            rw [hget_v]
                                                            have hse : (vs.values[((rng' >>> 32 %
                                                                h.cur_vars) <<< (1 : Nat)).toNat /
                                                                1].signExtend 32) = 0#32 := by
                                                              assumption
                                                            exact bv8_sext32_eq_zero _ hse
                                                          refine hQ (h1.set_rng_state rng') gu4 idx
                                                            F1 m4a
                                                            (h1_core.trans
                                                              (CoreHdrEq.set_rng h1 rng'))
                                                            (hPHdr_step h h1 rng' h1_core h1_ph)
                                                            hlen4 hpre4
                                                            (.inr ⟨hidx_lt, hfl_nz, hval0⟩)
                                                            hInv4a ?_
                                                          rw [← ArrSet.congr_hdr (h := h)
                                                            (h' := h1.set_rng_state rng')
                                                            (FullHdr.CfgEq.trans h1_cfg
                                                              (cfgEq_set_rng h1 rng')),
                                                            rdU]
                                                          exact hm4a')
                                                      · ftactic => rfl
                                                      · ftactic => rfl))
                                          · ftactic =>
                                              exact retNeg1 (h1.set_rng_state rng) gu4 F1 m4
                                                (h1_core.trans (CoreHdrEq.set_rng h1 rng))
                                                (hPHdr_step h h1 rng h1_core h1_ph)
                                                hlen4 hpre4 hInv4 hm4)
                                · intro Jmt hJmt
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => (
                                        have hlt4k : h.cur_vars.toNat < 4096 := by assumption
                                        dsimp only [maxT]
                                        split <;> first | exact ⟨rfl, rfl⟩ | (exfalso; bv_omega))
                                    · ftactic => (
                                        have hnlt4k : ¬ h.cur_vars.toNat < 4096 := by assumption
                                        dsimp only [maxT]
                                        split <;> first | (exfalso; bv_omega) | exact ⟨rfl, rfl⟩))
                          · intro J2 hJ2
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact retNeg1 h1 gu2 F1 m2 h1_core
                                    (by
                                      have hr := hPHdr_step h h1 h1.rng_state h1_core h1_ph
                                      rwa [set_rng_state_self] at hr)
                                    hlen2 hpre2 hInv2 hm2
                              · ftactic => (
                                  c0_hcall hGet64
                                  refine ⟨h1, { vs with glue_used := gu2 }, F1, R, h1_ok gu2 hlen2,
                                    hInv2, by rw [rdU, h1_v, h1_f, h1_gu]; framecalc, ?_⟩
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        exact retNeg1 h1 gu2 F1 m2 h1_core
                                          (by
                                            have hr := hPHdr_step h h1 h1.rng_state h1_core h1_ph
                                            rwa [set_rng_state_self] at hr)
                                          hlen2 hpre2 hInv2 hm2
                                    · ftactic => (
                                        c0_hcall hGet64
                                        refine ⟨h1, { vs with glue_used := gu2 }, F1, R,
                                          h1_ok gu2 hlen2, hInv2, by
                                            rw [randecArrs_unfold_sep, h1_v, h1_f, h1_gu]
                                            framecalc,
                                          ?_⟩
                                        sym =>
                                          fsteps_nogrp
                                          ftactic => (
                                            c0_hcall hSet64
                                            refine ⟨h1, { vs with glue_used := gu2 }, F1, R,
                                              h1_ok gu2 hlen2, hInv2,
                                              by
                                                rw [randecArrs_unfold_sep, h1_v, h1_f, h1_gu]
                                                framecalc,
                                              ?_⟩
                                            intro m2a gu2a hInv2a hm2a
                                            rw [rdU] at hm2a
                                            dsimp only [gu2a] at hm2a hInv2a
                                            have h2a : GOk gu2a := by
                                              dsimp only [gu2a]
                                              exact gu_set64_upd _ hlen2 hpre2 (by decide)
                                                (by decide)
                                            sym =>
                                              fsteps_nogrp
                                              ftactic => (
                                                refine wp_join_state_pure
                                                  (fun q : BitVec 64 => (q, ()))
                                                  (fun _ => True) ?_ ?_
                                                · intro Jqa qarg _
                                                  rw [Blocks.get_here]
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic => (
                                                      c0_hcall hLog10
                                                      intro lg
                                                      sym =>
                                                        fsteps_nogrp
                                                        ftactic => (
                                                          c0_hcall hMul
                                                          intro m_len
                                                          sym =>
                                                            fsteps_nogrp
                                                            ftactic => (
                                                              c0_hcall hToU64
                                                              intro len1
                                                              sym =>
                                                                fsteps_nogrp
                                                                ftactic => (
                                                                  refine wp_join_state_pure
                                                                    (fun l : BitVec 64 => (l, ()))
                                                                    (fun _ => True) ?_ ?_
                                                                  · intro Jl len _
                                                                    rw [Blocks.get_here]
                                                                    sym =>
                                                                      fsteps_nogrp
                                                                      ftactic => (
                                                                        c0_hcall hMul
                                                                        intro m_d
                                                                        sym =>
                                                                          fsteps_nogrp
                                                                          ftactic => (
                                                                            c0_hcall hToU64
                                                                            intro delta
                                                                            sym =>
                                                                              fsteps_nogrp
                                                                              ftactic => (
                                                                                c0_hcall hSet64
                                                                                refine ⟨h1,
                                                                                  { vs with
                                                                                    glue_used :=
                                                                                      gu2a },
                                                                                  F1, R,
                                                                                  h1_ok gu2a h2a.1,
                                                                                  hInv2a,
                                                                                  by
                                                                                    rw [rdU, h1_v,
                                                                                      h1_f, h1_gu]
                                                                                    framecalc,
                                                                                  ?_⟩
                                                                                intro m2g gu2g
                                                                                  hInv2g hm2g
                                                                                rw [rdU] at hm2g
                                                                                dsimp only [gu2g]
                                                                                  at hm2g hInv2g
                                                                                have h2g :
                                                                                  GOk gu2g := by
                                                                                  dsimp only [gu2g]
                                                                                  exact
                                                                                    gu_set64_upd _
                                                                                      h2a.1 h2a.2
                                                                                      (by decide)
                                                                                      (by decide)
                                                                                sym =>
                                                                                  fsteps_nogrp
                                                                                  ftactic => (
                                                                                    c0_hcall hSet64
                                                                                    refine ⟨h1,
                                                                                      { vs with
                                                                                        glue_used :=
                                                                                          gu2g },
                                                                                      F1, R,
                                                                                      h1_ok gu2g
                                                                                        h2g.1,
                                                                                      hInv2g,
                                                                                      by
                                                                                        rw [rdU,
                                                                                          h1_v,
                                                                                          h1_f,
                                                                                          h1_gu]
                                                                                        framecalc,
                                                                                      ?_⟩
                                                                                    intro m2h gu2h
                                                                                      hInv2h hm2h
                                                                                    rw [rdU, h1_v,
                                                                                      h1_f, h1_gu]
                                                                                      at hm2h
                                                                                    have h2h :
                                                                                      GOk gu2h := by
                                                                                      dsimp only
                                                                                        [gu2h]
                                                                                      exact
                                                                                        gu_set64_upd
                                                                                          _ h2g.1
                                                                                          h2g.2
                                                                                          (by
                                                                                            decide)
                                                                                          (by
                                                                                            decide)
                                                                                    sym =>
                                                                                      fsteps_nogrp
                                                                                      ftactic => (
                                                                                        refine ⟨_,
                                                                                          h2h.1,
                                                                                          h2h.2,
                                                                                          hInv2h,
                                                                                          ?_⟩
                                                                                        framecalc
                                                                                        )))))
                                                                  · intro Jl _hJl
                                                                    sym => fsteps_nogrp <;>
                                                                      ftactic => trivial))))
                                                · intro Jqa _hJqa
                                                  sym => fsteps_nogrp <;>
                                                    ftactic => trivial))))
                              · ftactic => (
                                  refine ⟨gu2, hlen2, hpre2, hInv2, ?_⟩
                                  framecalc))
                    · intro J hJ
                      sym =>
                        fsteps_nogrp
                        · ftactic => (
                            refine wp_join_state_pure (fun r : BitVec 64 => (r, ()))
                              (fun _ => True) ?_ ?_
                            · intro Jrm rem1 _
                              rw [Blocks.get_here]
                              sym =>
                                fsteps_nogrp
                                ftactic => (
                                  c0_hcall hSet64
                                  refine ⟨h1, { vs with glue_used := gu1 }, F1, R,
                                    h1_ok gu1 hok1.1, hInv1,
                                    by rw [rdU, h1_v, h1_f, h1_gu]; framecalc, ?_⟩
                                  intro m1a gu1a hInv1a hm1a
                                  rw [rdU] at hm1a
                                  dsimp only [gu1a] at hm1a hInv1a
                                  have h1a : GOk gu1a := by
                                    dsimp only [gu1a]
                                    exact gu_set64_upd _ hok1.1 hpre1 (by decide) (by decide)
                                  sym =>
                                    fsteps_nogrp
                                    ftactic => (
                                      c0_hcall hSet64
                                      refine ⟨h1, { vs with glue_used := gu1a }, F1, R,
                                        h1_ok gu1a h1a.1, hInv1a,
                                        by rw [rdU, h1_v, h1_f, h1_gu]; framecalc, ?_⟩
                                      intro m1b gu1b hInv1b hm1b
                                      rw [rdU, h1_v, h1_f, h1_gu] at hm1b
                                      dsimp only [gu1b] at hm1b hInv1b
                                      have h1b : GOk gu1b := by
                                        dsimp only [gu1b]
                                        exact gu_set64_upd _ h1a.1 h1a.2 (by decide) (by decide)
                                      sym =>
                                        fsteps_nogrp
                                        ftactic => (
                                          refine ⟨_, h1b.1, h1b.2, hInv1b, ?_⟩
                                          framecalc)))
                            · intro Jrm _hJrm
                              sym => fsteps_nogrp <;> ftactic => trivial)
                        · ftactic => (
                            refine ⟨gu1, hok1.1, hpre1, hInv1, ?_⟩
                            framecalc)))))

/-- Soundness proof of `kissat_next_random_decision_level` against `randecVarLvlSpec`. -/
public theorem kissat_next_random_decision_level_wp (Γ : Env)
    (hMode : Γ.Has "kissat_mode_state_init" modeStateInitSpec)
    (hGet64 : Γ.Has "kissat_ext_get64" extGet64Spec)
    (hSet64 : Γ.Has "kissat_ext_set64" extSet64Spec)
    (hLog10 : Γ.Has "f64u_log10_u64" f64uLog10U64Spec)
    (hToU64 : Γ.Has "f64u_to_u64" f64uToU64Spec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hLcg : Γ.Has "kissat_lcg_next" lcgNextSpec) :
    ∀ xs m Q X, randecVarLvlSpec xs m Q X →
      Func.wp Γ kissat_next_random_decision_level_body xs m Q X := by
  rintro ⟨hp, max_lvl, ⟨⟩⟩ m Q X ⟨h, vs, R, hok, hm, hQ⟩
  refine kissat_next_random_decision_level_wp_framed (fun h h' => h' = h)
    (fun h h' => ∃ rng', h' = h.set_rng_state rng') (fun _ _ _ F => F = emp) Γ
    (fun h => ⟨h.rng_state, (set_rng_state_self h).symm⟩)
    (fun h h1 rng' _ h1_eq => ⟨rng', congrArg (·.set_rng_state rng') h1_eq⟩)
    (rdMode_of_small hMode) (rdGet64_of_small hGet64) (rdSet64_of_small hSet64)
    hLog10 hToU64 hMul (rdLcg_of_small hLcg) (hp, max_lvl, ()) m Q X
    ⟨h, vs, emp, R, hok, rfl, by framecalc, fun h' gu' r F' m' _ hph hl hpre hrv hF hm' => by
      rcases hph with ⟨rng', rfl⟩; subst hF; exact hQ rng' gu' r m' hl hpre hrv (by framecalc)⟩

end LeanQbe.T.Examples.Kissat.Proofs.Decide
