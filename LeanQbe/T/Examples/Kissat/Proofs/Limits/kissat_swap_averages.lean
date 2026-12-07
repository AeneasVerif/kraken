/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_swap_averages
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mode_state_init
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_get64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_set64
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Proof of `kissat_swap_averages` (`Proofs.Limits.kissat_swap_averages`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Limits

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Src.Limits
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Limits

private theorem fullHdr_set_stable_twice (h : FullHdr) (s1 s2 : BitVec 64) :
    (h.set_stable s1).set_stable s2 = h.set_stable s2 := by
  unfold FullHdr.set_stable; rfl

private theorem fullHdr_set_stable_glue_used (h : FullHdr) (s : BitVec 64) :
    (h.set_stable s).glue_used = h.glue_used := by
  unfold FullHdr.set_stable; rfl

private theorem fullHdr_s1_glue_used (h : FullHdr) (fb : BitVec 64) :
    (h.set_ema_fast_biased fb).glue_used = h.glue_used := by
  unfold FullHdr.set_ema_fast_biased; rfl

private theorem fullHdr_s2_glue_used (h : FullHdr) (fb fe : BitVec 64) :
    ((h.set_ema_fast_biased fb).set_ema_fast_exp fe).glue_used = h.glue_used := by
  unfold FullHdr.set_ema_fast_exp FullHdr.set_ema_fast_biased; rfl

private theorem fullHdr_s3_glue_used (h : FullHdr) (fb fe sb : BitVec 64) :
    (((h.set_ema_fast_biased fb).set_ema_fast_exp fe).set_ema_slow_biased sb).glue_used =
      h.glue_used := by
  unfold FullHdr.set_ema_slow_biased FullHdr.set_ema_fast_exp FullHdr.set_ema_fast_biased; rfl

private theorem fullHdr_ema_glue_used (h : FullHdr) (fb fe sb se : BitVec 64) :
    ((((h.set_ema_fast_biased fb).set_ema_fast_exp fe).set_ema_slow_biased
      sb).set_ema_slow_exp se).glue_used = h.glue_used := by
  unfold FullHdr.set_ema_slow_exp FullHdr.set_ema_slow_biased
    FullHdr.set_ema_fast_exp FullHdr.set_ema_fast_biased
  rfl

private theorem extGet64_of_sep {Inv : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop}
    {hp idx : BitVec 64} {h0 h_base : FullHdr} {gu : List (BitVec 32)}
    {Fr R : Mem 64 → Prop} {m : Mem 64} {Q : BitVec 64 × PUnit → Mem 64 → Prop} {X : XPost}
    (hInv : Inv hp h0 Fr) (hlen : gu.length = 64)
    (hm : (Eq (h0.toBytes.At hp) ⋆ (array (t := i32) h_base.glue_used gu ⋆ (Fr ⋆ R))) m)
    (hgu : h0.glue_used = h_base.glue_used)
    (hk : Q (if idx.toNat < 63 then extGet64Val gu idx.toNat else 0#64, ()) m) :
    extGet64SpecWith Inv (hp, idx, ()) m Q X := by
  refine ⟨h0, gu, Fr, R, hInv, hlen, ?_, hk⟩
  dsimp only [FullHdr.At]; rw [hgu, sep_assoc, sep_assoc]; exact hm

private theorem set64_swap_upd {hp : BitVec 64} {h hcur : FullHdr} {Fr R : Mem 64 → Prop}
    {m' : Mem 64} {gu0 gu1 : List (BitVec 32)} {idx val : BitVec 64}
    (_hgu : hcur.glue_used = h.glue_used)
    (hpre : GuPrefixPres gu0 gu1) (hok : ModeStateInitOk gu1)
    (_hm : (Eq (hcur.At hp) ⋆ array (t := i32) hcur.glue_used
      (if idx.toNat < 63 then extSet64List gu1 idx.toNat val else gu1) ⋆ Fr ⋆ R) m')
    (hge : 38 ≤ idx.toNat) (hlt : idx.toNat < 63) :
    GuPrefixPres gu0 (if idx.toNat < 63 then extSet64List gu1 idx.toNat val else gu1) ∧
    ModeStateInitOk (if idx.toNat < 63 then extSet64List gu1 idx.toNat val else gu1) := by
  simp only [hlt, ↓reduceIte]
  exact ⟨guPrefixPres_trans hpre (guPrefixPres_extSet64 (by omega)),
    modeStateInitOk_extSet64_ge38 hok hge⟩

local syntax "swap_set64" ident ident ident ident ident ident ident ident ident : tactic

macro_rules
  | `(tactic| swap_set64 $hSet:ident $hc:ident $hgu:ident $Fr:ident $R:ident $hInv:ident
      $hpre:ident $hok:ident $hm:ident) =>
    `(tactic|
      (refine wp_call_of_spec _ _ ?_
       dsimp only [LeanQbe.T.vals, Arg.val]
       apply $hSet
       refine ⟨$hc, _, $Fr, $R, $hInv, ($hok).1, ?_, ?_⟩
       · dsimp only [FullHdr.At]
         have h_g := $hgu
         rw [h_g]
         exact $hm
       intro m_n gu_n hm_n
       clear $hm
       dsimp only [FullHdr.At] at hm_n
       have h_upd := set64_swap_upd $hgu $hpre $hok hm_n
         (by first | decide | ((try simp only [BitVec.toNat_add,
           show (2 : BitVec 64).toNat = 2 by decide,
           show (4 : BitVec 64).toNat = 4 by decide,
           show (6 : BitVec 64).toNat = 6 by decide]); omega))
         (by first | decide | ((try simp only [BitVec.toNat_add,
           show (2 : BitVec 64).toNat = 2 by decide,
           show (4 : BitVec 64).toNat = 4 by decide,
           show (6 : BitVec 64).toNat = 6 by decide]); omega))
       have h_g := $hgu
       rw [h_g] at hm_n
       clear $hpre $hok
       have $hpre := h_upd.1
       have $hok := h_upd.2
       have $hm := hm_n
       clear h_upd hm_n))

public theorem kissat_swap_averages_wp_framed
    {Inv : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop} (PHdr : FullHdr → FullHdr → Prop)
    (hSt : ∀ hp h Fr v, Inv hp h Fr → Inv hp (h.set_stable v) Fr)
    (hFb : ∀ hp h Fr v, Inv hp h Fr → Inv hp (h.set_ema_fast_biased v) Fr)
    (hFe : ∀ hp h Fr v, Inv hp h Fr → Inv hp (h.set_ema_fast_exp v) Fr)
    (hSb : ∀ hp h Fr v, Inv hp h Fr → Inv hp (h.set_ema_slow_biased v) Fr)
    (hSe : ∀ hp h Fr v, Inv hp h Fr → Inv hp (h.set_ema_slow_exp v) Fr)
    (hAdapt : ∀ hp h h_mid Fr v w,
      Inv hp h_mid Fr → PHdr (h.set_stable v) h_mid → h_mid.glue_used = h.glue_used →
      ∃ h_b, PHdr h h_b ∧ Inv hp h_b Fr ∧ h_b.glue_used = h.glue_used ∧
        h_b.set_stable w = h_mid.set_stable w)
    (Γ : Env)
    (hInit : Γ.Has "kissat_mode_state_init" (modeStateInitSpecWith Inv PHdr))
    (hGet64 : Γ.Has "kissat_ext_get64" (extGet64SpecWith Inv))
    (hSet64 : Γ.Has "kissat_ext_set64" (extSet64SpecWith Inv)) :
    ∀ a m Q X, swapAveragesSpecWith Inv PHdr a m Q X →
      Func.wp Γ kissat_swap_averages_body a m Q X := by
  intro (hp, old_m, new_m, ()) m Q X ⟨h, gu, Fr, R, hInv, hlen, hm, hQ⟩
  let om_v : BitVec 64 := if old_m ≠ 0#64 then 1#64 else 0#64
  let nm_v : BitVec 64 := if new_m ≠ 0#64 then 1#64 else 0#64
  have hQw : False ∨
      ∀ (h_mid : FullHdr) (fb fe sb se : BitVec 64) (gu' : List (BitVec 32))
        (Fr' : Mem 64 → Prop) (m' : Mem 64),
        let h' :=
          ((((h_mid.set_stable nm_v).set_ema_fast_biased fb).set_ema_fast_exp
            fe).set_ema_slow_biased sb).set_ema_slow_exp se
        PHdr (h.set_stable om_v) h_mid → Inv hp h_mid Fr' → h_mid.glue_used = h.glue_used →
        GuPrefixPres gu gu' → ModeStateInitOk gu' →
        (Eq (h'.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆ Fr' ⋆ R) m' → Q () m' :=
    Or.inr fun h_mid fb fe sb se gu' Fr' m' hP hI hgu_m hpre hok hm' => by
      obtain ⟨h_b, hPb, hIb, hgu_b, hst_eq⟩ := hAdapt hp h h_mid Fr' om_v nm_v hI hP hgu_m
      have hm'' : (Eq ((((((h_b.set_stable nm_v).set_ema_fast_biased fb).set_ema_fast_exp
          fe).set_ema_slow_biased sb).set_ema_slow_exp se).At hp) ⋆
          array (t := i32) h.glue_used gu' ⋆ Fr' ⋆ R) m' := by
        simpa only [hst_eq] using hm'
      exact hQ h_b fb fe sb se gu' Fr' m' hPb hIb hgu_b hpre hok hm''
  clear hQ
  unfold Func.wp kissat_swap_averages_body
  sym =>
    fsteps_nogrp
    ftactic => (
      refine wp_join_group (ts := [i64]) (fun (om, ()) ml1 => ml1 = m ∧ om = om_v) ?_ ?_
      · rintro _ ⟨om, ⟨⟩⟩ ml1 ⟨hml1, rfl⟩
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          ftactic => (
            refine wp_join_group (ts := [i64]) (fun (nm, ()) ml2 => ml2 = ml1 ∧ nm = nm_v) ?_ ?_
            · rintro _ ⟨nm, ⟨⟩⟩ ml2 ⟨hml2, rfl⟩
              rw [Blocks.get_here]; dsimp only
              let h1 := h.set_stable om_v
              have hgu1 : h1.glue_used = h.glue_used := fullHdr_set_stable_glue_used h om_v
              have hInv1 : Inv hp h1 Fr := hSt hp h Fr om_v hInv
              sym =>
                fsteps_nogrp
                ftactic => (
                  clear hm
                  refine wp_call_of_spec _ _ ?_
                  dsimp only [LeanQbe.T.vals, Arg.val]
                  apply hInit
                  refine ⟨h1, gu, Fr, R, hInv1, hlen, ?_, ?_⟩
                  · dsimp only [FullHdr.At]; rw [hgu1, sep_assoc, sep_assoc]; assumption
                  · intro h_mid gu1 Fr1 m1 hPHdr hInv_mid hgu_mid hpre hok hm_cur
                    rw [hgu1] at hgu_mid
                    dsimp only [FullHdr.At] at hm_cur
                    rw [hgu1] at hm_cur
                    let h2 := h_mid.set_stable nm_v
                    have hgu2 : h2.glue_used = h.glue_used :=
                      (fullHdr_set_stable_glue_used h_mid nm_v).trans hgu_mid
                    have hInv2 : Inv hp h2 Fr1 := hSt hp h_mid Fr1 nm_v hInv_mid
                    sym =>
                      fsteps_nogrp
                      ftactic => (
                        clear hm_cur
                        refine wp_join_group (ts := [i64])
                          (fun (ob, ()) ml3 =>
                            (Eq (h2.toBytes.At hp) ⋆ array (t := i32) h.glue_used gu1 ⋆
                              Fr1 ⋆ R) ml3 ∧ (ob = 40#64 ∨ ob = 48#64)) ?_ ?_
                        · rintro _ ⟨ob, ⟨⟩⟩ ml3 ⟨hm_cur, hob⟩
                          rw [Blocks.get_here]; dsimp only
                          have _hob_lo : 40 ≤ ob.toNat := by rcases hob with rfl | rfl <;> decide
                          have _hob_hi : ob.toNat ≤ 48 := by rcases hob with rfl | rfl <;> decide
                          sym =>
                            fsteps_nogrp
                            ftactic => swap_set64 hSet64 h2 hgu2 Fr1 R hInv2 hpre hok hm_cur
                            fsteps_nogrp
                            ftactic => swap_set64 hSet64 h2 hgu2 Fr1 R hInv2 hpre hok hm_cur
                            fsteps_nogrp
                            ftactic => swap_set64 hSet64 h2 hgu2 Fr1 R hInv2 hpre hok hm_cur
                            fsteps_nogrp
                            ftactic => swap_set64 hSet64 h2 hgu2 Fr1 R hInv2 hpre hok hm_cur
                            fsteps_nogrp
                            ftactic => (
                              refine wp_call_of_spec _ _ ?_
                              dsimp only [LeanQbe.T.vals, Arg.val]
                              apply hGet64
                              refine ⟨h2, _, Fr1, R, hInv2, hok.1, ?_, ?_⟩
                              · dsimp only [FullHdr.At]; rw [hgu2]; exact hm_cur
                              · let Pj : Tup Val [i64] → Mem 64 → Prop := fun _ ml4 =>
                                  ∃ fb fe sb se gu_k,
                                    let h' :=
                                      ((((h_mid.set_stable nm_v).set_ema_fast_biased
                                        fb).set_ema_fast_exp fe).set_ema_slow_biased
                                        sb).set_ema_slow_exp se
                                    GuPrefixPres gu gu_k ∧ ModeStateInitOk gu_k ∧
                                    (Eq (h'.toBytes.At hp) ⋆ array (t := i32) h.glue_used
                                      gu_k ⋆ Fr1 ⋆ R) ml4
                                refine wp_join_group (ts := [i64])
                                  (fun (nb, ()) ml4 =>
                                    ∃ gu_nb, GuPrefixPres gu gu_nb ∧ ModeStateInitOk gu_nb ∧
                                    (Eq (h2.toBytes.At hp) ⋆ array (t := i32) h.glue_used
                                      gu_nb ⋆ Fr1 ⋆ R) ml4 ∧ (nb = 40#64 ∨ nb = 48#64)) ?_ ?_
                                · rintro _ ⟨nb, ⟨⟩⟩ ml4 ⟨gu_nb, hpre, hok, hm_cur2, hnb⟩
                                  rw [Blocks.get_here]; dsimp only
                                  have _hnb_lo : 40 ≤ nb.toNat := by
                                    rcases hnb with rfl | rfl <;> decide
                                  have _hnb_hi : nb.toNat ≤ 48 := by
                                    rcases hnb with rfl | rfl <;> decide
                                  sym =>
                                    fsteps_nogrp
                                    ftactic => (
                                      refine wp_join_group (ts := [i64]) Pj ?_ ?_
                                      · rintro _ ⟨mask', ⟨⟩⟩ ml5
                                          ⟨fb, fe, sb, se, gu_k, hpre_k, hok_k, hm_cur3⟩
                                        rw [Blocks.get_here]; dsimp only
                                        let h3 :=
                                          ((((h_mid.set_stable nm_v).set_ema_fast_biased
                                            fb).set_ema_fast_exp fe).set_ema_slow_biased
                                            sb).set_ema_slow_exp se
                                        have hgu3 : h3.glue_used = h.glue_used :=
                                          (fullHdr_ema_glue_used h2 fb fe sb se).trans hgu2
                                        have hInv3 : Inv hp h3 Fr1 :=
                                          hSe hp _ Fr1 se (hSb hp _ Fr1 sb
                                            (hFe hp _ Fr1 fe (hFb hp h2 Fr1 fb hInv2)))
                                        sym =>
                                          fsteps_nogrp
                                          ftactic => (
                                            swap_set64 hSet64 h3 hgu3 Fr1 R hInv3 hpre_k hok_k
                                              hm_cur3
                                            rcases hQw with hF | hQ
                                            · exact hF.elim
                                            exact hQ h_mid fb fe sb se _ Fr1 _ hPHdr hInv_mid
                                              hgu_mid hpre_k hok_k hm_cur3)
                                      · intro _ hJoinBody
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => (
                                              refine wp_call_of_spec _ _ ?_
                                              dsimp only [LeanQbe.T.vals, Arg.val]
                                              apply hGet64
                                              refine ⟨h2, _, Fr1, R, hInv2, hok.1, ?_, ?_⟩
                                              · dsimp only [FullHdr.At]; rw [hgu2]
                                                exact hm_cur2
                                              · sym => fsteps_nogrp; ftactic => (
                                                  clear hm_cur2 hm_cur
                                                  rename_i hm_s1
                                                  refine wp_call_of_spec _ _ ?_
                                                  dsimp only [LeanQbe.T.vals, Arg.val]
                                                  apply hGet64
                                                  refine extGet64_of_sep (hFb hp h2 Fr1 _ hInv2)
                                                    hok.1 hm_s1
                                                    ((fullHdr_s1_glue_used _ _).trans hgu2) ?_
                                                  sym => fsteps_nogrp; ftactic => (
                                                    clear hm_s1
                                                    rename_i hm_s2
                                                    refine wp_call_of_spec _ _ ?_
                                                    dsimp only [LeanQbe.T.vals, Arg.val]
                                                    apply hGet64
                                                    refine extGet64_of_sep
                                                      (hFe hp _ Fr1 _ (hFb hp h2 Fr1 _ hInv2))
                                                      hok.1 hm_s2
                                                      ((fullHdr_s2_glue_used _ _ _).trans hgu2) ?_
                                                    sym => fsteps_nogrp; ftactic => (
                                                      clear hm_s2
                                                      rename_i hm_s3
                                                      refine wp_call_of_spec _ _ ?_
                                                      dsimp only [LeanQbe.T.vals, Arg.val]
                                                      apply hGet64
                                                      refine extGet64_of_sep
                                                        (hSb hp _ Fr1 _
                                                          (hFe hp _ Fr1 _ (hFb hp h2 Fr1 _ hInv2)))
                                                        hok.1 hm_s3
                                                        ((fullHdr_s3_glue_used _ _ _ _).trans hgu2)
                                                        ?_
                                                      sym => fsteps_nogrp; ftactic => (
                                                        clear hm_s3
                                                        rename_i hm_s4
                                                        rw [← sep_assoc, ← sep_assoc] at hm_s4
                                                        exact ⟨_, _, _, _, _, hpre, hok, hm_s4⟩)))))
                                          · ftactic => (
                                              clear hm_cur2 hm_cur
                                              let h3_0 :=
                                                ((((h2.set_ema_fast_biased 0#64).set_ema_fast_exp
                                                  emaInitExp).set_ema_slow_biased
                                                  0#64).set_ema_slow_exp emaInitExp)
                                              have hgu3_0 : h3_0.glue_used = h.glue_used :=
                                                (fullHdr_ema_glue_used h2 0#64 emaInitExp 0#64
                                                  emaInitExp).trans hgu2
                                              have hInv3_0 : Inv hp h3_0 Fr1 :=
                                                hSe hp _ Fr1 emaInitExp (hSb hp _ Fr1 0#64
                                                  (hFe hp _ Fr1 emaInitExp
                                                    (hFb hp h2 Fr1 0#64 hInv2)))
                                              rename_i hm_zero
                                              rw [← sep_assoc, ← sep_assoc] at hm_zero
                                              swap_set64 hSet64 h3_0 hgu3_0 Fr1 R hInv3_0 hpre hok
                                                hm_zero
                                              sym =>
                                                fsteps_nogrp
                                                ftactic => swap_set64 hSet64 h3_0 hgu3_0 Fr1 R
                                                  hInv3_0 hpre hok hm_zero
                                                fsteps_nogrp
                                                ftactic => swap_set64 hSet64 h3_0 hgu3_0 Fr1 R
                                                  hInv3_0 hpre hok hm_zero
                                                fsteps_nogrp
                                                ftactic => swap_set64 hSet64 h3_0 hgu3_0 Fr1 R
                                                  hInv3_0 hpre hok hm_zero
                                                fsteps_nogrp
                                                ftactic => exact ⟨_, _, _, _, _,
                                                  hpre, hok, hm_zero⟩))
                                · intro _ hJoinNb
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => exact ⟨_, hpre, hok, hm_cur, Or.inl rfl⟩
                                    · ftactic => exact ⟨_, hpre, hok, hm_cur, Or.inr rfl⟩)
                        · intro _ hJoinOb
                          sym =>
                            fsteps_nogrp
                            · ftactic => (
                                refine ⟨?_, Or.inl rfl⟩
                                rw [sep_assoc, sep_assoc]
                                assumption)
                            · ftactic => (
                                refine ⟨?_, Or.inr rfl⟩
                                rw [sep_assoc, sep_assoc]
                                assumption)))
            · intro _ hJoinNm
              sym =>
                fsteps_nogrp
                · ftactic => (
                    have hne : new_m ≠ 0#64 := by assumption
                    refine ⟨rfl, ?_⟩; simp [nm_v, hne])
                · ftactic => (
                    have heq : new_m = 0#64 := by assumption
                    refine ⟨rfl, ?_⟩; simp [nm_v, heq]))
      · intro _ hJoinOm
        sym =>
          fsteps_nogrp
          · ftactic => (
              have hne : old_m ≠ 0#64 := by assumption
              refine ⟨rfl, ?_⟩; simp [om_v, hne])
          · ftactic => (
              have heq : old_m = 0#64 := by assumption
              refine ⟨rfl, ?_⟩; simp [om_v, heq]))

public theorem kissat_swap_averages_wp (Γ : Env)
    (hInit : Γ.Has "kissat_mode_state_init" modeStateInitSpec)
    (hGet64 : Γ.Has "kissat_ext_get64" extGet64Spec)
    (hSet64 : Γ.Has "kissat_ext_set64" extSet64Spec) :
    ∀ a m Q X, swapAveragesSpec a m Q X →
      Func.wp Γ kissat_swap_averages_body a m Q X := by
  intro (hp, old_m, new_m, ()) m Q X ⟨h, gu, R, hlen, hm, hQ⟩
  have hInitW : Γ.Has "kissat_mode_state_init"
      (modeStateInitSpecWith (fun _ _ Fr => Fr = emp) (fun h0 h1 => h1 = h0)) := by
    rintro ⟨hp', ⟨⟩⟩ m' Q' X' ⟨h0, gu0, Fr0, R0, rfl, hg0, hm0, hk0⟩
    rw [sep_assoc, emp_sep] at hm0
    exact hInit (hp', ()) m' Q' X' ⟨h0, gu0, R0, hg0, hm0, fun gu' m'' hpre hok hm'' =>
      hk0 h0 gu' emp m'' rfl rfl rfl hpre hok (by rw [sep_assoc, emp_sep]; exact hm'')⟩
  have hGetW : Γ.Has "kissat_ext_get64" (extGet64SpecWith (fun _ _ Fr => Fr = emp)) := by
    rintro ⟨hp', idx, ⟨⟩⟩ m' Q' X' ⟨h0, gu0, Fr0, R0, _, hg0, hm0, hk0⟩
    rw [sep_assoc] at hm0
    exact hGet64 (hp', idx, ()) m' Q' X' ⟨h0, gu0, Fr0 ⋆ R0, hg0, hm0, hk0⟩
  have hSetW : Γ.Has "kissat_ext_set64" (extSet64SpecWith (fun _ _ Fr => Fr = emp)) := by
    rintro ⟨hp', idx, val, ⟨⟩⟩ m' Q' X' ⟨h0, gu0, Fr0, R0, _, hg0, hm0, hk0⟩
    rw [sep_assoc] at hm0
    exact hSet64 (hp', idx, val, ()) m' Q' X' ⟨h0, gu0, Fr0 ⋆ R0, hg0, hm0, fun m'' hm'' =>
      hk0 m'' (by rw [sep_assoc]; exact hm'')⟩
  refine kissat_swap_averages_wp_framed (fun h0 h1 => h1 = h0)
    (fun _ _ _ _ rfl => rfl) (fun _ _ _ _ rfl => rfl) (fun _ _ _ _ rfl => rfl)
    (fun _ _ _ _ rfl => rfl) (fun _ _ _ _ rfl => rfl)
    (fun _ h0 _ Fr v w hFr hPHdr _ =>
      ⟨h0, rfl, hFr, rfl, hPHdr ▸ (fullHdr_set_stable_twice h0 v w).symm⟩)
    Γ hInitW hGetW hSetW (hp, old_m, new_m, ()) m Q X ⟨h, gu, emp, R, rfl, hlen, ?_, ?_⟩
  · rw [sep_assoc, emp_sep]; exact hm
  · rintro h_b fb fe sb se gu' Fr' m' _st' _h' rfl rfl _ hpre hok hm'
    rw [sep_assoc, emp_sep] at hm'
    exact hQ fb fe sb se gu' m' hpre hok hm'

end LeanQbe.T.Examples.Kissat.Proofs.Limits
