/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mode_state_init
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_get64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_set64
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Proof of `kissat_mode_state_init` (`Proofs.Limits.kissat_mode_state_init`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Limits

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Src.Limits
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Limits
open Std.ExtHashMap

private theorem set64_upd {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop}
    {m' : Mem 64} {gu0 gu1 : List (BitVec 32)} {idx val : BitVec 64}
    (hpre : GuPrefixPres gu0 gu1) (hok : ModeStateInitOk gu1)
    (_hm : (Eq (h.At hp) ⋆ array (t := i32) h.glue_used
      (if idx.toNat < 63 then extSet64List gu1 idx.toNat val else gu1) ⋆ R) m')
    (hge : 38 ≤ idx.toNat) (hlt : idx.toNat < 63) :
    GuPrefixPres gu0 (if idx.toNat < 63 then extSet64List gu1 idx.toNat val else gu1) ∧
    ModeStateInitOk (if idx.toNat < 63 then extSet64List gu1 idx.toNat val else gu1) := by
  simp only [hlt, ↓reduceIte]
  exact ⟨guPrefixPres_trans hpre (guPrefixPres_extSet64 (by omega)),
    modeStateInitOk_extSet64_ge38 hok hge⟩

local syntax "call_set64" ident ident ident ident ident ident ident : tactic

macro_rules
  | `(tactic| call_set64 $hSet:ident $h:ident $Fr:ident $R:ident $hInv:ident $hpre:ident
      $hok:ident) =>
    `(tactic|
      (refine wp_call_of_spec _ _ ?_
       dsimp only [LeanQbe.T.vals, Arg.val]
       apply $hSet
       refine ⟨$h, _, $Fr, $R, $hInv, ($hok).1, by rw [sep_assoc]; assumption, ?_⟩
       intro m_n gu_n hm_n
       rw [sep_assoc] at hm_n
       dsimp only [FullHdr.At] at hm_n
       have h_upd := set64_upd $hpre $hok hm_n (by decide) (by decide)
       clear $hpre $hok
       have $hpre := h_upd.1
       have $hok := h_upd.2
       clear h_upd))

public theorem kissat_mode_state_init_wp_framed
    {Inv : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop} (PHdr : FullHdr → FullHdr → Prop)
    (hp_refl : ∀ h, PHdr h h) (Γ : Env)
    (hGet64 : Γ.Has "kissat_ext_get64" (extGet64SpecWith Inv))
    (hSet64 : Γ.Has "kissat_ext_set64" (extSet64SpecWith Inv)) :
    ∀ a m Q X, modeStateInitSpecWith Inv PHdr a m Q X →
      Func.wp Γ kissat_mode_state_init_body a m Q X := by
  intro (hp, ()) m Q X ⟨h, gu, Fr, R, hInv, hlen, hm, hQ⟩
  rw [sep_assoc] at hm
  have hQw : False ∨
      ∀ (gu' : List (BitVec 32)) (m' : Mem 64),
        GuPrefixPres gu gu' → ModeStateInitOk gu' →
        (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆ (Fr ⋆ R)) m' → Q () m' :=
    Or.inr fun gu' m' hpre hok hm' =>
      hQ h gu' Fr m' (hp_refl h) hInv rfl hpre hok (by rw [sep_assoc]; exact hm')
  clear hQ
  unfold Func.wp kissat_mode_state_init_body
  sym =>
    fsteps_nogrp
    ftactic => (
      refine wp_call_of_spec _ _ ?_
      dsimp only [LeanQbe.T.vals, Arg.val]
      apply hGet64
      refine ⟨h, gu, Fr, R, hInv, hlen, by rw [sep_assoc]; exact hm, ?_⟩
      sym =>
        fsteps_nogrp
        · ftactic => (
            rcases hQw with hF | hQ
            · exact hF.elim
            have hmag : extGet64Val gu guMagicIdx = searchMagic := by
              simpa [guMagicIdx, searchMagic] using (by assumption : _)
            exact hQ gu m (guPrefixPres_refl gu) ⟨hlen, hmag⟩ hm)
        · ftactic => (
            refine wp_call_of_spec _ _ ?_
            dsimp only [LeanQbe.T.vals, Arg.val]
            apply hSet64
            refine ⟨h, gu, Fr, R, hInv, hlen, by rw [sep_assoc]; exact hm, ?_⟩
            intro m1 gu1 hm1
            rw [sep_assoc] at hm1
            have hlt36 : (BitVec.toNat (36 : BitVec 64) : Nat) < 63 := by decide
            have hpre : GuPrefixPres gu gu1 := by
              simpa [gu1, hlt36, searchMagic] using guPrefixPres_extSet64 (gu := gu) (idx := 36)
                (val := searchMagic) (by decide)
            have hok : ModeStateInitOk gu1 := by
              simpa [gu1, hlt36, guMagicIdx, searchMagic] using modeStateInitOk_extSet64_self hlen
            sym =>
              fsteps_nogrp
              ftactic => (
                refine wp_join_group (ts := [i64]) (fun (cm, ()) ml => ml = m1 ∧
                  (cm = 0#64 ∨ cm = 1#64)) ?_ ?_
                · rintro _ ⟨cm, ⟨⟩⟩ _ ⟨rfl, _hcm⟩
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    ftactic => call_set64 hSet64 h Fr R hInv hpre hok
                    ftactic => (
                      refine wp_join_group (ts := [])
                        (fun _ ml2 => ∃ gu_j, GuPrefixPres gu gu_j ∧ ModeStateInitOk gu_j ∧
                          (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu_j ⋆ (Fr ⋆ R)) ml2)
                        ?_ ?_
                      · rintro _ ⟨⟩ ml2 ⟨gu_j, hpre, hok, hm_j⟩
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic => call_set64 hSet64 h Fr R hInv hpre hok
                          fsteps_nogrp
                          ftactic => call_set64 hSet64 h Fr R hInv hpre hok
                          fsteps_nogrp
                          ftactic => call_set64 hSet64 h Fr R hInv hpre hok
                          fsteps_nogrp
                          ftactic => call_set64 hSet64 h Fr R hInv hpre hok
                          fsteps_nogrp
                          ftactic => (
                            rcases hQw with hF | hQ
                            · exact hF.elim
                            exact hQ _ _ hpre hok (by assumption))
                      · intro _ hJoinCm
                        sym =>
                          fsteps_nogrp
                          · ftactic => (
                              sym =>
                                fsteps_nogrp
                                ftactic => call_set64 hSet64 h Fr R hInv hpre hok
                                fsteps_nogrp
                                ftactic => call_set64 hSet64 h Fr R hInv hpre hok
                                fsteps_nogrp
                                ftactic => call_set64 hSet64 h Fr R hInv hpre hok
                                fsteps_nogrp
                                ftactic => call_set64 hSet64 h Fr R hInv hpre hok
                                fsteps_nogrp
                                ftactic => call_set64 hSet64 h Fr R hInv hpre hok
                                fsteps_nogrp
                                ftactic => call_set64 hSet64 h Fr R hInv hpre hok
                                fsteps_nogrp
                                ftactic => call_set64 hSet64 h Fr R hInv hpre hok
                                fsteps_nogrp
                                ftactic => call_set64 hSet64 h Fr R hInv hpre hok
                                fsteps_nogrp
                                ftactic => exact ⟨_, hpre, hok, by assumption⟩)
                          · ftactic => (
                              sym =>
                                fsteps_nogrp
                                ftactic => call_set64 hSet64 h Fr R hInv hpre hok
                                fsteps_nogrp
                                ftactic => call_set64 hSet64 h Fr R hInv hpre hok
                                fsteps_nogrp
                                ftactic => call_set64 hSet64 h Fr R hInv hpre hok
                                fsteps_nogrp
                                ftactic => call_set64 hSet64 h Fr R hInv hpre hok
                                fsteps_nogrp
                                ftactic => call_set64 hSet64 h Fr R hInv hpre hok
                                fsteps_nogrp
                                ftactic => call_set64 hSet64 h Fr R hInv hpre hok
                                fsteps_nogrp
                                ftactic => call_set64 hSet64 h Fr R hInv hpre hok
                                fsteps_nogrp
                                ftactic => call_set64 hSet64 h Fr R hInv hpre hok
                                fsteps_nogrp
                                ftactic => exact ⟨_, hpre, hok, by assumption⟩))
                · intro _ hJoinSt
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact ⟨rfl, Or.inr rfl⟩
                    · ftactic => exact ⟨rfl, Or.inl rfl⟩)))

public theorem kissat_mode_state_init_wp (Γ : Env)
    (hGet64 : Γ.Has "kissat_ext_get64" extGet64Spec)
    (hSet64 : Γ.Has "kissat_ext_set64" extSet64Spec) :
    ∀ a m Q X, modeStateInitSpec a m Q X →
      Func.wp Γ kissat_mode_state_init_body a m Q X := by
  intro (hp, ()) m Q X ⟨h, gu, R, hlen, hm, hQ⟩
  have hGet : Γ.Has "kissat_ext_get64" (extGet64SpecWith (fun _ _ Fr => Fr = emp)) := by
    rintro ⟨hp', idx, ⟨⟩⟩ m' Q' X' ⟨h0, gu0, Fr0, R0, _, hg0, hm0, hk0⟩
    rw [sep_assoc] at hm0
    exact hGet64 (hp', idx, ()) m' Q' X' ⟨h0, gu0, Fr0 ⋆ R0, hg0, hm0, hk0⟩
  have hSet : Γ.Has "kissat_ext_set64" (extSet64SpecWith (fun _ _ Fr => Fr = emp)) := by
    rintro ⟨hp', idx, val, ⟨⟩⟩ m' Q' X' ⟨h0, gu0, Fr0, R0, _, hg0, hm0, hk0⟩
    rw [sep_assoc] at hm0
    exact hSet64 (hp', idx, val, ()) m' Q' X' ⟨h0, gu0, Fr0 ⋆ R0, hg0, hm0, fun m'' hm'' =>
      hk0 m'' (by rw [sep_assoc]; exact hm'')⟩
  refine kissat_mode_state_init_wp_framed (fun h0 h1 => h1 = h0) (fun _ => rfl) Γ hGet hSet
    (hp, ()) m Q X ⟨h, gu, emp, R, rfl, hlen, ?_, ?_⟩
  · rw [sep_assoc, emp_sep]; exact hm
  · rintro h' gu' Fr' m' rfl rfl _ hpre hok hm'
    rw [sep_assoc, emp_sep] at hm'
    exact hQ gu' m' hpre hok hm'

end LeanQbe.T.Examples.Kissat.Proofs.Limits
