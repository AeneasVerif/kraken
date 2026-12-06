/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Decide
public import LeanQbe.T.Examples.Kissat.Spec.Decide.kissat_decide
public import LeanQbe.T.Examples.Kissat.Spec.Decide.kissat_decide_core
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_decision_rate_init
public import LeanQbe.T.Examples.Kissat.Proofs.Decide.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Decide.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_decide` (`Proofs.Decide.kissat_decide`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Decide

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Src.Decide
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Decide

private theorem m6ExtInitOk_set_dr {ext : List (BitVec 64)}
    (hi : Config.M6ExtInitOk ext) (v : BitVec 64) :
    Config.M6ExtInitOk (ext.set m6WDrState v) := by
  refine ⟨by rw [List.length_set]; exact hi.1, ?_⟩
  rw [List.getElem?_set_ne (by decide)]
  exact hi.2

private theorem m6ExtW2aPres_refl (ext : List (BitVec 64)) : M6ExtW2aPres ext ext :=
  ⟨rfl, fun _ _ _ => rfl⟩

private theorem m6ExtW2aPres_trans {a b c : List (BitVec 64)}
    (hab : M6ExtW2aPres a b) (hbc : M6ExtW2aPres b c) : M6ExtW2aPres a c :=
  ⟨hbc.1.trans hab.1, fun k hk1 hk2 => (hbc.2 k hk1 hk2).trans (hab.2 k hk1 hk2)⟩

private theorem m6ExtW2aPres_set_dr (ext : List (BitVec 64)) (v : BitVec 64) :
    M6ExtW2aPres ext (ext.set m6WDrState v) :=
  ⟨List.getElem?_set_ne (by decide),
    fun k hk _ => List.getElem?_set_ne (by simp [m6WDrState]; omega)⟩

/-- Abstract framed core contract consumed by `kissat_decide_wp_gen`. -/
@[expose] public def decideCoreGenSpec
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop)
    (HPost : BitVec 64 → BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) :
    Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (F R : Mem 64 → Prop),
      HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ ArrSet h decideArrs vs ⋆ F ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (F' : Mem 64 → Prop) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) → HPost r hp h' vs' F' →
        (Eq (h'.At hp) ⋆ ArrSet h' decideArrs vs' ⋆ F' ⋆ R) m' →
        Q (r, ()) m'

/-- Generic framed `kissat_decision_rate_init` contract parameterized by `W2a`. -/
@[expose] public def dcDrInitSpecGen
    (W2a : List (BitVec 64) → List (BitVec 64) → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (F R : Mem 64 → Prop),
      M6Geom hp ext ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h decideArrs vs ⋆ F ⋆ R) m ∧
      ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' → Config.M6ExtInitOk ext' → (Config.M6ExtInitOk ext → W2a ext ext') →
        HInv hp h vs F →
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h decideArrs vs ⋆ F ⋆ R) m' →
        Q () m'

/-- Abstract framed outer contract parameterized by `W2a`. -/
@[expose] public def decideGenSpecW2a
    (W2a : List (BitVec 64) → List (BitVec 64) → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop)
    (HPost : BitVec 64 → BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) :
    Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (F R : Mem 64 → Prop),
      M6Geom hp ext ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h decideArrs vs ⋆ F ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (F' : Mem 64 → Prop) (m' : Mem 64),
        M6Geom hp ext' → (r = 0#64 ∨ r = 1#64) → HPost r hp h' vs' F' →
        (r = 0#64 → ext' = ext) →
        (r = 1#64 → Config.M6ExtInitOk ext' ∧ (Config.M6ExtInitOk ext → W2a ext ext')) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' decideArrs vs' ⋆ F' ⋆ R) m' →
        Q (r, ()) m'

/-- Abstract framed outer contract established by `kissat_decide_wp_gen`. -/
public abbrev decideGenSpec
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop)
    (HPost : BitVec 64 → BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) :
    Spec [i64] [i64] :=
  decideGenSpecW2a M6ExtW2aPres HInv HPost

/-- Generic framed soundness proof of `kissat_decide` against `decideGenSpecW2a`. -/
public theorem kissat_decide_wp_genW2a
    (W2a : List (BitVec 64) → List (BitVec 64) → Prop)
    (hRefl : ∀ e, W2a e e)
    (hTrans : ∀ {a b c}, W2a a b → W2a b c → W2a a c)
    (hSetDr : ∀ e v, W2a e (e.set m6WDrState v))
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop)
    (HPost : BitVec 64 → BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) (Γ : Env)
    (hCore : Γ.Has "kissat_decide_core" (decideCoreGenSpec HInv HPost))
    (hDrInit : Γ.Has "kissat_decision_rate_init" (dcDrInitSpecGen W2a (HPost 1#64))) :
    ∀ xs m Q X, decideGenSpecW2a W2a HInv HPost xs m Q X →
      Func.wp Γ kissat_decide_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, F, R, hgeom, hInv, hm, hQ⟩
  unfold Func.wp kissat_decide_body
  sym =>
    ftactic => (
      refine wp_call_of_spec _ _ ?_
      dsimp only [LeanQbe.T.vals, Arg.val]
      apply hCore
      refine ⟨h, vs, F, array64 (hp - 2304#64) ext ⋆ R, hInv, by framecalc, ?_⟩
      intro r h' vs' F' m1 hret hpost hm1
      sym =>
        fsteps_nogrp
        · ftactic => (
            have hr0 : r = 0#64 := by assumption
            subst hr0
            exact hQ 0#64 h' ext vs' F' m1 hgeom (.inl rfl) hpost (fun _ => rfl)
              (fun h1 => by simp at h1) (by framecalc))
        · ftactic => (
            have hr_nz : r ≠ 0#64 := by assumption
            have hr1 : r = 1#64 := by
              rcases hret with rfl | rfl <;> first | contradiction | rfl
            subst hr1
            let DrJoinInv : BitVec 64 → Mem 64 → Prop := fun st1 m2 =>
              ∃ ext1 : List (BitVec 64),
                M6Geom hp ext1 ∧ Config.M6ExtInitOk ext1 ∧
                (Config.M6ExtInitOk ext → W2a ext ext1) ∧
                (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
                  ArrSet h' decideArrs vs' ⋆ F' ⋆ R) m2
            have hlen_ext : ext.length = 288 := hgeom.len
            have hcfg_ext : 2304 ≤ hp.toNat := hgeom.cfg
            sym =>
              fsteps_nogrp
              ftactic => (
                refine wp_join_state (ts := [i64]) (fun st1 : BitVec 64 => (st1, ()))
                  DrJoinInv ?_ ?_
                · intro Jdr st1 m2 ⟨ext1, hgeom1, hi1, hpres1, hm2⟩
                  rw [Blocks.get_here]
                  have hlen1 : ext1.length = 288 := hgeom1.len
                  let DrDoneInv : Mem 64 → Prop := fun m3 =>
                    ∃ ext2 : List (BitVec 64),
                      M6Geom hp ext2 ∧ Config.M6ExtInitOk ext2 ∧
                      (Config.M6ExtInitOk ext → W2a ext ext2) ∧
                      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext2 ⋆
                        ArrSet h' decideArrs vs' ⋆ F' ⋆ R) m3
                  sym =>
                    fsteps_nogrp
                    ftactic => (
                      refine wp_join0 DrDoneInv ?_ ?_
                      · intro Jret m3 ⟨ext2, hgeom2, hi2, hpres2, hm3⟩
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic => (
                            exact hQ 1#64 h' ext2 vs' F' m3 hgeom2 (.inr rfl) hpost
                              (fun h0 => by simp at h0) (fun _ => ⟨hi2, hpres2⟩) hm3)
                      · intro Jret hJret
                        sym =>
                          fsteps_nogrp
                          · ftactic => (
                              let nv := (st1 &&& ~~~((1#64 <<< (56 : Nat)) - 1#64)) |||
                                ((st1 &&& ((1#64 <<< (56 : Nat)) - 1#64)) + 1#64)
                              refine ⟨ext1.set m6WDrState nv,
                                ⟨hcfg_ext, by rw [List.length_set]; exact hlen1⟩,
                                m6ExtInitOk_set_dr hi1 nv,
                                fun hinit => hTrans (hpres1 hinit) (hSetDr ext1 nv),
                                ?_⟩
                              dsimp only [nv]
                              rw [show m6WDrState = (1#64 * 8#64).toNat / 8 from by decide]
                              framecalc)
                          · ftactic => exact ⟨ext1, hgeom1, hi1, hpres1, by framecalc⟩)
                · intro Jdr hJdr
                  sym =>
                    fsteps_nogrp
                    ftactic => (
                      refine wp_join0 (fun m2 => m2 = m1) ?_ ?_
                      · intro Js m2 hm2
                        subst m2
                        rw [Blocks.get_here]
                        sym =>
                          ftactic => (
                            refine wp_call_of_spec _ _ ?_
                            dsimp only [LeanQbe.T.vals, Arg.val]
                            apply hDrInit
                            refine ⟨h', ext, vs', F', R, hgeom, hpost, by framecalc, ?_⟩
                            intro ext1 m3 hgeom1 hi1 hpres1 _ hm3
                            have hlen1 : ext1.length = 288 := hgeom1.len
                            sym =>
                              fsteps_nogrp
                              ftactic => exact ⟨ext1, hgeom1, hi1, hpres1, by framecalc⟩)
                      · intro Js hJs
                        sym =>
                          fsteps_nogrp
                          · ftactic => rfl
                          · ftactic => rfl
                          · ftactic => (
                              have hm_eq : ext[0 / 8] = m6ExtMagic := by
                                simpa [m6ExtMagic] using (by assumption : _)
                              have hi0 : Config.M6ExtInitOk ext :=
                                ⟨hlen_ext, by
                                  rw [List.getElem?_eq_getElem (by omega)]
                                  simpa using congrArg some hm_eq⟩
                              exact ⟨ext, hgeom, hi0, fun _ => hRefl ext,
                                by framecalc⟩)))))

/-- Generic framed soundness proof of `kissat_decide` against `decideGenSpec`. -/
public theorem kissat_decide_wp_gen
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop)
    (HPost : BitVec 64 → BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) (Γ : Env)
    (hCore : Γ.Has "kissat_decide_core" (decideCoreGenSpec HInv HPost))
    (hDrInit : Γ.Has "kissat_decision_rate_init" (dcDrInitSpecWith (HPost 1#64))) :
    ∀ xs m Q X, decideGenSpec HInv HPost xs m Q X →
      Func.wp Γ kissat_decide_body xs m Q X :=
  kissat_decide_wp_genW2a M6ExtW2aPres m6ExtW2aPres_refl m6ExtW2aPres_trans m6ExtW2aPres_set_dr
    HInv HPost Γ hCore (by
      rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, F, R, hg, hi, hm, hQ⟩
      exact hDrInit (hp, ()) m Q X ⟨h, ext, vs, F, R, hg, hi, hm, hQ⟩)

/-- Framed soundness proof of `kissat_decide` against `decideSpecWith`. -/
public theorem kissat_decide_wp_framed
    (POut : FullHdr → ArrVals → FullHdr → ArrVals → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) (Γ : Env)
    (hCore : Γ.Has "kissat_decide_core" (decideCoreSpecWith POut HInv))
    (hDrInit : Γ.Has "kissat_decision_rate_init" (dcDrInitSpecWith HInv)) :
    ∀ xs m Q X, decideSpecWith POut HInv xs m Q X →
      Func.wp Γ kissat_decide_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, F, R, hgeom, hb, hlen, hw, hfd, hInv, hm, hQ⟩
  let HPre : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop := fun hp0 h0 vs0 F0' =>
    hp0 = hp ∧ h0 = h ∧ vs0 = vs ∧ HInv hp0 h0 vs0 F0'
  let HPost : BitVec 64 → BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop :=
    fun r hp' h' vs' F' =>
      DecidePostFlex F0 F_cur h h' vs vs' r ∧ POut h vs h' vs' ∧ HInv hp' h' vs' F'
  have hCoreG : Γ.Has "kissat_decide_core" (decideCoreGenSpec HPre HPost) := by
    rintro ⟨hp1, ⟨⟩⟩ m1 Q1 X1 ⟨h1, vs1, F1, R1, ⟨rfl, rfl, rfl, hI1⟩, hm1, hQ1⟩
    exact hCore (hp1, ()) m1 Q1 X1
      ⟨F0, F_cur, h1, vs1, F1, R1, hb, hlen, hw, hfd, hI1, hm1,
        fun r h' vs' F' m' hpst hpout hI' hm' =>
          hQ1 r h' vs' F' m' hpst.ret_cases ⟨hpst, hpout, hI'⟩ hm'⟩
  have hDrG : Γ.Has "kissat_decision_rate_init" (dcDrInitSpecWith (HPost 1#64)) := by
    rintro ⟨hp1, ⟨⟩⟩ m1 Q1 X1 ⟨h1, ext1, vs1, F1, R1, hg1, ⟨hpst, hpout, hI1⟩, hm1, hQ1⟩
    exact hDrInit (hp1, ()) m1 Q1 X1
      ⟨h1, ext1, vs1, F1, R1, hg1, hI1, hm1, fun ext' m' hg' hi' hpres' hI' hm' =>
        hQ1 ext' m' hg' hi' hpres' ⟨hpst, hpout, hI'⟩ hm'⟩
  exact kissat_decide_wp_gen HPre HPost Γ hCoreG hDrG (hp, ()) m Q X
    ⟨h, ext, vs, F, R, hgeom, ⟨rfl, rfl, rfl, hInv⟩, hm,
      fun r h' ext' vs' F' m' hg' _ hpst h0 h1 hm' =>
        hQ r h' ext' vs' F' m' hg' hpst.1 hpst.2.1 h0 h1 hpst.2.2 hm'⟩

/-- Soundness proof of `kissat_decide` against `decideSpec`. -/
public theorem kissat_decide_wp (Γ : Env)
    (hCore : Γ.Has "kissat_decide_core" decideCoreSpec)
    (hDrInit : Γ.Has "kissat_decision_rate_init" decisionRateInitSpec) :
    ∀ xs m Q X, decideSpec xs m Q X → Func.wp Γ kissat_decide_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hgeom, hb, hlen, hw, hfd, hm, hQ⟩
  refine kissat_decide_wp_framed DecideSmallOut (fun _ _ _ F => F = emp) Γ
    (decideCore_of_small hCore) (dcDrInit_of_small hDrInit) (hp, ()) m Q X
    ⟨F0, F_cur, h, ext, vs, emp, R, hgeom, hb, hlen, hw, hfd, rfl, by framecalc,
      fun r h' ext' vs' F' m' hg' hpst ⟨hh', hun', hro', hgu'⟩ h0 h1 hF hm' => by
        subst hF
        exact hQ r h' ext' vs' m' hg'
          ⟨hh', hpst.bounds, hpst.lens_ok, hun', hro', hgu', hpst.witness, hpst.frame_dec_ok,
            hpst.ret_cases,
            fun hz => ⟨(hpst.on_0 hz).2.2.2.2.2.2.2.1, (hpst.on_0 hz).2.2.2.2.2.2.2.2⟩,
            fun ho => ⟨(hpst.on_1 ho).2.2.2.2.2.2.2.1, (hpst.on_1 ho).2.2.2.2.2.2.2.2⟩⟩
          h0 h1 (by framecalc)⟩

end LeanQbe.T.Examples.Kissat.Proofs.Decide
