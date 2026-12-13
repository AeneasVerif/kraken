/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Src.Driver
public import LeanQbe.T.Examples.Arisca.Spec.Parse.ar_parse_aig
public import LeanQbe.T.Examples.Arisca.Spec.Driver.arisca_check_aig
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_check_main
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `ar_check_main` (`Arisca.Proofs.Driver.ar_check_main`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Src.Driver
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Parse
open LeanQbe.T.Examples.Arisca.Spec.Driver

/-- WP soundness for `ar_check_main(cx, aig, aig_len, art, art_len)`. -/
public theorem ar_check_main_wp (Γ : LeanQbe.T.Env)
    (hParseAig : ∀ xs m Q X, arParseAigSpec xs m Q X →
      Γ "ar_parse_aig" [i64, i64, i64] [.bool] xs m Q X)
    (hCheckAig : ∀ xs m Q X, ariscaCheckAigSpec xs m Q X →
      Γ "arisca_check_aig" [i64, i64, i64] [.bool] xs m Q X) :
    ∀ xs m Q X, arCheckMainSpec xs m Q X → Func.wp Γ ar_check_main_body xs m Q X := by
  rintro ⟨cx, aig, aigLen, art, artLen, ⟨⟩⟩ m Q X ⟨s, aigBytes, artBytes, R,
    hwPos, htop, hwlenGe, hwFit, haigLen, hartLen, hartFit,
    hrsn, hrspt, hrscap, hrspcap, hptop, htn, hqn, hpc, htc, hcnr, hm, hQ⟩
  sym =>
    fsteps
    fcall hParseAig
    ftactic =>
      rename_i okA m1 hA
      rcases hA with ⟨rfl, s', _, _, _, _, _, _, _, _, _, hm1⟩ |
        ⟨rfl, g, aigArr, olit, s1, hParseG, hAig, _, hs1w, hs1wl, _, _, _,
          hs1rsn, hs1rspt, hs1rscap, hs1rspcap, hs1ptop, hs1tn, hs1qn, hs1pc, hs1tc, hs1cnr,
          hs1M, hs1I, hs1A, hs1O, hs1aig, hs1ol, hs1top, hs1tlen, hm1⟩
      · sym =>
          fsteps
          · ftactic => intro h; cases h
          · ftactic => exact ⟨s', by framecalc using hm1⟩
      · have hAigArr : AigArraysRep g aigArr olit :=
          ⟨hAig.aig_len, hAig.olit_len, hAig.ands_eq, hAig.olit_eq⟩
        sym =>
          fsteps
          fcall hCheckAig
          · fsteps
            · ftactic => c0_grind
            · ftactic =>
                rw [hs1w, hs1wl] at *
                exact ⟨_, by framecalc⟩
          all_goals ftactic => c0_grind

end LeanQbe.T.Examples.Arisca.Proofs.Driver
