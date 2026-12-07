/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Src.Driver
public import LeanQbe.T.Examples.Arisca.Spec.Parse.ar_parse_aig
public import LeanQbe.T.Examples.Arisca.Spec.Driver.arisca_check_aig
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_check_main
import LeanQbe.T.Examples.Arisca.Spec.Sem
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import Kraken.Separation

/-!
# WP Soundness Proof for `ar_check_main` (`Arisca.Proofs.Driver.ar_check_main`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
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
  ar_hstraight
  apply wp_call_of_spec
  refine hParseAig (cx, aig, aigLen, ()) _ _ _ ⟨s, aigBytes, bytes art artBytes ⋆ R,
    hwPos, htop, hwlenGe, hwFit, haigLen, by framecalc using hm,
    fun okA m1 hA => ?_⟩
  rcases hA with ⟨rfl, s', hs'w, hs'wl, _, _, _, _, _, _, _, hm1⟩ |
    ⟨rfl, g, aigArr, olit, s1, hParseG, hAig, _, hs1w, hs1wl, _, _, _,
      hs1rsn, hs1rspt, hs1rscap, hs1rspcap, hs1ptop, hs1tn, hs1qn, hs1pc, hs1tc, hs1cnr,
      hs1M, hs1I, hs1A, hs1O, hs1aig, hs1ol, hs1top, hs1tlen, hm1⟩
  · refine FC.Head.head_wp_jnz rfl (fun h => by cases h) (fun _ => ?_)
    ar_hstraight
    exact hQ false m1 (fun h => by cases h) ⟨s', by framecalc using hm1⟩
  · refine FC.Head.head_wp_jnz rfl (fun _ => ?_) (fun h => by cases h)
    ar_hstraight
    have hm1' : (arCtxMem cx s1 ⋆ array64 s1.aig aigArr ⋆
        array (t := i32) s1.olit olit ⋆ region (s1.w + s1.top) (s1.wlen.toNat - s1.top.toNat) ⋆
        bytes art artBytes ⋆ (bytes aig aigBytes ⋆ R)) m1 := by
      framecalc using hm1
    have hAigArr : AigArraysRep g aigArr olit :=
      ⟨hAig.aig_len, hAig.olit_len, hAig.ands_eq, hAig.olit_eq⟩
    apply wp_call_of_spec
    refine hCheckAig (cx, art, artLen, ()) _ _ _ ⟨s1, g, aigArr, olit, artBytes,
      bytes aig aigBytes ⋆ R,
      hs1w ▸ hwPos, hs1w ▸ hs1wl ▸ hwFit, hs1top, hs1tlen,
      hs1w ▸ hs1aig, hs1w ▸ hs1ol, hAigArr,
      hs1M, hs1I, hs1A, hs1O,
      hs1rsn.trans hrsn, hs1rspt.trans hrspt, hs1rscap.trans hrscap, hs1rspcap.trans hrspcap,
      hs1ptop.trans hptop, hs1tn.trans htn, hs1qn.trans hqn, hs1pc.trans hpc, hs1tc.trans htc,
      hs1cnr.trans hcnr, hartLen, hartFit, hm1', fun okC m2 hokC ⟨s', hm2⟩ => ?_⟩
    ar_hstraight
    rw [hs1w, hs1wl] at hm2
    exact hQ okC m2 (fun hok => ⟨g, hParseG, hokC hok⟩) ⟨s', by framecalc using hm2⟩

end LeanQbe.T.Examples.Arisca.Proofs.Driver
