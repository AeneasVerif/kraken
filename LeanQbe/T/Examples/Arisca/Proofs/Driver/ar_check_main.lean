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
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Parse
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Spec.Driver

/-- Circuit-predicate-parameterized `arisca_check_aig` contract (`P = ariscaCircuitProp` is
definitionally `ariscaCheckAigSpec`). -/
@[expose] public def arCheckAigPredSpec (P : BitVec 32 → Aig → Prop) :
    Spec [i64, i64, i64] [.bool] :=
  fun ⟨cx, art, artLen, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (g : Aig) (aig : List (BitVec 64)) (olit : List (BitVec 32))
      (artBytes : List UInt8) (R : Mem 64 → Prop),
      0 < s.w.toNat ∧ s.w.toNat + s.wlen.toNat < 2 ^ 64 ∧
      s.top.toNat = 776 + 8 * (g.I + 1 + g.ands.length) + 4 * g.outs.length ∧
      s.top.toNat ≤ s.wlen.toNat ∧ s.aig = s.w + 776#64 ∧
      s.olit = s.w + BitVec.ofNat 64 (776 + 8 * (g.I + 1 + g.ands.length)) ∧
      AigArraysRep g aig olit ∧ s.M.toNat = g.M ∧ s.I.toNat = g.I ∧
      s.A.toNat = g.ands.length ∧ s.O.toNat = g.outs.length ∧
      s.rs_n = 0#32 ∧ s.rs_ptop = 0#64 ∧ s.rs_cap = 0#32 ∧ s.rs_pcap = 0#64 ∧
      s.ptop = 0#64 ∧ s.tn = 0#32 ∧ s.qn = 0#32 ∧ s.pc = 0#32 ∧ s.tc = 0#32 ∧ s.cur_nr = 0#32 ∧
      artLen.toNat = artBytes.length ∧ art.toNat + artBytes.length < 2 ^ 64 ∧
      (arCtxMem cx s ⋆ array64 s.aig aig ⋆ array (t := i32) s.olit olit ⋆
        region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆ bytes art artBytes ⋆ R) m ∧
      (∀ (ok : Bool) (m' : Mem 64),
        (ok = true → P (BitVec.ofNat 32 (wordAt artBytes 2)) g) →
        (∃ s' : ArCtxState, (arCtxMem cx s' ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
          bytes art artBytes ⋆ R) m') → Q (ok, ⟨⟩) m')

/-- Circuit-predicate-parameterized `ar_check_main` contract (`P = ariscaCircuitProp` is
definitionally `arCheckMainSpec`). -/
@[expose] public def arCheckMainPredSpec (P : BitVec 32 → Aig → Prop) :
    Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun ⟨cx, aig, aigLen, art, artLen, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (aigBytes artBytes : List UInt8) (R : Mem 64 → Prop),
      0 < s.w.toNat ∧ s.top = 776#64 ∧ 776 ≤ s.wlen.toNat ∧ s.w.toNat + s.wlen.toNat < 2 ^ 64 ∧
      aigLen.toNat = aigBytes.length ∧ artLen.toNat = artBytes.length ∧
      art.toNat + artBytes.length < 2 ^ 64 ∧
      s.rs_n = 0#32 ∧ s.rs_ptop = 0#64 ∧ s.rs_cap = 0#32 ∧ s.rs_pcap = 0#64 ∧
      s.ptop = 0#64 ∧ s.tn = 0#32 ∧ s.qn = 0#32 ∧ s.pc = 0#32 ∧ s.tc = 0#32 ∧ s.cur_nr = 0#32 ∧
      (arCtxMem cx s ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
        bytes aig aigBytes ⋆ bytes art artBytes ⋆ R) m ∧
      (∀ (ok : Bool) (m' : Mem 64),
        (ok = true → ∃ g : Aig, parseAig (toNatBytes aigBytes) = some g ∧
          P (BitVec.ofNat 32 (wordAt artBytes 2)) g) →
        (∃ s' : ArCtxState, (arCtxMem cx s' ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
          bytes aig aigBytes ⋆ bytes art artBytes ⋆ R) m') → Q (ok, ⟨⟩) m')

/-- Circuit-predicate-polymorphic WP soundness for `ar_check_main`. -/
public theorem ar_check_main_gen_wp {P : BitVec 32 → Aig → Prop} (Γ : LeanQbe.T.Env)
    (hParseAig : ∀ xs m Q X, arParseAigSpec xs m Q X →
      Γ "ar_parse_aig" [i64, i64, i64] [.bool] xs m Q X)
    (hCheckAig : ∀ xs m Q X, arCheckAigPredSpec P xs m Q X →
      Γ "arisca_check_aig" [i64, i64, i64] [.bool] xs m Q X) :
    ∀ xs m Q X, arCheckMainPredSpec P xs m Q X → Func.wp Γ ar_check_main_body xs m Q X := by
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
            · ftactic => rw [hs1w, hs1wl] at *; exact ⟨_, by framecalc⟩
          all_goals ftactic => c0_grind

/-- WP soundness for `ar_check_main(cx, aig, aig_len, art, art_len)`. -/
public theorem ar_check_main_wp (Γ : LeanQbe.T.Env)
    (hParseAig : ∀ xs m Q X, arParseAigSpec xs m Q X →
      Γ "ar_parse_aig" [i64, i64, i64] [.bool] xs m Q X)
    (hCheckAig : ∀ xs m Q X, ariscaCheckAigSpec xs m Q X →
      Γ "arisca_check_aig" [i64, i64, i64] [.bool] xs m Q X) :
    ∀ xs m Q X, arCheckMainSpec xs m Q X → Func.wp Γ ar_check_main_body xs m Q X :=
  ar_check_main_gen_wp (P := ariscaCircuitProp) Γ hParseAig hCheckAig

end LeanQbe.T.Examples.Arisca.Proofs.Driver
