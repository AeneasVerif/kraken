/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proofs.Full
public import LeanQbe.T.Examples.Arisca.Proofs.CertBridge
import LeanQbe.T.Examples.Arisca.Proofs.Header
import LeanQbe.T.Examples.Arisca.Proofs.Parse
import LeanQbe.T.Examples.Arisca.Proofs.Poly
import LeanQbe.T.Examples.Arisca.Proofs.Driver
import LeanQbe.T.Examples.Arisca.Proofs.Driver.arisca_check_aig
import LeanQbe.T.Examples.Arisca.Proofs.Driver.arisca_check_bytes
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude
import Kraken.Separation

/-!
# Certificate-Opaque Well-Formedness Corollaries for ARiSCA (`Arisca.Proofs.FullWf`)

Strengthens the top-level `arisca_check_aig` / `ar_check_main` / `arisca_check_bytes` contracts
into `ariscaWfEnv` (`ariscaWfEnv_moduleOk : ModuleOk ariscaWfEnv ariscaModule`) so that acceptance
(`ret = 20#64`) certifies not only `ariscaCircuitProp` but also:
- `AigRep.outs_wf`: `∀ j < g.outs.length, g.outs.getD j 0 / 2 ≤ g.M`;
- multiplier dimension bounds (`spec ≠ 2#32 → g.I % 2 = 0 ∧ 2 ≤ g.I ∧ 1 ≤ g.outs.length ∧
  g.outs.length ≤ 128`), ruling out empty-output `BitVec 0` or odd-input vacuity.

Exports arch-agnostic `BenchAbi` certificate-opaque corollaries fixing `wordAt artBytes 2 = 0`
(unsigned multiplier) and `wordAt artBytes 2 = 1` (signed multiplier). Strictly arch-free
(`0` `public section`, `0` `Arisca.Proof.*` imports, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.FullWf

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil
open LeanQbe.T.BenchmarkCertKit Kraken
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Src
open LeanQbe.T.Examples.Arisca.Src.Driver
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Parse
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Build.CertCommon
open LeanQbe.T.Examples.Arisca.Proofs.Parse
open LeanQbe.T.Examples.Arisca.Proofs.Poly
open LeanQbe.T.Examples.Arisca.Proofs.Driver
open LeanQbe.T.Examples.Arisca.Proofs.Full
open LeanQbe.T.Examples.Arisca.Proofs.CertBridge

/-! ## 1. Strengthened Circuit + AIG Well-Formedness Contracts -/

/-- Extra AIG output-literal and multiplier-dimension well-formedness side conditions checked
during `arisca_check_aig` preflight and `ar_parse_art_header_and_tables`. -/
@[expose] public def ariscaExtraWf (spec : BitVec 32) (g : Aig) : Prop :=
  (∀ j < g.outs.length, g.outs.getD j 0 / 2 ≤ g.M) ∧
  (spec ≠ 2#32 → g.I % 2 = 0 ∧ 2 ≤ g.I ∧ 1 ≤ g.outs.length ∧ g.outs.length ≤ 128)

/-- Full circuit correctness plus `AigRep.outs_wf` and non-vacuous multiplier dimensions. -/
@[expose] public def ariscaAigWfProp (spec : BitVec 32) (g : Aig) : Prop :=
  ariscaCircuitProp spec g ∧ ariscaExtraWf spec g

/-- Strengthened `arisca_check_aig` contract carrying `ariscaAigWfProp`. -/
@[expose] public def ariscaCheckAigWfSpec : Spec [i64, i64, i64] [.bool] :=
  fun ⟨cx, art, art_len, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (g : Aig) (aig : List (BitVec 64)) (olit : List (BitVec 32))
      (artBytes : List UInt8) (R : Mem 64 → Prop),
      0 < s.w.toNat ∧
      s.w.toNat + s.wlen.toNat < 2 ^ 64 ∧
      s.top.toNat = 776 + 8 * (g.I + 1 + g.ands.length) + 4 * g.outs.length ∧
      s.top.toNat ≤ s.wlen.toNat ∧
      s.aig = s.w + 776#64 ∧
      s.olit = s.w + BitVec.ofNat 64 (776 + 8 * (g.I + 1 + g.ands.length)) ∧
      AigArraysRep g aig olit ∧
      s.M.toNat = g.M ∧ s.I.toNat = g.I ∧
      s.A.toNat = g.ands.length ∧ s.O.toNat = g.outs.length ∧
      s.rs_n = 0#32 ∧ s.rs_ptop = 0#64 ∧ s.rs_cap = 0#32 ∧ s.rs_pcap = 0#64 ∧
      s.ptop = 0#64 ∧ s.tn = 0#32 ∧ s.qn = 0#32 ∧ s.pc = 0#32 ∧ s.tc = 0#32 ∧
      s.cur_nr = 0#32 ∧
      art_len.toNat = artBytes.length ∧
      art.toNat + artBytes.length < 2 ^ 64 ∧
      (arCtxMem cx s ⋆
        array64 s.aig aig ⋆
        array (t := i32) s.olit olit ⋆
        region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆
        bytes art artBytes ⋆ R) m ∧
      (∀ (ok : Bool) (m' : Mem 64),
        (ok = true → ariscaAigWfProp (BitVec.ofNat 32 (wordAt artBytes 2)) g) →
        (∃ s' : ArCtxState,
          (arCtxMem cx s' ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
            bytes art artBytes ⋆ R) m') →
        Q (ok, ⟨⟩) m')

/-- Strengthened `ar_check_main` contract carrying `ariscaAigWfProp`. -/
@[expose] public def arCheckMainWfSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun ⟨cx, aig, aig_len, art, art_len, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (aigBytes artBytes : List UInt8) (R : Mem 64 → Prop),
      0 < s.w.toNat ∧
      s.top = 776#64 ∧
      776 ≤ s.wlen.toNat ∧
      s.w.toNat + s.wlen.toNat < 2 ^ 64 ∧
      aig_len.toNat = aigBytes.length ∧
      art_len.toNat = artBytes.length ∧
      art.toNat + artBytes.length < 2 ^ 64 ∧
      s.rs_n = 0#32 ∧ s.rs_ptop = 0#64 ∧ s.rs_cap = 0#32 ∧ s.rs_pcap = 0#64 ∧
      s.ptop = 0#64 ∧ s.tn = 0#32 ∧ s.qn = 0#32 ∧ s.pc = 0#32 ∧ s.tc = 0#32 ∧
      s.cur_nr = 0#32 ∧
      (arCtxMem cx s ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
        bytes aig aigBytes ⋆ bytes art artBytes ⋆ R) m ∧
      (∀ (ok : Bool) (m' : Mem 64),
        (ok = true → ∃ g : Aig, parseAig (toNatBytes aigBytes) = some g ∧
          ariscaAigWfProp (BitVec.ofNat 32 (wordAt artBytes 2)) g) →
        (∃ s' : ArCtxState,
          (arCtxMem cx s' ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
            bytes aig aigBytes ⋆ bytes art artBytes ⋆ R) m') →
        Q (ok, ⟨⟩) m')

/-- Strengthened `arisca_check_bytes` contract carrying `ariscaAigWfProp`. -/
@[expose] public def ariscaCheckBytesWfSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨aigPtr, aigLen, artPtr, artLen, workPtr, workLen, ⟨⟩⟩ m Q _ =>
    ∃ (aigBytes artBytes : List UInt8) (R : Mem 64 → Prop),
      aigLen.toNat = aigBytes.length ∧
      artLen.toNat = artBytes.length ∧
      (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆
        region workPtr workLen.toNat ⋆ R) m ∧
      (∀ (ret : BitVec 64) (m' : Mem 64),
        (ret = 20#64 → ∃ g : Aig, parseAig (toNatBytes aigBytes) = some g ∧
          ariscaAigWfProp (BitVec.ofNat 32 (wordAt artBytes 2)) g) →
        (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆
          region workPtr workLen.toNat ⋆ R) m' →
        Q (ret, ⟨⟩) m')

/-! ## 2. Strengthened Driver Proofs (`arisca_check_aig`, `ar_check_main`, `arisca_check_bytes`) -/

private theorem arisca_check_aig_wf_impl (Γ : LeanQbe.T.Env)
    (hParseArt : ∀ xs m Q X, arParseArtHeaderAndTablesSpec xs m Q X →
      Γ "ar_parse_art_header_and_tables" [i64, i64, i64] [.bool] xs m Q X)
    (hSetupDyn : ∀ xs m Q X, arSetupDynamicSpec xs m Q X →
      Γ "ar_setup_dynamic" [i64] [.bool] xs m Q X)
    (hGate : ∀ xs m Q X, arDoGateSpec xs m Q X → Γ "ar_do_gate" [i64] [.bool] xs m Q X)
    (hCone : ∀ xs m Q X, arDoConeSpec xs m Q X → Γ "ar_do_cone" [i64] [.bool] xs m Q X)
    (hBuildSp0 : ∀ xs m Q X, arBuildSp0Spec xs m Q X → Γ "ar_build_sp0" [i64] [.bool] xs m Q X)
    (hNW : ∀ xs m Q X, arNextWordSpec xs m Q X → Γ "ar_next_word" [i64] [.bool, i32] xs m Q X)
    (hBuildR : ∀ xs m Q X, arBuildRSpec xs m Q X → Γ "ar_build_R" [i64, i32] [.bool] xs m Q X)
    (hApply : ∀ xs m Q X, arApplySpec xs m Q X → Γ "ar_apply" [i64, i32] [.bool] xs m Q X)
    (hCneg : ∀ xs m Q X, arCnegSpec xs m Q X →
      Γ "ar_cneg" [i64, i64, i64] [i64, i64] xs m Q X) :
    ∀ xs m Q X, ariscaCheckAigWfSpec xs m Q X →
      Func.wp Γ arisca_check_aig_body xs m Q X := by
  rintro ⟨cx, art, artLen, ⟨⟩⟩ m Q X ⟨s, g, aig, olit, artBytes, R,
    hwPos, hwFit, htop, htle, haig, hol, hAigArr, hM, hI, hA, hO,
    hrsn, hrspt, hrscap, hrspcap, hptop, htn, hqn, hpc, htc, hcnr, hartLen, hartFit, hm, hQ⟩
  by_cases hEx : ariscaExtraWf (BitVec.ofNat 32 (wordAt artBytes 2)) g
  · exact arisca_check_aig_wp Γ hParseArt hSetupDyn hGate hCone hBuildSp0 hNW hBuildR hApply hCneg
      (cx, art, artLen, ()) m Q X
      ⟨s, g, aig, olit, artBytes, R, hwPos, hwFit, htop, htle, haig, hol, hAigArr,
        hM, hI, hA, hO, hrsn, hrspt, hrscap, hrspcap, hptop, htn, hqn, hpc, htc, hcnr,
        hartLen, hartFit, hm, fun ok m' hok hm' => hQ ok m' (fun h => ⟨hok h, hEx⟩) hm'⟩
  · exact aig_check_preflight_parse_fail Γ hParseArt hwPos hwFit htop htle haig hol hAigArr
      hM hI hA hO hrsn hrspt hrscap hrspcap hartLen hartFit hm hEx
      (fun m' hs' => hQ false m' (fun h => by cases h) hs')

private theorem ar_check_main_wf_impl (Γ : LeanQbe.T.Env)
    (hParseAig : ∀ xs m Q X, arParseAigSpec xs m Q X →
      Γ "ar_parse_aig" [i64, i64, i64] [.bool] xs m Q X)
    (hCheckAig : ∀ xs m Q X, ariscaCheckAigWfSpec xs m Q X →
      Γ "arisca_check_aig" [i64, i64, i64] [.bool] xs m Q X) :
    ∀ xs m Q X, arCheckMainWfSpec xs m Q X → Func.wp Γ ar_check_main_body xs m Q X := by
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

private theorem arisca_check_bytes_wf_impl (Γ : LeanQbe.T.Env)
    (hMain : ∀ xs m Q X, arCheckMainWfSpec xs m Q X →
      Γ "ar_check_main" [i64, i64, i64, i64, i64] [.bool] xs m Q X) :
    ∀ xs m Q X, ariscaCheckBytesWfSpec xs m Q X →
      Func.wp Γ arisca_check_bytes_body xs m Q X := by
  rintro ⟨aigPtr, aigLen, artPtr, artLen, workPtr, workLen, ⟨⟩⟩ m Q X
    ⟨aigBytes, artBytes, R, haigLen, hartLen, hm, hQ⟩
  exact arisca_check_bytes_gen_wp Γ
    (fun _ _ _ _ _ _ _ _ s aigB artB Rf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
      h17 hmF hQF =>
      hMain _ _ _ _ ⟨s, aigB, artB, Rf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
        h14, h15, h16, h17, hmF, hQF⟩)
    haigLen hartLen hm (fun ret m' _ h20 hm' => hQ ret m' h20 hm')

/-! ## 3. Strengthened Closed Environment `ariscaWfEnv` & `ModuleOk` -/

/-- Driver rows with top 3 entries upgraded to carry `ariscaAigWfProp`. -/
@[expose] public def ariscaDriverWfSpecs : List SpecEntry :=
  Spec.Driver.specs.take 11 ++
  [ ⟨"arisca_check_aig", [i64, i64, i64], [.bool], ariscaCheckAigWfSpec, true⟩
  , ⟨"ar_check_main", [i64, i64, i64, i64, i64], [.bool], arCheckMainWfSpec, true⟩
  , ⟨"arisca_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], ariscaCheckBytesWfSpec, true⟩ ]

/-- Closed `45`-row specification table for `ariscaModule` carrying `ariscaAigWfProp`. -/
@[expose] public def ariscaWfSpecTable : List SpecEntry :=
  Spec.Header.specs ++ Spec.Parse.specs ++ Spec.Poly.specs ++ ariscaDriverWfSpecs

/-- Closed `Env` for `ariscaModule` with `AigRep.outs_wf` and multiplier dimension bounds. -/
@[expose] public def ariscaWfEnv : T.Env := T.Env.ofTable ariscaWfSpecTable

private theorem ariscaWfSpecTable_nodup : (ariscaWfSpecTable.map SpecEntry.name).Nodup := by
  have h : ariscaWfSpecTable.map SpecEntry.name = ariscaSpecTable.map SpecEntry.name := rfl
  rw [h]; exact ariscaSpecTable_nodup

private theorem ariscaWfSpecTable_noExit : ∀ e ∈ ariscaWfSpecTable, e.noExit = true := by
  intro e he
  simp only [ariscaWfSpecTable, ariscaDriverWfSpecs, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with (((h | h) | h) | (h | rfl | rfl | rfl))
  · exact List.all_eq_true.mp Spec.Header.specs_noExit e h
  · exact List.all_eq_true.mp Spec.Parse.specs_noExit e h
  · exact List.all_eq_true.mp Spec.Poly.specs_noExit e h
  · exact List.all_eq_true.mp Spec.Driver.specs_noExit e (List.mem_of_mem_take h)
  · rfl
  · rfl
  · rfl

/-- Every function in `ariscaModule` ignores exit continuations in `ariscaWfEnv`. -/
private theorem ariscaWfEnv_inlNoExit : ∀ g ∈ ariscaModule.fns, InlNoExit ariscaWfEnv g :=
  fun g _ => T.Env.ofTable_noExit ariscaWfSpecTable_noExit g.name g.as g.rs

private theorem ariscaWfEnv_sat_self : ariscaWfEnv.Sat ariscaWfSpecTable :=
  T.Env.Sat.ofTable_self ariscaWfSpecTable_nodup

private theorem ariscaWfEnv_sat_driver_weak : ariscaWfEnv.Sat Spec.Driver.specs := by
  intro e he xs m Q X hspec
  have hdrv : ariscaWfEnv.Sat ariscaDriverWfSpecs := Env.Sat.right ariscaWfEnv_sat_self
  simp only [Spec.Driver.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact hdrv _ (by simp [ariscaDriverWfSpecs, Spec.Driver.specs]) xs m Q X hspec
  · exact hdrv _ (by simp [ariscaDriverWfSpecs, Spec.Driver.specs]) xs m Q X hspec
  · exact hdrv _ (by simp [ariscaDriverWfSpecs, Spec.Driver.specs]) xs m Q X hspec
  · exact hdrv _ (by simp [ariscaDriverWfSpecs, Spec.Driver.specs]) xs m Q X hspec
  · exact hdrv _ (by simp [ariscaDriverWfSpecs, Spec.Driver.specs]) xs m Q X hspec
  · exact hdrv _ (by simp [ariscaDriverWfSpecs, Spec.Driver.specs]) xs m Q X hspec
  · exact hdrv _ (by simp [ariscaDriverWfSpecs, Spec.Driver.specs]) xs m Q X hspec
  · exact hdrv _ (by simp [ariscaDriverWfSpecs, Spec.Driver.specs]) xs m Q X hspec
  · exact hdrv _ (by simp [ariscaDriverWfSpecs, Spec.Driver.specs]) xs m Q X hspec
  · exact hdrv _ (by simp [ariscaDriverWfSpecs, Spec.Driver.specs]) xs m Q X hspec
  · exact hdrv _ (by simp [ariscaDriverWfSpecs, Spec.Driver.specs]) xs m Q X hspec
  · rcases xs with ⟨cx, art, artLen, ⟨⟩⟩
    rcases hspec with ⟨s, g, aig, olit, artBytes, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, hQ⟩
    exact hdrv ⟨"arisca_check_aig", [i64, i64, i64], [.bool], ariscaCheckAigWfSpec, true⟩
      (by simp [ariscaDriverWfSpecs]) _ _ _ _
      ⟨s, g, aig, olit, artBytes, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
        h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, fun ok m' hok hm' =>
          hQ ok m' (fun h => (hok h).1) hm'⟩
  · rcases xs with ⟨cx, aig, aigLen, art, artLen, ⟨⟩⟩
    rcases hspec with ⟨s, aigBytes, artBytes, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      h12, h13, h14, h15, h16, h17, h18, hQ⟩
    exact hdrv ⟨"ar_check_main", [i64, i64, i64, i64, i64], [.bool], arCheckMainWfSpec, true⟩
      (by simp [ariscaDriverWfSpecs]) _ _ _ _
      ⟨s, aigBytes, artBytes, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
        h15, h16, h17, h18, fun ok m' hok hm' =>
          hQ ok m' (fun h => let ⟨g, hp, hwf⟩ := hok h; ⟨g, hp, hwf.1⟩) hm'⟩
  · rcases xs with ⟨aigPtr, aigLen, artPtr, artLen, workPtr, workLen, ⟨⟩⟩
    rcases hspec with ⟨aigBytes, artBytes, R, h1, h2, h3, hQ⟩
    exact hdrv ⟨"arisca_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      ariscaCheckBytesWfSpec, true⟩ (by simp [ariscaDriverWfSpecs]) _ _ _ _
      ⟨aigBytes, artBytes, R, h1, h2, h3, fun ret m' h20 hm' =>
        hQ ret m' (fun h => let ⟨g, hp, hwf⟩ := h20 h; ⟨g, hp, hwf.1⟩) hm'⟩

/-- Closed `ModuleOk` for `ariscaModule` against the strengthened `ariscaWfEnv`. -/
private theorem ariscaWfEnv_moduleOk : ModuleOk ariscaWfEnv ariscaModule := by
  have h012 := Env.Sat.left ariscaWfEnv_sat_self
  have h01 := Env.Sat.left h012
  have hHdr := Env.Sat.left h01
  have hPrs := Env.Sat.right h01
  have hPly := Env.Sat.right h012
  have hDrvWf := Env.Sat.right ariscaWfEnv_sat_self
  have hH := Proofs.Header.cert ariscaWfEnv (Env.Sat.nil ariscaWfEnv) hHdr
  have hP := Proofs.Parse.cert ariscaWfEnv hHdr hPrs
  have hPo := Proofs.Poly.cert ariscaWfEnv hHdr hPly
  have hDWeak := Proofs.Driver.cert ariscaWfEnv h012 ariscaWfEnv_sat_driver_weak
  have hParseAig := Spec.Parse.has_ar_parse_aig hPrs
  have hParseArt := Spec.Parse.has_ar_parse_art_header_and_tables hPrs
  have hNW := Spec.Header.has_ar_next_word hHdr
  have hCneg := Spec.Header.has_ar_cneg hHdr
  have hBuildSp0 := Spec.Poly.has_ar_build_sp0 hPly
  have hBuildR := Spec.Poly.has_ar_build_R hPly
  have hApply := Spec.Poly.has_ar_apply hPly
  have hSetupDyn := Spec.Driver.has_ar_setup_dynamic ariscaWfEnv_sat_driver_weak
  have hGate := Spec.Driver.has_ar_do_gate ariscaWfEnv_sat_driver_weak
  have hCone := Spec.Driver.has_ar_do_cone ariscaWfEnv_sat_driver_weak
  have hCheckAigWf : ariscaWfEnv.Has "arisca_check_aig" ariscaCheckAigWfSpec :=
    fun xs m Q X h => hDrvWf ⟨"arisca_check_aig", [i64, i64, i64], [.bool],
      ariscaCheckAigWfSpec, true⟩ (by simp [ariscaDriverWfSpecs]) xs m Q X h
  have hCheckMainWf : ariscaWfEnv.Has "ar_check_main" arCheckMainWfSpec :=
    fun xs m Q X h => hDrvWf ⟨"ar_check_main", [i64, i64, i64, i64, i64], [.bool],
      arCheckMainWfSpec, true⟩ (by simp [ariscaDriverWfSpecs]) xs m Q X h
  have hDWf : TableImpl ariscaWfEnv Src.Driver.fns ariscaDriverWfSpecs := by
    simp only [TableImpl, Src.Driver.fns, Src.Driver.arisca_driver_fns,
      ariscaDriverWfSpecs, Spec.Driver.specs] at hDWeak ⊢
    rcases hDWeak with ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, _⟩
    exact ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10,
      SpecEntry.Impl.of (arisca_check_aig_wf_impl ariscaWfEnv hParseArt hSetupDyn hGate hCone
        hBuildSp0 hNW hBuildR hApply hCneg),
      SpecEntry.Impl.of (ar_check_main_wf_impl ariscaWfEnv hParseAig hCheckAigWf),
      SpecEntry.Impl.of (arisca_check_bytes_wf_impl ariscaWfEnv hCheckMainWf),
      trivial⟩
  have hHP := TableImpl.append_sigs hH Proofs.Header.specs_sigs hP
  have hHPPo := TableImpl.append_sigs hHP
    (by simp [List.map_append, Proofs.Header.specs_sigs, Proofs.Parse.specs_sigs]) hPo
  have hAll := TableImpl.append_sigs hHPPo
    (by simp [List.map_append, Proofs.Header.specs_sigs, Proofs.Parse.specs_sigs,
      Proofs.Poly.specs_sigs]) hDWf
  have hImpl : TableImpl ariscaWfEnv ariscaModule.fns ariscaWfSpecTable := by
    simpa only [ariscaModule_fns, ariscaFns, ariscaWfSpecTable] using hAll
  exact Module.moduleOk_of_checkAcyclic ariscaModule_checkAcyclic ariscaModule_wf
    (Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclic ariscaModule_checkAcyclic) hImpl)

private theorem ariscaWfEnv_check_bytes :
    ∀ xs m Q X, ariscaCheckBytesWfSpec xs m Q X →
      ariscaWfEnv "arisca_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X :=
  fun xs m Q X h =>
    T.Env.ofTable_of_mem
      (e := ⟨"arisca_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
        ariscaCheckBytesWfSpec, true⟩)
      (by simp [ariscaWfSpecTable, ariscaDriverWfSpecs])
      ariscaWfSpecTable_nodup h

/-! ## 4. Certificate-Opaque Multiplier `BenchAbi` Corollaries (`spec = 0`, `spec = 1`) -/

section AbiWf

variable (A : BenchAbi) [PostPairOk A.T]

/-- Strengthened end-to-end `BenchAbi` theorem carrying `ariscaAigWfProp` (`AigRep.outs_wf` +
multiplier dimension bounds). -/
private theorem arisca_check_bytes_wf_abi
    (cert : LinkedCert A.T A.L A.lt A.hcl ariscaModule [] [] 0 2048)
    (hleg : LegalSigAll A.lt ariscaModule.fns)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (aig_ptr aig_len art_ptr art_len work_ptr work_len : BitVec 64)
    (aigBytes artBytes : List UInt8)
    (haig : aig_len.toNat = aigBytes.length)
    (hart : art_len.toNat = artBytes.length)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (h0 : A.argAt 0 s = aig_ptr) (h1 : A.argAt 1 s = aig_len)
    (h2 : A.argAt 2 s = art_ptr) (h3 : A.argAt 3 s = art_len)
    (h4 : A.argAt 4 s = work_ptr) (h5 : A.argAt 5 s = work_len)
    (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆
      (bytes aig_ptr aigBytes ⋆ bytes art_ptr artBytes ⋆ region work_ptr work_len.toNat) ⋆
      A.entryFrame s ra (cert.bound "arisca_check_bytes") ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        (A.retGpr (A.T.mach.data st) = 20#64 →
          ∃ g : Aig,
            parseAig (toNatBytes aigBytes) = some g ∧
            ariscaAigWfProp (BitVec.ofNat 32 (wordAt artBytes 2)) g) ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.T.mach.mem (A.T.mach.data st) =⋆
          (bytes aig_ptr aigBytes ⋆ bytes art_ptr artBytes ⋆ region work_ptr work_len.toNat) ⋆
          A.exitFrame s (cert.bound "arisca_check_bytes") ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "arisca_check_bytes")) := by
  obtain ⟨m, hm, hmEq⟩ := sep_extract_eq hmem
  have hspec : ariscaWfEnv "arisca_check_bytes" [i64, i64, i64, i64, i64, i64] [i64]
      (aig_ptr, aig_len, art_ptr, art_len, work_ptr, work_len, ()) m
      (fun r m' =>
        (r.1 = 20#64 →
          ∃ g : Aig,
            parseAig (toNatBytes aigBytes) = some g ∧
            ariscaAigWfProp (BitVec.ofNat 32 (wordAt artBytes 2)) g) ∧
        (bytes aig_ptr aigBytes ⋆ bytes art_ptr artBytes ⋆
          region work_ptr work_len.toNat) m')
      (fun _ _ _ _ => False) :=
    ariscaWfEnv_check_bytes _ _ _ _
      ⟨aigBytes, artBytes, emp, haig, hart, by rwa [sep_emp],
        fun _ _ h20 hm' => ⟨h20, by rwa [sep_emp] at hm'⟩⟩
  refine eventually_weaken _ _ _ _ ?_
    (arisca_entry_eventually_of_moduleOk_abi A cert hleg hh ariscaWfEnv ariscaWfEnv_moduleOk
      ariscaWfEnv_inlNoExit k₀ hc hu aig_ptr aig_len art_ptr art_len work_ptr work_len
      hspec s ra R h0 h1 h2 h3 h4 h5 hsp hmEq)
  rintro st ⟨hpc, hcs, hsp', m', ⟨h20, hm'⟩, hdmem⟩
  exact ⟨hpc, h20, hcs, hsp', sep_mono (fun _ => sep_mono (fun _ e => e ▸ hm')) hdmem⟩

/-- Certificate-opaque unsigned-multiplier corollary (`wordAt artBytes 2 = 0`): acceptance
(`ret = 20#64`) certifies `AigRep.outs_wf`, non-vacuous dimensions (`g.I % 2 = 0 ∧ 2 ≤ g.I ∧
1 ≤ g.outs.length ∧ g.outs.length ≤ 128`), and exact unsigned multiplication modulo `2^|O|`. -/
public theorem arisca_check_bytes_unsigned_mul_abi
    (cert : LinkedCert A.T A.L A.lt A.hcl ariscaModule [] [] 0 2048)
    (hleg : LegalSigAll A.lt ariscaModule.fns)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (aig_ptr aig_len art_ptr art_len work_ptr work_len : BitVec 64)
    (aigBytes artBytes : List UInt8)
    (haig : aig_len.toNat = aigBytes.length)
    (hart : art_len.toNat = artBytes.length)
    (hspec : wordAt artBytes 2 = 0)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (h0 : A.argAt 0 s = aig_ptr) (h1 : A.argAt 1 s = aig_len)
    (h2 : A.argAt 2 s = art_ptr) (h3 : A.argAt 3 s = art_len)
    (h4 : A.argAt 4 s = work_ptr) (h5 : A.argAt 5 s = work_len)
    (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆
      (bytes aig_ptr aigBytes ⋆ bytes art_ptr artBytes ⋆ region work_ptr work_len.toNat) ⋆
      A.entryFrame s ra (cert.bound "arisca_check_bytes") ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        (A.retGpr (A.T.mach.data st) = 20#64 →
          ∃ g : Aig,
            parseAig (toNatBytes aigBytes) = some g ∧
            (∀ j < g.outs.length, g.outs.getD j 0 / 2 ≤ g.M) ∧
            g.I % 2 = 0 ∧ 2 ≤ g.I ∧ 1 ≤ g.outs.length ∧ g.outs.length ≤ 128 ∧
            ∀ ρ : Nat → Bool,
              BitVec.ofNat g.outs.length (outWord g ρ) =
                BitVec.ofInt g.outs.length (inWord false (g.I / 2) ρ 0) *
                  BitVec.ofInt g.outs.length (inWord false (g.I / 2) ρ (g.I / 2))))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "arisca_check_bytes")) := by
  refine eventually_weaken _ _ _ _ ?_
    (arisca_check_bytes_wf_abi A cert hleg hh k₀ hc hu aig_ptr aig_len art_ptr art_len
      work_ptr work_len aigBytes artBytes haig hart s ra R h0 h1 h2 h3 h4 h5 hsp hmem)
  rintro st ⟨hpc, h20, _⟩
  refine ⟨hpc, fun hret => ?_⟩
  obtain ⟨g, hp, hcirc, houts, hdim⟩ := h20 hret
  rw [hspec] at hcirc hdim
  have hne2 : (BitVec.ofNat 32 0 : BitVec 32) ≠ 2#32 := by decide
  obtain ⟨hie, hi2, ho1, ho128⟩ := hdim hne2
  simp only [ariscaCircuitProp, hne2, ↓reduceIte] at hcirc
  exact ⟨g, hp, houts, hie, hi2, ho1, ho128, by simpa using hcirc.2⟩

/-- Certificate-opaque signed-multiplier corollary (`wordAt artBytes 2 = 1`): acceptance
(`ret = 20#64`) certifies `AigRep.outs_wf`, non-vacuous dimensions (`g.I % 2 = 0 ∧ 2 ≤ g.I ∧
1 ≤ g.outs.length ∧ g.outs.length ≤ 128`), and exact signed multiplication modulo `2^|O|`. -/
public theorem arisca_check_bytes_signed_mul_abi
    (cert : LinkedCert A.T A.L A.lt A.hcl ariscaModule [] [] 0 2048)
    (hleg : LegalSigAll A.lt ariscaModule.fns)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (aig_ptr aig_len art_ptr art_len work_ptr work_len : BitVec 64)
    (aigBytes artBytes : List UInt8)
    (haig : aig_len.toNat = aigBytes.length)
    (hart : art_len.toNat = artBytes.length)
    (hspec : wordAt artBytes 2 = 1)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (h0 : A.argAt 0 s = aig_ptr) (h1 : A.argAt 1 s = aig_len)
    (h2 : A.argAt 2 s = art_ptr) (h3 : A.argAt 3 s = art_len)
    (h4 : A.argAt 4 s = work_ptr) (h5 : A.argAt 5 s = work_len)
    (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆
      (bytes aig_ptr aigBytes ⋆ bytes art_ptr artBytes ⋆ region work_ptr work_len.toNat) ⋆
      A.entryFrame s ra (cert.bound "arisca_check_bytes") ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        (A.retGpr (A.T.mach.data st) = 20#64 →
          ∃ g : Aig,
            parseAig (toNatBytes aigBytes) = some g ∧
            (∀ j < g.outs.length, g.outs.getD j 0 / 2 ≤ g.M) ∧
            g.I % 2 = 0 ∧ 2 ≤ g.I ∧ 1 ≤ g.outs.length ∧ g.outs.length ≤ 128 ∧
            ∀ ρ : Nat → Bool,
              BitVec.ofNat g.outs.length (outWord g ρ) =
                BitVec.ofInt g.outs.length (inWord true (g.I / 2) ρ 0) *
                  BitVec.ofInt g.outs.length (inWord true (g.I / 2) ρ (g.I / 2))))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "arisca_check_bytes")) := by
  refine eventually_weaken _ _ _ _ ?_
    (arisca_check_bytes_wf_abi A cert hleg hh k₀ hc hu aig_ptr aig_len art_ptr art_len
      work_ptr work_len aigBytes artBytes haig hart s ra R h0 h1 h2 h3 h4 h5 hsp hmem)
  rintro st ⟨hpc, h20, _⟩
  refine ⟨hpc, fun hret => ?_⟩
  obtain ⟨g, hp, hcirc, houts, hdim⟩ := h20 hret
  rw [hspec] at hcirc hdim
  have hne2 : (BitVec.ofNat 32 1 : BitVec 32) ≠ 2#32 := by decide
  obtain ⟨hie, hi2, ho1, ho128⟩ := hdim hne2
  simp only [ariscaCircuitProp, hne2, ↓reduceIte] at hcirc
  exact ⟨g, hp, houts, hie, hi2, ho1, ho128, by simpa using hcirc.2⟩

end AbiWf

end LeanQbe.T.Examples.Arisca.Proofs.FullWf
