/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.ModuleLink
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Cec.Witness.Src.Module
public import LeanQbe.T.Examples.Cec.Witness.Spec.Core
public import LeanQbe.T.Examples.Cec.Witness.Spec.Stages
public import LeanQbe.T.Examples.Cec.Witness.Proofs.Model
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Header
public import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.Header
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Header
import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Parse19
import LeanQbe.T.Examples.Cec.Witness.Proofs.Common
import LeanQbe.T.Examples.Cec.Witness.Proofs.InitLayout
import LeanQbe.T.Examples.Cec.Witness.Proofs.LoadAig
import LeanQbe.T.Examples.Cec.Witness.Proofs.Check
import LeanQbe.T.Examples.Cec.Witness.Proofs.RunFrames

/-!
# End-to-End Standalone Witness Checker Composition (`Cec/Witness/Proofs/Full.lean`)

Proves:
- `aig_check_witness_wp`: FrameCalc V2 WP soundness for `aig_check_witness` against
  `aigCheckWitnessSpec`.
- `aigWitnessSpecs` & `aigWitnessEnv`: canonical `23`-row specification table matching
  `aigWitnessModule.fns` 1-to-1 (`externs := []`, `exits := []`).
- `aigWitness_moduleOk : ModuleOk aigWitnessEnv aigWitnessModule`: closed module soundness.
- `aig_check_witness_sound`: top-level IR WP soundness (`10#64` ⇒ valid parsed AIGER 1.9 +
  `parseWitness19` + `WitnessHits` + `g.BadReachableAt w.prop t`, `0#64` ⇒ reject; `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.Witness.Proofs.Full

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.Parse19
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs
open LeanQbe.T.Examples.Cec.Witness.Src.ParseAig
open LeanQbe.T.Examples.Cec.Witness.Src.Check
open LeanQbe.T.Examples.Cec.Witness.Src.Module
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.Witness.Proofs

/-! ## 1. Arena Packing & Collapse Helpers -/

private def wcFullPads (s : WcCtxState) : Mem 64 → Prop :=
  let szLnxt := align8Nat (4 * s.L.toNat)
  let szLrst := align8Nat s.L.toNat
  let szBad  := align8Nat (4 * s.n_bad.toNat)
  let szCons := align8Nat (4 * s.C.toNat)
  let szVal  := align8Nat (s.M.toNat + 1)
  let szSt   := align8Nat s.L.toNat
  let need   := wcNeedBytes s
  region (s.lnxt + BitVec.ofNat 64 (4 * s.L.toNat)) (szLnxt - 4 * s.L.toNat) ⋆
  region (s.lrst + BitVec.ofNat 64 s.L.toNat) (szLrst - s.L.toNat) ⋆
  region (s.bad + BitVec.ofNat 64 (4 * s.n_bad.toNat)) (szBad - 4 * s.n_bad.toNat) ⋆
  region (s.cons + BitVec.ofNat 64 (4 * s.C.toNat)) (szCons - 4 * s.C.toNat) ⋆
  region (s.val + BitVec.ofNat 64 (s.M.toNat + 1)) (szVal - (s.M.toNat + 1)) ⋆
  region (s.state + BitVec.ofNat 64 s.L.toNat) (szSt - s.L.toNat) ⋆
  region (s.work_ptr + BitVec.ofNat 64 need) (s.work_cap.toNat - need)

private theorem wf_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private theorem wcArenaMem_unpack_full {s : WcCtxState}
    {lnxt : List (BitVec 32)} {lrst : List UInt8}
    {bad cons ands : List (BitVec 32)} {val st : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (wcArenaMem s lnxt lrst bad cons ands val st ⋆ R) m) :
    (wcCtxMem s.work_ptr s ⋆ array (t := i32) s.lnxt lnxt ⋆ bytesMem s.lrst lrst ⋆
      array (t := i32) s.bad bad ⋆ array (t := i32) s.cons cons ⋆
      array (t := i32) s.ands ands ⋆ bytesMem s.val val ⋆ bytesMem s.state st ⋆
      wcFullPads s ⋆ R) m := by
  unfold wcArenaMem at hm
  unfold wcFullPads
  dsimp only at hm ⊢
  exact wf_sep_of_eq hm (by ac_rfl)

private theorem wcFull_collapse_arena {s sCur : WcCtxState}
    {lnxt : List (BitVec 32)} {lrst : List UInt8}
    {bad cons ands : List (BitVec 32)} {val st : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hPtrs : WcArenaPtrs s)
    (hSame : ∃ p1 p2 p3, sCur = { s with aig_pos := p1, prop := p2, wit_pos := p3 })
    (hLn : lnxt.length = s.L.toNat) (hLr : lrst.length = s.L.toNat)
    (hBd : bad.length = s.n_bad.toNat) (hCn : cons.length = s.C.toNat)
    (hAn : ands.length = 2 * s.A.toNat) (hVl : val.length = s.M.toNat + 1)
    (hSt : st.length = s.L.toNat)
    (hm : (wcCtxMem s.work_ptr sCur ⋆ array (t := i32) s.lnxt lnxt ⋆ bytesMem s.lrst lrst ⋆
      array (t := i32) s.bad bad ⋆ array (t := i32) s.cons cons ⋆
      array (t := i32) s.ands ands ⋆ bytesMem s.val val ⋆ bytesMem s.state st ⋆
      wcFullPads s ⋆ R) m) :
    ∃ workBs' : List UInt8,
      workBs'.length = s.work_cap.toNat ∧ (bytesMem s.work_ptr workBs' ⋆ R) m := by
  rcases hSame with ⟨p1, p2, p3, rfl⟩
  let s' : WcCtxState := { s with aig_pos := p1, prop := p2, wit_pos := p3 }
  have hArena : (wcArenaMem s' lnxt lrst bad cons ands val st ⋆ R) m := by
    unfold wcArenaMem
    unfold wcFullPads at hm
    dsimp only [s', wcNeedBytes] at hm ⊢
    exact wf_sep_of_eq hm (by ac_rfl)
  have hPtrs' : WcArenaPtrs s' := hPtrs
  exact wcArenaMem_to_bytesMem (s := s') hPtrs' hLn hLr hBd hCn hAn hVl hSt hArena

private theorem wcArenaPtrs_aigPos {s : WcCtxState} {p : BitVec 64} (h : WcArenaPtrs s) :
    WcArenaPtrs { s with aig_pos := p } := h

private theorem wcFull_collapse_wit_post {d : WitDescState} {descPtr : BitVec 64}
    {aigBs witBs : List UInt8} {s sCur : WcCtxState}
    {lnxt : List (BitVec 32)} {lrst : List UInt8}
    {bad cons ands : List (BitVec 32)} {val st : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hWp : s.work_ptr = d.work_ptr) (hWc : s.work_cap = d.work_cap)
    (hPtrs : WcArenaPtrs s)
    (hSame : ∃ p1 p2 p3, sCur = { s with aig_pos := p1, prop := p2, wit_pos := p3 })
    (hLn : lnxt.length = s.L.toNat) (hLr : lrst.length = s.L.toNat)
    (hBd : bad.length = s.n_bad.toNat) (hCn : cons.length = s.C.toNat)
    (hAn : ands.length = 2 * s.A.toNat) (hVl : val.length = s.M.toNat + 1)
    (hSt : st.length = s.L.toNat)
    (hm : (wcCtxMem d.work_ptr sCur ⋆ array (t := i32) s.lnxt lnxt ⋆ bytesMem s.lrst lrst ⋆
      array (t := i32) s.bad bad ⋆ array (t := i32) s.cons cons ⋆
      array (t := i32) s.ands ands ⋆ bytesMem s.val val ⋆ bytesMem s.state st ⋆
      wcFullPads s ⋆ witDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆
      bytesMem d.wit_ptr witBs ⋆ R) m) :
    ∃ workBs' : List UInt8,
      workBs'.length = d.work_cap.toNat ∧
      (witDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem d.wit_ptr witBs ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m := by
  rw [← hWp] at hm
  obtain ⟨workBs', hWLen, hm'⟩ := wcFull_collapse_arena hPtrs hSame
    hLn hLr hBd hCn hAn hVl hSt (wf_sep_of_eq hm (by ac_rfl) :
      (wcCtxMem s.work_ptr sCur ⋆ array (t := i32) s.lnxt lnxt ⋆ bytesMem s.lrst lrst ⋆
        array (t := i32) s.bad bad ⋆ array (t := i32) s.cons cons ⋆
        array (t := i32) s.ands ands ⋆ bytesMem s.val val ⋆ bytesMem s.state st ⋆
        wcFullPads s ⋆ (witDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆
          bytesMem d.wit_ptr witBs ⋆ R)) m)
  refine ⟨workBs', by rw [← hWc]; exact hWLen, ?_⟩
  rw [hWp] at hm'
  exact wf_sep_of_eq hm' (by ac_rfl)

private def wcFullPreRest (descPtr : BitVec 64) (d : WitDescState) (witBs : List UInt8)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  witDescMem descPtr d ⋆ bytesMem d.wit_ptr witBs ⋆ R

private def wcFullBaseRest (s : WcCtxState) (descPtr : BitVec 64) (d : WitDescState)
    (aigBs : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  wcFullPads s ⋆ witDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ R

private def wcFullKeepRest (s : WcCtxState) (g : Aiger19) (descPtr : BitVec 64)
    (d : WitDescState) (aigBs : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) s.lnxt (wcU32List g.base.latchNext) ⋆
    array (t := i32) s.bad (wcU32List g.badLits) ⋆
    array (t := i32) s.cons (wcU32List g.cons) ⋆
    array (t := i32) s.ands (wcAndsFlat g.base.ands) ⋆
    wcFullBaseRest s descPtr d aigBs R

private theorem wcFull_hdrMatch_of_pres {s1 s2 : WcCtxState} {hdr : AigerHdr19}
    (hPres : WcLayoutPreserves s2 s1) (hMatch : WcHdrMatch s1 hdr) : WcHdrMatch s2 hdr := by
  rcases hPres with ⟨_, _, _, _, _, _, _, _, hM, hI, hL, hO, hA, hB, hC, hJ, hF, hNb⟩
  rcases hMatch with ⟨mM, mI, mL, mO, mA, mB, mC, mJ, mF, mNb, mBd, mSum⟩
  exact ⟨hM ▸ mM, hI ▸ mI, hL ▸ mL, hO ▸ mO, hA ▸ mA, hB ▸ mB,
    hC ▸ mC, hJ ▸ mJ, hF ▸ mF, hNb ▸ mNb, mBd, mSum⟩

/-! ## 2. `aig_check_witness_wp` -/

/-- FrameCalc V2 WP soundness for `aig_check_witness`. -/
public theorem aig_check_witness_wp (Γ : Env)
    (hInit : Γ.Has "wc_init" wcInitSpec)
    (hHdr : Γ.Has "wc_parse_hdr" wcParseHdrSpec)
    (hLayout : Γ.Has "wc_layout" wcLayoutSpec)
    (hLoadAig : Γ.Has "wc_load_aiger" wcLoadAigerSpec)
    (hWitHead : Γ.Has "wc_wit_head" wcWitHeadSpec)
    (hInitSt : Γ.Has "wc_init_state" wcInitStateSpec)
    (hRunFrames : Γ.Has "wc_run_frames" wcRunFramesSpec) :
    ∀ xs m Q X, aigCheckWitnessSpec xs m Q X →
      Func.wp Γ aig_check_witness_body xs m Q X := by
  rintro ⟨descPtr, ⟨⟩⟩ m Q X ⟨d, aigBs, witBs, workBs, R, hDescNz, hAigLen, hWitLen, hWorkLen,
    hm, hQ⟩
  let QRej : Mem 64 → Prop := fun m' =>
    ∃ workBs' : List UInt8, workBs'.length = d.work_cap.toNat ∧
      (witDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem d.wit_ptr witBs ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m'
  have hFinishRej : ∀ m', QRej m' → Q (wcReject64, ()) m' := by
    rintro m' ⟨workBs', hLen, hm'⟩
    exact hQ wcReject64 workBs' m' hLen (Or.inr rfl) hm' (fun h => by cases h)
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hInit; dsimp only [vals, Arg.val]
      refine ⟨d, workBs, bytesMem d.aig_ptr aigBs ⋆ bytesMem d.wit_ptr witBs ⋆ R,
        hDescNz, hWorkLen, wf_sep_of_eq hm (by ac_rfl), ?_⟩
      intro ctxAddr m0 hInit0 hInitNz
      sym =>
        fsteps_nogrp
        · ftactic =>
            obtain ⟨workBs', hLen, hm0'⟩ := hInit0 ‹ctxAddr = 0#64›
            exact hFinishRej m0 ⟨workBs', hLen, wf_sep_of_eq hm0' (by ac_rfl)⟩
        · ftactic =>
            obtain ⟨hCtxEq, _, _, _, _, hCap, hAigFit, hWitFit, hWorkFit,
              s0, hs0Ap, hs0Al, _, hs0Wp, hs0Wl, _, hs0Work, hs0Cap, hm0⟩ :=
              hInitNz ‹ctxAddr ≠ 0#64›
            subst hCtxEq
            have hm0' : (wcCtxMem d.work_ptr s0 ⋆ bytesMem s0.aig_ptr aigBs ⋆
                (region (d.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
                  (d.work_cap.toNat - wcCtxBytesNat) ⋆ wcFullPreRest descPtr d witBs R)) m0 := by
              rw [hs0Ap]; unfold wcFullPreRest; exact wf_sep_of_eq hm0 (by ac_rfl)
            clear hm0
            apply wp_call_of_spec; apply hHdr; dsimp only [vals, Arg.val]
            refine ⟨s0, aigBs,
              region (d.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
                (d.work_cap.toNat - wcCtxBytesNat) ⋆ wcFullPreRest descPtr d witBs R,
              by rw [hs0Al, hAigLen], by rw [hs0Ap, hs0Al]; exact hAigFit, hm0', ?_⟩
            intro okH s1 m1 hHT hHF hm1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  obtain ⟨hdr, p1, hHdrP, hs1Eq, hMatch, hs1Pos⟩ := hHT ‹okH = true›
                  have hs1Work : s1.work_ptr = d.work_ptr := by rw [hs1Eq, hs0Work]
                  have hs1Cap : s1.work_cap = d.work_cap := by rw [hs1Eq, hs0Cap]
                  have hS1MBd : s1.M.toNat ≤ wcAigerMaxMNat :=
                    hMatch.1.symm ▸ hMatch.2.2.2.2.2.2.2.2.2.2.1
                  rw [← hs1Work, ← hs1Cap, hs0Ap] at hm1
                  apply wp_call_of_spec; apply hLayout; dsimp only [vals, Arg.val]
                  refine ⟨s1, bytesMem d.aig_ptr aigBs ⋆ wcFullPreRest descPtr d witBs R,
                    hs1Work.symm, by rw [hs1Cap]; exact hCap,
                    by rw [hs1Work, hs1Cap]; exact hWorkFit, hS1MBd,
                    wf_sep_of_eq hm1 (by ac_rfl), ?_⟩
                  intro okL m2 hLT hLF
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        obtain ⟨s2, ln0, lr0, bd0, cn0, an0, vl0, st0, hPres, hPtrs2,
                          hLn0, hLr0, hBd0, hCn0, hAn0, hVl0, hSt0, hm2⟩ := hLT ‹okL = true›
                        have hMatch2 : WcHdrMatch s2 hdr := wcFull_hdrMatch_of_pres hPres hMatch
                        rcases hPres with ⟨h2Ap0, h2Al0, h2Apos, h2Wp0, h2Wl0, _, h2Work0, h2Cap0,
                          h2M, _, h2L, _, h2A, _, h2C, _, _, h2Nb⟩
                        have h2Work : s2.work_ptr = d.work_ptr := by rw [h2Work0, hs1Work]
                        have h2Cap : s2.work_cap = d.work_cap := by rw [h2Cap0, hs1Cap]
                        have h2Ap : s2.aig_ptr = d.aig_ptr := by rw [h2Ap0, hs1Eq, hs0Ap]
                        have h2Al : s2.aig_len = d.aig_len := by rw [h2Al0, hs1Eq, hs0Al]
                        have h2Wp : s2.wit_ptr = d.wit_ptr := by rw [h2Wp0, hs1Eq, hs0Wp]
                        have h2Wl : s2.wit_len = d.wit_len := by rw [h2Wl0, hs1Eq, hs0Wl]
                        have hHdrP2 : parseAigerHdr19 aigBs = some (hdr, s2.aig_pos.toNat) := by
                          rw [h2Apos, hs1Pos]; exact hHdrP
                        apply wp_call_of_spec; apply hLoadAig; dsimp only [vals, Arg.val]
                        refine ⟨s2, hdr, aigBs, ln0, lr0, bd0, cn0, an0, vl0, st0,
                          wcFullPreRest descPtr d witBs R, h2Work.symm,
                          by rw [h2Al, hAigLen], by rw [h2Ap, h2Al]; exact hAigFit, hHdrP2, hMatch2,
                          by rw [h2L]; exact hLn0, by rw [h2L]; exact hLr0,
                          by rw [h2Nb]; exact hBd0, by rw [h2C]; exact hCn0,
                          by rw [h2A]; exact hAn0, by rw [h2M]; exact hVl0,
                          by rw [h2L]; exact hSt0,
                          by rw [h2Ap]; exact wf_sep_of_eq hm2 (by ac_rfl), ?_⟩
                        intro okA s3 ln1 lr1 bd1 cn1 an1 m3 hLn1 hLr1 hBd1 hCn1 hAn1
                          hs3Ex hAT hm3
                        rcases hs3Ex with ⟨pA, hs3Eq⟩
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              obtain ⟨g, hParseG, hGI, hGL, hGO, hGA, hGM, hGBad, hGCons,
                                hLn1Eq, hLr1Eq, hBd1Eq, hCn1Eq, hAn1Eq⟩ := hAT ‹okA = true›
                              have hwfG : g.Wf := parseAiger19_wf hParseG
                              have h3Work : s3.work_ptr = d.work_ptr := by rw [hs3Eq, h2Work]
                              have h3Cap : s3.work_cap = d.work_cap := by rw [hs3Eq, h2Cap]
                              have h3Wp : s3.wit_ptr = d.wit_ptr := by rw [hs3Eq, h2Wp]
                              have h3Wl : s3.wit_len = d.wit_len := by rw [hs3Eq, h2Wl]
                              have hPtrs3 : WcArenaPtrs s3 := by
                                rw [hs3Eq]; exact wcArenaPtrs_aigPos hPtrs2
                              have hGI3 : g.base.I = s3.I.toNat := by rw [hs3Eq]; exact hGI
                              have hGL3 : g.base.L = s3.L.toNat := by rw [hs3Eq]; exact hGL
                              have hGA3 : g.base.A = s3.A.toNat := by rw [hs3Eq]; exact hGA
                              have hGM3 : g.base.M = s3.M.toNat := by rw [hs3Eq]; exact hGM
                              have hGBad3 : g.badLits.size = s3.n_bad.toNat := by
                                rw [hs3Eq]; exact hGBad
                              have hGCons3 : g.cons.size = s3.C.toNat := by
                                rw [hs3Eq]; exact hGCons
                              have hLn3 : (wcU32List g.base.latchNext).length = s3.L.toNat := by
                                rw [wcU32List_length, hwfG.base_wf.latchNext_sz, hGL3]
                              have hLr3 : (wcRstBytes g.base.latchReset).length = s3.L.toNat := by
                                rw [wcRstBytes_length, hwfG.base_wf.latchReset_sz, hGL3]
                              have hBd3 : (wcU32List g.badLits).length = s3.n_bad.toNat := by
                                rw [wcU32List_length, hGBad3]
                              have hCn3 : (wcU32List g.cons).length = s3.C.toNat := by
                                rw [wcU32List_length, hGCons3]
                              have hAn3 : (wcAndsFlat g.base.ands).length = 2 * s3.A.toNat := by
                                rw [wcAndsFlat_length, hwfG.base_wf.ands_sz, hGA3]
                              have hVl3 : vl0.length = s3.M.toNat + 1 := by
                                rw [hs3Eq, h2M]; exact hVl0
                              have hSt3 : st0.length = s3.L.toNat := by
                                rw [hs3Eq, h2L]; exact hSt0
                              rw [h2Ap] at hm3
                              have hm3u := wcArenaMem_unpack_full
                                (wf_sep_of_eq hm3 (by ac_rfl) :
                                  (wcArenaMem s3 ln1 lr1 bd1 cn1 an1 vl0 st0 ⋆
                                    (bytesMem d.aig_ptr aigBs ⋆
                                      wcFullPreRest descPtr d witBs R)) m3)
                              rw [hLn1Eq, hLr1Eq, hBd1Eq, hCn1Eq, hAn1Eq, h3Work] at hm3u
                              have hRejOf : ∀ (sCur : WcCtxState) (valC stC : List UInt8)
                                  (mC : Mem 64),
                                  (∃ p2 p3, sCur = { s3 with prop := p2, wit_pos := p3 }) →
                                  valC.length = s3.M.toNat + 1 → stC.length = s3.L.toNat →
                                  (wcCtxMem d.work_ptr sCur ⋆ bytesMem s3.lrst
                                    (wcRstBytes g.base.latchReset) ⋆ bytesMem s3.val valC ⋆
                                    bytesMem s3.state stC ⋆ bytesMem d.wit_ptr witBs ⋆
                                    wcFullKeepRest s3 g descPtr d aigBs R) mC →
                                  QRej mC := by
                                rintro sCur valC stC mC ⟨p2, p3, hsC⟩ hV hS hmC
                                unfold wcFullKeepRest wcFullBaseRest at hmC
                                exact wcFull_collapse_wit_post h3Work h3Cap hPtrs3
                                  ⟨s3.aig_pos, p2, p3, hsC⟩ hLn3 hLr3 hBd3 hCn3 hAn3 hV hS
                                  (wf_sep_of_eq hmC (by ac_rfl))
                              have hm3b : (wcCtxMem d.work_ptr s3 ⋆ bytesMem s3.wit_ptr witBs ⋆
                                  (bytesMem s3.lrst (wcRstBytes g.base.latchReset) ⋆
                                    bytesMem s3.val vl0 ⋆ bytesMem s3.state st0 ⋆
                                    wcFullKeepRest s3 g descPtr d aigBs R)) m3 := by
                                rw [h3Wp]; unfold wcFullPreRest at hm3u
                                unfold wcFullKeepRest wcFullBaseRest
                                exact wf_sep_of_eq hm3u (by ac_rfl)
                              clear hm3u hm3
                              apply wp_call_of_spec; apply hWitHead; dsimp only [vals, Arg.val]
                              refine ⟨s3, witBs,
                                bytesMem s3.lrst (wcRstBytes g.base.latchReset) ⋆
                                  bytesMem s3.val vl0 ⋆ bytesMem s3.state st0 ⋆
                                  wcFullKeepRest s3 g descPtr d aigBs R,
                                by rw [h3Wl, hWitLen], by rw [h3Wp, h3Wl]; exact hWitFit, hm3b, ?_⟩
                              intro okW s4 m4 hWT hWF hm4
                              rw [h3Wp] at hm4
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    obtain ⟨p1w, p2w, p3w, p4w, p5w, prop32, hc1, hc2, hc3, hDec,
                                      hc4, hPropNb, hs4Eq, hs4Pos⟩ := hWT ‹okW = true›
                                    have hPropLt : prop32.toNat < g.badLits.size := by
                                      rw [hGBad3]; exact hPropNb
                                    have hRstSz : g.base.latchReset.size = g.base.L :=
                                      hwfG.base_wf.latchReset_sz
                                    have h4Wp : s4.wit_ptr = d.wit_ptr := by rw [hs4Eq, h3Wp]
                                    have h4Wl : s4.wit_len = d.wit_len := by rw [hs4Eq, h3Wl]
                                    have h4Lrst : s4.lrst = s3.lrst := by rw [hs4Eq]
                                    have h4St : s4.state = s3.state := by rw [hs4Eq]
                                    have h4L : s4.L = s3.L := by rw [hs4Eq]
                                    have hm4b : (wcCtxMem d.work_ptr s4 ⋆
                                        bytesMem s4.wit_ptr witBs ⋆
                                        bytesMem s4.lrst (wcRstBytes g.base.latchReset) ⋆
                                        bytesMem s4.state st0 ⋆
                                        (bytesMem s3.val vl0 ⋆
                                          wcFullKeepRest s3 g descPtr d aigBs R)) m4 := by
                                      rw [h4Wp, h4Lrst, h4St]
                                      exact wf_sep_of_eq hm4 (by ac_rfl)
                                    clear hm4
                                    apply wp_call_of_spec; apply hInitSt; dsimp only [vals, Arg.val]
                                    refine ⟨s4, g, witBs, st0,
                                      bytesMem s3.val vl0 ⋆ wcFullKeepRest s3 g descPtr d aigBs R,
                                      by rw [h4Wl, hWitLen], by rw [h4Wp, h4Wl]; exact hWitFit,
                                      by rw [h4L]; exact hGL3, hRstSz, by rw [h4L]; exact hSt3,
                                      hm4b, ?_⟩
                                    intro okI s5 st1 m5 hSt1Len hIT hIF hm5
                                    rw [h4Wp, h4Lrst, h4St] at hm5
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          obtain ⟨init, p6w, hInitLine, hs5Eq, hs5Pos, hCompat,
                                            hSt1Eq⟩ := hIT ‹okI = true›
                                          rw [hs4Pos] at hInitLine
                                          have hs5S : s5 = { s3 with
                                              prop := prop32.toBitVec,
                                              wit_pos := BitVec.ofNat 64 p6w } := by
                                            rw [hs5Eq, hs4Eq]
                                          have hs5Prop : s5.prop = prop32.toBitVec := by rw [hs5S]
                                          have hVlG : vl0.length = g.base.M + 1 := by
                                            rw [hGM3]; exact hVl3
                                          have h5Wp : s5.wit_ptr = d.wit_ptr := by rw [hs5S, h3Wp]
                                          have h5Wl : s5.wit_len = d.wit_len := by rw [hs5S, h3Wl]
                                          have h5Lnxt : s5.lnxt = s3.lnxt := by rw [hs5S]
                                          have h5Bad : s5.bad = s3.bad := by rw [hs5S]
                                          have h5Cons : s5.cons = s3.cons := by rw [hs5S]
                                          have h5Ands : s5.ands = s3.ands := by rw [hs5S]
                                          have h5Val : s5.val = s3.val := by rw [hs5S]
                                          have h5St : s5.state = s3.state := by rw [hs5S]
                                          have hm5b : (wcCtxMem d.work_ptr s5 ⋆
                                              array (t := i32) s5.lnxt
                                                (wcU32List g.base.latchNext) ⋆
                                              array (t := i32) s5.bad (wcU32List g.badLits) ⋆
                                              array (t := i32) s5.cons (wcU32List g.cons) ⋆
                                              array (t := i32) s5.ands (wcAndsFlat g.base.ands) ⋆
                                              bytesMem s5.val vl0 ⋆
                                              bytesMem s5.state (wcBitsVecBytes
                                                (Witness19.groundInit g
                                                  { prop := 0, init := init, frames := #[] })) ⋆
                                              bytesMem s5.wit_ptr witBs ⋆
                                              (bytesMem s3.lrst (wcRstBytes g.base.latchReset) ⋆
                                                wcFullBaseRest s3 descPtr d aigBs R)) m5 := by
                                            rw [hSt1Eq] at hm5; unfold wcFullKeepRest at hm5
                                            rw [h5Lnxt, h5Bad, h5Cons, h5Ands, h5Val, h5St, h5Wp]
                                            exact wf_sep_of_eq hm5 (by ac_rfl)
                                          clear hm5
                                          apply wp_call_of_spec; apply hRunFrames
                                          dsimp only [vals, Arg.val]
                                          refine ⟨s5, g, witBs, vl0, init, p1w, p2w, p3w, p4w, p5w,
                                            p6w, prop32,
                                            bytesMem s3.lrst (wcRstBytes g.base.latchReset) ⋆
                                              wcFullBaseRest s3 descPtr d aigBs R,
                                            hwfG, by rw [h5Wl, hWitLen],
                                            by rw [h5Wp, h5Wl]; exact hWitFit,
                                            by rw [hs5S]; exact hGI3, by rw [hs5S]; exact hGL3,
                                            by rw [hs5S]; exact hGA3, by rw [hs5S]; exact hGM3,
                                            by rw [hs5S]; exact hGBad3, by rw [hs5S]; exact hGCons3,
                                            hVlG, hc1, hc2, hc3, hDec, hc4, hInitLine, hPropLt,
                                            hs5Prop, hs5Pos, hCompat, hm5b, ?_⟩
                                          intro res s6 val6 st6 m6 hVal6 hSt6 hs6Ex hRes hSat6 hm6
                                          rcases hs6Ex with ⟨p6f, hs6Eq⟩
                                          rw [h5Lnxt, h5Bad, h5Cons, h5Ands, h5Val, h5St, h5Wp]
                                            at hm6
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              have hs6S : s6 = { s3 with
                                                  prop := prop32.toBitVec, wit_pos := p6f } := by
                                                rw [hs6Eq, hs5S]
                                              obtain ⟨workBs', hWLen', hmW'⟩ :=
                                                hRejOf s6 val6 st6 m6 ⟨prop32.toBitVec, p6f, hs6S⟩
                                                  (by rw [← hGM3]; exact hVal6)
                                                  (by rw [← hGL3]; exact hSt6)
                                                  (by
                                                    unfold wcFullKeepRest
                                                    exact wf_sep_of_eq hm6 (by ac_rfl))
                                              exact hQ res workBs' m6 hWLen' hRes hmW'
                                                (fun hEq => by
                                                obtain ⟨w, t, hPw, hTLe, hHits, hBad⟩ := hSat6 hEq
                                                exact ⟨g, w, t, hParseG, hPw, hTLe, hHits, hBad⟩)
                                      · ftactic =>
                                          have hs5Eq := hIF ‹okI = false›
                                          have hs5S : s5 = { s3 with
                                              prop := prop32.toBitVec,
                                              wit_pos := BitVec.ofNat 64 p5w } := by
                                            rw [hs5Eq, hs4Eq]
                                          exact hFinishRej m5 (hRejOf s5 vl0 st1 m5
                                            ⟨prop32.toBitVec, BitVec.ofNat 64 p5w, hs5S⟩
                                            hVl3 (by rw [h4L] at hSt1Len; exact hSt1Len)
                                            (wf_sep_of_eq hm5 (by ac_rfl)))
                                · ftactic =>
                                    have hs4Eq := hWF ‹okW = false›
                                    exact hFinishRej m4 (hRejOf s4 vl0 st0 m4
                                      ⟨s3.prop, s3.wit_pos, hs4Eq⟩ hVl3 hSt3
                                      (wf_sep_of_eq hm4 (by ac_rfl)))
                          · ftactic =>
                              rw [h2Ap] at hm3
                              obtain ⟨workBs', hWLen', hmW'⟩ := wcArenaMem_to_bytesMem
                                (by rw [hs3Eq]; exact wcArenaPtrs_aigPos hPtrs2)
                                (by rw [hs3Eq]; exact hLn1) (by rw [hs3Eq]; exact hLr1)
                                (by rw [hs3Eq]; exact hBd1) (by rw [hs3Eq]; exact hCn1)
                                (by rw [hs3Eq]; exact hAn1)
                                (by rw [hs3Eq, h2M]; exact hVl0)
                                (by rw [hs3Eq, h2L]; exact hSt0)
                                (wf_sep_of_eq hm3 (by ac_rfl) :
                                  (wcArenaMem s3 ln1 lr1 bd1 cn1 an1 vl0 st0 ⋆
                                    (bytesMem d.aig_ptr aigBs ⋆
                                      wcFullPreRest descPtr d witBs R)) m3)
                              rw [hs3Eq, h2Cap] at hWLen'
                              rw [hs3Eq, h2Work] at hmW'
                              unfold wcFullPreRest at hmW'
                              exact hFinishRej m3 ⟨workBs', hWLen', wf_sep_of_eq hmW' (by ac_rfl)⟩
                    · ftactic =>
                        have hmF := hLF ‹okL = false›
                        obtain ⟨workBs', hWLen', hmW'⟩ := wcCtx_region_to_bytesMem
                          (by rw [hs1Cap]; exact hCap)
                          (wf_sep_of_eq hmF (by ac_rfl) :
                            (wcCtxMem s1.work_ptr s1 ⋆
                              region (s1.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
                                (s1.work_cap.toNat - wcCtxBytesNat) ⋆
                              (bytesMem d.aig_ptr aigBs ⋆ wcFullPreRest descPtr d witBs R)) m2)
                        rw [hs1Cap] at hWLen'
                        rw [hs1Work] at hmW'
                        unfold wcFullPreRest at hmW'
                        exact hFinishRej m2 ⟨workBs', hWLen', wf_sep_of_eq hmW' (by ac_rfl)⟩
              · ftactic =>
                  have hs1Eq := hHF ‹okH = false›
                  rw [hs1Eq, hs0Ap, ← hs0Work, ← hs0Cap] at hm1
                  obtain ⟨workBs', hWLen', hmW'⟩ := wcCtx_region_to_bytesMem
                    (by rw [hs0Cap]; exact hCap)
                    (wf_sep_of_eq hm1 (by ac_rfl) :
                      (wcCtxMem s0.work_ptr s0 ⋆
                        region (s0.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
                          (s0.work_cap.toNat - wcCtxBytesNat) ⋆
                        (bytesMem d.aig_ptr aigBs ⋆ wcFullPreRest descPtr d witBs R)) m1)
                  rw [hs0Cap] at hWLen'
                  rw [hs0Work] at hmW'
                  unfold wcFullPreRest at hmW'
                  exact hFinishRej m1 ⟨workBs', hWLen', wf_sep_of_eq hmW' (by ac_rfl)⟩

/-! ## 3. Canonical `23`-Row Specification Table & Closed `ModuleOk` -/

/-- Canonical `23`-row specification table matching `aigWitnessModule.fns` 1-to-1. -/
@[expose] public def aigWitnessSpecs : List SpecEntry :=
  [ ⟨"fd_pch", [i64, i64, i64, i8], [.bool, i64], fdPchSpec, true⟩
  , ⟨"fd_pnum", [i64, i64, i64], [.bool, i64, i32], fdPnumSpec, true⟩
  , ⟨"fd_pvarint", [i64, i64, i64], [.bool, i64, i32], fdPvarintSpec, true⟩
  , ⟨"fd19_hdr_tail", [i64, i64, i64, i32], [.bool, i64, i32], fd19HdrTailSpec, true⟩
  , ⟨"fd19_skip_lits", [i64, i64, i64, i64, i32], [.bool, i64], fd19SkipLitsSpec, true⟩
  , ⟨"fd19_sum_sizes", [i64, i64, i64, i32], [.bool, i64, i64], fd19SumSizesSpec, true⟩
  , ⟨"wc_init", [i64], [i64], wcInitSpec, true⟩
  , ⟨"wc_parse_hdr", [i64], [.bool], wcParseHdrSpec, true⟩
  , ⟨"wc_layout", [i64], [.bool], wcLayoutSpec, true⟩
  , ⟨"wc_load_latches", [i64], [.bool], wcLoadLatchesSpec, true⟩
  , ⟨"wc_load_lits", [i64, i64, i32], [.bool], wcLoadLitsSpec, true⟩
  , ⟨"wc_skip_jf", [i64], [.bool], wcSkipJfSpec, true⟩
  , ⟨"wc_load_ands", [i64], [.bool], wcLoadAndsSpec, true⟩
  , ⟨"wc_load_aiger", [i64], [.bool], wcLoadAigerSpec, true⟩
  , ⟨"wc_wit_head", [i64], [.bool], wcWitHeadSpec, true⟩
  , ⟨"wc_parse_bits", [i64, i64, i32], [.bool], wcParseBitsSpec, true⟩
  , ⟨"wc_init_state", [i64], [.bool], wcInitStateSpec, true⟩
  , ⟨"wc_eval_frame", [i64], [], wcEvalFrameSpec, true⟩
  , ⟨"wc_check_cons", [i64], [.bool], wcCheckConsSpec, true⟩
  , ⟨"wc_step_state", [i64], [], wcStepStateSpec, true⟩
  , ⟨"wc_drain_frames", [i64], [.bool], wcDrainFramesSpec, true⟩
  , ⟨"wc_run_frames", [i64], [i64], wcRunFramesSpec, true⟩
  , ⟨"aig_check_witness", [i64], [i64], aigCheckWitnessSpec, true⟩
  ]

/-- Canonical environment for `aigWitnessModule`. -/
@[expose] public def aigWitnessEnv : Env :=
  Env.ofTable aigWitnessSpecs

private theorem aigWitnessSpecs_nodup : (aigWitnessSpecs.map SpecEntry.name).Nodup := by
  decide

private theorem aigWitnessModule_fns_nodup : (aigWitnessModule.fns.map Fn.name).Nodup :=
  Module.fns_namesNodup_of_checkAcyclic aigWitnessModule_checkAcyclic

private theorem wc_has_at {Γ : Env} (hSat : Γ.Sat aigWitnessSpecs)
    (i : Nat) {n : Sym} {as rs : List Ty} {S : Spec as rs}
    (hi : aigWitnessSpecs[i]? = some ⟨n, as, rs, S, true⟩ := by rfl)
    (hX : Spec.XFree S := by xfree) :
    Γ.Has n S :=
  hSat.has (List.mem_of_getElem? hi) hX

private theorem aigWitness_tableImpl :
    TableImpl aigWitnessEnv aigWitnessModule.fns aigWitnessSpecs := by
  have hSat : aigWitnessEnv.Sat aigWitnessSpecs :=
    Env.Sat.ofTable_self aigWitnessSpecs_nodup
  exact
    ⟨ ⟨⟨rfl, rfl, rfl⟩, fd_pch_wp aigWitnessEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_pnum_wp aigWitnessEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_pvarint_wp aigWitnessEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_hdr_tail_wp aigWitnessEnv
        (wc_has_at hSat 0) (wc_has_at hSat 1)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_skip_lits_wp aigWitnessEnv
        (wc_has_at hSat 0) (wc_has_at hSat 1)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_sum_sizes_wp aigWitnessEnv
        (wc_has_at hSat 0) (wc_has_at hSat 1)⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_init_wp aigWitnessEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_parse_hdr_wp aigWitnessEnv
        (wc_has_at hSat 0) (wc_has_at hSat 1) (wc_has_at hSat 3)⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_layout_wp aigWitnessEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_load_latches_wp aigWitnessEnv
        (wc_has_at hSat 0) (wc_has_at hSat 1)⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_load_lits_wp aigWitnessEnv
        (wc_has_at hSat 0) (wc_has_at hSat 1)⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_skip_jf_wp aigWitnessEnv
        (wc_has_at hSat 5) (wc_has_at hSat 4)⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_load_ands_wp aigWitnessEnv (wc_has_at hSat 2)⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_load_aiger_wp aigWitnessEnv
        (wc_has_at hSat 9) (wc_has_at hSat 10) (wc_has_at hSat 4)
        (wc_has_at hSat 11) (wc_has_at hSat 12)⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_wit_head_wp aigWitnessEnv
        (wc_has_at hSat 0) (wc_has_at hSat 1)⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_parse_bits_wp aigWitnessEnv (wc_has_at hSat 0)⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_init_state_wp aigWitnessEnv (wc_has_at hSat 0)⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_eval_frame_wp aigWitnessEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_check_cons_wp aigWitnessEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_step_state_wp aigWitnessEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_drain_frames_wp aigWitnessEnv (wc_has_at hSat 15)⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_run_frames_wp aigWitnessEnv
        (wc_has_at hSat 15) (wc_has_at hSat 17) (wc_has_at hSat 18)
        (wc_has_at hSat 19) (wc_has_at hSat 20)⟩
    , ⟨⟨rfl, rfl, rfl⟩, aig_check_witness_wp aigWitnessEnv
        (wc_has_at hSat 6) (wc_has_at hSat 7) (wc_has_at hSat 8)
        (wc_has_at hSat 13) (wc_has_at hSat 14) (wc_has_at hSat 16)
        (wc_has_at hSat 21)⟩
    , trivial ⟩

/-- Closed `ModuleOk` certificate for the standalone `23`-fn `aigWitnessModule` (`0` externs). -/
public theorem aigWitness_moduleOk : ModuleOk aigWitnessEnv aigWitnessModule :=
  Module.moduleOk_of_checkAcyclic aigWitnessModule_checkAcyclic
    aigWitnessFns_wf
    (Env.ofTable_sound aigWitnessModule_fns_nodup aigWitness_tableImpl)

private def aigWitnessPreFns : List Fn :=
  wc_reused_hdr_fns ++ wc_reused_fd19_fns ++ wc_aig_fns ++
    [ wc_wit_head, wc_parse_bits, wc_init_state, wc_eval_frame
    , wc_check_cons, wc_step_state, wc_drain_frames, wc_run_frames ]

private theorem aigWitnessModule_fns_split :
    aigWitnessModule.fns = aigWitnessPreFns ++ [aig_check_witness] := rfl

public theorem aigWitnessModule_fn_mem : aig_check_witness ∈ aigWitnessModule.fns := by
  rw [aigWitnessModule_fns_split]; simp

/-- End-to-end closed IR WP soundness for `aig_check_witness` under
`Env.ofModule aigWitnessModule aigWitnessEnv`: returns `10#64 | 0#64`, preserves
descriptor/AIGER/witness/frame memory, and `10#64` guarantees valid `parseAiger19`,
`parseWitness19`, `WitnessHits g w t`, and `g.BadReachableAt w.prop t`. -/
public theorem aig_check_witness_sound
    (descPtr : BitVec 64) (d : WitDescState)
    (aigBs witBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64)
    (hAigLen : aigBs.length = d.aig_len.toNat)
    (hWitLen : witBs.length = d.wit_len.toNat)
    (hWorkLen : workBs.length = d.work_cap.toNat)
    (hm : (witDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem d.wit_ptr witBs ⋆
      bytesMem d.work_ptr workBs ⋆ R) m) :
    Func.wp (Env.ofModule aigWitnessModule aigWitnessEnv)
      aig_check_witness_body (descPtr, ()) m
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = d.work_cap.toNat ∧
          (res = wcSat64 ∨ res = wcReject64) ∧
          (witDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem d.wit_ptr witBs ⋆
            bytesMem d.work_ptr workBs' ⋆ R) m' ∧
          (res = wcSat64 →
            ∃ (g : Aiger19) (w : Witness19) (t : Nat),
              parseAiger19 aigBs = some g ∧
              parseWitness19 witBs g.base.I g.base.L = some w ∧
              t + 1 ≤ w.frames.size ∧
              WitnessHits g w t ∧
              g.BadReachableAt w.prop t))
      (fun _ _ _ _ => False) := by
  have hsig : aig_check_witness.sig ∈ aigWitnessModule.sigs :=
    List.mem_append_left _ (List.mem_map_of_mem aigWitnessModule_fn_mem)
  refine aigWitness_moduleOk.ofModule.wp_mem aigWitnessModule_fn_mem ⟨hsig, ?_⟩
  refine Env.ofTable_of_mem (List.mem_of_getElem? (i := 22) (by rfl))
    aigWitnessSpecs_nodup ?_
  exact ⟨d, aigBs, witBs, workBs, R, hDescNz, hAigLen, hWitLen, hWorkLen, hm,
    fun res workBs' m' hLen hRes hm' hSat => ⟨workBs', hLen, hRes, hm', hSat⟩⟩

end LeanQbe.T.Examples.Cec.Witness.Proofs.Full
