/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_install_rule
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_mvanish
public import LeanQbe.T.Examples.Arisca.Src.Driver
import LeanQbe.T.Examples.Arisca.Proofs.Driver.Driver1Helpers
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Ctx
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import Kraken.Separation

/-!
# WP Soundness Proof for `ar_install_rule` (`Arisca.Proofs.Driver.ar_install_rule`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open Std
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Proofs.Poly
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Src.Driver

private def InstallInv (cx : BitVec 64) (s : ArCtxState)
    (ruleOff ruleN partnerArr rsM rsPool gsy : List (BitVec 32))
    (rsL rsH gcl gch : List (BitVec 64)) (Rpad : Mem 64 → Prop)
    (cnt i : BitVec 32) (m' : Mem 64) : Prop :=
  ∃ (sCur : ArCtxState) (rsMCur rsPoolCur : List (BitVec 32))
    (rsLCur rsHCur : List (BitVec 64)),
    sCur = { s with rs_n := sCur.rs_n, rs_ptop := sCur.rs_ptop } ∧
    sCur.rs_n.toNat = s.rs_n.toNat + cnt.toNat ∧
    s.rs_ptop.toNat ≤ sCur.rs_ptop.toNat ∧
    sCur.rs_n.toNat ≤ s.rs_cap.toNat ∧ sCur.rs_ptop.toNat ≤ s.rs_pcap.toNat ∧
    rsMCur.length = rsM.length ∧ rsLCur.length = rsL.length ∧
    rsHCur.length = rsH.length ∧ rsPoolCur.length = rsPool.length ∧
    (∀ k < s.rs_n.toNat,
      rsMCur.getD k 0#32 = rsM.getD k 0#32 ∧
      rsLCur.getD k 0#64 = rsL.getD k 0#64 ∧ rsHCur.getD k 0#64 = rsH.getD k 0#64) ∧
    (∀ k < s.rs_ptop.toNat, rsPoolCur.getD k 0#32 = rsPool.getD k 0#32) ∧
    (∀ k < sCur.rs_n.toNat,
      MonoSliceOk rsPoolCur (rsMCur.getD k 0#32).toNat sCur.rs_ptop.toNat ∧
      (rsPoolCur.getD (rsMCur.getD k 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
    RulesSorted rsPoolCur rsMCur sCur.rs_n.toNat ∧
    monoTotalWords rsPoolCur rsMCur sCur.rs_n.toNat ≤ sCur.rs_ptop.toNat ∧
    (∀ k < sCur.rs_n.toNat, s.rs_n.toNat ≤ k →
      ∃ idx < i.toNat, symListAt rsPoolCur (rsMCur.getD k 0#32).toNat =
        symListAt gsy (5 * idx)) ∧
    (∀ σ : Nat → Bool, PartnerRep σ s.n_nets.toNat partnerArr →
      polyEvalRange s.modW σ rsPoolCur rsMCur rsLCur rsHCur s.rs_n.toNat cnt.toNat =
        polyEval s.modW σ gsy gsyMOff gcl gch i.toNat) ∧
    (arCtxMem cx sCur ⋆ array (t := i32) s.rule_off ruleOff ⋆
      array (t := i32) s.rule_n ruleN ⋆ array (t := i32) s.partner partnerArr ⋆
      array (t := i32) s.gsy gsy ⋆ array64 s.gcl gcl ⋆ array64 s.gch gch ⋆
      array (t := i32) s.rs_m rsMCur ⋆ array64 s.rs_l rsLCur ⋆ array64 s.rs_h rsHCur ⋆
      array (t := i32) s.rs_pool rsPoolCur ⋆ Rpad) m'

private abbrev installRpad (s : ArCtxState) (rsM rsPool : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  u32PadTail s.rs_m rsM.length ⋆ u32PadTail s.rs_pool rsPool.length ⋆ R

private theorem install_repack {cx : BitVec 64} {s s' : ArCtxState}
    {ruleOff ruleN partnerArr rsM rsM' rsPool rsPool' gsy : List (BitVec 32)}
    {rsL' rsH' gcl gch : List (BitVec 64)} {R : Mem 64 → Prop} {m'' : Mem 64}
    (hs' : s' = { s with rs_n := s'.rs_n, rs_ptop := s'.rs_ptop })
    (hml : rsM'.length = rsM.length) (hpl : rsPool'.length = rsPool.length)
    (hm'' : (arCtxMem cx s' ⋆ array (t := i32) s.rule_off ruleOff ⋆
      array (t := i32) s.rule_n ruleN ⋆ array (t := i32) s.partner partnerArr ⋆
      array (t := i32) s.gsy gsy ⋆ array64 s.gcl gcl ⋆ array64 s.gch gch ⋆
      array (t := i32) s.rs_m rsM' ⋆ array64 s.rs_l rsL' ⋆ array64 s.rs_h rsH' ⋆
      array (t := i32) s.rs_pool rsPool' ⋆ installRpad s rsM rsPool R) m'') :
    (arCtxMem cx s' ⋆ array (t := i32) s'.rule_off ruleOff ⋆
      array (t := i32) s'.rule_n ruleN ⋆ array (t := i32) s'.partner partnerArr ⋆
      array (t := i32) s'.gsy gsy ⋆ array64 s'.gcl gcl ⋆ array64 s'.gch gch ⋆
      rsMem s' rsM' rsL' rsH' rsPool' ⋆ R) m'' := by
  have hro' : s'.rule_off = s.rule_off := by rw [hs']
  have hrn' : s'.rule_n = s.rule_n := by rw [hs']
  have hpa' : s'.partner = s.partner := by rw [hs']
  have hgy' : s'.gsy = s.gsy := by rw [hs']
  have hgl' : s'.gcl = s.gcl := by rw [hs']
  have hgh' : s'.gch = s.gch := by rw [hs']
  have hrm' : s'.rs_m = s.rs_m := by rw [hs']
  have hrl' : s'.rs_l = s.rs_l := by rw [hs']
  have hrh' : s'.rs_h = s.rs_h := by rw [hs']
  have hrp' : s'.rs_pool = s.rs_pool := by rw [hs']
  rw [hro', hrn', hpa', hgy', hgl', hgh', ← rsMem_repack hml hpl, hrm', hrl', hrh', hrp']
  dsimp only [installRpad] at hm''
  framecalc

private theorem ar_install_rule_step_inv
    {s sCur : ArCtxState} {rsM rsMCur rsPool rsPoolCur rsPoolJ gsy : List (BitVec 32)}
    {rsL rsLCur rsH rsHCur gcl gch : List (BitVec 64)} {partnerArr : List (BitVec 32)}
    {i cnt mlen : BitVec 32} (hi_lt : i.toNat < 16)
    (hmlen_eq : mlen = gsy.getD (5 * i.toNat) 0#32)
    (hmlen32 : mlen.toNat + 1 < 2 ^ 32)
    (hrsn_eq : sCur.rs_n.toNat = s.rs_n.toNat + cnt.toNat)
    (hm_len : rsMCur.length = rsM.length) (hsn_lt : sCur.rs_n.toNat < rsM.length)
    (hl_len : rsLCur.length = rsL.length) (hsn_ltL : sCur.rs_n.toNat < rsL.length)
    (hh_len : rsHCur.length = rsH.length) (hsn_ltH : sCur.rs_n.toNat < rsH.length)
    (hspt_ge : s.rs_ptop.toNat ≤ sCur.rs_ptop.toNat)
    (hpt_lt32 : sCur.rs_ptop.toNat < 2 ^ 32)
    (hpreM : ∀ k < s.rs_n.toNat,
      rsMCur.getD k 0#32 = rsM.getD k 0#32 ∧
      rsLCur.getD k 0#64 = rsL.getD k 0#64 ∧ rsHCur.getD k 0#64 = rsH.getD k 0#64)
    (hpreP : ∀ k < s.rs_ptop.toNat, rsPoolCur.getD k 0#32 = rsPool.getD k 0#32)
    (hpj_pre : ∀ k < sCur.rs_ptop.toNat, rsPoolJ.getD k 0#32 = rsPoolCur.getD k 0#32)
    (hpj_cp : ∀ r < mlen.toNat + 1,
      rsPoolJ.getD (sCur.rs_ptop.toNat + r) 0#32 = gsy.getD (5 * i.toNat + r) 0#32)
    (hSl : ∀ k < sCur.rs_n.toNat,
      MonoSliceOk rsPoolCur (rsMCur.getD k 0#32).toNat sCur.rs_ptop.toNat ∧
      (rsPoolCur.getD (rsMCur.getD k 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hSorted : RulesSorted rsPoolCur rsMCur sCur.rs_n.toNat)
    (hGsySorted : MonoSorted gsy (5 * i.toNat))
    (hTotCur : monoTotalWords rsPoolCur rsMCur sCur.rs_n.toNat ≤ sCur.rs_ptop.toNat)
    (hPoly : ∀ σ : Nat → Bool, PartnerRep σ s.n_nets.toNat partnerArr →
      polyEvalRange s.modW σ rsPoolCur rsMCur rsLCur rsHCur s.rs_n.toNat cnt.toNat =
        polyEval s.modW σ gsy gsyMOff gcl gch i.toNat) :
    let rsM1 := rsMCur.set sCur.rs_n.toNat (sCur.rs_ptop.setWidth 32)
    let rsL1 := rsLCur.set sCur.rs_n.toNat (gcl.getD i.toNat 0#64)
    let rsH1 := rsHCur.set sCur.rs_n.toNat (gch.getD i.toNat 0#64)
    let newPtop := sCur.rs_ptop.toNat + mlen.toNat + 1
    let newRsn := sCur.rs_n.toNat + 1
    (∀ k < s.rs_n.toNat,
      rsM1.getD k 0#32 = rsM.getD k 0#32 ∧
      rsL1.getD k 0#64 = rsL.getD k 0#64 ∧ rsH1.getD k 0#64 = rsH.getD k 0#64) ∧
    (∀ k < s.rs_ptop.toNat, rsPoolJ.getD k 0#32 = rsPool.getD k 0#32) ∧
    (∀ k < newRsn, MonoSliceOk rsPoolJ (rsM1.getD k 0#32).toNat newPtop ∧
      (rsPoolJ.getD (rsM1.getD k 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
    RulesSorted rsPoolJ rsM1 newRsn ∧
    monoTotalWords rsPoolJ rsM1 newRsn ≤ newPtop ∧
    (∀ σ : Nat → Bool, PartnerRep σ s.n_nets.toNat partnerArr →
      polyEvalRange s.modW σ rsPoolJ rsM1 rsL1 rsH1 s.rs_n.toNat (cnt.toNat + 1) =
        polyEval s.modW σ gsy gsyMOff gcl gch (i.toNat + 1)) := by
  intro rsM1 rsL1 rsH1 newPtop newRsn
  have hsym := symListAt_copy_slice (mlen := mlen.toNat)
    (by rw [← hmlen_eq]; simp) mlen.isLt (fun r hr => hpj_cp r (by omega))
  have h0_eq : rsPoolJ.getD sCur.rs_ptop.toNat 0#32 = mlen := by
    rw [show sCur.rs_ptop.toNat = sCur.rs_ptop.toNat + 0 by omega,
      hpj_cp 0 (by omega), Nat.add_zero, ← hmlen_eq]
  have hrs_ptop_sw : (sCur.rs_ptop.setWidth 32).toNat = sCur.rs_ptop.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hpt_lt32]
  have hm_last : (rsM1.getD sCur.rs_n.toNat 0#32).toNat = sCur.rs_ptop.toNat := by
    dsimp only [rsM1]; rw [d_getD_set_eq rsMCur 0#32 _ (by omega), hrs_ptop_sw]
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, ?_, fun σ hPart => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hpreM k hk
    exact ⟨by dsimp only [rsM1]; rw [getD_set_ne rsMCur 0#32 _ (by omega), h1],
      by dsimp only [rsL1]; rw [getD_set_ne rsLCur 0#64 _ (by omega), h2],
      by dsimp only [rsH1]; rw [getD_set_ne rsHCur 0#64 _ (by omega), h3]⟩
  · rw [hpj_pre k (by omega), hpreP k hk]
  · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hklt
    · rw [hm_last]
      exact ⟨hsym.2, by rw [h0_eq]; exact hmlen32⟩
    · have hm_old : rsM1.getD k 0#32 = rsMCur.getD k 0#32 := by
        dsimp only [rsM1]; exact getD_set_ne rsMCur 0#32 _ (by omega)
      obtain ⟨hm_sl, hm_lt⟩ := hSl k hklt
      have hc := symListAt_congr_lt hm_sl (fun idx hidx => (hpj_pre idx hidx).symm)
      rw [hm_old]
      exact ⟨⟨by have := hc.2.1; dsimp only [newPtop]; omega,
        by have := hc.2.2; dsimp only [newPtop]; omega⟩,
        by rw [hpj_pre _ hm_sl.1]; exact hm_lt⟩
  · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hklt
    · rw [hm_last]; exact monoSorted_congr hsym.1.symm hGsySorted
    · have hm_old : rsM1.getD k 0#32 = rsMCur.getD k 0#32 := by
        dsimp only [rsM1]; exact getD_set_ne rsMCur 0#32 _ (by omega)
      have hc := symListAt_congr_lt (hSl k hklt).1 (fun idx hidx => (hpj_pre idx hidx).symm)
      rw [hm_old]; exact monoSorted_congr hc.1.symm (hSorted k hklt)
  · dsimp only [newRsn]
    rw [monoTotalWords_succ]
    have hprev : monoTotalWords rsPoolJ rsM1 sCur.rs_n.toNat =
        monoTotalWords rsPoolCur rsMCur sCur.rs_n.toNat :=
      monoTotalWords_congr_lt (fun k hk => (hSl k hk).1)
        (fun idx hidx => (hpj_pre idx hidx).symm)
        (fun k hk => (getD_set_ne rsMCur 0#32 _ (by omega)).symm)
    rw [hprev, hm_last, h0_eq]
    dsimp only [newPtop]; omega
  · rw [polyEvalRange_succ, polyEval, polyEvalRange_succ, Nat.zero_add]
    have hpe_pre : polyEvalRange s.modW σ rsPoolJ rsM1 rsL1 rsH1 s.rs_n.toNat cnt.toNat =
        polyEvalRange s.modW σ rsPoolCur rsMCur rsLCur rsHCur s.rs_n.toNat cnt.toNat := by
      refine polyEvalRange_congr_lt (fun k hk => (hSl (s.rs_n.toNat + k) (by omega)).1)
        (fun k hk => (hpj_pre k hk).symm) (fun k hk => ⟨?_, ?_, ?_⟩)
      · dsimp only [rsM1]; exact getD_set_ne rsMCur 0#32 _ (by omega)
      · dsimp only [rsL1]; exact getD_set_ne rsLCur 0#64 _ (by omega)
      · dsimp only [rsH1]; exact getD_set_ne rsHCur 0#64 _ (by omega)
    rw [hpe_pre, hPoly σ hPart]
    congr 1
    have hm_last' : (rsM1.getD (s.rs_n.toNat + cnt.toNat) 0#32).toNat = sCur.rs_ptop.toNat := by
      rw [← hrsn_eq, hm_last]
    have hl_last : rsL1.getD (s.rs_n.toNat + cnt.toNat) 0#64 = gcl.getD i.toNat 0#64 := by
      dsimp only [rsL1]; rw [← hrsn_eq, d_getD_set_eq rsLCur 0#64 _ (by omega)]
    have hh_last : rsH1.getD (s.rs_n.toNat + cnt.toNat) 0#64 = gch.getD i.toNat 0#64 := by
      dsimp only [rsH1]; rw [← hrsn_eq, d_getD_set_eq rsHCur 0#64 _ (by omega)]
    simp only [termEval, hm_last', hl_last, hh_last, hsym.1, gsyMOff_getD i.toNat hi_lt]

/-- WP soundness proof for `ar_install_rule` against `arInstallRuleSpec`. -/
public theorem ar_install_rule_wp (Γ : LeanQbe.T.Env)
    (hMvanish : Γ.Has "ar_mvanish" arMvanishSpec) :
    ∀ xs m Q X, arInstallRuleSpec xs m Q X → Func.wp Γ ar_install_rule_body xs m Q X := by
  rintro ⟨cx, o, n, ⟨⟩⟩ m Q X
    ⟨s, ruleOff, ruleN, partnerArr, rsM, rsL, rsH, rsPool, gsy, gcl, gch, R,
     ho_lt, hn16, hnnets32, hrcap30, hrpcap32, hro_len, hrn_len, hpart_len,
     hrsn_le, hrspt_le, hrsm_len, hrsl_len, hrsh_len, hrsp_len,
     hgsy_len, hgcl_len, hgch_len, hmasks, hGsyOk, hGsySorted, hRsOk, hRsSorted, hTot,
     hPartEx, hm, hQ⟩
  rw [rsMem_unpack] at hm
  let Rpad := installRpad s rsM rsPool R
  have hm0 : (arCtxMem cx s ⋆ array (t := i32) s.rule_off ruleOff ⋆
      array (t := i32) s.rule_n ruleN ⋆ array (t := i32) s.partner partnerArr ⋆
      array (t := i32) s.gsy gsy ⋆ array64 s.gcl gcl ⋆ array64 s.gch gch ⋆
      array (t := i32) s.rs_m rsM ⋆ array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆
      array (t := i32) s.rs_pool rsPool ⋆ Rpad) m := by
    dsimp only [Rpad, installRpad]; framecalc
  c0_hsteps_nogrp
  refine wp_loop_group (fun rem ⟨cnt, i, ⟨⟩⟩ m' =>
      i.toNat ≤ n.toNat ∧ cnt.toNat ≤ i.toNat ∧ rem = n.toNat - i.toNat ∧
      InstallInv cx s ruleOff ruleN partnerArr rsM rsPool gsy rsL rsH gcl gch Rpad cnt i m')
    ?_ ?_
  · intro J rem ⟨cnt, i, ⟨⟩⟩ m' hrec
      ⟨hi_le, hcnt_le, _, sCur, rsMCur, rsPoolCur, rsLCur, rsHCur,
       hsCur, hrsn_eq, hspt_ge, hsn_cap, hspt_cap, hm_l, hl_l, hh_l, hp_l,
       hpreM, hpreP, hSl, hRsSortedCur, hTotCur, hGsyMapCur, hPoly, hmCur⟩
    have hrsn_c : sCur.n_nets = s.n_nets := by rw [hsCur]
    have hrs_cap_c : sCur.rs_cap = s.rs_cap := by rw [hsCur]
    have hrs_pcap_c : sCur.rs_pcap = s.rs_pcap := by rw [hsCur]
    have hrs_part_c : sCur.partner = s.partner := by rw [hsCur]
    c0_hsteps_nogrp
    · have hi_lt : i.toNat < n.toNat := hc; clear hc
      have hip1 := bv32_add1_toNat (by omega : i.toNat + 1 < 2 ^ 32)
      have h5i_sw : (BitVec.setWidth 64 (5 * i) * 4) =
          BitVec.ofNat 64 (4 * (5 * i.toNat)) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_mul, Nat.mul_comm,
          Nat.mod_eq_of_lt (by omega : 4 * (5 * i.toNat) < 2 ^ 64)]
      have h5i_ok := hGsyOk i.toNat hi_lt
      have h5i_1 : 5 * i.toNat < 80 := h5i_ok.1.1
      have h5i_len : MonoSliceOk gsy (5 * i.toNat) gsy.length :=
        ⟨by omega, Nat.le_trans h5i_ok.1.2 hgsy_len⟩
      have hmMv : (arCtxMem cx sCur ⋆ array (t := i32) sCur.partner partnerArr ⋆
          array (t := i32) s.gsy gsy ⋆
          (array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
           array64 s.gcl gcl ⋆ array64 s.gch gch ⋆ array (t := i32) s.rs_m rsMCur ⋆
           array64 s.rs_l rsLCur ⋆ array64 s.rs_h rsHCur ⋆
           array (t := i32) s.rs_pool rsPoolCur ⋆ Rpad)) m' := by
        rw [hrs_part_c]; framecalc
      have hgsy_c : sCur.gsy = s.gsy := by rw [hsCur]
      dsimp only [Arg.val]; rw [hgsy_c, h5i_sw]
      refine wp_join_group (fun ⟨cnt', _⟩ m'' =>
          cnt'.toNat ≤ i.toNat + 1 ∧
          InstallInv cx s ruleOff ruleN partnerArr rsM rsPool gsy rsL rsH gcl gch Rpad
            cnt' (i + 1) m'')
        (fun _ ⟨cnt', _⟩ m'' hjoin => by
          c0_hsteps
          rw [← hip1] at hjoin
          exact hrec (n.toNat - (i + 1).toNat) (cnt', i + 1, ⟨⟩) m'' (by omega)
            ⟨by omega, hjoin.1, rfl, hjoin.2⟩)
        (fun J1 hJ1 => by
          apply wp_call_of_spec
          refine ar_mvanish_univ hMvanish h5i_len h5i_ok.2
            (by rw [hrsn_c]; omega) (by rw [hrsn_c]; exact hPartEx) hmMv fun okVan hokVan => ?_
          c0_hsteps_nogrp
          · have hvan : okVan = true := hc
            have hvan_all := hokVan hvan
            rw [hrsn_c] at hvan_all
            refine hJ1 (cnt, ⟨⟩) m' ⟨by omega, sCur, rsMCur, rsPoolCur, rsLCur, rsHCur,
              hsCur, hrsn_eq, hspt_ge, hsn_cap, hspt_cap, hm_l, hl_l, hh_l, hp_l,
              hpreM, hpreP, hSl, hRsSortedCur, hTotCur,
              fun k hk hge => by
                obtain ⟨idx, hidx, heq⟩ := hGsyMapCur k hk hge
                exact ⟨idx, by rw [hip1]; exact Nat.lt_succ_of_lt hidx, heq⟩,
              fun σ hPart => ?_, hmCur⟩
            rw [hip1, polyEval, polyEvalRange_succ, Nat.zero_add, hPoly σ hPart,
              termEval, gsyMOff_getD i.toNat (by omega), hvan_all σ hPart]
            simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
            rfl
          · have hgsy_idx : 5 * i.toNat < gsy.length := by omega
            try c0_hsteps_nogrp
            refine wp_load_arr32 (base := s.gsy) (xs := gsy) (off := 5 * i.toNat) (i := 0)
              (R := arCtxMem cx sCur ⋆ array (t := i32) s.rule_off ruleOff ⋆
                array (t := i32) s.rule_n ruleN ⋆ array (t := i32) s.partner partnerArr ⋆
                array64 s.gcl gcl ⋆ array64 s.gch gch ⋆ array (t := i32) s.rs_m rsMCur ⋆
                array64 s.rs_l rsLCur ⋆ array64 s.rs_h rsHCur ⋆
                array (t := i32) s.rs_pool rsPoolCur ⋆ Rpad)
              (by simp) (by omega) (by framecalc using hmCur) (by
              let mlen := gsy[5 * i.toNat]'hgsy_idx
              have hmlen_eq : mlen = gsy.getD (5 * i.toNat) 0#32 :=
                getElem_eq_getD 0#32 hgsy_idx rfl
              have hmlen32 : mlen.toNat + 1 < 2 ^ 32 := by rw [hmlen_eq]; exact h5i_ok.2
              c0_hsteps_nogrp
              · exact hQ false sCur ruleOff ruleN rsMCur rsLCur rsHCur rsPoolCur m'
                  hsn_cap hspt_cap hsCur rfl rfl hm_l hl_l hh_l hp_l (fun h => by cases h)
                  (install_repack hsCur hm_l hp_l hmCur)
              · exact hQ false sCur ruleOff ruleN rsMCur rsLCur rsHCur rsPoolCur m'
                  hsn_cap hspt_cap hsCur rfl rfl hm_l hl_l hh_l hp_l (fun h => by cases h)
                  (install_repack hsCur hm_l hp_l hmCur)
              · have hrsn_lt : sCur.rs_n.toNat < s.rs_cap.toNat := by
                  have h' : ¬ s.rs_cap.toNat ≤ sCur.rs_n.toNat := by rw [← hrs_cap_c]; assumption
                  omega
                have hpt_le : sCur.rs_ptop.toNat ≤ s.rs_pcap.toNat := hspt_cap
                have hsub_eq : (s.rs_pcap - sCur.rs_ptop).toNat =
                    s.rs_pcap.toNat - sCur.rs_ptop.toNat :=
                  BitVec.toNat_sub_of_le (BitVec.le_def.mpr hpt_le)
                have hadd_lt64 : mlen.toNat + 1 < 2 ^ 64 := by omega
                have hadd_eq64 : (BitVec.setWidth 64 mlen + 1#64).toNat = mlen.toNat + 1 := by
                  rw [BitVec.toNat_add, bv64_sw_toNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt hadd_lt64]
                have hfit_p : mlen.toNat + 1 ≤ s.rs_pcap.toNat - sCur.rs_ptop.toNat := by
                  have h' : ¬ (s.rs_pcap - sCur.rs_ptop).toNat <
                      (BitVec.setWidth 64 mlen + 1#64).toNat := by
                    rw [← hrs_pcap_c]; assumption
                  omega
                have hpt_add_le : sCur.rs_ptop.toNat + mlen.toNat + 1 ≤ s.rs_pcap.toNat := by omega
                have hpt_lt32 : sCur.rs_ptop.toNat < 2 ^ 32 := by omega
                have hrm_lt : (BitVec.setWidth 64 sCur.rs_n).toNat < rsMCur.length := by
                  rw [bv64_sw_toNat]; omega
                have hrl_lt : (BitVec.setWidth 64 sCur.rs_n).toNat < rsLCur.length := by
                  rw [bv64_sw_toNat]; omega
                have hrh_lt : (BitVec.setWidth 64 sCur.rs_n).toNat < rsHCur.length := by
                  rw [bv64_sw_toNat]; omega
                have hi_gcl : (BitVec.setWidth 64 i).toNat < gcl.length := by
                  rw [bv64_sw_toNat]; omega
                have hi_gch : (BitVec.setWidth 64 i).toNat < gch.length := by
                  rw [bv64_sw_toNat]; omega
                have hrm_c : sCur.rs_m = s.rs_m := by rw [hsCur]
                have hrl_c : sCur.rs_l = s.rs_l := by rw [hsCur]
                have hrh_c : sCur.rs_h = s.rs_h := by rw [hsCur]
                have hrp_c : sCur.rs_pool = s.rs_pool := by rw [hsCur]
                have hgl_c : sCur.gcl = s.gcl := by rw [hsCur]
                have hgh_c : sCur.gch = s.gch := by rw [hsCur]
                rw [← hrm_c, ← hrl_c, ← hrh_c, ← hrp_c, ← hgl_c, ← hgh_c] at hmCur
                c0_hsteps_nogrp
                let rsM1 := rsMCur.set sCur.rs_n.toNat (sCur.rs_ptop.setWidth 32)
                let rsL1 := rsLCur.set sCur.rs_n.toNat (gcl.getD i.toNat 0#64)
                let rsH1 := rsHCur.set sCur.rs_n.toNat (gch.getD i.toNat 0#64)
                refine wp_loop_group (fun remj ⟨jV, _⟩ mj =>
                    jV.toNat ≤ mlen.toNat + 1 ∧ remj = mlen.toNat + 1 - jV.toNat ∧
                    ∃ rsPoolJ : List (BitVec 32),
                      rsPoolJ.length = rsPool.length ∧
                      (∀ k < sCur.rs_ptop.toNat, rsPoolJ.getD k 0#32 = rsPoolCur.getD k 0#32) ∧
                      (∀ r < jV.toNat,
                        rsPoolJ.getD (sCur.rs_ptop.toNat + r) 0#32 =
                          gsy.getD (5 * i.toNat + r) 0#32) ∧
                      (arCtxMem cx sCur ⋆ array (t := i32) s.rule_off ruleOff ⋆
                        array (t := i32) s.rule_n ruleN ⋆ array (t := i32) s.partner partnerArr ⋆
                        array (t := i32) s.gsy gsy ⋆ array64 s.gcl gcl ⋆ array64 s.gch gch ⋆
                        array (t := i32) s.rs_m rsM1 ⋆ array64 s.rs_l rsL1 ⋆
                        array64 s.rs_h rsH1 ⋆ array (t := i32) sCur.rs_pool rsPoolJ ⋆
                        Rpad) mj) ?_ ?_
                · intro Jj remj ⟨jV, _⟩ mj hrecj ⟨hj_le, _, rsPoolJ, hpj_l, hpj_pre, hpj_cp, hmj⟩
                  c0_hsteps_nogrp
                  · have hj_le_m : jV.toNat ≤ mlen.toNat := hc; clear hc
                    have hjp1 := bv32_add1_toNat (by omega : jV.toNat + 1 < 2 ^ 32)
                    have hsrc_lt : 5 * i.toNat + jV.toNat < gsy.length := by
                      have := h5i_ok.1.2; rw [← hmlen_eq] at this; omega
                    have hdst_lt : (sCur.rs_ptop + BitVec.setWidth 64 jV).toNat <
                        rsPoolJ.length := by
                      rw [BitVec.toNat_add, bv64_sw_toNat, Nat.mod_eq_of_lt (by omega)]; omega
                    have hdst_eq : (sCur.rs_ptop + BitVec.setWidth 64 jV).toNat =
                        sCur.rs_ptop.toNat + jV.toNat := by
                      rw [BitVec.toNat_add, bv64_sw_toNat, Nat.mod_eq_of_lt (by omega)]
                    have hsrc_adr : s.gsy + BitVec.ofNat 64 (4 * (5 * i.toNat)) +
                        BitVec.setWidth 64 jV * 4 =
                        s.gsy + BitVec.ofNat 64 (4 * (5 * i.toNat + jV.toNat)) := by
                      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
                      simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
                        Nat.mul_add, Nat.mul_comm jV.toNat 4]
                    refine wp_load_arr32_idx (base := s.gsy) (xs := gsy) (off := 5 * i.toNat)
                      (i := jV)
                      (R := arCtxMem cx sCur ⋆ array (t := i32) s.rule_off ruleOff ⋆
                        array (t := i32) s.rule_n ruleN ⋆ array (t := i32) s.partner partnerArr ⋆
                        array64 s.gcl gcl ⋆ array64 s.gch gch ⋆ array (t := i32) s.rs_m rsM1 ⋆
                        array64 s.rs_l rsL1 ⋆ array64 s.rs_h rsH1 ⋆
                        array (t := i32) sCur.rs_pool rsPoolJ ⋆ Rpad)
                      rfl hsrc_lt (by framecalc) ?_
                    c0_hsteps_nogrp
                    let rsPoolNext := rsPoolJ.set (sCur.rs_ptop.toNat + jV.toNat)
                      (gsy[5 * i.toNat + jV.toNat]'hsrc_lt)
                    refine hrecj (mlen.toNat + 1 - (jV + 1).toNat) (jV + 1, ⟨⟩) _ (by omega)
                      ⟨by omega, rfl, rsPoolNext, by simp [rsPoolNext, hpj_l], fun k hk => ?_,
                        fun r hr => ?_, ?_⟩
                    · dsimp only [rsPoolNext]
                      rw [getD_set_ne rsPoolJ 0#32 _ (by omega)]; exact hpj_pre k hk
                    · dsimp only [rsPoolNext]; rw [hjp1] at hr
                      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with rfl | hrlt
                      · rw [d_getD_set_eq rsPoolJ 0#32 _ (by omega),
                          getElem_eq_getD 0#32 hsrc_lt rfl]
                      · rw [getD_set_ne rsPoolJ 0#32 _ (by omega)]; exact hpj_cp r hrlt
                    · dsimp only [rsPoolNext]
                      rw [← set_eq_of_eq (j := sCur.rs_ptop.toNat + jV.toNat)
                        (w := gsy[5 * i.toNat + jV.toNat]'hsrc_lt) hdst_eq rfl]
                      framecalc
                  · have hj_eq : jV.toNat = mlen.toNat + 1 := by
                      simp only [Nat.add_zero] at hc
                      change ¬ jV.toNat ≤ mlen.toNat at hc
                      omega
                    have hrsn_p1 := bv32_add1_toNat (by omega : sCur.rs_n.toNat + 1 < 2 ^ 32)
                    have hcnt_p1 := bv32_add1_toNat (by omega : cnt.toNat + 1 < 2 ^ 32)
                    have hpt_new_eq : (sCur.rs_ptop + BitVec.setWidth 64 mlen + 1#64).toNat =
                        sCur.rs_ptop.toNat + mlen.toNat + 1 := by
                      rw [BitVec.toNat_add, BitVec.toNat_add, bv64_sw_toNat,
                        show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega : sCur.rs_ptop.toNat + mlen.toNat < 2 ^ 64),
                        Nat.mod_eq_of_lt (by omega)]
                    c0_hsteps
                    let sNext := { sCur with
                      rs_ptop := sCur.rs_ptop + BitVec.setWidth 64 mlen + 1#64,
                      rs_n := sCur.rs_n + 1 }
                    have hsNext_eq :
                        sNext = { s with rs_n := sNext.rs_n, rs_ptop := sNext.rs_ptop } := by
                      dsimp only [sNext]; rw [hsCur]
                    have hinv := ar_install_rule_step_inv (by omega)
                      hmlen_eq hmlen32 hrsn_eq hm_l (by omega) hl_l (by omega) hh_l (by omega)
                      hspt_ge hpt_lt32 hpreM hpreP hpj_pre (fun r hr => hpj_cp r (by omega))
                      hSl hRsSortedCur (hGsySorted i.toNat (by omega)) hTotCur hPoly
                    rcases hinv with
                      ⟨hpreM_next, hpreP_next, hSl_next, hRsSorted_next, hTot_next, hPoly_next⟩
                    refine hJ1 (cnt + 1, ⟨⟩) _ ⟨by rw [hcnt_p1]; omega, sNext, rsM1, rsPoolJ,
                      rsL1, rsH1, hsNext_eq,
                      by dsimp only [sNext]; rw [hrsn_p1, hcnt_p1, hrsn_eq]; omega,
                      by dsimp only [sNext]; rw [hpt_new_eq]; omega,
                      by dsimp only [sNext]; rw [hrsn_p1]; omega,
                      by dsimp only [sNext]; rw [hpt_new_eq]; exact hpt_add_le,
                      by simp [rsM1, hm_l], by simp [rsL1, hl_l], by simp [rsH1, hh_l], hpj_l,
                      hpreM_next, hpreP_next,
                      by simpa only [sNext, hrsn_p1, hpt_new_eq] using hSl_next,
                      by simpa only [sNext, hrsn_p1] using hRsSorted_next,
                      by simpa only [sNext, hrsn_p1, hpt_new_eq] using hTot_next,
                      fun k hk hge => by
                        have hk' : k < sCur.rs_n.toNat + 1 := by
                          dsimp only [sNext] at hk; rw [hrsn_p1] at hk; exact hk
                        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk') with rfl | hklt
                        · have hsym_last := symListAt_copy_slice (mlen := mlen.toNat)
                            (by rw [← hmlen_eq]; simp) mlen.isLt
                            (fun r hr => hpj_cp r (by omega))
                          have hrs_ptop_sw :
                              (sCur.rs_ptop.setWidth 32).toNat = sCur.rs_ptop.toNat := by
                            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hpt_lt32]
                          have hm_last :
                              (rsM1.getD sCur.rs_n.toNat 0#32).toNat = sCur.rs_ptop.toNat := by
                            dsimp only [rsM1]
                            rw [d_getD_set_eq rsMCur 0#32 _ (by omega), hrs_ptop_sw]
                          exact ⟨i.toNat, by rw [hip1]; exact Nat.lt_succ_self _,
                            by rw [hm_last, hsym_last.1]⟩
                        · have hm_old : rsM1.getD k 0#32 = rsMCur.getD k 0#32 := by
                            dsimp only [rsM1]; exact getD_set_ne rsMCur 0#32 _ (by omega)
                          have hc := symListAt_congr_lt (hSl k hklt).1
                            (fun idx hidx => (hpj_pre idx hidx).symm)
                          obtain ⟨idx, hidx, heq⟩ := hGsyMapCur k hklt hge
                          exact ⟨idx, by rw [hip1]; exact Nat.lt_succ_of_lt hidx,
                            by rw [hm_old, hc.1, heq]⟩,
                      by simpa only [hcnt_p1, hip1] using hPoly_next, ?_⟩
                    dsimp only [sNext]
                    rw [← hrp_c, show sCur.rs_ptop + BitVec.setWidth 64 mlen + 1#64 =
                      sCur.rs_ptop + BitVec.setWidth 64 (gsy[5 * i.toNat + 0]'hgsy_idx) + 1
                      from rfl]
                    framecalc
                · intro Jj hJj; c0_hsteps
                  refine hJj (mlen.toNat + 1) (0#32, ⟨⟩) _
                    ⟨Nat.zero_le _, rfl, rsPoolCur, hp_l, fun _ _ => rfl,
                      fun _ hr => absurd hr (Nat.not_lt_zero _), ?_⟩
                  dsimp only [rsM1, rsL1, rsH1]
                  rw [← hrm_c, ← hrl_c, ← hrh_c, ← hgl_c, ← hgh_c,
                    ← set_eq_of_eq (j := sCur.rs_n.toNat) (w := sCur.rs_ptop.setWidth 32)
                      bv64_sw_toNat rfl,
                    ← set_eq_of_eq (j := sCur.rs_n.toNat) (w := gcl.getD i.toNat 0#64)
                      bv64_sw_toNat (getElem_eq_getD 0#64 hi_gcl bv64_sw_toNat),
                    ← set_eq_of_eq (j := sCur.rs_n.toNat) (w := gch.getD i.toNat 0#64)
                      bv64_sw_toNat (getElem_eq_getD 0#64 hi_gch bv64_sw_toNat)]
                  framecalc))
    · have hi_eq : i.toNat = n.toNat := by omega
      have hro_lt : (BitVec.setWidth 64 o).toNat < ruleOff.length := by rw [bv64_sw_toNat]; omega
      have hrn_lt : (BitVec.setWidth 64 o).toNat < ruleN.length := by rw [bv64_sw_toNat]; omega
      have hro_c : sCur.rule_off = s.rule_off := by rw [hsCur]
      have hrn_c : sCur.rule_n = s.rule_n := by rw [hsCur]
      rw [← hro_c, ← hrn_c] at hmCur
      c0_hsteps
      let ruleOff' := ruleOff.set o.toNat s.rs_n
      let ruleN' := ruleN.set o.toNat cnt
      have hm_fin : (arCtxMem cx sCur ⋆ array (t := i32) s.rule_off ruleOff' ⋆
          array (t := i32) s.rule_n ruleN' ⋆ array (t := i32) s.partner partnerArr ⋆
          array (t := i32) s.gsy gsy ⋆ array64 s.gcl gcl ⋆ array64 s.gch gch ⋆
          array (t := i32) s.rs_m rsMCur ⋆ array64 s.rs_l rsLCur ⋆ array64 s.rs_h rsHCur ⋆
          array (t := i32) s.rs_pool rsPoolCur ⋆ Rpad) m := by
        dsimp only [ruleOff', ruleN']
        rw [set_eq_of_eq (j := o.toNat) (w := s.rs_n) bv64_sw_toNat rfl,
          set_eq_of_eq (j := o.toNat) (w := cnt) bv64_sw_toNat rfl] at hm
        rw [hro_c, hrn_c] at hm
        framecalc
      have hm_final := install_repack hsCur hm_l hp_l hm_fin
      refine hQ true sCur ruleOff' ruleN' rsMCur rsLCur rsHCur rsPoolCur m
        hsn_cap hspt_cap hsCur (by simp [ruleOff']) (by simp [ruleN'])
        hm_l hl_l hh_l hp_l (fun _ => ⟨hTotCur, ?_, hSl, hRsSortedCur, fun σ hPart hRep hev => ?_⟩)
        hm_final
      · intro bd hSbRs hSbGsy k hk x hx
        by_cases hk_lt : k < s.rs_n.toNat
        · have hm_eq := (hpreM k hk_lt).1
          have hpool_eq : symListAt rsPoolCur (rsMCur.getD k 0#32).toNat =
              symListAt rsPool (rsM.getD k 0#32).toNat := by
            have h0 : rsPoolCur.getD (rsMCur.getD k 0#32).toNat 0#32 =
                rsPool.getD (rsM.getD k 0#32).toNat 0#32 := by
              rw [hm_eq]; exact hpreP (rsM.getD k 0#32).toNat (hRsOk k hk_lt).1.1
            simp only [symListAt, h0]
            apply List.map_congr_left
            intro r hr; rw [List.mem_range] at hr
            rw [hm_eq]
            exact congrArg BitVec.toNat
              (hpreP ((rsM.getD k 0#32).toNat + 1 + r) (by have := (hRsOk k hk_lt).1.2; omega))
          rw [hpool_eq] at hx
          exact hSbRs k hk_lt x hx
        · obtain ⟨idx, hidx, heq⟩ := hGsyMapCur k hk (Nat.le_of_not_lt hk_lt)
          rw [heq] at hx
          exact hSbGsy idx (by omega) x hx
      have hnout_c : sCur.modW = s.modW := by rw [hsCur]; rfl
      rw [hnout_c]
      refine rulesRep_install_done hsCur ho_lt hn16 (by simp [ruleOff']) (by simp [ruleN'])
        hm_l hl_l hh_l hp_l hsn_cap hspt_cap rfl hrsn_eq.symm (by omega)
        (fun k hk => (hSl k hk).1) (fun v hv hvo => ⟨?_, ?_⟩) ?_ ?_ hpreM hpreP hRep ?_ hev
      · dsimp only [ruleOff']; exact getD_set_ne ruleOff 0#32 _ hvo
      · dsimp only [ruleN']; exact getD_set_ne ruleN 0#32 _ hvo
      · dsimp only [ruleOff']; rw [d_getD_set_eq ruleOff 0#32 _ (by omega)]; simp
      · dsimp only [ruleN']; rw [d_getD_set_eq ruleN 0#32 _ (by omega)]; simp
      · rw [← hi_eq]; exact hPoly σ hPart
  · intro J hJ; c0_hsteps
    refine hJ n.toNat (0#32, 0#32, ⟨⟩) m
      ⟨Nat.zero_le _, Nat.le_refl _, Nat.sub_zero _, s, rsM, rsPool, rsL, rsH,
       ?_, rfl, Nat.le_refl _, hrsn_le, hrspt_le, rfl, rfl, rfl, rfl,
       fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, hRsOk, hRsSorted, hTot,
       fun _ hk hge => absurd hk (Nat.not_lt_of_le hge), fun σ _ => ?_, hm0⟩
    · cases s; rfl
    · simp [polyEvalRange_zero, polyEval_zero]

end LeanQbe.T.Examples.Arisca.Proofs.Driver
