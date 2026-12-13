/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_store_rule
public import LeanQbe.T.Examples.Arisca.Src.Poly
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Basic
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Poly1Helpers
import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_add_q
import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_load_rule
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `ar_store_rule` (`Arisca.Proofs.Poly.ar_store_rule`)

`XPost`-polymorphic (`noExit = true`, `<= std3`) `Γ`-parametric FrameCalc proof for
`ar_store_rule_wp` against `arStoreRuleSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Poly

open Std
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Src.Poly

/-! ## 1. Rule Store Step & Exit Helpers -/

private theorem storeRule_step_inv {srcPool srcTm rsPool0 rsPool rsM0 rsM : List (BitVec 32)}
    {srcTl srcTh rsL0 rsL rsH0 rsH : List (BitVec 64)}
    {rsN0 rsPt0 i rsN pt mOff mlen : Nat}
    (hrsN : rsN = rsN0 + i) (hpt_le0 : rsPt0 ≤ pt)
    (hPrefIdx : ∀ k < rsN0,
      rsM.getD k 0#32 = rsM0.getD k 0#32 ∧
      rsL.getD k 0#64 = rsL0.getD k 0#64 ∧
      rsH.getD k 0#64 = rsH0.getD k 0#64)
    (hPrefPool : ∀ idx < rsPt0, rsPool.getD idx 0#32 = rsPool0.getD idx 0#32)
    (hSlices : ∀ k < rsN, MonoSliceOk rsPool (rsM.getD k 0#32).toNat pt ∧
      (rsPool.getD (rsM.getD k 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hWords : monoTotalWords rsPool rsM rsN ≤ pt)
    (hCorr : ∀ t < i,
      symListAt rsPool (rsM.getD (rsN0 + t) 0#32).toNat =
        symListAt srcPool (srcTm.getD t 0#32).toNat ∧
      rsL.getD (rsN0 + t) 0#64 = srcTl.getD t 0#64 ∧
      rsH.getD (rsN0 + t) 0#64 = srcTh.getD t 0#64)
    (hrsN_len : rsN < rsM.length) (hrsL_len : rsN < rsL.length) (hrsH_len : rsN < rsH.length)
    (hm_eq : (srcTm.getD i 0#32).toNat = mOff)
    (hm_len : (srcPool.getD mOff 0#32).toNat = mlen)
    (hmlen32 : mlen + 1 < 2 ^ 32) (hpt32 : pt < 2 ^ 32)
    {rsPool' : List (BitVec 32)}
    (hOld : ∀ q < pt, rsPool'.getD q 0#32 = rsPool.getD q 0#32)
    (hCopied : ∀ r ≤ mlen, rsPool'.getD (pt + r) 0#32 = srcPool.getD (mOff + r) 0#32)
    {lNew hNew : BitVec 64}
    (hlNew : lNew = srcTl.getD i 0#64) (hhNew : hNew = srcTh.getD i 0#64) :
    let rsM' := rsM.set rsN (BitVec.ofNat 32 pt)
    let rsL' := rsL.set rsN lNew
    let rsH' := rsH.set rsN hNew
    let pt' := pt + mlen + 1
    (∀ k < rsN0,
      rsM'.getD k 0#32 = rsM0.getD k 0#32 ∧
      rsL'.getD k 0#64 = rsL0.getD k 0#64 ∧
      rsH'.getD k 0#64 = rsH0.getD k 0#64) ∧
    (∀ idx < rsPt0, rsPool'.getD idx 0#32 = rsPool0.getD idx 0#32) ∧
    (∀ k < rsN + 1, MonoSliceOk rsPool' (rsM'.getD k 0#32).toNat pt' ∧
      (rsPool'.getD (rsM'.getD k 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
    monoTotalWords rsPool' rsM' (rsN + 1) ≤ pt' ∧
    (∀ t < i + 1,
      symListAt rsPool' (rsM'.getD (rsN0 + t) 0#32).toNat =
        symListAt srcPool (srcTm.getD t 0#32).toNat ∧
      rsL'.getD (rsN0 + t) 0#64 = srcTl.getD t 0#64 ∧
      rsH'.getD (rsN0 + t) 0#64 = srcTh.getD t 0#64) := by
  intro rsM' rsL' rsH' pt'
  have hpt_toNat : (BitVec.ofNat 32 pt).toNat = pt := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpt32]
  have hpt0 : rsPool'.getD pt 0#32 = srcPool.getD mOff 0#32 := by
    simpa only [Nat.add_zero] using hCopied 0 (Nat.zero_le mlen)
  have hpt0_nat : (rsPool'.getD pt 0#32).toNat = mlen := by rw [hpt0, hm_len]
  have hWords_eq : monoTotalWords rsPool' rsM rsN = monoTotalWords rsPool rsM rsN :=
    monoTotalWords_congr_prefix (fun k hk => (hSlices k hk).1) hOld (fun _ _ => rfl)
  refine ⟨fun k hk => ?_, fun idx hidx => ?_, fun k hk => ?_, ?_, fun t ht => ?_⟩
  · have hkn : k ≠ rsN := by omega
    obtain ⟨h1, h2, h3⟩ := hPrefIdx k hk
    exact ⟨by dsimp only [rsM']; rw [getD_set_eq rsM 0#32 _ hrsN_len, ite_eq_right hkn, h1],
      by dsimp only [rsL']; rw [getD_set_eq rsL 0#64 _ hrsL_len, ite_eq_right hkn, h2],
      by dsimp only [rsH']; rw [getD_set_eq rsH 0#64 _ hrsH_len, ite_eq_right hkn, h3]⟩
  · rw [hOld idx (by omega), hPrefPool idx hidx]
  · by_cases hkn : k = rsN
    · subst hkn
      have hrm_k : (rsM'.getD k 0#32).toNat = pt := by
        dsimp only [rsM']; rw [getD_set_eq rsM 0#32 _ hrsN_len, ite_eq_left rfl, hpt_toNat]
      rw [hrm_k]
      exact ⟨⟨by omega, by rw [hpt0_nat]; dsimp only [pt']; omega⟩,
        by rw [hpt0_nat]; exact hmlen32⟩
    · obtain ⟨hsl, h32⟩ := hSlices k (by omega)
      have hrm_k : rsM'.getD k 0#32 = rsM.getD k 0#32 := by
        dsimp only [rsM']; rw [getD_set_eq rsM 0#32 _ hrsN_len, ite_eq_right hkn]
      rw [hrm_k]
      have hlen_keep : rsPool'.getD (rsM.getD k 0#32).toNat 0#32 =
          rsPool.getD (rsM.getD k 0#32).toNat 0#32 := hOld _ hsl.1
      have := hsl.1; have := hsl.2
      dsimp only [pt']
      exact ⟨⟨by omega, by rw [hlen_keep]; omega⟩, by rw [hlen_keep]; exact h32⟩
  · rw [monoTotalWords_succ]
    have hpref : monoTotalWords rsPool' rsM' rsN = monoTotalWords rsPool' rsM rsN :=
      monoTotalWords_congr_prefix (fun k hk => ⟨(hSlices k hk).1.1,
        by rw [hOld _ (hSlices k hk).1.1]; exact (hSlices k hk).1.2⟩) (fun _ _ => rfl)
        (fun k hk => by
          dsimp only [rsM']; rw [getD_set_eq rsM 0#32 _ hrsN_len, ite_eq_right (by omega)])
    rw [hpref, hWords_eq]
    dsimp only [rsM']
    rw [getD_set_eq rsM 0#32 _ hrsN_len, ite_eq_left rfl, hpt_toNat, hpt0_nat]
    dsimp only [pt']; omega
  · by_cases hti : t = i
    · subst hti
      rw [show rsN0 + t = rsN from hrsN.symm]
      have hrm_eq : (rsM'.getD rsN 0#32).toNat = pt := by
        dsimp only [rsM']; rw [getD_set_eq rsM 0#32 _ hrsN_len, ite_eq_left rfl, hpt_toNat]
      refine ⟨?_, ?_, ?_⟩
      · rw [hrm_eq, hm_eq]
        exact symListAt_congr_slice (by rw [hpt0_nat, hm_len]) (fun r hr => by
          rw [hm_len] at hr; exact hCopied r hr)
      · dsimp only [rsL']; rw [getD_set_eq rsL 0#64 _ hrsL_len, ite_eq_left rfl, hlNew]
      · dsimp only [rsH']; rw [getD_set_eq rsH 0#64 _ hrsH_len, ite_eq_left rfl, hhNew]
    · have hne : rsN0 + t ≠ rsN := by omega
      obtain ⟨hsy, htl, hth⟩ := hCorr t (by omega)
      have hrm_eq : rsM'.getD (rsN0 + t) 0#32 = rsM.getD (rsN0 + t) 0#32 := by
        dsimp only [rsM']; rw [getD_set_eq rsM 0#32 _ hrsN_len, ite_eq_right hne]
      have hsl := (hSlices (rsN0 + t) (by omega)).1
      have hlen_keep : rsPool'.getD (rsM.getD (rsN0 + t) 0#32).toNat 0#32 =
          rsPool.getD (rsM.getD (rsN0 + t) 0#32).toNat 0#32 := hOld _ hsl.1
      refine ⟨?_, ?_, ?_⟩
      · rw [hrm_eq, ← hsy]
        exact symListAt_congr_slice (by rw [hlen_keep])
          (fun r hr => hOld _ (by have := hsl.2; omega))
      · dsimp only [rsL']; rw [getD_set_eq rsL 0#64 _ hrsL_len, ite_eq_right hne, htl]
      · dsimp only [rsH']; rw [getD_set_eq rsH 0#64 _ hrsH_len, ite_eq_right hne, hth]

private theorem storeRule_done_rulesRep {s : ArCtxState} {v : BitVec 32}
    {ruleOff ruleN rsM rsM' rsPool rsPool' srcPool srcTm : List (BitVec 32)}
    {rsL rsL' rsH rsH' srcTl srcTh : List (BitVec 64)}
    {pt : Nat} {Valid : (Nat → Bool) → Prop}
    (hv_lt : v.toNat < s.n_nets.toNat)
    (htcap30 : s.tcap.toNat < 2 ^ 30) (htn_le : s.tn.toNat ≤ s.tcap.toNat)
    (hrspcap32 : s.rs_pcap.toNat < 2 ^ 32)
    (hrsN_cap : s.rs_n.toNat + s.tn.toNat ≤ s.rs_cap.toNat) (hpt_cap : pt ≤ s.rs_pcap.toNat)
    (hrsm_len : rsM'.length = rsM.length) (hrsl_len : rsL'.length = rsL.length)
    (hrsh_len : rsH'.length = rsH.length) (hrsp_len : rsPool'.length = rsPool.length)
    (hRules : ∀ σ, Valid σ → RulesRep s.modW σ s ruleOff ruleN rsM rsL rsH rsPool)
    (htEval : ∀ σ, Valid σ →
      polyEval s.modW σ srcPool srcTm srcTl srcTh s.tn.toNat =
        bv s.modW (σ (2 * v.toNat)))
    (hPrefIdx : ∀ k < s.rs_n.toNat,
      rsM'.getD k 0#32 = rsM.getD k 0#32 ∧ rsL'.getD k 0#64 = rsL.getD k 0#64 ∧
      rsH'.getD k 0#64 = rsH.getD k 0#64)
    (hPrefPool : ∀ idx < s.rs_ptop.toNat, rsPool'.getD idx 0#32 = rsPool.getD idx 0#32)
    (hSlices : ∀ k < s.rs_n.toNat + s.tn.toNat,
      MonoSliceOk rsPool' (rsM'.getD k 0#32).toNat pt)
    (hCorr : ∀ t < s.tn.toNat,
      symListAt rsPool' (rsM'.getD (s.rs_n.toNat + t) 0#32).toNat =
        symListAt srcPool (srcTm.getD t 0#32).toNat ∧
      rsL'.getD (s.rs_n.toNat + t) 0#64 = srcTl.getD t 0#64 ∧
      rsH'.getD (s.rs_n.toNat + t) 0#64 = srcTh.getD t 0#64) :
    let s' : ArCtxState :=
      { s with rs_n := BitVec.ofNat 32 (s.rs_n.toNat + s.tn.toNat), rs_ptop := BitVec.ofNat 64 pt }
    ∀ σ, Valid σ → RulesRep s'.modW σ s' (ruleOff.set v.toNat s.rs_n)
      (ruleN.set v.toNat s.tn) rsM' rsL' rsH' rsPool' := by
  intro s' σ hV
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hRules σ hV
  have hrs_pt32 : pt < 2 ^ 32 := Nat.lt_of_le_of_lt hpt_cap hrspcap32
  have hrsN_32 : s.rs_n.toNat + s.tn.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt hrsN_cap s.rs_cap.isLt
  have hs'n : s'.rs_n.toNat = s.rs_n.toNat + s.tn.toNat := by
    dsimp only [s']; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrsN_32]
  have hs'pt : s'.rs_ptop.toNat = pt := by
    dsimp only [s']; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hs'mod : s'.modW = s.modW := by simp only [ArCtxState.modW, s']
  refine ⟨by dsimp only [s']; simp; omega, by dsimp only [s']; simp; omega,
    by rw [hs'n]; dsimp only [s']; exact hrsN_cap,
    by rw [hs'pt]; dsimp only [s']; exact hpt_cap,
    by dsimp only [s']; omega, by dsimp only [s']; omega,
    by dsimp only [s']; omega, by dsimp only [s']; omega,
    by rw [hs'n, hs'pt]; exact hSlices,
    fun w hw hwn => ?_⟩
  have hw0 : w < s.n_nets.toNat := by dsimp only [s'] at hw; exact hw
  rw [hs'n]; dsimp only [s']
  by_cases hwv : w = v.toNat
  · subst hwv
    rw [getD_set_eq ruleOff 0#32 s.rs_n (by omega), getD_set_eq ruleN 0#32 s.tn (by omega),
      ite_eq_left rfl, ite_eq_left rfl]
    refine ⟨le_refl _, ?_⟩
    rw [hs'mod, ← htEval σ hV]
    exact polyEval_eq_polyEvalRange_of_prefix s.modW σ
      (pool1 := srcPool) (tm1 := srcTm) (pool2 := rsPool') (mOff2 := rsM')
      (tl1 := srcTl) (th1 := srcTh) (cl2 := rsL') (ch2 := rsH')
      (off := s.rs_n.toNat) (n := s.tn.toNat)
      (fun t ht => ⟨(hCorr t ht).1.symm, (hCorr t ht).2.1.symm, (hCorr t ht).2.2.symm⟩)
  · rw [getD_set_eq ruleN 0#32 s.tn (by omega), ite_eq_right hwv] at hwn
    rw [getD_set_eq ruleOff 0#32 s.rs_n (by omega), getD_set_eq ruleN 0#32 s.tn (by omega),
      ite_eq_right hwv, ite_eq_right hwv]
    obtain ⟨hoff_old, hev_old⟩ := h10 w hw0 hwn
    refine ⟨by omega, ?_⟩
    rw [hs'mod, hev_old]
    have h10' : ∀ t < (ruleN.getD w 0#32).toNat,
        MonoSliceOk rsPool' (rsM'.getD ((ruleOff.getD w 0#32).toNat + t) 0#32).toNat
          s.rs_ptop.toNat := by
      intro t ht
      have hoff_old' : (ruleOff.getD w 0#32).toNat + (ruleN.getD w 0#32).toNat ≤ s.rs_n.toNat :=
        hoff_old
      have hlt : (ruleOff.getD w 0#32).toNat + t < s.rs_n.toNat := by omega
      have hms := h9 _ hlt
      rw [(hPrefIdx _ hlt).1]
      exact ⟨hms.1, by rw [hPrefPool _ hms.1]; exact hms.2⟩
    exact polyEvalRange_congr_prefix s.modW σ
      (pool1 := rsPool') (pool2 := rsPool) (mOff1 := rsM') (mOff2 := rsM)
      (cl1 := rsL') (ch1 := rsH') (cl2 := rsL) (ch2 := rsH)
      (bd := s.rs_ptop.toNat) (lo := (ruleOff.getD w 0#32).toNat)
      (len := (ruleN.getD w 0#32).toNat) h10' (fun idx hidx => (hPrefPool idx hidx).symm)
      (fun t ht =>
        have hoff_old' : (ruleOff.getD w 0#32).toNat + (ruleN.getD w 0#32).toNat ≤ s.rs_n.toNat :=
          hoff_old
        have hlt : (ruleOff.getD w 0#32).toNat + t < s.rs_n.toNat := by omega
        have hk := hPrefIdx _ hlt; ⟨hk.1.symm, hk.2.1.symm, hk.2.2.symm⟩)

private theorem storeRule_pack_mem {cx : BitVec 64} {s s' : ArCtxState}
    {tm0 tm1 pool0 pool1 srcTm srcPool ruleOff' ruleN'
      rsM rsPool rsMC rsPoolC : List (BitVec 32)}
    {ts0 tl0 th0 ts1 tl1 th1 srcTl srcTh rsLC rsHC : List (BitVec 64)}
    {restT R : Mem 64 → Prop} {m : Mem 64}
    (htms : s'.tm = s.tm) (htss : s'.ts = s.ts) (htls : s'.tl = s.tl)
    (hths : s'.th = s.th) (hpools : s'.pool = s.pool)
    (hro : s'.rule_off = s.rule_off) (hrn : s'.rule_n = s.rule_n)
    (hrsm_ptr : s'.rs_m = s.rs_m) (hrsl_ptr : s'.rs_l = s.rs_l)
    (hrsh_ptr : s'.rs_h = s.rs_h) (hrsp_ptr : s'.rs_pool = s.rs_pool)
    (hsrc_p : srcPool = if s.pc.toNat = 0 then pool0 else pool1)
    (hsrc_m : srcTm = if s.tc.toNat = 0 then tm0 else tm1)
    (hsrc_l : srcTl = if s.tc.toNat = 0 then tl0 else tl1)
    (hsrc_h : srcTh = if s.tc.toNat = 0 then th0 else th1)
    (hrsmC_len : rsMC.length = rsM.length) (hrspC_len : rsPoolC.length = rsPool.length)
    (htBack : ∀ (s1 : ArCtxState) (tm' : List (BitVec 32)) (ts' tl' th' : List (BitVec 64))
        (pool' : List (BitVec 32)),
      s1.tm = s.tm → s1.ts = s.ts → s1.tl = s.tl → s1.th = s.th → s1.pool = s.pool →
      tm'.length = srcTm.length → ts'.length = (if s.tc.toNat = 0 then ts0 else ts1).length →
      tl'.length = srcTl.length → th'.length = srcTh.length → pool'.length = srcPool.length →
      tMem s1 (if s.tc.toNat = 0 then tm' else tm0) (if s.tc.toNat = 0 then tm1 else tm')
          (if s.tc.toNat = 0 then ts' else ts0) (if s.tc.toNat = 0 then tl' else tl0)
          (if s.tc.toNat = 0 then th' else th0) (if s.tc.toNat = 0 then ts1 else ts')
          (if s.tc.toNat = 0 then tl1 else tl') (if s.tc.toNat = 0 then th1 else th')
          (if s.pc.toNat = 0 then pool' else pool0)
          (if s.pc.toNat = 0 then pool1 else pool') =
        (array (t := i32) (s.pool.getD s.pc.toNat 0#64) pool' ⋆
         array (t := i32) (s.tm.getD s.tc.toNat 0#64) tm' ⋆
         array64 (s.ts.getD s.tc.toNat 0#64) ts' ⋆
         array64 (s.tl.getD s.tc.toNat 0#64) tl' ⋆
         array64 (s.th.getD s.tc.toNat 0#64) th' ⋆ restT))
    (hmF : (arCtxMem cx s' ⋆ array (t := i32) s.rs_m rsMC ⋆ array64 s.rs_l rsLC ⋆
      array64 s.rs_h rsHC ⋆ array (t := i32) s.rs_pool rsPoolC ⋆
      (array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
        array (t := i32) (s.tm.getD s.tc.toNat 0#64) srcTm ⋆
        array64 (s.tl.getD s.tc.toNat 0#64) srcTl ⋆
        array64 (s.th.getD s.tc.toNat 0#64) srcTh ⋆
        array (t := i32) s.rule_off ruleOff' ⋆ array (t := i32) s.rule_n ruleN' ⋆
        array64 (s.ts.getD s.tc.toNat 0#64) (if s.tc.toNat = 0 then ts0 else ts1) ⋆
        u32PadTail s.rs_m rsM.length ⋆ u32PadTail s.rs_pool rsPool.length ⋆ restT ⋆ R)) m) :
    (arCtxMem cx s' ⋆ array (t := i32) s'.rule_off ruleOff' ⋆
      array (t := i32) s'.rule_n ruleN' ⋆ rsMem s' rsMC rsLC rsHC rsPoolC ⋆
      tMem s' tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆ R) m := by
  have htC := htBack s' srcTm (if s.tc.toNat = 0 then ts0 else ts1) srcTl srcTh srcPool
    htms htss htls hths hpools rfl rfl rfl rfl rfl
  have ht_eq : (if s.tc.toNat = 0 then srcTm else tm0) = tm0 ∧
      (if s.tc.toNat = 0 then tm1 else srcTm) = tm1 ∧
      (if s.tc.toNat = 0 then (if s.tc.toNat = 0 then ts0 else ts1) else ts0) = ts0 ∧
      (if s.tc.toNat = 0 then srcTl else tl0) = tl0 ∧
      (if s.tc.toNat = 0 then srcTh else th0) = th0 ∧
      (if s.tc.toNat = 0 then ts1 else (if s.tc.toNat = 0 then ts0 else ts1)) = ts1 ∧
      (if s.tc.toNat = 0 then tl1 else srcTl) = tl1 ∧
      (if s.tc.toNat = 0 then th1 else srcTh) = th1 ∧
      (if s.pc.toNat = 0 then srcPool else pool0) = pool0 ∧
      (if s.pc.toNat = 0 then pool1 else srcPool) = pool1 := by
    rw [hsrc_m, hsrc_l, hsrc_h, hsrc_p]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> split <;> rfl
  rw [ht_eq.1, ht_eq.2.1, ht_eq.2.2.1, ht_eq.2.2.2.1, ht_eq.2.2.2.2.1,
    ht_eq.2.2.2.2.2.1, ht_eq.2.2.2.2.2.2.1, ht_eq.2.2.2.2.2.2.2.1,
    ht_eq.2.2.2.2.2.2.2.2.1, ht_eq.2.2.2.2.2.2.2.2.2] at htC
  rw [htC, rsMem_unfold, hro, hrn, hrsm_ptr, hrsl_ptr, hrsh_ptr, hrsp_ptr, hrsmC_len, hrspC_len]
  framecalc using hmF

private theorem storeRule_true_exit {cx : BitVec 64} {s : ArCtxState} {v : BitVec 32}
    {ruleOff ruleN rsM rsPool tm0 tm1 pool0 pool1 rsMC rsPoolC : List (BitVec 32)}
    {rsL rsH ts0 tl0 th0 ts1 tl1 th1 rsLC rsHC : List (BitVec 64)}
    {Valid : (Nat → Bool) → Prop} {restT R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]}
    {rsN pt : Nat} {iV : BitVec 32}
    (hv_lt : v.toNat < s.n_nets.toNat)
    (htcap30 : s.tcap.toNat < 2 ^ 30) (htn_le : s.tn.toNat ≤ s.tcap.toNat)
    (hrspcap32 : s.rs_pcap.toNat < 2 ^ 32)
    (hi_done : iV.toNat = s.tn.toNat) (hrsN_eq : rsN = s.rs_n.toNat + iV.toNat)
    (hrsN_le : rsN ≤ s.rs_cap.toNat) (hpt_le : pt ≤ s.rs_pcap.toNat)
    (hrsmC_len : rsMC.length = rsM.length) (hrslC_len : rsLC.length = rsL.length)
    (hrshC_len : rsHC.length = rsH.length) (hrspC_len : rsPoolC.length = rsPool.length)
    (hRules : ∀ σ, Valid σ → RulesRep s.modW σ s ruleOff ruleN rsM rsL rsH rsPool)
    (hrsSorted : RulesSorted rsPool rsM s.rs_n.toNat)
    (htSorted : ∀ i < s.tn.toNat,
      MonoSorted (if s.pc.toNat = 0 then pool0 else pool1)
        ((if s.tc.toNat = 0 then tm0 else tm1).getD i 0#32).toNat)
    (htEval : ∀ σ, Valid σ →
      polyEval s.modW σ (if s.pc.toNat = 0 then pool0 else pool1)
        (if s.tc.toNat = 0 then tm0 else tm1) (if s.tc.toNat = 0 then tl0 else tl1)
        (if s.tc.toNat = 0 then th0 else th1) s.tn.toNat =
        bv s.modW (σ (2 * v.toNat)))
    (hrsSlices : ∀ i < s.rs_n.toNat, MonoSliceOk rsPool (rsM.getD i 0#32).toNat s.rs_ptop.toNat)
    (hPrefIdx : ∀ k < s.rs_n.toNat,
      rsMC.getD k 0#32 = rsM.getD k 0#32 ∧ rsLC.getD k 0#64 = rsL.getD k 0#64 ∧
      rsHC.getD k 0#64 = rsH.getD k 0#64)
    (hPrefPool : ∀ idx < s.rs_ptop.toNat, rsPoolC.getD idx 0#32 = rsPool.getD idx 0#32)
    (hSlices : ∀ k < rsN, MonoSliceOk rsPoolC (rsMC.getD k 0#32).toNat pt ∧
      (rsPoolC.getD (rsMC.getD k 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hWords : monoTotalWords rsPoolC rsMC rsN ≤ pt)
    (hCorr : ∀ t < iV.toNat,
      symListAt rsPoolC (rsMC.getD (s.rs_n.toNat + t) 0#32).toNat =
        symListAt (if s.pc.toNat = 0 then pool0 else pool1)
          ((if s.tc.toNat = 0 then tm0 else tm1).getD t 0#32).toNat ∧
      rsLC.getD (s.rs_n.toNat + t) 0#64 = (if s.tc.toNat = 0 then tl0 else tl1).getD t 0#64 ∧
      rsHC.getD (s.rs_n.toNat + t) 0#64 = (if s.tc.toNat = 0 then th0 else th1).getD t 0#64)
    (htBack : ∀ (s1 : ArCtxState) (tm' : List (BitVec 32)) (ts' tl' th' : List (BitVec 64))
        (pool' : List (BitVec 32)),
      s1.tm = s.tm → s1.ts = s.ts → s1.tl = s.tl → s1.th = s.th → s1.pool = s.pool →
      tm'.length = (if s.tc.toNat = 0 then tm0 else tm1).length →
      ts'.length = (if s.tc.toNat = 0 then ts0 else ts1).length →
      tl'.length = (if s.tc.toNat = 0 then tl0 else tl1).length →
      th'.length = (if s.tc.toNat = 0 then th0 else th1).length →
      pool'.length = (if s.pc.toNat = 0 then pool0 else pool1).length →
      tMem s1 (if s.tc.toNat = 0 then tm' else tm0) (if s.tc.toNat = 0 then tm1 else tm')
          (if s.tc.toNat = 0 then ts' else ts0) (if s.tc.toNat = 0 then tl' else tl0)
          (if s.tc.toNat = 0 then th' else th0) (if s.tc.toNat = 0 then ts1 else ts')
          (if s.tc.toNat = 0 then tl1 else tl') (if s.tc.toNat = 0 then th1 else th')
          (if s.pc.toNat = 0 then pool' else pool0)
          (if s.pc.toNat = 0 then pool1 else pool') =
        (array (t := i32) (s.pool.getD s.pc.toNat 0#64) pool' ⋆
         array (t := i32) (s.tm.getD s.tc.toNat 0#64) tm' ⋆
         array64 (s.ts.getD s.tc.toNat 0#64) ts' ⋆ array64 (s.tl.getD s.tc.toNat 0#64) tl' ⋆
         array64 (s.th.getD s.tc.toNat 0#64) th' ⋆ restT))
    (hm : (arCtxMem cx
        { s with
            rs_n := BitVec.ofNat 32 (s.rs_n.toNat + s.tn.toNat),
            rs_ptop := BitVec.ofNat 64 pt } ⋆
      array (t := i32) s.rs_m rsMC ⋆ array64 s.rs_l rsLC ⋆ array64 s.rs_h rsHC ⋆
      array (t := i32) s.rs_pool rsPoolC ⋆
      array (t := i32) (s.pool.getD s.pc.toNat 0#64) (if s.pc.toNat = 0 then pool0 else pool1) ⋆
      array (t := i32) (s.tm.getD s.tc.toNat 0#64) (if s.tc.toNat = 0 then tm0 else tm1) ⋆
      array64 (s.tl.getD s.tc.toNat 0#64) (if s.tc.toNat = 0 then tl0 else tl1) ⋆
      array64 (s.th.getD s.tc.toNat 0#64) (if s.tc.toNat = 0 then th0 else th1) ⋆
      array (t := i32) s.rule_off (ruleOff.set v.toNat s.rs_n) ⋆
      array (t := i32) s.rule_n (ruleN.set v.toNat s.tn) ⋆
      array64 (s.ts.getD s.tc.toNat 0#64) (if s.tc.toNat = 0 then ts0 else ts1) ⋆
      u32PadTail s.rs_m rsM.length ⋆ u32PadTail s.rs_pool rsPool.length ⋆ restT ⋆ R) m)
    (hQ : ∀ (ok : Bool) (s' : ArCtxState) (ruleOff' ruleN' rsM' : List (BitVec 32))
        (rsL' rsH' : List (BitVec 64)) (rsPool' : List (BitVec 32)) (m' : Mem 64),
      s'.rs_n.toNat ≤ s.rs_cap.toNat → s'.rs_ptop.toNat ≤ s.rs_pcap.toNat →
      s' = { s with rs_n := s'.rs_n, rs_ptop := s'.rs_ptop } →
      ruleOff'.length = ruleOff.length → ruleN'.length = ruleN.length →
      rsM'.length = rsM.length → rsL'.length = rsL.length →
      rsH'.length = rsH.length → rsPool'.length = rsPool.length →
      (ok = true →
        (∀ σ, Valid σ → RulesRep s'.modW σ s' ruleOff' ruleN' rsM' rsL' rsH' rsPool') ∧
        RulesSorted rsPool' rsM' s'.rs_n.toNat ∧
        monoTotalWords rsPool' rsM' s'.rs_n.toNat ≤ s'.rs_ptop.toNat ∧
        (∀ bd : Nat, SymsBound rsPool rsM s.rs_n.toNat bd →
          SymsBound (if s.pc.toNat = 0 then pool0 else pool1)
            (if s.tc.toNat = 0 then tm0 else tm1) s.tn.toNat bd →
          SymsBound rsPool' rsM' s'.rs_n.toNat bd) ∧
        (∀ i < s'.rs_n.toNat,
          (rsPool'.getD (rsM'.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)) →
      (arCtxMem cx s' ⋆ array (t := i32) s'.rule_off ruleOff' ⋆
        array (t := i32) s'.rule_n ruleN' ⋆ rsMem s' rsM' rsL' rsH' rsPool' ⋆
        tMem s' tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆ R) m' →
      Q (ok, ⟨⟩) m') :
    Q (true, ⟨⟩) m := by
  have hrsN_done : rsN = s.rs_n.toNat + s.tn.toNat := by rw [hrsN_eq, hi_done]
  let s' : ArCtxState :=
    { s with rs_n := BitVec.ofNat 32 (s.rs_n.toNat + s.tn.toNat), rs_ptop := BitVec.ofNat 64 pt }
  have hDone := storeRule_done_rulesRep hv_lt htcap30 htn_le hrspcap32 (by omega) hpt_le
    hrsmC_len hrslC_len hrshC_len hrspC_len hRules htEval hPrefIdx hPrefPool
    (fun k hk => (hSlices k (by rw [hrsN_done]; exact hk)).1)
    (fun t ht => hCorr t (by rw [hi_done]; exact ht))
  have hm2' := storeRule_pack_mem (s := s) (s' := s')
    (srcTm := if s.tc.toNat = 0 then tm0 else tm1)
    (srcTl := if s.tc.toNat = 0 then tl0 else tl1)
    (srcTh := if s.tc.toNat = 0 then th0 else th1)
    (srcPool := if s.pc.toNat = 0 then pool0 else pool1)
    (ruleOff' := ruleOff.set v.toNat s.rs_n) (ruleN' := ruleN.set v.toNat s.tn)
    (restT := restT) (R := R) (m := m) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl hrsmC_len hrspC_len htBack (by dsimp only [s']; framecalc using hm)
  have hs'n_toNat : s'.rs_n.toNat = s.rs_n.toNat + s.tn.toNat := by
    dsimp only [s']; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := s.rs_cap.isLt; omega)]
  have hs'pt_toNat : s'.rs_ptop.toNat = pt := by
    dsimp only [s']; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := s.rs_pcap.isLt; omega)]
  refine hQ true s' (ruleOff.set v.toNat s.rs_n) (ruleN.set v.toNat s.tn)
    rsMC rsLC rsHC rsPoolC m (by rw [hs'n_toNat]; omega) (by rw [hs'pt_toNat]; omega)
    rfl (by simp) (by simp) hrsmC_len hrslC_len hrshC_len hrspC_len (fun _ => ?_) hm2'
  refine ⟨hDone, fun k hk => ?_, ?_, fun bd hSbRs hSbT k hk x hx => ?_, fun k hk => ?_⟩
  · rw [hs'n_toNat, ← hrsN_done] at hk
    by_cases hkn : k < s.rs_n.toNat
    · have hsm := hrsSlices k hkn
      have hsy : symListAt rsPool (rsM.getD k 0#32).toNat =
          symListAt rsPoolC (rsMC.getD k 0#32).toNat := by
        rw [(hPrefIdx k hkn).1]
        simp only [symListAt, hPrefPool _ hsm.1]
        exact List.map_congr_left fun r hr => by
          have := List.mem_range.mp hr; have := hsm.2
          rw [hPrefPool _ (by omega)]
      exact monoSorted_congr hsy (hrsSorted k hkn)
    · have hkt : k - s.rs_n.toNat < s.tn.toNat := by omega
      have hc := (hCorr (k - s.rs_n.toNat) (by rw [hi_done]; exact hkt)).1
      rw [show s.rs_n.toNat + (k - s.rs_n.toNat) = k by omega] at hc
      exact monoSorted_congr hc.symm (htSorted (k - s.rs_n.toNat) hkt)
  · rw [hs'n_toNat, hs'pt_toNat, ← hrsN_done]; exact hWords
  · rw [hs'n_toNat, ← hrsN_done] at hk
    by_cases hkn : k < s.rs_n.toNat
    · have hsm := hrsSlices k hkn
      have hsy : symListAt rsPool (rsM.getD k 0#32).toNat =
          symListAt rsPoolC (rsMC.getD k 0#32).toNat := by
        rw [(hPrefIdx k hkn).1]
        simp only [symListAt, hPrefPool _ hsm.1]
        exact List.map_congr_left fun r hr => by
          have := List.mem_range.mp hr; have := hsm.2
          rw [hPrefPool _ (by omega)]
      rw [← hsy] at hx
      exact hSbRs k hkn x hx
    · have hkt : k - s.rs_n.toNat < s.tn.toNat := by omega
      have hc := (hCorr (k - s.rs_n.toNat) (by rw [hi_done]; exact hkt)).1
      rw [show s.rs_n.toNat + (k - s.rs_n.toNat) = k by omega] at hc
      rw [hc] at hx
      exact hSbT (k - s.rs_n.toNat) hkt x hx
  · rw [hs'n_toNat, ← hrsN_done] at hk; exact (hSlices k hk).2

/-! ## 2. WP Proof: `ar_store_rule_wp` -/

private c0_subexpr! storeRuleOuterExpr from ar_store_rule_body at [to_group 1]

private c0_subexpr! storeRuleCopyExpr from ar_store_rule_body at
  [to_group 1, body 0, to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1]

private theorem storeRule_copy_loop_wp (Γ : T.Env)
    {cx srcPoolPtr mPtr : BitVec 64} {s : ArCtxState}
    {srcPool rsPoolC : List (BitVec 32)} {Rj : Mem 64 → Prop}
    {J : Cont [i32]} {iV mlen : BitVec 32} {rsN pt mOff : Nat}
    {Q : Post [.bool]} {X : XPost} {m0 : Mem 64}
    (hrsN_lt : rsN < s.rs_cap.toNat) (hrscap30 : s.rs_cap.toNat < 2 ^ 30)
    (hrspcap32 : s.rs_pcap.toNat < 2 ^ 32)
    (hpt_add : pt + mlen.toNat + 1 ≤ s.rs_pcap.toNat)
    (hm_end : mOff + (mlen.toNat + 1) ≤ srcPool.length)
    (hrsp_len : s.rs_pcap.toNat ≤ rsPoolC.length)
    (hmPtr : mPtr = srcPoolPtr + BitVec.ofNat 64 (4 * mOff))
    (hm0 : (arCtxMem cx { s with rs_n := BitVec.ofNat 32 rsN, rs_ptop := BitVec.ofNat 64 pt } ⋆
      array (t := i32) s.rs_pool rsPoolC ⋆ array (t := i32) srcPoolPtr srcPool ⋆ Rj) m0)
    (hDone : ∀ (rsPJ : List (BitVec 32)) (m' : Mem 64),
      rsPJ.length = rsPoolC.length →
      (∀ q < pt, rsPJ.getD q 0#32 = rsPoolC.getD q 0#32) →
      (∀ r ≤ mlen.toNat, rsPJ.getD (pt + r) 0#32 = srcPool.getD (mOff + r) 0#32) →
      (arCtxMem cx
          { s with
            rs_n := BitVec.ofNat 32 (rsN + 1),
            rs_ptop := BitVec.ofNat 64 (pt + mlen.toNat + 1) } ⋆
        array (t := i32) s.rs_pool rsPJ ⋆ array (t := i32) srcPoolPtr srcPool ⋆ Rj) m' →
      J (iV + 1#32, ⟨⟩) m') :
    wp Γ Q X (storeRuleCopyExpr cx (J, ()) iV mPtr mlen) m0 := by
  subst hmPtr
  let sC : ArCtxState := { s with rs_n := BitVec.ofNat 32 rsN, rs_ptop := BitVec.ofNat 64 pt }
  have hrsN_toNat : (BitVec.ofNat 32 rsN).toNat = rsN := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpt_toNat : (BitVec.ofNat 64 pt).toNat = pt := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  delta storeRuleCopyExpr
  refine wp_loop_group (fun remj ⟨jV, ⟨⟩⟩ mJ =>
      jV.toNat ≤ mlen.toNat + 1 ∧ remj = mlen.toNat + 1 - jV.toNat ∧
      ∃ rsPJ : List (BitVec 32), rsPJ.length = rsPoolC.length ∧
        (∀ q < pt, rsPJ.getD q 0#32 = rsPoolC.getD q 0#32) ∧
        (∀ r < jV.toNat, rsPJ.getD (pt + r) 0#32 = srcPool.getD (mOff + r) 0#32) ∧
        (arCtxMem cx sC ⋆ array (t := i32) s.rs_pool rsPJ ⋆
          array (t := i32) srcPoolPtr srcPool ⋆ Rj) mJ) ?_ ?_
  · intro Jj remj ⟨jV, ⟨⟩⟩ mJ hrecj ⟨hj_le, _, rsPJ, hrspJ_len, hOld, hCopied, hmJ⟩
    sym =>
      peel_blocks; fstep; fstep
      · ftactic =>
          have hj_ml : jV.toNat ≤ mlen.toNat := by c0_grind
          have hj_src : mOff + jV.toNat < srcPool.length := by omega
          have hj_dst : pt + jV.toNat < rsPJ.length := by omega
          have hjp1 : (jV + 1#32).toNat = jV.toNat + 1 := bv32_succ_toNat (by omega)
          have hptj_toNat : (BitVec.ofNat 64 pt + BitVec.setWidth 64 jV).toNat =
              pt + jV.toNat := by
            rw [BitVec.toNat_add, BitVec.toNat_setWidth, hpt_toNat,
              Nat.mod_eq_of_lt (by have := jV.isLt; omega), Nat.mod_eq_of_lt (by omega)]
        fsteps_nogrp
        ftactic =>
          refine hrecj (mlen.toNat + 1 - (jV + 1#32).toNat) (jV + 1#32, ⟨⟩) _ (by omega)
            ⟨by omega, rfl, rsPJ.set (pt + jV.toNat) (srcPool[mOff + jV.toNat]'hj_src),
              by simp [hrspJ_len], fun q hq => ?_, fun r hr => ?_, ?_⟩
          · rw [getD_set_eq rsPJ 0#32 _ hj_dst, ite_eq_right (by omega)]
            exact hOld q hq
          · rw [getD_set_eq rsPJ 0#32 _ hj_dst]
            by_cases hrj : r = jV.toNat
            · subst hrj; rw [ite_eq_left rfl, getD_eq_getElem srcPool 0#32 hj_src]
            · rw [ite_eq_right (by omega)]; exact hCopied r (by rw [hjp1] at hr; omega)
          · rw [hptj_toNat] at *; framecalc
      · ftactic =>
          have hj_done : jV.toNat = mlen.toNat + 1 := by c0_grind
        fsteps_nogrp
        ftactic =>
          have hCopied' : ∀ r ≤ mlen.toNat,
              rsPJ.getD (pt + r) 0#32 = srcPool.getD (mOff + r) 0#32 :=
            fun r hr => hCopied r (by omega)
          have hpt'_eq :
              BitVec.ofNat 64 pt + BitVec.setWidth 64 mlen + (1 : BitVec 64) =
                BitVec.ofNat 64 (pt + mlen.toNat + 1) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
              show ((1 : BitVec 64)).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega : pt < 2 ^ 64),
              Nat.mod_eq_of_lt (by have := mlen.isLt; omega : mlen.toNat < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : pt + mlen.toNat < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : pt + mlen.toNat + 1 < 2 ^ 64)]
          have hrsn'_eq : BitVec.ofNat 32 rsN + (1 : BitVec 32) = BitVec.ofNat 32 (rsN + 1) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
              show ((1 : BitVec 32)).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega : rsN < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : rsN + 1 < 2 ^ 32)]
          try refine FC.Head.head_wp_jump rfl rfl ?_
          refine hDone rsPJ _ hrspJ_len hOld hCopied' ?_
          dsimp only [sC] at *
          try rw [hpt'_eq] at *
          try rw [hrsn'_eq] at *
          framecalc
  · intro Jj hJj
    exact FC.Head.head_wp_jump rfl rfl (hJj (mlen.toNat + 1) (0#32, ⟨⟩) m0
      ⟨Nat.zero_le _, rfl, rsPoolC, rfl, fun _ _ => rfl,
        fun _ hr => absurd hr (Nat.not_lt_zero _), hm0⟩)

private theorem storeRule_outer_loop_wp (Γ : T.Env)
    {cx : BitVec 64} {v : BitVec 32} {s : ArCtxState}
    {ruleOff ruleN rsM rsPool srcPool srcTm : List (BitVec 32)}
    {rsL rsH srcTl srcTh : List (BitVec 64)}
    {Rro : Mem 64 → Prop}
    {Q : Post [.bool]} {X : XPost} {m0 : Mem 64}
    (hv_lt : v.toNat < s.n_nets.toNat) (htcap30 : s.tcap.toNat < 2 ^ 30)
    (htn_le : s.tn.toNat ≤ s.tcap.toNat)
    (hrscap30 : s.rs_cap.toNat < 2 ^ 30) (hrspcap32 : s.rs_pcap.toNat < 2 ^ 32)
    (htm_len : s.tcap.toNat ≤ srcTm.length)
    (htl_len : s.tcap.toNat ≤ srcTl.length) (hth_len : s.tcap.toNat ≤ srcTh.length)
    (hroff_len : s.n_nets.toNat ≤ ruleOff.length) (hrn_len : s.n_nets.toNat ≤ ruleN.length)
    (hrsn_le : s.rs_n.toNat ≤ s.rs_cap.toNat) (hrspt_le : s.rs_ptop.toNat ≤ s.rs_pcap.toNat)
    (hrsm_len : s.rs_cap.toNat ≤ rsM.length) (hrsl_len : s.rs_cap.toNat ≤ rsL.length)
    (hrsh_len : s.rs_cap.toNat ≤ rsH.length) (hrsp_len : s.rs_pcap.toNat ≤ rsPool.length)
    (hrsSlices : ∀ i < s.rs_n.toNat, MonoSliceOk rsPool (rsM.getD i 0#32).toNat s.rs_ptop.toNat)
    (hrsOk32 : ∀ i < s.rs_n.toNat,
      (rsPool.getD (rsM.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hrsWords : monoTotalWords rsPool rsM s.rs_n.toNat ≤ s.rs_ptop.toNat)
    (htSlices : ∀ i < s.tn.toNat,
      MonoSliceOk srcPool (srcTm.getD i 0#32).toNat srcPool.length ∧
      (srcPool.getD (srcTm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hm0 : (arCtxMem cx s ⋆ array (t := i32) s.rs_m rsM ⋆ array64 s.rs_l rsL ⋆
      array64 s.rs_h rsH ⋆ array (t := i32) s.rs_pool rsPool ⋆
      array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
      array (t := i32) (s.tm.getD s.tc.toNat 0#64) srcTm ⋆
      array64 (s.tl.getD s.tc.toNat 0#64) srcTl ⋆
      array64 (s.th.getD s.tc.toNat 0#64) srcTh ⋆
      array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆ Rro) m0)
    (hFail : ∀ (rsN pt : Nat) (rsMC rsPoolC : List (BitVec 32)) (rsLC rsHC : List (BitVec 64))
        (mF : Mem 64),
      rsN ≤ s.rs_cap.toNat → pt ≤ s.rs_pcap.toNat →
      rsMC.length = rsM.length → rsLC.length = rsL.length →
      rsHC.length = rsH.length → rsPoolC.length = rsPool.length →
      (arCtxMem cx { s with rs_n := BitVec.ofNat 32 rsN, rs_ptop := BitVec.ofNat 64 pt } ⋆
        array (t := i32) s.rs_m rsMC ⋆ array64 s.rs_l rsLC ⋆
        array64 s.rs_h rsHC ⋆ array (t := i32) s.rs_pool rsPoolC ⋆
        array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
        array (t := i32) (s.tm.getD s.tc.toNat 0#64) srcTm ⋆
        array64 (s.tl.getD s.tc.toNat 0#64) srcTl ⋆
        array64 (s.th.getD s.tc.toNat 0#64) srcTh ⋆
        array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆ Rro) mF →
      Q (false, ⟨⟩) mF)
    (hExit : ∀ (rsN pt : Nat) (iV : BitVec 32)
        (rsMC rsPoolC : List (BitVec 32)) (rsLC rsHC : List (BitVec 64)) (mE : Mem 64),
      iV.toNat = s.tn.toNat → rsN = s.rs_n.toNat + iV.toNat →
      rsN ≤ s.rs_cap.toNat → pt ≤ s.rs_pcap.toNat →
      rsMC.length = rsM.length → rsLC.length = rsL.length →
      rsHC.length = rsH.length → rsPoolC.length = rsPool.length →
      (∀ k < s.rs_n.toNat, rsMC.getD k 0#32 = rsM.getD k 0#32 ∧
        rsLC.getD k 0#64 = rsL.getD k 0#64 ∧ rsHC.getD k 0#64 = rsH.getD k 0#64) →
      (∀ idx < s.rs_ptop.toNat, rsPoolC.getD idx 0#32 = rsPool.getD idx 0#32) →
      (∀ k < rsN, MonoSliceOk rsPoolC (rsMC.getD k 0#32).toNat pt ∧
        (rsPoolC.getD (rsMC.getD k 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) →
      monoTotalWords rsPoolC rsMC rsN ≤ pt →
      (∀ t < iV.toNat,
        symListAt rsPoolC (rsMC.getD (s.rs_n.toNat + t) 0#32).toNat =
          symListAt srcPool (srcTm.getD t 0#32).toNat ∧
        rsLC.getD (s.rs_n.toNat + t) 0#64 = srcTl.getD t 0#64 ∧
        rsHC.getD (s.rs_n.toNat + t) 0#64 = srcTh.getD t 0#64) →
      (arCtxMem cx
          { s with
            rs_n := BitVec.ofNat 32 (s.rs_n.toNat + s.tn.toNat),
            rs_ptop := BitVec.ofNat 64 pt } ⋆
        array (t := i32) s.rs_m rsMC ⋆ array64 s.rs_l rsLC ⋆
        array64 s.rs_h rsHC ⋆ array (t := i32) s.rs_pool rsPoolC ⋆
        array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
        array (t := i32) (s.tm.getD s.tc.toNat 0#64) srcTm ⋆
        array64 (s.tl.getD s.tc.toNat 0#64) srcTl ⋆
        array64 (s.th.getD s.tc.toNat 0#64) srcTh ⋆
        array (t := i32) s.rule_off (ruleOff.set v.toNat s.rs_n) ⋆
        array (t := i32) s.rule_n (ruleN.set v.toNat s.tn) ⋆ Rro) mE →
      Q (true, ⟨⟩) mE) :
    wp Γ Q X (storeRuleOuterExpr cx v s.rs_n
      (s.pool.getD s.pc.toNat 0#64) (s.tm.getD s.tc.toNat 0#64)
      (s.tl.getD s.tc.toNat 0#64) (s.th.getD s.tc.toNat 0#64)) m0 := by
  delta storeRuleOuterExpr
  refine wp_loop_group (fun rem ⟨iV, ⟨⟩⟩ mL =>
      iV.toNat ≤ s.tn.toNat ∧ rem = s.tn.toNat - iV.toNat ∧
      ∃ (rsN pt : Nat) (rsMC rsPoolC : List (BitVec 32)) (rsLC rsHC : List (BitVec 64)),
        rsN = s.rs_n.toNat + iV.toNat ∧ rsN ≤ s.rs_cap.toNat ∧
        s.rs_ptop.toNat ≤ pt ∧ pt ≤ s.rs_pcap.toNat ∧
        rsMC.length = rsM.length ∧ rsLC.length = rsL.length ∧
        rsHC.length = rsH.length ∧ rsPoolC.length = rsPool.length ∧
        (∀ k < s.rs_n.toNat, rsMC.getD k 0#32 = rsM.getD k 0#32 ∧
          rsLC.getD k 0#64 = rsL.getD k 0#64 ∧ rsHC.getD k 0#64 = rsH.getD k 0#64) ∧
        (∀ idx < s.rs_ptop.toNat, rsPoolC.getD idx 0#32 = rsPool.getD idx 0#32) ∧
        (∀ k < rsN, MonoSliceOk rsPoolC (rsMC.getD k 0#32).toNat pt ∧
          (rsPoolC.getD (rsMC.getD k 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
        monoTotalWords rsPoolC rsMC rsN ≤ pt ∧
        (∀ t < iV.toNat,
          symListAt rsPoolC (rsMC.getD (s.rs_n.toNat + t) 0#32).toNat =
            symListAt srcPool (srcTm.getD t 0#32).toNat ∧
          rsLC.getD (s.rs_n.toNat + t) 0#64 = srcTl.getD t 0#64 ∧
          rsHC.getD (s.rs_n.toNat + t) 0#64 = srcTh.getD t 0#64) ∧
        (arCtxMem cx { s with rs_n := BitVec.ofNat 32 rsN, rs_ptop := BitVec.ofNat 64 pt } ⋆
          array (t := i32) s.rs_m rsMC ⋆ array64 s.rs_l rsLC ⋆
          array64 s.rs_h rsHC ⋆ array (t := i32) s.rs_pool rsPoolC ⋆
          array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
          array (t := i32) (s.tm.getD s.tc.toNat 0#64) srcTm ⋆
          array64 (s.tl.getD s.tc.toNat 0#64) srcTl ⋆
          array64 (s.th.getD s.tc.toNat 0#64) srcTh ⋆
          array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆ Rro) mL)
    ?_ ?_
  · intro J rem ⟨iV, ⟨⟩⟩ mL hrec
      ⟨hi_le, _, rsN, pt, rsMC, rsPoolC, rsLC, rsHC, hrsN_eq, hrsN_le, hpt_ge, hpt_le,
        hrsmC_len, hrslC_len, hrshC_len, hrspC_len, hPrefIdx, hPrefPool, hSlices,
        hWords, hCorr, hmL⟩
    have hrsN_toNat : (BitVec.ofNat 32 rsN).toNat = rsN := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := s.rs_cap.isLt; omega)]
    have hpt_toNat : (BitVec.ofNat 64 pt).toNat = pt := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := s.rs_pcap.isLt; omega)]
    have hv_ro : v.toNat < ruleOff.length := by omega
    have hv_rn : v.toNat < ruleN.length := by omega
    sym =>
      peel_blocks; fstep; fstep; fstep; fstep
      · ftactic =>
          have hi_lt : iV.toNat < s.tn.toNat := by c0_grind
          have hi_tm : iV.toNat < srcTm.length := by omega
          have hi_tl : iV.toNat < srcTl.length := by omega
          have hi_th : iV.toNat < srcTh.length := by omega
          let mOff32 := srcTm[iV.toNat]'hi_tm
          have hmOff_eq : mOff32.toNat = (srcTm.getD iV.toNat 0#32).toNat := by
            dsimp only [mOff32]; rw [← getD_eq_getElem srcTm 0#32 hi_tm]
          have htSl := (htSlices iV.toNat hi_lt).1
          have htOk32 := (htSlices iV.toNat hi_lt).2
          rw [← hmOff_eq] at htSl htOk32
          have hm_len_pool : mOff32.toNat < srcPool.length := by have := htSl.1; omega
          let mlen := srcPool[mOff32.toNat]'hm_len_pool
          have hmlen_eq : mlen.toNat = (srcPool.getD mOff32.toNat 0#32).toNat := by
            dsimp only [mlen]; rw [← getD_eq_getElem srcPool 0#32 hm_len_pool]
          have hmlen32 : mlen.toNat + 1 < 2 ^ 32 := by rw [hmlen_eq]; exact htOk32
          have hm_end : mOff32.toNat + (mlen.toNat + 1) ≤ srcPool.length := by
            have := htSl.2; rw [← hmlen_eq] at this; omega
        fsteps_nogrp
        · ftactic =>
            exact hFail rsN pt rsMC rsPoolC rsLC rsHC _ hrsN_le hpt_le hrsmC_len hrslC_len
              hrshC_len hrspC_len (by framecalc)
        · ftactic =>
            exact hFail rsN pt rsMC rsPoolC rsLC rsHC _ hrsN_le hpt_le hrsmC_len hrslC_len
              hrshC_len hrspC_len (by framecalc)
        · ftactic =>
            have hrsN_lt : rsN < s.rs_cap.toNat := by
              have : ¬ (BitVec.ofNat 32 rsN).ult s.rs_cap = false := by c0_grind
              rw [Bool.not_eq_false, BitVec.ult_iff_toNat_lt, hrsN_toNat] at this
              exact this
            have hpt_add : pt + mlen.toNat + 1 ≤ s.rs_pcap.toNat := by
              dsimp only [mlen, mOff32]; c0_grind
            clear hmL
            let rsM' := rsMC.set rsN (BitVec.ofNat 32 pt)
            let rsL' := rsLC.set rsN (srcTl[iV.toNat]'hi_tl)
            let rsH' := rsHC.set rsN (srcTh[iV.toNat]'hi_th)
            have hrs_val : (BitVec.ofNat 64 pt).setWidth 32 = BitVec.ofNat 32 pt := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : pt < 2 ^ 32),
                Nat.mod_eq_of_lt (by omega : pt < 2 ^ 64)]
            have hmPtr : s.pool.getD s.pc.toNat 0#64 + BitVec.setWidth 64 mOff32 * 4#64 =
                s.pool.getD s.pc.toNat 0#64 + BitVec.ofNat 64 (4 * mOff32.toNat) := by
              congr 1; apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                Nat.mul_comm 4 mOff32.toNat]
            refine FC.Ext.wp_congr_expr rfl ?_
            refine storeRule_copy_loop_wp (rsPoolC := rsPoolC)
              (Rj := array (t := i32) s.rs_m rsM' ⋆
                array64 s.rs_l rsL' ⋆ array64 s.rs_h rsH' ⋆
                array (t := i32) (s.tm.getD s.tc.toNat 0#64) srcTm ⋆
                array64 (s.tl.getD s.tc.toNat 0#64) srcTl ⋆
                array64 (s.th.getD s.tc.toNat 0#64) srcTh ⋆
                array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆ Rro)
              Γ hrsN_lt hrscap30 hrspcap32 hpt_add hm_end
                (by omega : s.rs_pcap.toNat ≤ rsPoolC.length)
              hmPtr ?_ ?_
            · dsimp only [rsM', rsL', rsH']
              rw [← hrs_val]
              framecalc
            · intro rsPJ m' hrspJ_len hOld hCopied hm'
              have hstep := storeRule_step_inv hrsN_eq hpt_ge hPrefIdx hPrefPool
                hSlices hWords hCorr (by omega) (by omega) (by omega)
                hmOff_eq.symm hmlen_eq.symm hmlen32 (by omega) hOld hCopied
                (show srcTl[iV.toNat]'hi_tl = srcTl.getD iV.toNat 0#64 by
                  rw [← getD_eq_getElem srcTl 0#64 hi_tl])
                (show srcTh[iV.toNat]'hi_th = srcTh.getD iV.toNat 0#64 by
                  rw [← getD_eq_getElem srcTh 0#64 hi_th])
              have hip1 : (iV + 1#32).toNat = iV.toNat + 1 := bv32_succ_toNat (by omega)
              refine hrec (s.tn.toNat - (iV + 1#32).toNat) (iV + 1#32, ⟨⟩) m' (by omega)
                ⟨by omega, rfl, rsN + 1, pt + mlen.toNat + 1, rsM', rsPJ, rsL', rsH',
                  by omega, by omega, by omega, hpt_add,
                  by simp [rsM', hrsmC_len], by simp [rsL', hrslC_len],
                  by simp [rsH', hrshC_len], hrspJ_len.trans hrspC_len,
                  hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1,
                  by rw [hip1]; exact hstep.2.2.2.2, ?_⟩
              exact sep_cast hm' (by ac_rfl)
      · ftactic =>
          have hi_done : iV.toNat = s.tn.toNat := by c0_grind
          have hrsN_done : rsN = s.rs_n.toNat + s.tn.toNat := by rw [hrsN_eq, hi_done]
        fsteps_nogrp
        ftactic =>
          refine hExit rsN pt iV rsMC rsPoolC rsLC rsHC _ hi_done hrsN_eq hrsN_le hpt_le
            hrsmC_len hrslC_len hrshC_len hrspC_len hPrefIdx hPrefPool hSlices hWords hCorr ?_
          rw [hrsN_done] at *
          framecalc
  · intro J hJ
    exact FC.Head.head_wp_jump rfl rfl (hJ s.tn.toNat (0#32, ⟨⟩) m0
      ⟨Nat.zero_le _, rfl, s.rs_n.toNat, s.rs_ptop.toNat, rsM, rsPool, rsL, rsH,
        by simp, hrsn_le, le_refl _, hrspt_le, rfl, rfl, rfl, rfl,
        fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl,
        fun k hk => ⟨hrsSlices k hk, hrsOk32 k hk⟩,
        hrsWords, fun _ ht => absurd ht (Nat.not_lt_zero _),
        by simp only [BitVec.ofNat_toNat]; exact hm0⟩)

/-- WP soundness proof for `ar_store_rule` against `arStoreRuleSpec`. -/
public theorem ar_store_rule_wp (Γ : T.Env) :
    ∀ xs m Q X, arStoreRuleSpec xs m Q X → Func.wp Γ ar_store_rule_body xs m Q X := by
  rintro ⟨cx, v, ⟨⟩⟩ m Q X
    ⟨s, ruleOff, ruleN, rsM, rsL, rsH, rsPool, tm0, tm1, ts0, tl0, th0, ts1, tl1, th1,
      pool0, pool1, Valid, R, hpc, htc, hv_lt, htn_le, htcap30, hpcap32, hrscap30, hrspcap32,
      htm0_len, htm1_len, htl0_len, hth0_len, htl1_len, hth1_len, hp0_len, hp1_len,
      hNonEmpty, hRules, hrsSorted, hrsWords, hrsOk32, htSlices, htSorted, htWords, htEval, hm, hQ⟩
  obtain ⟨σ₀, hV₀⟩ := hNonEmpty
  obtain ⟨hroff_len, hrn_len, hrsn_le, hrspt_le, hrsm_len, hrsl_len, hrsh_len, hrsp_len,
    hrsSlices, _⟩ := hRules σ₀ hV₀
  let srcPool := if s.pc.toNat = 0 then pool0 else pool1
  let srcTm := if s.tc.toNat = 0 then tm0 else tm1
  let srcTl := if s.tc.toNat = 0 then tl0 else tl1
  let srcTh := if s.tc.toNat = 0 then th0 else th1
  have htm_len : s.tcap.toNat ≤ srcTm.length := by dsimp only [srcTm]; split <;> assumption
  have htl_len : s.tcap.toNat ≤ srcTl.length := by dsimp only [srcTl]; split <;> assumption
  have hth_len : s.tcap.toNat ≤ srcTh.length := by dsimp only [srcTh]; split <;> assumption
  obtain ⟨restT, htEq, htBack⟩ :=
    tMem_focus_cur s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 hpc htc
  let Rro : Mem 64 → Prop :=
    array64 (s.ts.getD s.tc.toNat 0#64) (if s.tc.toNat = 0 then ts0 else ts1) ⋆
    u32PadTail s.rs_m rsM.length ⋆ u32PadTail s.rs_pool rsPool.length ⋆ restT ⋆ R
  obtain ⟨R0_opq, hR0, hm0_only⟩ :
      ∃ R0_opq : Mem 64 → Prop,
        R0_opq = (array (t := i32) s.rs_m rsM ⋆ array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆
          array (t := i32) s.rs_pool rsPool ⋆
          array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
          array (t := i32) (s.tm.getD s.tc.toNat 0#64) srcTm ⋆
          array64 (s.tl.getD s.tc.toNat 0#64) srcTl ⋆
          array64 (s.th.getD s.tc.toNat 0#64) srcTh ⋆
          array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆ Rro) ∧
        (arCtxMem cx s ⋆ R0_opq) m :=
    ⟨_, rfl, by
      have hm0 := hm; rw [rsMem_unfold, htEq] at hm0; dsimp only [Rro]; framecalc using hm0⟩
  clear hm htEq
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [hR0] at hm0_only
      clear hR0
      dsimp +zetaDelta only []
      repeat (first
        | (rename_i _x; have _ : BitVec 64 := _x; clear this _x)
        | (rename_i _x; have _ : BitVec 32 := _x; clear this _x))
      repeat rw [arCtx_pool_slice _ s.pc.toNat hpc]
      repeat rw [arCtx_tm_slice _ s.tc.toNat htc]
      repeat rw [arCtx_tl_slice _ s.tc.toNat htc]
      repeat rw [arCtx_th_slice _ s.tc.toNat htc]
      dsimp only [ArCtxState.toArCtx, ArCtx.set_rs_n, ArCtx.set_pc, ArCtx.set_tc]
      repeat rw [mkC0Arr_get _ _ _ _ hpc]
      repeat rw [mkC0Arr_get _ _ _ _ htc]
      refine FC.Ext.wp_congr_expr rfl ?_
      refine storeRule_outer_loop_wp Γ hv_lt htcap30 htn_le hrscap30
        hrspcap32 htm_len htl_len hth_len hroff_len hrn_len hrsn_le hrspt_le
        hrsm_len hrsl_len hrsh_len hrsp_len hrsSlices hrsOk32 hrsWords
        (fun i hi => ⟨⟨(htSlices i hi).1.1, (htSlices i hi).1.2⟩, (htSlices i hi).2⟩)
        (by framecalc using hm0_only) ?_ ?_
      · intro rsN pt rsMC rsPoolC rsLC rsHC mF hrsN_le hpt_le
          hrsmC_len hrslC_len hrshC_len hrspC_len hmF
        exact hQ false { s with rs_n := BitVec.ofNat 32 rsN, rs_ptop := BitVec.ofNat 64 pt }
          ruleOff ruleN rsMC rsLC rsHC rsPoolC mF
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := s.rs_cap.isLt; omega)]
              exact hrsN_le)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := s.rs_pcap.isLt; omega)]
              exact hpt_le)
          rfl rfl rfl hrsmC_len hrslC_len hrshC_len hrspC_len (fun h => by cases h)
          (storeRule_pack_mem rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            hrsmC_len hrspC_len htBack (by framecalc using hmF))
      · intro rsN pt iV rsMC rsPoolC rsLC rsHC mE hi_done hrsN_eq hrsN_le hpt_le
          hrsmC_len hrslC_len hrshC_len hrspC_len hPrefIdx hPrefPool hSlices hWords hCorr hmE
        exact storeRule_true_exit hv_lt htcap30 htn_le hrspcap32 hi_done hrsN_eq
          hrsN_le hpt_le hrsmC_len hrslC_len hrshC_len hrspC_len hRules hrsSorted
          htSorted htEval hrsSlices hPrefIdx hPrefPool hSlices hWords hCorr htBack
          (by dsimp only [srcPool, srcTm, srcTl, srcTh, Rro] at *; framecalc using hmE)
          hQ

end LeanQbe.T.Examples.Arisca.Proofs.Poly
