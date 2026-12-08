/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.Base
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.Driver0Helpers
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.Basic
import LeanQbe.T.Examples.Arisca.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# Shared Driver1 `RulesRep`, `PartnerRep`, Truth-Table & Memory Helpers
(`Arisca.Proofs.Driver.Driver1Helpers`)

Shared pure lemmas and separation-logic memory pack/unpack/split helpers extracted from legacy
`Driver1Base` (`0` `Src.*` imports, `0` `Proof.*` imports, `0` hub imports, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open Std
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Arisca (Aig tOf tOf_bit tOf_lt xmask xmask_bit)
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Proofs.Poly

/-- Universal non-vanishing wrapper for `ar_mvanish`, instantiating any witness `σ` via
excluded-middle over matching partner pairs in the monomial slice. -/
public theorem ar_mvanish_univ {Γ : LeanQbe.T.Env}
    (hMvanish : Γ.Has "ar_mvanish" arMvanishSpec)
    {cx mBase : BitVec 64} {s : ArCtxState} {partnerArr mArr : List (BitVec 32)} {mOff : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hM : MonoSliceOk mArr mOff mArr.length)
    (hlt32 : (mArr.getD mOff 0#32).toNat + 1 < 2 ^ 32)
    (hn32 : 2 * s.n_nets.toNat ≤ 2 ^ 32)
    (hPartEx : ∃ σ0 : Nat → Bool, PartnerRep σ0 s.n_nets.toNat partnerArr)
    (hm : (arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆
      array (t := i32) mBase mArr ⋆ R) m)
    (hQ : ∀ ok : Bool,
      (ok = true → ∀ σ : Nat → Bool, PartnerRep σ s.n_nets.toNat partnerArr →
        monoValL σ (symListAt mArr mOff) = false) → Q (ok, ⟨⟩) m) :
    Γ "ar_mvanish" [i64, i64] [.bool] (cx, mBase + BitVec.ofNat 64 (4 * mOff), ⟨⟩) m Q X := by
  let ms := symListAt mArr mOff
  by_cases hpair : ∃ v < s.n_nets.toNat, partnerArr.getD v 0#32 ≠ cNone32 ∧
      (2 * v) ∈ ms ∧ (2 * (partnerArr.getD v 0#32).toNat) ∈ ms
  · obtain ⟨σ0, hPart0⟩ := hPartEx
    refine hMvanish _ m Q X
      ⟨s, partnerArr, mBase, mArr, mOff, σ0, R, rfl, hM, hlt32, hn32, hPart0, hm, fun ok _ => ?_⟩
    refine hQ ok (fun _ σ hPart => ?_)
    obtain ⟨v, hv, hne, hv_mem, hp_mem⟩ := hpair
    have hnot := (hPart.2 v hv hne).2
    by_cases hsv : σ (2 * v) = true
    · have hsp : σ (2 * (partnerArr.getD v 0#32).toNat) = false := by
        cases hb : σ (2 * (partnerArr.getD v 0#32).toNat)
        · rfl
        · exfalso; exact hnot ⟨hsv, hb⟩
      exact monoValL_false_of_mem hp_mem hsp
    · have hsf : σ (2 * v) = false := Bool.eq_false_iff.mpr hsv
      exact monoValL_false_of_mem hv_mem hsf
  · obtain ⟨σ0, hPart0⟩ := hPartEx
    let σms : Nat → Bool := fun x => decide (x ∈ ms)
    have hPartMs : PartnerRep σms s.n_nets.toNat partnerArr := by
      refine ⟨hPart0.1, fun v hv hne => ⟨(hPart0.2 v hv hne).1, fun ⟨h1, h2⟩ => ?_⟩⟩
      exact hpair ⟨v, hv, hne, of_decide_eq_true h1, of_decide_eq_true h2⟩
    refine hMvanish _ m Q X
      ⟨s, partnerArr, mBase, mArr, mOff, σms, R, rfl, hM, hlt32, hn32, hPartMs, hm,
        fun ok hok => ?_⟩
    refine hQ ok (fun htrue => ?_)
    have hfalse : monoValL σms ms = false := hok htrue
    have htrue_ms : monoValL σms ms = true := by
      rw [monoValL_eq_decide, decide_eq_true_eq]
      intro z hz; exact decide_eq_true hz
    rw [htrue_ms] at hfalse; cases hfalse

public theorem symListAt_congr_lt {pool1 pool2 : List (BitVec 32)} {off bound : Nat}
    (hM : MonoSliceOk pool1 off bound)
    (heq : ∀ k < bound, pool1.getD k 0#32 = pool2.getD k 0#32) :
    symListAt pool2 off = symListAt pool1 off ∧ MonoSliceOk pool2 off bound := by
  have h0 : pool2.getD off 0#32 = pool1.getD off 0#32 := (heq off hM.1).symm
  have hM2 : MonoSliceOk pool2 off bound := ⟨hM.1, by rw [h0]; exact hM.2⟩
  refine ⟨?_, hM2⟩
  simp only [symListAt, h0]
  apply List.map_congr_left
  intro r hr; rw [List.mem_range] at hr
  rw [heq (off + 1 + r) (by have := hM.2; omega)]

public theorem monoTotalWords_congr_lt {pool1 pool2 tm1 tm2 : List (BitVec 32)} {n bound : Nat}
    (hm : ∀ i < n, MonoSliceOk pool1 (tm1.getD i 0#32).toNat bound)
    (hp : ∀ k < bound, pool1.getD k 0#32 = pool2.getD k 0#32)
    (ht : ∀ i < n, tm1.getD i 0#32 = tm2.getD i 0#32) :
    monoTotalWords pool2 tm2 n = monoTotalWords pool1 tm1 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [monoTotalWords_succ, monoTotalWords_succ,
      ih (fun i hi => hm i (Nat.lt_succ_of_lt hi)) (fun i hi => ht i (Nat.lt_succ_of_lt hi)),
      ← ht n (Nat.lt_succ_self n), ← hp (tm1.getD n 0#32).toNat (hm n (Nat.lt_succ_self n)).1]

public theorem polyEvalRange_congr_lt {nOut : Nat} {σ : Nat → Bool}
    {pool1 pool2 mOff1 mOff2 : List (BitVec 32)} {cl1 cl2 ch1 ch2 : List (BitVec 64)}
    {lo n bound : Nat}
    (hm : ∀ k < n, MonoSliceOk pool1 (mOff1.getD (lo + k) 0#32).toNat bound)
    (hp : ∀ idx < bound, pool1.getD idx 0#32 = pool2.getD idx 0#32)
    (heq : ∀ k < n, mOff2.getD (lo + k) 0#32 = mOff1.getD (lo + k) 0#32 ∧
      cl2.getD (lo + k) 0#64 = cl1.getD (lo + k) 0#64 ∧
      ch2.getD (lo + k) 0#64 = ch1.getD (lo + k) 0#64) :
    polyEvalRange nOut σ pool2 mOff2 cl2 ch2 lo n =
      polyEvalRange nOut σ pool1 mOff1 cl1 ch1 lo n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [polyEvalRange_succ, polyEvalRange_succ,
      ih (fun k hk => hm k (Nat.lt_succ_of_lt hk)) (fun k hk => heq k (Nat.lt_succ_of_lt hk))]
    obtain ⟨hm', hl', hh'⟩ := heq n (Nat.lt_succ_self n)
    have hsym := (symListAt_congr_lt (hm n (Nat.lt_succ_self n)) hp).1
    simp only [termEval, hm', hl', hh', hsym]

public theorem symListAt_copy_slice {gsy rsPool : List (BitVec 32)} {gOff pOff mlen : Nat}
    (hg : gsy.getD gOff 0#32 = BitVec.ofNat 32 mlen)
    (hmlen : mlen < 2 ^ 32)
    (hcopy : ∀ j ≤ mlen, rsPool.getD (pOff + j) 0#32 = gsy.getD (gOff + j) 0#32) :
    symListAt rsPool pOff = symListAt gsy gOff ∧
      MonoSliceOk rsPool pOff (pOff + mlen + 1) := by
  have h0 : (rsPool.getD pOff 0#32).toNat = mlen := by
    rw [show pOff = pOff + 0 by omega, hcopy 0 (Nat.zero_le _), Nat.add_zero, hg,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmlen]
  have hg0 : (gsy.getD gOff 0#32).toNat = mlen := by
    rw [hg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmlen]
  refine ⟨?_, ⟨by omega, by omega⟩⟩
  simp only [symListAt, h0, hg0]
  apply List.map_congr_left
  intro r hr; rw [List.mem_range] at hr
  rw [show pOff + 1 + r = pOff + (1 + r) by omega, hcopy (1 + r) (by omega),
    show gOff + (1 + r) = gOff + 1 + r by omega]

public theorem rulesRep_install_done {nOut : Nat} {σ : Nat → Bool}
    {s s' : ArCtxState} {ruleOff ruleN rsM : List (BitVec 32)}
    {rsL rsH : List (BitVec 64)} {rsPool : List (BitVec 32)}
    {ruleOff' ruleN' rsM' : List (BitVec 32)}
    {rsL' rsH' : List (BitVec 64)} {rsPool' : List (BitVec 32)}
    {gsy : List (BitVec 32)} {gcl gch : List (BitVec 64)} {o n off cnt : Nat}
    (hs' : s' = { s with rs_n := s'.rs_n, rs_ptop := s'.rs_ptop })
    (ho : o < s.n_nets.toNat) (hn16 : n ≤ 16)
    (ho_len1 : ruleOff'.length = ruleOff.length) (ho_len2 : ruleN'.length = ruleN.length)
    (hm_len : rsM'.length = rsM.length) (hl_len : rsL'.length = rsL.length)
    (hh_len : rsH'.length = rsH.length) (hp_len : rsPool'.length = rsPool.length)
    (hsn_le : s'.rs_n.toNat ≤ s.rs_cap.toNat) (hspt_le : s'.rs_ptop.toNat ≤ s.rs_pcap.toNat)
    (hoff_eq : off = s.rs_n.toNat) (hcnt_eq : off + cnt = s'.rs_n.toNat) (hcnt_le : cnt ≤ n)
    (hSlices : ∀ i < s'.rs_n.toNat, MonoSliceOk rsPool' (rsM'.getD i 0#32).toNat s'.rs_ptop.toNat)
    (hrO : ∀ v < s.n_nets.toNat, v ≠ o →
      ruleOff'.getD v 0#32 = ruleOff.getD v 0#32 ∧ ruleN'.getD v 0#32 = ruleN.getD v 0#32)
    (hro_o : ruleOff'.getD o 0#32 = BitVec.ofNat 32 off)
    (hrn_o : ruleN'.getD o 0#32 = BitVec.ofNat 32 cnt)
    (hpreM : ∀ i < s.rs_n.toNat,
      rsM'.getD i 0#32 = rsM.getD i 0#32 ∧ rsL'.getD i 0#64 = rsL.getD i 0#64 ∧
      rsH'.getD i 0#64 = rsH.getD i 0#64)
    (hpreP : ∀ k < s.rs_ptop.toNat, rsPool'.getD k 0#32 = rsPool.getD k 0#32)
    (hRep : RulesRep nOut σ s ruleOff ruleN rsM rsL rsH rsPool)
    (hnew : polyEvalRange nOut σ rsPool' rsM' rsL' rsH' off cnt =
      polyEval nOut σ gsy gsyMOff gcl gch n)
    (heval : polyEval nOut σ gsy gsyMOff gcl gch n = bv nOut (σ (2 * o))) :
    RulesRep nOut σ s' ruleOff' ruleN' rsM' rsL' rsH' rsPool' := by
  have hsn : s'.n_nets.toNat = s.n_nets.toNat := by rw [hs']
  have hsc : s'.rs_cap.toNat = s.rs_cap.toNat := by rw [hs']
  have hspc : s'.rs_pcap.toNat = s.rs_pcap.toNat := by rw [hs']
  refine ⟨by rw [hsn, ho_len1]; exact hRep.1, by rw [hsn, ho_len2]; exact hRep.2.1,
    by rw [hsc]; exact hsn_le, by rw [hspc]; exact hspt_le,
    by rw [hsc, hm_len]; exact hRep.2.2.2.2.1, by rw [hsc, hl_len]; exact hRep.2.2.2.2.2.1,
    by rw [hsc, hh_len]; exact hRep.2.2.2.2.2.2.1, by rw [hspc, hp_len]; exact hRep.2.2.2.2.2.2.2.1,
    hSlices, fun v hv hne => ?_⟩
  rw [hsn] at hv
  by_cases hvo : v = o
  · subst hvo
    have hoff_lt : off < 2 ^ 32 := by rw [hoff_eq]; exact s.rs_n.isLt
    have hcnt_lt : cnt < 2 ^ 32 := by omega
    rw [hro_o, hrn_o, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hoff_lt, Nat.mod_eq_of_lt hcnt_lt]
    refine ⟨by omega, ?_⟩
    rw [hnew, heval]
  · obtain ⟨ho_eq, hn_eq⟩ := hrO v hv hvo
    rw [ho_eq, hn_eq]
    rw [hn_eq] at hne
    obtain ⟨hbd, hev⟩ := hRep.2.2.2.2.2.2.2.2.2 v hv hne
    refine ⟨by omega, ?_⟩
    rw [hev]
    refine (polyEvalRange_congr_lt
      (fun k hk => hRep.2.2.2.2.2.2.2.2.1 _ (by omega))
      (fun k hk => (hpreP k hk).symm)
      (fun k hk => hpreM _ (by omega))).symm

public theorem all_mask_testBit {nl : BitVec 32} (hnl1 : 1 ≤ nl.toNat) (hnl6 : nl.toNat ≤ 6)
    {t : Nat} (ht : t < 2 ^ nl.toNat) :
    (if nl = 6#32 then ~~~0#64
      else (1#64 <<< BitVec.setWidth 64 (1#32 <<< nl)) - 1#64).toNat.testBit t = true := by
  by_cases h6 : nl = 6#32
  · rw [ite_eq_left h6]
    have ht64 : t < 64 := by
      have : nl.toNat = 6 := by rw [h6]; decide
      rw [this] at ht; omega
    have hval : (~~~0#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
    rw [hval, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
  · rw [ite_eq_right h6]
    have hlt6 : nl.toNat < 6 := by
      have hne : nl.toNat ≠ 6 := fun h => h6 (BitVec.eq_of_toNat_eq (by simpa using h))
      omega
    have hpow_le : 2 ^ nl.toNat ≤ 32 :=
      Nat.pow_le_pow_right (by decide) (by omega : nl.toNat ≤ 5)
    have h1sh : (1#32 <<< nl).toNat = 2 ^ nl.toNat := by
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
    have hsw : (BitVec.setWidth 64 (1#32 <<< nl)).toNat = 2 ^ nl.toNat := by
      rw [bv64_sw_toNat, h1sh]
    have h2sh : (1#64 <<< BitVec.setWidth 64 (1#32 <<< nl)).toNat = 2 ^ (2 ^ nl.toNat) := by
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hsw,
        show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega : 2 ^ nl.toNat < 64))]
    have hpos : (1#64 : BitVec 64).toNat ≤ (1#64 <<< BitVec.setWidth 64 (1#32 <<< nl)).toNat := by
      rw [show (1#64 : BitVec 64).toNat = 1 from rfl, h2sh]; exact Nat.one_le_pow _ _ (by decide)
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hpos), h2sh,
      show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true ht

public theorem gLmask_row_ok (g : Aig) (ρ : Nat → Bool) {nl : Nat} (hnl : nl ≤ 6)
    (all : BitVec 64) (bs : List (BitVec 32)) (lnode : List (BitVec 32))
    (lmask : List (BitVec 64))
    (hall : ∀ t < 2 ^ nl, all.toNat.testBit t = true)
    (hnode : ∀ j < nl, lnode.getD j 0#32 = bs.getD j 0#32 >>> 1)
    (hmask : ∀ j < nl, lmask.getD j 0#64 =
      (BitVec.ofNat 64 (xmask j) &&& all) ^^^
        (if bs.getD j 0#32 &&& 1#32 ≠ 0#32 then all else 0#64)) :
    let t := tOf ((List.range nl).map (fun j => g.litVal ρ (bs.getD j 0#32).toNat))
    t < 2 ^ nl ∧ t < 64 ∧ all.toNat.testBit t = true ∧
      ∀ j < nl, (lmask.getD j 0#64).toNat.testBit t =
        g.nodeVal ρ (lnode.getD j 0#32).toNat := by
  dsimp only
  let lits := (List.range nl).map (fun j => g.litVal ρ (bs.getD j 0#32).toNat)
  let t := tOf lits
  have hlen : lits.length = nl := by simp [lits]
  have ht : t < 2 ^ nl := by simpa [hlen] using tOf_lt lits
  have ht64 : t < 64 := lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide) hnl)
  have hallt : all.toNat.testBit t = true := hall t ht
  refine ⟨ht, ht64, hallt, fun j hj => ?_⟩
  rw [hmask j hj, hnode j hj, bv32_ushr1]
  have hxm : (BitVec.ofNat 64 (xmask j) &&& all).toNat.testBit t =
      g.litVal ρ (bs.getD j 0#32).toNat := by
    rw [bv64_and_testBit _ _ ht64, hallt, Bool.and_true]
    have hxlt : xmask j < 2 ^ 64 := by
      rcases show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega with
        rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxlt, xmask_bit j t (by omega) ht64]
    change (tOf lits).testBit j = _
    rw [tOf_bit, List.getD_eq_getElem?_getD]
    simp [lits, hj]
  rw [BitVec.toNat_xor, Nat.testBit_xor, hxm]
  by_cases hodd : bs.getD j 0#32 &&& 1#32 ≠ 0#32
  · rw [ite_eq_left hodd, hallt]
    have h1 : ((bs.getD j 0#32).toNat % 2 == 1) = true :=
      beq_iff_eq.mpr ((bv32_and1_ne _).mp hodd)
    dsimp only [Aig.litVal]; rw [h1]
    cases g.nodeVal ρ ((bs.getD j 0#32).toNat / 2) <;> rfl
  · have hev : ((bs.getD j 0#32).toNat % 2 == 1) = false :=
      beq_eq_false_iff_ne.mpr (fun h1 => hodd ((bv32_and1_ne _).mpr h1))
    rw [ite_eq_right hodd, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.zero_testBit]
    dsimp only [Aig.litVal]; rw [hev]
    cases g.nodeVal ρ ((bs.getD j 0#32).toNat / 2) <;> rfl

public theorem partnerRep_set_pair {σ : Nat → Bool} {nNets : Nat} {o0 o1 : BitVec 32}
    {partnerArr : List (BitVec 32)}
    (hPart : PartnerRep σ nNets partnerArr)
    (ho0 : o0.toNat < nNets) (ho1 : o1.toNat < nNets) (hne : o0 ≠ o1)
    (hno : ¬ (σ (2 * o0.toNat) = true ∧ σ (2 * o1.toNat) = true)) :
    PartnerRep σ nNets ((partnerArr.set o0.toNat o1).set o1.toNat o0) := by
  have hlen0 : o0.toNat < partnerArr.length := by have := hPart.1; omega
  have hlen1 : o1.toNat < (partnerArr.set o0.toNat o1).length := by
    rw [List.length_set]; have := hPart.1; omega
  have hneN : o0.toNat ≠ o1.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
  refine ⟨by simp [hPart.1], fun v hv hne_c => ?_⟩
  by_cases hv1 : v = o1.toNat
  · subst hv1
    rw [d_getD_set_eq (partnerArr.set o0.toNat o1) 0#32 o0 hlen1]
    exact ⟨ho0, fun ⟨h1, h2⟩ => hno ⟨h2, h1⟩⟩
  · rw [getD_set_ne (partnerArr.set o0.toNat o1) 0#32 o0 hv1]
    by_cases hv0 : v = o0.toNat
    · subst hv0
      rw [d_getD_set_eq partnerArr 0#32 o1 hlen0]
      exact ⟨ho1, hno⟩
    · rw [getD_set_ne partnerArr 0#32 o1 hv0]
      rw [getD_set_ne (partnerArr.set o0.toNat o1) 0#32 o0 hv1,
        getD_set_ne partnerArr 0#32 o1 hv0] at hne_c
      exact hPart.2 v hv hne_c

public theorem rsMem_unpack {s : ArCtxState} {rsM : List (BitVec 32)}
    {rsL rsH : List (BitVec 64)} {rsPool : List (BitVec 32)} :
    rsMem s rsM rsL rsH rsPool =
      (array (t := i32) s.rs_m rsM ⋆ array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆
       array (t := i32) s.rs_pool rsPool ⋆
       u32PadTail s.rs_m rsM.length ⋆ u32PadTail s.rs_pool rsPool.length) := by
  simp only [rsMem, arrayPad_u32_unfold]; ac_rfl

public theorem rsMem_repack {s : ArCtxState} {rsM rsM' : List (BitVec 32)}
    {rsL' rsH' : List (BitVec 64)} {rsPool rsPool' : List (BitVec 32)}
    (hm : rsM'.length = rsM.length) (hp : rsPool'.length = rsPool.length) :
    (array (t := i32) s.rs_m rsM' ⋆ array64 s.rs_l rsL' ⋆ array64 s.rs_h rsH' ⋆
     array (t := i32) s.rs_pool rsPool' ⋆
     u32PadTail s.rs_m rsM.length ⋆ u32PadTail s.rs_pool rsPool.length) =
      rsMem s rsM' rsL' rsH' rsPool' := by
  rw [rsMem_unpack, hm, hp]

public theorem netTablesMem_unpack {s : ArCtxState}
    {bindArr ruleOff ruleN partnerArr : List (BitVec 32)}
    {flippedArr : List (BitVec 8)} {inNetArr outRefArr : List (BitVec 32)} :
    netTablesMem s bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr =
      (array (t := i32) s.bind bindArr ⋆ array (t := i32) s.rule_off ruleOff ⋆
       array (t := i32) s.rule_n ruleN ⋆ array (t := i32) s.partner partnerArr ⋆
       u32PadTail s.bind bindArr.length ⋆ u32PadTail s.rule_off ruleOff.length ⋆
       u32PadTail s.rule_n ruleN.length ⋆ u32PadTail s.partner partnerArr.length ⋆
       arrayPad i8 s.flipped flippedArr ⋆ arrayPad i32 s.in_net inNetArr ⋆
       arrayPad i32 s.out_ref outRefArr) := by
  simp only [netTablesMem, arrayPad_u32_unfold]; ac_rfl

public theorem netTablesMem_repack {s : ArCtxState}
    {bindArr ruleOff ruleOff' ruleN ruleN' partnerArr partnerArr' : List (BitVec 32)}
    {flippedArr : List (BitVec 8)} {inNetArr outRefArr : List (BitVec 32)}
    (h1 : ruleOff'.length = ruleOff.length) (h2 : ruleN'.length = ruleN.length)
    (h3 : partnerArr'.length = partnerArr.length) :
    (array (t := i32) s.bind bindArr ⋆ array (t := i32) s.rule_off ruleOff' ⋆
     array (t := i32) s.rule_n ruleN' ⋆ array (t := i32) s.partner partnerArr' ⋆
     u32PadTail s.bind bindArr.length ⋆ u32PadTail s.rule_off ruleOff.length ⋆
     u32PadTail s.rule_n ruleN.length ⋆ u32PadTail s.partner partnerArr.length ⋆
     arrayPad i8 s.flipped flippedArr ⋆ arrayPad i32 s.in_net inNetArr ⋆
     arrayPad i32 s.out_ref outRefArr) =
      netTablesMem s bindArr ruleOff' ruleN' partnerArr' flippedArr inNetArr outRefArr := by
  rw [netTablesMem_unpack, h1, h2, h3]

public theorem gateScratchMem_unpack {s : ArCtxState} {stkN stkP memoN : List (BitVec 32)}
    {memoV dense : List (BitVec 64)} {gsy : List (BitVec 32)} {gcl gch : List (BitVec 64)} :
    gateScratchMem s stkN stkP memoN memoV dense gsy gcl gch =
      (arrayPad i32 s.stk_n stkN ⋆ arrayPad i32 s.stk_p stkP ⋆ arrayPad i32 s.memo_n memoN ⋆
       array64 s.memo_v memoV ⋆ array64 s.dense dense ⋆ array (t := i32) s.gsy gsy ⋆
       array64 s.gcl gcl ⋆ array64 s.gch gch ⋆ u32PadTail s.gsy gsy.length) := by
  simp only [gateScratchMem, arrayPad_u32_unfold]; ac_rfl

public theorem gateScratchMem_repack {s : ArCtxState} {stkN stkP memoN : List (BitVec 32)}
    {memoV dense : List (BitVec 64)} {gsy gsy' : List (BitVec 32)}
    {gcl gch : List (BitVec 64)} (hg : gsy'.length = gsy.length) :
    (arrayPad i32 s.stk_n stkN ⋆ arrayPad i32 s.stk_p stkP ⋆ arrayPad i32 s.memo_n memoN ⋆
     array64 s.memo_v memoV ⋆ array64 s.dense dense ⋆ array (t := i32) s.gsy gsy' ⋆
     array64 s.gcl gcl ⋆ array64 s.gch gch ⋆ u32PadTail s.gsy gsy.length) =
      gateScratchMem s stkN stkP memoN memoV dense gsy' gcl gch := by
  rw [gateScratchMem_unpack, hg]

public theorem array64_split_16 {p : BitVec 64} {xs : List (BitVec 64)} (h : 16 ≤ xs.length) :
    array64 p xs = (array64 p (xs.take 16) ⋆ array64 (p + 128#64) (xs.drop 16)) := by
  conv => lhs; rw [← List.take_append_drop 16 xs]
  rw [array64_append, show (xs.take 16).length = 16 by simp [h]]

public theorem dense_split8 (p : BitVec 64) (dense : List (BitVec 64)) (hd : 128 ≤ dense.length) :
    let d0 := dense.take 16
    let d1 := (dense.drop 16).take 16
    let d2 := (dense.drop 32).take 16
    let d3 := (dense.drop 48).take 16
    let d4 := (dense.drop 64).take 16
    let d5 := (dense.drop 80).take 16
    let d6 := (dense.drop 96).take 16
    let d7 := (dense.drop 112).take 16
    let dRest := dense.drop 128
    d0.length = 16 ∧ d1.length = 16 ∧ d2.length = 16 ∧ d3.length = 16 ∧
    d4.length = 16 ∧ d5.length = 16 ∧ d6.length = 16 ∧ d7.length = 16 ∧
    array64 p dense =
      (array64 p d0 ⋆ array64 (p + 128#64) d1 ⋆ array64 (p + 256#64) d2 ⋆
       array64 (p + 384#64) d3 ⋆ array64 (p + 512#64) d4 ⋆ array64 (p + 640#64) d5 ⋆
       array64 (p + 768#64) d6 ⋆ array64 (p + 896#64) d7 ⋆ array64 (p + 1024#64) dRest) := by
  refine ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega,
    by simp; omega, by simp; omega, by simp; omega, ?_⟩
  rw [array64_split_16 (by omega)]
  rw [array64_split_16 (p := p + 128#64) (xs := dense.drop 16) (by simp; omega), List.drop_drop]
  rw [array64_split_16 (p := p + 128#64 + 128#64) (xs := dense.drop (16 + 16)) (by simp; omega),
    List.drop_drop]
  rw [array64_split_16 (p := p + 128#64 + 128#64 + 128#64) (xs := dense.drop (16 + 16 + 16))
    (by simp; omega), List.drop_drop]
  rw [array64_split_16 (p := p + 128#64 + 128#64 + 128#64 + 128#64)
    (xs := dense.drop (16 + 16 + 16 + 16)) (by simp; omega), List.drop_drop]
  rw [array64_split_16 (p := p + 128#64 + 128#64 + 128#64 + 128#64 + 128#64)
    (xs := dense.drop (16 + 16 + 16 + 16 + 16)) (by simp; omega), List.drop_drop]
  rw [array64_split_16 (p := p + 128#64 + 128#64 + 128#64 + 128#64 + 128#64 + 128#64)
    (xs := dense.drop (16 + 16 + 16 + 16 + 16 + 16)) (by simp; omega), List.drop_drop]
  rw [array64_split_16 (p := p + 128#64 + 128#64 + 128#64 + 128#64 + 128#64 + 128#64 + 128#64)
    (xs := dense.drop (16 + 16 + 16 + 16 + 16 + 16 + 16)) (by simp; omega), List.drop_drop]
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  ac_rfl

public theorem dense_merge8 (p : BitVec 64) (d0 d1 d2 d3 d4 d5 d6 d7 dRest : List (BitVec 64))
    (h0 : d0.length = 16) (h1 : d1.length = 16) (h2 : d2.length = 16) (h3 : d3.length = 16)
    (h4 : d4.length = 16) (h5 : d5.length = 16) (h6 : d6.length = 16) (h7 : d7.length = 16) :
    let dense' := d0 ++ d1 ++ d2 ++ d3 ++ d4 ++ d5 ++ d6 ++ d7 ++ dRest
    dense'.length = 128 + dRest.length ∧
    (array64 p d0 ⋆ array64 (p + 128#64) d1 ⋆ array64 (p + 256#64) d2 ⋆
     array64 (p + 384#64) d3 ⋆ array64 (p + 512#64) d4 ⋆ array64 (p + 640#64) d5 ⋆
     array64 (p + 768#64) d6 ⋆ array64 (p + 896#64) d7 ⋆ array64 (p + 1024#64) dRest) =
      array64 p dense' := by
  refine ⟨by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega, ?_⟩
  simp only [List.append_assoc]
  rw [array64_append, h0, show p + BitVec.ofNat 64 (8 * 16) = p + 128#64 from rfl]
  rw [array64_append, h1, BitVec.add_assoc,
    show (128#64 : BitVec 64) + BitVec.ofNat 64 (8 * 16) = 256#64 from by decide]
  rw [array64_append, h2, BitVec.add_assoc,
    show (256#64 : BitVec 64) + BitVec.ofNat 64 (8 * 16) = 384#64 from by decide]
  rw [array64_append, h3, BitVec.add_assoc,
    show (384#64 : BitVec 64) + BitVec.ofNat 64 (8 * 16) = 512#64 from by decide]
  rw [array64_append, h4, BitVec.add_assoc,
    show (512#64 : BitVec 64) + BitVec.ofNat 64 (8 * 16) = 640#64 from by decide]
  rw [array64_append, h5, BitVec.add_assoc,
    show (640#64 : BitVec 64) + BitVec.ofNat 64 (8 * 16) = 768#64 from by decide]
  rw [array64_append, h6, BitVec.add_assoc,
    show (768#64 : BitVec 64) + BitVec.ofNat 64 (8 * 16) = 896#64 from by decide]
  rw [array64_append, h7, BitVec.add_assoc,
    show (896#64 : BitVec 64) + BitVec.ofNat 64 (8 * 16) = 1024#64 from by decide]
  ac_rfl

public theorem monoTotalWords_drop_le {pool rsM : List (BitVec 32)} {off cnt n : Nat}
    (h : off + cnt ≤ n) :
    monoTotalWords pool (rsM.drop off) cnt ≤ monoTotalWords pool rsM n := by
  have h1 : monoTotalWords pool (rsM.drop off) cnt =
      (List.range cnt).foldl
        (fun acc r => acc + ((pool.getD (rsM.getD (off + r) 0#32).toNat 0#32).toNat + 1)) 0 := by
    induction cnt with
    | zero => rfl
    | succ c ih =>
      rw [monoTotalWords_succ, ih (by omega), List.range_succ, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hsplit : ∀ a b, monoTotalWords pool rsM (a + b) = monoTotalWords pool rsM a +
      (List.range b).foldl
        (fun acc r => acc + ((pool.getD (rsM.getD (a + r) 0#32).toNat 0#32).toNat + 1)) 0 := by
    intro a b
    induction b with
    | zero => simp [monoTotalWords]
    | succ b ih =>
      rw [← Nat.add_assoc, monoTotalWords_succ, ih, List.range_succ, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      omega
  have hmono : ∀ a b, a ≤ b → monoTotalWords pool rsM a ≤ monoTotalWords pool rsM b := by
    intro a b hab
    rw [show b = a + (b - a) by omega, hsplit]
    omega
  calc
    monoTotalWords pool (rsM.drop off) cnt ≤ monoTotalWords pool rsM (off + cnt) := by
      rw [h1, hsplit off cnt]; omega
    _ ≤ monoTotalWords pool rsM n := hmono _ _ h

private theorem polyEvalRange_drop_eq (nOut : Nat) (σ : Nat → Bool)
    (rsPool rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64)) (off cnt : Nat) :
    polyEvalRange nOut σ rsPool rsM rsL rsH off cnt =
      polyEval nOut σ rsPool (rsM.drop off) (rsL.drop off) (rsH.drop off) cnt := by
  induction cnt with
  | zero => rw [polyEvalRange_zero, polyEval_zero]
  | succ c ih =>
    rw [polyEval, polyEvalRange_succ, polyEvalRange_succ, Nat.zero_add, ← polyEval, ih]
    congr 1
    have hm_eq : (rsM.drop off).getD c 0#32 = rsM.getD (off + c) 0#32 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
    have hl_eq : (rsL.drop off).getD c 0#64 = rsL.getD (off + c) 0#64 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
    have hh_eq : (rsH.drop off).getD c 0#64 = rsH.getD (off + c) 0#64 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
    simp only [termEval, hm_eq, hl_eq, hh_eq]

public theorem curRRep_of_rulesRep_drop {nOut : Nat} {σ : Nat → Bool} {s : ArCtxState}
    {ruleOff ruleN rsM : List (BitVec 32)} {rsL rsH : List (BitVec 64)}
    {rsPool : List (BitVec 32)} {v : BitVec 32}
    (hRep : RulesRep nOut σ s ruleOff ruleN rsM rsL rsH rsPool)
    (hv : v.toNat < s.n_nets.toNat) (hne : ruleN.getD v.toNat 0#32 ≠ cNone32) :
    let off := (ruleOff.getD v.toNat 0#32).toNat
    let cnt := (ruleN.getD v.toNat 0#32).toNat
    CurRRep nOut σ cnt (2 * v.toNat) (rsM.drop off) (rsL.drop off) (rsH.drop off) rsPool := by
  dsimp only
  obtain ⟨hbd, hev⟩ := hRep.2.2.2.2.2.2.2.2.2 v.toNat hv hne
  have hm_len : s.rs_n.toNat ≤ rsM.length := by have := hRep.2.2.1; have := hRep.2.2.2.2.1; omega
  have hl_len : s.rs_n.toNat ≤ rsL.length := by
    have := hRep.2.2.1; have := hRep.2.2.2.2.2.1; omega
  have hh_len : s.rs_n.toNat ≤ rsH.length := by
    have := hRep.2.2.1; have := hRep.2.2.2.2.2.2.1; omega
  have hp_len : s.rs_ptop.toNat ≤ rsPool.length := by
    have := hRep.2.2.2.1; have := hRep.2.2.2.2.2.2.2.1; omega
  let off := (ruleOff.getD v.toNat 0#32).toNat
  let cnt := (ruleN.getD v.toNat 0#32).toNat
  refine ⟨by rw [List.length_drop]; omega, by rw [List.length_drop]; omega,
    by rw [List.length_drop]; omega, fun i hi => ?_, ?_⟩
  · have hdrop : (rsM.drop off).getD i 0#32 = rsM.getD (off + i) 0#32 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [hdrop]
    have hsl := hRep.2.2.2.2.2.2.2.2.1 (off + i) (by omega)
    exact ⟨Nat.lt_of_lt_of_le hsl.1 hp_len, Nat.le_trans hsl.2 hp_len⟩
  · rw [hev, polyEvalRange_drop_eq]

public theorem rs_split_at {s : ArCtxState} {rsM : List (BitVec 32)} {rsL rsH : List (BitVec 64)}
    {off : Nat} (hm : off ≤ rsM.length) (hl : off ≤ rsL.length) (hh : off ≤ rsH.length) :
    (array (t := i32) s.rs_m rsM ⋆ array64 s.rs_l rsL ⋆ array64 s.rs_h rsH) =
      (array (t := i32) s.rs_m (rsM.take off) ⋆
       array (t := i32) (s.rs_m + BitVec.ofNat 64 (4 * off)) (rsM.drop off) ⋆
       array64 s.rs_l (rsL.take off) ⋆
       array64 (s.rs_l + BitVec.ofNat 64 (8 * off)) (rsL.drop off) ⋆
       array64 s.rs_h (rsH.take off) ⋆
       array64 (s.rs_h + BitVec.ofNat 64 (8 * off)) (rsH.drop off)) := by
  conv => lhs; rw [← List.take_append_drop off rsM, ← List.take_append_drop off rsL,
    ← List.take_append_drop off rsH]
  rw [array_append, array64_append, array64_append]
  simp only [List.length_take_of_le hm, List.length_take_of_le hl, List.length_take_of_le hh,
    Ty.bytes, Ty.size, Nat.reduceDiv, Nat.reduceAdd]
  ac_rfl

end LeanQbe.T.Examples.Arisca.Proofs.Driver
