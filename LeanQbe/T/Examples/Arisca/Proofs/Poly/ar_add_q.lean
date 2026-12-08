/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_add_q
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_mvanish
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_msig
public import LeanQbe.T.Examples.Arisca.Src.Poly
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Poly
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Basic
import LeanQbe.T.Examples.Arisca.Proofs.Lib.ProofPrelude

/-!
# WP Soundness Proof for `ar_add_q` (`Arisca.Proofs.Poly.ar_add_q`)

`XPost`-polymorphic (`noExit = true`, `<= std3`) `Γ`-parametric FrameCalc proof for
`ar_add_q_wp` against `arAddQSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Poly

open Std
open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Src.Poly

/-! ## 1. Pure Congruence & Pool Focus Helpers -/

public theorem polyEval_congr_prefix (nOut : Nat) (σ : Nat → Bool)
    {pool1 pool2 mOff1 mOff2 : List (BitVec 32)} {cl1 ch1 cl2 ch2 : List (BitVec 64)}
    {bd n : Nat}
    (hSl : ∀ i < n, MonoSliceOk pool1 (mOff1.getD i 0#32).toNat bd)
    (hP : ∀ idx < bd, pool2.getD idx 0#32 = pool1.getD idx 0#32)
    (hM : ∀ i < n, mOff2.getD i 0#32 = mOff1.getD i 0#32 ∧
      cl2.getD i 0#64 = cl1.getD i 0#64 ∧ ch2.getD i 0#64 = ch1.getD i 0#64) :
    polyEval nOut σ pool2 mOff2 cl2 ch2 n = polyEval nOut σ pool1 mOff1 cl1 ch1 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [polyEval_succ, polyEval_succ,
      ih (fun i hi => hSl i (by omega)) (fun i hi => hM i (by omega))]
    congr 1
    have hmn := hM n (Nat.lt_succ_self n)
    have hsn := hSl n (Nat.lt_succ_self n)
    have hsy : symListAt pool2 (mOff2.getD n 0#32).toNat =
        symListAt pool1 (mOff1.getD n 0#32).toNat := by
      rw [hmn.1]
      simp only [symListAt, hP _ hsn.1]
      exact List.map_congr_left fun i hi =>
        by have := List.mem_range.mp hi; have := hsn.2; rw [hP _ (by omega)]
    simp only [termEval, hsy, hmn.2.1, hmn.2.2]

public theorem monoTotalWords_congr_prefix
    {pool1 pool2 mOff1 mOff2 : List (BitVec 32)} {bd n : Nat}
    (hSl : ∀ i < n, MonoSliceOk pool1 (mOff1.getD i 0#32).toNat bd)
    (hP : ∀ idx < bd, pool2.getD idx 0#32 = pool1.getD idx 0#32)
    (hM : ∀ i < n, mOff2.getD i 0#32 = mOff1.getD i 0#32) :
    monoTotalWords pool2 mOff2 n = monoTotalWords pool1 mOff1 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [monoTotalWords_succ, monoTotalWords_succ,
      ih (fun i hi => hSl i (by omega)) (fun i hi => hM i (by omega)),
      hM n (Nat.lt_succ_self n), hP _ (hSl n (Nat.lt_succ_self n)).1]

public theorem arCtx_lengths {cx : BitVec 64} {s : ArCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (arCtxMem cx s ⋆ R) m) : ArCtxLengthsOk s :=
  arCtxMem_lengths hm

private theorem tMem_focus_pool (s : ArCtxState) (tm0 tm1 : List (BitVec 32))
    (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)) (pool0 pool1 : List (BitVec 32))
    (hpc : s.pc.toNat < 2) :
    let srcPool := if s.pc.toNat = 0 then pool0 else pool1
    ∃ rest : Mem 64 → Prop,
      (tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 =
        (array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆ rest)) ∧
      (∀ (s' : ArCtxState) (pool' : List (BitVec 32)),
        s'.tm = s.tm → s'.ts = s.ts → s'.tl = s.tl → s'.th = s.th → s'.pool = s.pool →
        pool'.length = srcPool.length →
        tMem s' tm0 tm1 ts0 tl0 th0 ts1 tl1 th1
            (if s.pc.toNat = 0 then pool' else pool0)
            (if s.pc.toNat = 0 then pool1 else pool') =
          (array (t := i32) (s.pool.getD s.pc.toNat 0#64) pool' ⋆ rest)) := by
  rcases bv32_lt2_cases hpc with h0 | h1
  · refine ⟨arrayPad i32 (s.tm.getD 0 0#64) tm0 ⋆ array64 (s.ts.getD 0 0#64) ts0 ⋆
      array64 (s.tl.getD 0 0#64) tl0 ⋆ array64 (s.th.getD 0 0#64) th0 ⋆
      arrayPad i32 (s.tm.getD 1 0#64) tm1 ⋆ array64 (s.ts.getD 1 0#64) ts1 ⋆
      array64 (s.tl.getD 1 0#64) tl1 ⋆ array64 (s.th.getD 1 0#64) th1 ⋆
      u32PadTail (s.pool.getD 0 0#64) pool0.length ⋆ arrayPad i32 (s.pool.getD 1 0#64) pool1,
      by simp only [tMem, h0, BitVec.toNat_zero, ↓reduceIte, arrayPad_u32_unfold]; ac_rfl,
      fun s' pool' htm hts htl hth hpool hlen => by
        simp only [tMem, h0, BitVec.toNat_zero, ↓reduceIte, arrayPad_u32_unfold,
          htm, hts, htl, hth, hpool, hlen]; ac_rfl⟩
  · refine ⟨arrayPad i32 (s.tm.getD 0 0#64) tm0 ⋆ array64 (s.ts.getD 0 0#64) ts0 ⋆
      array64 (s.tl.getD 0 0#64) tl0 ⋆ array64 (s.th.getD 0 0#64) th0 ⋆
      arrayPad i32 (s.tm.getD 1 0#64) tm1 ⋆ array64 (s.ts.getD 1 0#64) ts1 ⋆
      array64 (s.tl.getD 1 0#64) tl1 ⋆ array64 (s.th.getD 1 0#64) th1 ⋆
      arrayPad i32 (s.pool.getD 0 0#64) pool0 ⋆ u32PadTail (s.pool.getD 1 0#64) pool1.length,
      by simp only [tMem, h1, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
          show ¬ (1 : Nat) = 0 by decide, ↓reduceIte, arrayPad_u32_unfold]; ac_rfl,
      fun s' pool' htm hts htl hth hpool hlen => by
        simp only [tMem, h1, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
          show ¬ (1 : Nat) = 0 by decide, ↓reduceIte, arrayPad_u32_unfold,
          htm, hts, htl, hth, hpool, hlen]; ac_rfl⟩

private theorem addQSyms_symListAt (pool : List (BitVec 32)) (ptop : Nat) (len s0 s1 : BitVec 32)
    (hlen : len.toNat ≤ 2) (h0 : pool.getD ptop 0#32 = len)
    (h1 : 1 ≤ len.toNat → pool.getD (ptop + 1) 0#32 = s0)
    (h2 : 2 ≤ len.toNat → pool.getD (ptop + 2) 0#32 = s1) :
    symListAt pool ptop = addQSyms len.toNat s0.toNat s1.toNat := by
  simp only [symListAt, h0, addQSyms]
  rcases Nat.lt_trichotomy len.toNat 1 with hlt | heq1 | hgt1
  · simp [show len.toNat = 0 by omega]
  · simp only [heq1, show ¬ (1 : Nat) = 0 by decide, ↓reduceIte, List.range_one,
      List.map_cons, List.map_nil, Nat.add_zero, h1 (by omega)]
  · have h2v : len.toNat = 2 := by omega
    simp only [h2v, show ¬ (2 : Nat) = 0 by decide, show ¬ (2 : Nat) = 1 by decide, ↓reduceIte,
      show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil, Nat.add_zero,
      h1 (by omega), h2 (by omega)]

private theorem addQ_done_ok {s : ArCtxState} {len s0 s1 : BitVec 32} {l h sig : BitVec 64}
    {srcPool pB qm : List (BitVec 32)} {qs ql qh : List (BitVec 64)}
    {Valid : (Nat → Bool) → Prop}
    (hlen_le2 : len.toNat ≤ 2) (hqn_lt : s.qn.toNat < s.qcap.toNat)
    (hpt_cap : s.ptop.toNat + len.toNat + 1 ≤ s.pcap.toNat) (hpcap32 : s.pcap.toNat < 2 ^ 32)
    (hqm_len : s.qcap.toNat ≤ qm.length) (hqs_len : s.qcap.toNat ≤ qs.length)
    (hql_len : s.qcap.toNat ≤ ql.length) (hqh_len : s.qcap.toNat ≤ qh.length)
    (hpref2 : ∀ idx < s.ptop.toNat, pB.getD idx 0#32 = srcPool.getD idx 0#32)
    (hp2_0 : pB.getD s.ptop.toNat 0#32 = len)
    (hp2_1 : 1 ≤ len.toNat → pB.getD (s.ptop.toNat + 1) 0#32 = s0)
    (hp2_2 : 2 ≤ len.toNat → pB.getD (s.ptop.toNat + 2) 0#32 = s1)
    (hQmOk : ∀ i < s.qn.toNat, MonoSliceOk srcPool (qm.getD i 0#32).toNat s.ptop.toNat ∧
      (srcPool.getD (qm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hQmSorted : ∀ i < s.qn.toNat, MonoSorted srcPool (qm.getD i 0#32).toNat)
    (hQmSig : SigOk srcPool qm qs s.qn.toNat)
    (hs01_lt : len.toNat = 2 → s0.toNat < s1.toNat)
    (hQwords : monoTotalWords srcPool qm s.qn.toNat ≤ s.ptop.toNat)
    (hsig : ∀ x ∈ symListAt pB s.ptop.toNat, (sig &&& sigBit (BitVec.ofNat 32 x)) ≠ 0#64) :
    let qm' := qm.set s.qn.toNat (s.ptop.setWidth 32)
    let qs' := qs.set s.qn.toNat sig
    let ql' := ql.set s.qn.toNat l
    let qh' := qh.set s.qn.toNat h
    (∀ i < s.qn.toNat + 1,
      MonoSliceOk pB (qm'.getD i 0#32).toNat (s.ptop.toNat + len.toNat + 1) ∧
      (pB.getD (qm'.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
    (∀ i < s.qn.toNat + 1, MonoSorted pB (qm'.getD i 0#32).toNat) ∧
    SigOk pB qm' qs' (s.qn.toNat + 1) ∧
    monoTotalWords pB qm' (s.qn.toNat + 1) ≤ s.ptop.toNat + len.toNat + 1 ∧
    (∀ σ, Valid σ →
      polyEval s.modW σ pB qm' ql' qh' (s.qn.toNat + 1) =
        polyEval s.modW σ srcPool qm ql qh s.qn.toNat +
          (if monoValL σ (addQSyms len.toNat s0.toNat s1.toNat)
           then coeff128 s.modW l h else 0#(s.modW))) := by
  intro qm' qs' ql' qh'
  have hsw_pt : (s.ptop.setWidth 32).toNat = s.ptop.toNat := by bv_omega
  have hQm2 : ∀ i < s.qn.toNat,
      MonoSliceOk pB (qm.getD i 0#32).toNat s.ptop.toNat ∧
      (pB.getD (qm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32 := fun i hi => by
    have ho := hQmOk i hi
    exact ⟨⟨ho.1.1, by rw [hpref2 _ ho.1.1]; exact ho.1.2⟩, by rw [hpref2 _ ho.1.1]; exact ho.2⟩
  have hSyEq : ∀ i < s.qn.toNat,
      symListAt pB (qm.getD i 0#32).toNat = symListAt srcPool (qm.getD i 0#32).toNat :=
    fun i hi => by
      have ho := (hQmOk i hi).1
      simp only [symListAt, hpref2 _ ho.1]
      exact List.map_congr_left fun r hr => congrArg BitVec.toNat (hpref2 _ (by
        have := ho.2; have := List.mem_range.mp hr; omega))
  have hsyB : symListAt pB s.ptop.toNat = addQSyms len.toNat s0.toNat s1.toNat :=
    addQSyms_symListAt pB s.ptop.toNat len s0 s1 hlen_le2 hp2_0 hp2_1 hp2_2
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi x hx => ?_, ?_, fun σ _ => ?_⟩
  · dsimp only [qm']; rw [getD_set_eq qm 0#32 _ (by omega)]
    by_cases hiq : i = s.qn.toNat
    · subst hiq; simp only [↓reduceIte, hsw_pt]
      exact ⟨⟨by omega, by rw [hp2_0]; omega⟩, by rw [hp2_0]; omega⟩
    · simp only [hiq, ↓reduceIte]; have hq := hQm2 i (by omega)
      exact ⟨⟨by have := hq.1.1; omega, by have := hq.1.2; omega⟩, hq.2⟩
  · dsimp only [qm']; rw [getD_set_eq qm 0#32 _ (by omega)]
    by_cases hiq : i = s.qn.toNat
    · subst hiq; simp only [↓reduceIte, hsw_pt]
      by_cases h2 : len.toNat = 2
      · exact monoSorted_two (by rw [hp2_0, h2])
          (by rw [hp2_1 (by omega), hp2_2 (by omega)]; exact hs01_lt h2)
      · exact monoSorted_of_le1 (by rw [hp2_0]; omega)
    · simp only [hiq, ↓reduceIte]
      exact monoSorted_congr (hSyEq i (by omega)).symm (hQmSorted i (by omega))
  · dsimp only [qm', qs'] at hx ⊢
    rw [getD_set_eq qm 0#32 _ (by omega)] at hx; rw [getD_set_eq qs 0#64 _ (by omega)]
    by_cases hiq : i = s.qn.toNat
    · subst hiq; simp only [↓reduceIte, hsw_pt] at hx ⊢; exact hsig x hx
    · simp only [hiq, ↓reduceIte] at hx ⊢
      rw [hSyEq i (by omega)] at hx; exact hQmSig i (by omega) x hx
  · dsimp only [qm']; rw [monoTotalWords_succ]
    rw [monoTotalWords_congr_prefix (fun i hi => (hQm2 i hi).1) (fun _ _ => rfl)
      (fun i hi => by rw [getD_set_eq qm 0#32 _ (by omega), ite_eq_right (by omega)]),
      monoTotalWords_congr_prefix (fun i hi => (hQmOk i hi).1) hpref2 (fun _ _ => rfl),
      getD_set_eq qm 0#32 _ (by omega), ite_eq_left rfl, hsw_pt, hp2_0]
    omega
  · rw [polyEval_succ]
    have hprev : polyEval s.modW σ pB qm' ql' qh' s.qn.toNat =
        polyEval s.modW σ srcPool qm ql qh s.qn.toNat := by
      rw [← polyEval_congr_prefix s.modW σ (fun i hi => (hQmOk i hi).1) hpref2
        (fun _ _ => ⟨rfl, rfl, rfl⟩)]
      exact polyEval_congr_prefix s.modW σ (fun i hi => (hQm2 i hi).1) (fun _ _ => rfl)
        fun i hi =>
          ⟨by dsimp only [qm']; rw [getD_set_eq qm 0#32 _ (by omega), ite_eq_right (by omega)],
          by dsimp only [ql']; rw [getD_set_eq ql 0#64 _ (by omega), ite_eq_right (by omega)],
          by dsimp only [qh']; rw [getD_set_eq qh 0#64 _ (by omega), ite_eq_right (by omega)]⟩
    have hsy : symListAt pB (qm'.getD s.qn.toNat 0#32).toNat =
        addQSyms len.toNat s0.toNat s1.toNat := by
      dsimp only [qm']; rw [getD_set_eq qm 0#32 _ (by omega), ite_eq_left rfl, hsw_pt]; exact hsyB
    have hql_n : ql'.getD s.qn.toNat 0#64 = l := by
      dsimp only [ql']; rw [getD_set_eq ql 0#64 _ (by omega), ite_eq_left rfl]
    have hqh_n : qh'.getD s.qn.toNat 0#64 = h := by
      dsimp only [qh']; rw [getD_set_eq qh 0#64 _ (by omega), ite_eq_left rfl]
    rw [hprev]; exact congrArg (_ + ·) (by simp only [termEval, hsy, hql_n, hqh_n])

private theorem addQ_pB_props {srcPool : List (BitVec 32)} {ptop pcap : Nat}
    {len s0 s1 : BitVec 32} (hpt_cap : ptop + len.toNat + 1 ≤ pcap)
    (hpool_len : pcap ≤ srcPool.length) :
    let p0 := srcPool.set ptop len
    let pA := if 1 ≤ len.toNat then p0.set (ptop + 1) s0 else p0
    let pB := if 2 ≤ len.toNat then pA.set (ptop + 2) s1 else pA
    pB.length = srcPool.length ∧
    (∀ idx < ptop, pB.getD idx 0#32 = srcPool.getD idx 0#32) ∧
    pB.getD ptop 0#32 = len ∧
    (1 ≤ len.toNat → pB.getD (ptop + 1) 0#32 = s0) ∧
    (2 ≤ len.toNat → pB.getD (ptop + 2) 0#32 = s1) ∧
    MonoSliceOk pB ptop pB.length := by
  intro p0 pA pB
  have hpt_len : ptop < srcPool.length := by omega
  have hlen' : pB.length = srcPool.length := by
    dsimp only [pB, pA, p0]; split <;> (try split) <;> simp
  have hp0 : pB.getD ptop 0#32 = len := by
    dsimp only [pB, pA, p0]
    by_cases h2 : 2 ≤ len.toNat <;> by_cases h1 : 1 ≤ len.toNat <;>
      simp only [h2, h1, ↓reduceIte] <;>
      repeat (first
        | rw [getD_set_eq _ 0#32 len hpt_len, ite_eq_left rfl]
        | rw [getD_set_eq _ 0#32 _ (by try simp only [List.length_set]; omega),
            ite_eq_right (by omega)])
  refine ⟨hlen', fun idx hidx => ?_, hp0, fun h1 => ?_, fun h2 => ?_,
    ⟨by omega, by rw [hp0]; omega⟩⟩
  · dsimp only [pB, pA, p0]
    by_cases h2 : 2 ≤ len.toNat <;> by_cases h1 : 1 ≤ len.toNat <;>
      simp only [h2, h1, ↓reduceIte]
    · rw [getD_set_eq _ 0#32 _ (by simp; omega), ite_eq_right (by omega),
        getD_set_eq _ 0#32 _ (by simp; omega), ite_eq_right (by omega),
        getD_set_eq _ 0#32 _ hpt_len, ite_eq_right (by omega)]
    · omega
    · rw [getD_set_eq _ 0#32 _ (by simp; omega), ite_eq_right (by omega),
        getD_set_eq _ 0#32 _ hpt_len, ite_eq_right (by omega)]
    · rw [getD_set_eq _ 0#32 _ hpt_len, ite_eq_right (by omega)]
  · dsimp only [pB, pA, p0]; simp only [h1, ↓reduceIte]
    by_cases h2 : 2 ≤ len.toNat <;> simp only [h2, ↓reduceIte]
    · rw [getD_set_eq _ 0#32 s1 (by simp; omega), ite_eq_right (by omega),
        getD_set_eq _ 0#32 s0 (by simp; omega), ite_eq_left rfl]
    · rw [getD_set_eq _ 0#32 s0 (by simp; omega), ite_eq_left rfl]
  · dsimp only [pB, pA, p0]; simp only [h2, show 1 ≤ len.toNat by omega, ↓reduceIte]
    rw [getD_set_eq _ 0#32 s1 (by simp; omega), ite_eq_left rfl]

private theorem addQ_vanish_ok {s : ArCtxState} {len s0 s1 : BitVec 32} {l h : BitVec 64}
    {srcPool pB qm : List (BitVec 32)} {qs ql qh : List (BitVec 64)}
    {Valid : (Nat → Bool) → Prop}
    (hlen_le2 : len.toNat ≤ 2)
    (hpref2 : ∀ idx < s.ptop.toNat, pB.getD idx 0#32 = srcPool.getD idx 0#32)
    (hp2_0 : pB.getD s.ptop.toNat 0#32 = len)
    (hp2_1 : 1 ≤ len.toNat → pB.getD (s.ptop.toNat + 1) 0#32 = s0)
    (hp2_2 : 2 ≤ len.toNat → pB.getD (s.ptop.toNat + 2) 0#32 = s1)
    (hQmOk : ∀ i < s.qn.toNat, MonoSliceOk srcPool (qm.getD i 0#32).toNat s.ptop.toNat ∧
      (srcPool.getD (qm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hQmSorted : ∀ i < s.qn.toNat, MonoSorted srcPool (qm.getD i 0#32).toNat)
    (hQmSig : SigOk srcPool qm qs s.qn.toNat)
    (hQwords : monoTotalWords srcPool qm s.qn.toNat ≤ s.ptop.toNat)
    (hvan : ∀ σ, Valid σ → monoValL σ (symListAt pB s.ptop.toNat) = false) :
    (∀ i < s.qn.toNat, MonoSliceOk pB (qm.getD i 0#32).toNat s.ptop.toNat ∧
      (pB.getD (qm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
    (∀ i < s.qn.toNat, MonoSorted pB (qm.getD i 0#32).toNat) ∧
    SigOk pB qm qs s.qn.toNat ∧
    monoTotalWords pB qm s.qn.toNat ≤ s.ptop.toNat ∧
    (∀ σ, Valid σ →
      polyEval s.modW σ pB qm ql qh s.qn.toNat =
        polyEval s.modW σ srcPool qm ql qh s.qn.toNat +
          (if monoValL σ (addQSyms len.toNat s0.toNat s1.toNat)
           then coeff128 s.modW l h else 0#(s.modW))) := by
  have hSyEq : ∀ i < s.qn.toNat,
      symListAt pB (qm.getD i 0#32).toNat = symListAt srcPool (qm.getD i 0#32).toNat :=
    fun i hi => by
      have ho := (hQmOk i hi).1
      simp only [symListAt, hpref2 _ ho.1]
      exact List.map_congr_left fun r hr => congrArg BitVec.toNat (hpref2 _ (by
        have := ho.2; have := List.mem_range.mp hr; omega))
  have hsyB : symListAt pB s.ptop.toNat = addQSyms len.toNat s0.toNat s1.toNat :=
    addQSyms_symListAt pB s.ptop.toNat len s0 s1 hlen_le2 hp2_0 hp2_1 hp2_2
  refine ⟨fun i hi => by
      have ho := hQmOk i hi
      exact ⟨⟨ho.1.1, by rw [hpref2 _ ho.1.1]; exact ho.1.2⟩,
        by rw [hpref2 _ ho.1.1]; exact ho.2⟩,
    fun i hi => monoSorted_congr (hSyEq i hi).symm (hQmSorted i hi),
    fun i hi x hx => by rw [hSyEq i hi] at hx; exact hQmSig i hi x hx,
    by rw [monoTotalWords_congr_prefix (fun i hi => (hQmOk i hi).1) hpref2 (fun _ _ => rfl)]
       exact hQwords,
    fun σ hV => ?_⟩
  have hvan0 : monoValL σ (addQSyms len.toNat s0.toNat s1.toNat) = false := by
    rw [← hsyB]; exact hvan σ hV
  have hev := polyEval_congr_prefix s.modW σ (fun i hi => (hQmOk i hi).1) hpref2
    (cl1 := ql) (ch1 := qh) (cl2 := ql) (ch2 := qh) (fun _ _ => ⟨rfl, rfl, rfl⟩)
  simp [hvan0, hev]

private theorem arCtx_pool_slice (r : ArCtx) (i : Nat) (hi : i < 2) :
    BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop (8 * i + 408) r.toBytes))) =
      r.pool.get i := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [ArCtx.slice_pool_0]; exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl _
  · rw [ArCtx.slice_pool_1]; exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl _

/-! ## 2. WP Proof: `ar_add_q_wp` -/

/-- WP soundness proof for `ar_add_q` against `arAddQSpec`. -/
public theorem ar_add_q_wp (Γ : T.Env)
    (hMvan : Γ.Has "ar_mvanish" arMvanishSpec)
    (hMsig : Γ.Has "ar_msig" arMsigSpec) :
    ∀ xs m Q X, arAddQSpec xs m Q X → Func.wp Γ ar_add_q_body xs m Q X := by
  rintro ⟨cx, len, s0, s1, l, h, ⟨⟩⟩ m Q X
    ⟨s, tm0, tm1, ts0, tl0, th0, ts1, tl1, th1, pool0, pool1, qm, qs, ql, qh, partnerArr,
      Valid, R, hpc, htc, hqn_le, hqcap32, hpt_le, hpcap32, hnn_le, hnn2, hp0_len, hp1_len,
      hqm_len, hqs_len, hql_len, hqh_len, hMasks, hNonEmpty, hPart,
      hQmOk, hQmSorted, hQmSig, hs01_lt, hQwords, hm, hQ⟩
  obtain ⟨restT, htEq, htBack⟩ :=
    tMem_focus_pool s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 hpc
  let srcPool := if s.pc.toNat = 0 then pool0 else pool1
  have hpool_len : s.pcap.toNat ≤ srcPool.length := by dsimp only [srcPool]; split <;> assumption
  have hl_s : ArCtxLengthsOk s := by ar_ctx_lengths
  have hpool_len2 : s.pool.length = 2 := hl_s.pool
  have hpool_pc : s.pool[s.pc.toNat]'(by rw [hl_s.pool]; exact hpc) =
      s.pool.getD s.pc.toNat 0#64 :=
    (getD_eq_getElem s.pool 0#64 (by rw [hl_s.pool]; exact hpc)).symm
  have houtPtr0 : s.pool.getD s.pc.toNat 0#64 + s.ptop * 4 =
      s.pool.getD s.pc.toNat 0#64 + BitVec.ofNat 64 (4 * s.ptop.toNat) := by
    congr 1; bv_omega
  have hfail : Q (false, ⟨⟩) m :=
    hQ false s pool0 pool1 qm qs ql qh m hqn_le hpt_le rfl rfl rfl rfl rfl rfl rfl
      (by split <;> rfl) (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl, rfl⟩) (by simp) hm
  have hTrue0 : l = 0#64 → h = 0#64 → Q (true, ⟨⟩) m := fun hl0 hh0 =>
    hQ true s pool0 pool1 qm qs ql qh m hqn_le hpt_le rfl rfl rfl rfl rfl rfl rfl
      (by split <;> rfl) (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl, rfl⟩)
      (fun _ => ⟨hQmOk, hQmSorted, hQmSig, hQwords, fun _ _ => by simp [hl0, hh0, coeff128]⟩) hm
  obtain ⟨Rtail, hRtail, mkHmU⟩ :
      ∃ Rtail : Mem 64 → Prop, Rtail = (restT ⋆ R) ∧
        (True → (arCtxMem cx s ⋆ (array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
          array (t := i32) s.partner partnerArr ⋆ array (t := i32) s.qm qm ⋆
          array64 s.qs qs ⋆ array64 s.ql ql ⋆ array64 s.qh qh ⋆ Rtail)) m) :=
    ⟨_, rfl, fun _ => by have hm0 := hm; rw [htEq] at hm0; framecalc using hm0⟩
  refine wp_join_group (fun (_ : Tup Val []) m0 => m0 = m) ?_ ?_
  · rintro _ ⟨⟩ m0 rfl
    clear htEq
    sym =>
      peel_blocks; fsteps_nogrp
      all_goals ftactic => try exact hfail
      ftactic =>
        have hlen_le2 : len.toNat ≤ 2 := by bv_omega
        have hqn_lt : s.qn.toNat < s.qcap.toNat := by bv_omega
        have hpt_cap : s.ptop.toNat + len.toNat + 1 ≤ s.pcap.toNat := by bv_omega
        have hpt_len : s.ptop.toNat < srcPool.length := by omega
        clear hm hfail hTrue0
        let p0 := srcPool.set s.ptop.toNat len
        let pA := if 1 ≤ len.toNat then p0.set (s.ptop.toNat + 1) s0 else p0
        let pB := if 2 ≤ len.toNat then pA.set (s.ptop.toNat + 2) s1 else pA
        let qm' := qm.set s.qn.toNat (s.ptop.setWidth 32)
        have hdst_eq : (if s.pc.toNat = 0 then (if s.pc.toNat = 0 then pB else pool0)
            else (if s.pc.toNat = 0 then pool1 else pB)) = pB := by split <;> rfl
        obtain ⟨hp2_len', hpref2, hp2_0, hp2_1, hp2_2, hmo2⟩ :=
          addQ_pB_props (s0 := s0) (s1 := s1) hpt_cap hpool_len
        have hm_u := mkHmU trivial
        clear mkHmU
        dsimp +zetaDelta only []
        simp only [arCtx_pool_slice _ s.pc.toNat hpc, ArCtxState.toArCtx, ArCtx.set_qn,
          mkC0Arr_get _ _ _ _ hpc]
      fsteps_nogrp
      fjoin (fun _ => arCtxMem cx s ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) pA ⋆
        array (t := i32) s.partner partnerArr ⋆ array (t := i32) s.qm qm ⋆
        array64 s.qs qs ⋆ array64 s.ql ql ⋆ array64 s.qh qh ⋆ Rtail)
      · fsteps_nogrp
        fjoin (fun _ => arCtxMem cx s ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) pB ⋆
          array (t := i32) s.partner partnerArr ⋆ array (t := i32) s.qm qm ⋆
          array64 s.qs qs ⋆ array64 s.ql ql ⋆ array64 s.qh qh ⋆ Rtail)
        · fsteps_nogrp
          ftactic =>
            let Rvan := array (t := i32) s.qm qm ⋆ array64 s.qs qs ⋆ array64 s.ql ql ⋆
              array64 s.qh qh ⋆ Rtail
            refine wp_call_of_spec _ _ (arMvanish_forall_of_spec Γ hMvan (R := Rvan)
              houtPtr0 hmo2 (by rw [hp2_0]; omega) (by omega) hNonEmpty hPart
              (by dsimp only [vals, Arg.val, Rvan]; framecalc) ?_)
            intro ok hvan
          fsteps_nogrp
          · ftactic =>
              have hok : ok = true := by c0_grind
              have htP := htBack s pB rfl rfl rfl rfl rfl hp2_len'
              refine hQ true s (if s.pc.toNat = 0 then pB else pool0)
                (if s.pc.toNat = 0 then pool1 else pB) qm qs ql qh _ hqn_le hpt_le rfl
                (by by_cases h0 : s.pc.toNat = 0
                    · simp only [h0, ↓reduceIte]
                      exact hp2_len'.trans (by dsimp only [srcPool]; simp only [h0, ↓reduceIte])
                    · simp only [h0, ↓reduceIte])
                (by by_cases h0 : s.pc.toNat = 0
                    · simp only [h0, ↓reduceIte]
                    · simp only [h0, ↓reduceIte]
                      exact hp2_len'.trans (by dsimp only [srcPool]; simp only [h0, ↓reduceIte]))
                rfl rfl rfl rfl (by split <;> rfl) (by rw [hdst_eq]; exact hpref2)
                (fun _ _ => ⟨rfl, rfl, rfl⟩)
                (fun _ => by
                  rw [hdst_eq]
                  exact addQ_vanish_ok hlen_le2 hpref2 hp2_0 hp2_1 hp2_2
                    hQmOk hQmSorted hQmSig hQwords (hvan hok))
                (by rw [htP]; rw [hRtail] at *; framecalc)
          · ftactic =>
              have hqm_lt : s.qn.toNat < qm.length := by omega
              have hqs_lt : s.qn.toNat < qs.length := by omega
              have hql_lt : s.qn.toNat < ql.length := by omega
              have hqh_lt : s.qn.toNat < qh.length := by omega
            fsteps_nogrp
            ftactic =>
              let Rsig := arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆
                array (t := i32) s.qm qm' ⋆ array64 s.qs qs ⋆ array64 s.ql ql ⋆
                array64 s.qh qh ⋆ Rtail
              refine wp_call_of_spec _ _ (hMsig _ _ _ _
                ⟨s.pool.getD s.pc.toNat 0#64, pB, s.ptop.toNat, Rsig,
                  houtPtr0, hmo2, by rw [hp2_0]; omega,
                  by dsimp only [vals, Arg.val, Rsig, qm']; framecalc, ?_⟩)
              intro sig hsig
            fsteps_nogrp
            ftactic =>
              let s' : ArCtxState :=
                { s with qn := s.qn + 1#32, ptop := s.ptop + BitVec.setWidth 64 len + 1#64 }
              let qs' := qs.set s.qn.toNat sig
              let ql' := ql.set s.qn.toNat l
              let qh' := qh.set s.qn.toNat h
              have hpt_add : (s.ptop + BitVec.setWidth 64 len + 1#64).toNat =
                  s.ptop.toNat + len.toNat + 1 := by bv_omega
              have hqn_add : (s.qn + 1#32).toNat = s.qn.toNat + 1 := by bv_omega
              have htP := htBack s' pB rfl rfl rfl rfl rfl hp2_len'
              have hdone := addQ_done_ok (l := l) (h := h) (Valid := Valid)
                hlen_le2 hqn_lt hpt_cap hpcap32 hqm_len hqs_len hql_len hqh_len
                hpref2 hp2_0 hp2_1 hp2_2
                hQmOk hQmSorted hQmSig hs01_lt hQwords hsig
              refine hQ true s' (if s.pc.toNat = 0 then pB else pool0)
                (if s.pc.toNat = 0 then pool1 else pB) qm' qs' ql' qh' _
                (by dsimp only [s']; rw [hqn_add]; omega)
                (by dsimp only [s']; rw [hpt_add]; exact hpt_cap) rfl
                (by by_cases h0 : s.pc.toNat = 0
                    · simp only [h0, ↓reduceIte]
                      exact hp2_len'.trans (by dsimp only [srcPool]; simp only [h0, ↓reduceIte])
                    · simp only [h0, ↓reduceIte])
                (by by_cases h0 : s.pc.toNat = 0
                    · simp only [h0, ↓reduceIte]
                    · simp only [h0, ↓reduceIte]
                      exact hp2_len'.trans (by dsimp only [srcPool]; simp only [h0, ↓reduceIte]))
                (by simp [qm']) (by simp [qs']) (by simp [ql']) (by simp [qh'])
                (by split <;> rfl) (by rw [hdst_eq]; exact hpref2)
                (fun i hi =>
                  ⟨by
                    dsimp only [qm']
                    rw [getD_set_eq qm 0#32 _ (by omega), ite_eq_right (by omega)],
                   by
                    dsimp only [ql']
                    rw [getD_set_eq ql 0#64 _ (by omega), ite_eq_right (by omega)],
                   by
                    dsimp only [qh']
                    rw [getD_set_eq qh 0#64 _ (by omega), ite_eq_right (by omega)]⟩)
                (fun _ => by
                  rw [hdst_eq]; dsimp only [s']; rw [hqn_add, hpt_add]; exact hdone)
                (by rw [htP]; rw [hRtail] at *; dsimp only [s', qm', qs', ql', qh']
                    try rw [BitVec.add_assoc s.ptop (BitVec.setWidth 64 len) 1] at *
                    try rw [BitVec.add_comm 1#64 (BitVec.setWidth 64 len)] at *
                    framecalc)
        · fsteps_nogrp
          · ftactic =>
              have h2le : 2 ≤ len.toNat := by bv_omega
              have : (s.ptop + 2#64).toNat = s.ptop.toNat + 2 := by bv_omega
              have : (s.ptop + 2#64).toNat < pA.length := by
                dsimp only [pA, p0]; split <;> simp <;> omega
            fsteps
            ftactic =>
              have h2le : 2 ≤ len.toNat := by bv_omega
              have hpt2 : (s.ptop + 2#64).toNat = s.ptop.toNat + 2 := by bv_omega
              dsimp only [pB]; simp only [h2le, ↓reduceIte, ← hpt2]; framecalc
          · fsteps
            ftactic =>
              have hn2 : ¬ 2 ≤ len.toNat := by bv_omega
              dsimp only [pB]; simp only [hn2, ↓reduceIte]; framecalc
      · fsteps_nogrp
        · ftactic =>
            have h1le : 1 ≤ len.toNat := by bv_omega
            have : (s.ptop + 1#64).toNat = s.ptop.toNat + 1 := by bv_omega
            have : (s.ptop + 1#64).toNat < p0.length := by dsimp only [p0]; simp; omega
          fsteps
          ftactic =>
            have h1le : 1 ≤ len.toNat := by bv_omega
            have hpt1 : (s.ptop + 1#64).toNat = s.ptop.toNat + 1 := by bv_omega
            dsimp only [pA, p0]; simp only [h1le, ↓reduceIte, ← hpt1]; framecalc
        · fsteps
          ftactic =>
            have hn1 : ¬ 1 ≤ len.toNat := by bv_omega
            dsimp only [pA, p0]; simp only [hn1, ↓reduceIte]; framecalc
  · intro Js hJs
    clear hm mkHmU hfail htEq hQ
    sym =>
      fsteps
      all_goals ftactic => c0_grind

end LeanQbe.T.Examples.Arisca.Proofs.Poly
