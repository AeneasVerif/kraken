/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_add_q
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_mvanish
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_msig
public import LeanQbe.T.Examples.Arisca.Src.Poly
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Ctx
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Poly
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Sem
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# WP Soundness Proof for `ar_add_q` (`Arisca.Proofs.Poly.ar_add_q`)

`XPost`-polymorphic (`noExit = true`, `<= std3`) `Γ`-parametric FrameCalc proof for
`ar_add_q_wp` against `arAddQSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.Poly

open Std
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Proofs.Lib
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
      have hlen_p : (pool2.getD (mOff1.getD n 0#32).toNat 0#32).toNat =
          (pool1.getD (mOff1.getD n 0#32).toNat 0#32).toNat := by
        rw [hP _ hsn.1]
      rw [hmn.1]
      simp only [symListAt, hlen_p]
      apply List.map_congr_left
      intro i hi
      have hil := List.mem_range.mp hi
      have hbd := hsn.2
      rw [hP _ (by omega)]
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
  have hpc' := bv32_lt2_cases hpc
  have hu := arrayPad_u32_unfold
  rcases hpc' with h0 | h1
  · refine ⟨arrayPad i32 (s.tm.getD 0 0#64) tm0 ⋆ array64 (s.ts.getD 0 0#64) ts0 ⋆
      array64 (s.tl.getD 0 0#64) tl0 ⋆ array64 (s.th.getD 0 0#64) th0 ⋆
      arrayPad i32 (s.tm.getD 1 0#64) tm1 ⋆ array64 (s.ts.getD 1 0#64) ts1 ⋆
      array64 (s.tl.getD 1 0#64) tl1 ⋆ array64 (s.th.getD 1 0#64) th1 ⋆
      u32PadTail (s.pool.getD 0 0#64) pool0.length ⋆ arrayPad i32 (s.pool.getD 1 0#64) pool1,
      by simp only [tMem, h0, BitVec.toNat_zero, ↓reduceIte, hu]; ac_rfl,
      fun s' pool' htm hts htl hth hpool hlen => by
        simp only [tMem, h0, BitVec.toNat_zero, ↓reduceIte, hu, htm, hts, htl, hth, hpool, hlen]
        ac_rfl⟩
  · refine ⟨arrayPad i32 (s.tm.getD 0 0#64) tm0 ⋆ array64 (s.ts.getD 0 0#64) ts0 ⋆
      array64 (s.tl.getD 0 0#64) tl0 ⋆ array64 (s.th.getD 0 0#64) th0 ⋆
      arrayPad i32 (s.tm.getD 1 0#64) tm1 ⋆ array64 (s.ts.getD 1 0#64) ts1 ⋆
      array64 (s.tl.getD 1 0#64) tl1 ⋆ array64 (s.th.getD 1 0#64) th1 ⋆
      arrayPad i32 (s.pool.getD 0 0#64) pool0 ⋆ u32PadTail (s.pool.getD 1 0#64) pool1.length,
      by simp only [tMem, h1, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
          show ¬ (1 : Nat) = 0 by decide, ↓reduceIte, hu]; ac_rfl,
      fun s' pool' htm hts htl hth hpool hlen => by
        simp only [tMem, h1, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
          show ¬ (1 : Nat) = 0 by decide, ↓reduceIte, hu, htm, hts, htl, hth, hpool, hlen]
        ac_rfl⟩

private theorem addQSyms_symListAt (pool : List (BitVec 32)) (ptop : Nat) (len s0 s1 : BitVec 32)
    (hlen : len.toNat ≤ 2) (h0 : pool.getD ptop 0#32 = len)
    (h1 : 1 ≤ len.toNat → pool.getD (ptop + 1) 0#32 = s0)
    (h2 : 2 ≤ len.toNat → pool.getD (ptop + 2) 0#32 = s1) :
    symListAt pool ptop = addQSyms len.toNat s0.toNat s1.toNat := by
  simp only [symListAt, h0, addQSyms]
  rcases Nat.lt_trichotomy len.toNat 1 with hlt | heq1 | hgt1
  · have hz : len.toNat = 0 := by omega
    simp [hz]
  · have h1v := h1 (by omega)
    rw [heq1, ite_eq_right (by decide), ite_eq_left rfl]
    simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero, List.cons.injEq,
      and_true]
    exact congrArg BitVec.toNat h1v
  · have h2v : len.toNat = 2 := by omega
    have h1' := h1 (by omega)
    have h2' := h2 (by omega)
    rw [h2v, ite_eq_right (by decide), ite_eq_right (by decide)]
    simp only [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil, Nat.add_zero,
      List.cons.injEq, and_true]
    exact ⟨congrArg BitVec.toNat h1', congrArg BitVec.toNat h2'⟩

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
  have hpool_len : s.pcap.toNat ≤ srcPool.length := by
    dsimp only [srcPool]; split <;> assumption
  have hm_u : (arCtxMem cx s ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
      array (t := i32) s.partner partnerArr ⋆ array (t := i32) s.qm qm ⋆
      array64 s.qs qs ⋆ array64 s.ql ql ⋆ array64 s.qh qh ⋆ (restT ⋆ R)) m := by
    have hm0 := hm; rw [htEq] at hm0; framecalc using hm0
  ar_hsteps_nogrp
  refine wp_join_group (fun (_ : Tup Val []) m0 => m0 = m ∧ ¬ (l = 0#64 ∧ h = 0#64)) ?_ ?_
  · intro Js _ m0 ⟨hm0, _hne⟩
    cases hm0
    ar_hsteps_nogrp
    · refine hQ false s pool0 pool1 qm qs ql qh m hqn_le hpt_le rfl rfl rfl rfl rfl rfl rfl
        (by split <;> rfl) (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl, rfl⟩)
        (fun h => by cases h) hm
    · refine hQ false s pool0 pool1 qm qs ql qh m hqn_le hpt_le rfl rfl rfl rfl rfl rfl rfl
        (by split <;> rfl) (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl, rfl⟩)
        (fun h => by cases h) hm
    · refine hQ false s pool0 pool1 qm qs ql qh m hqn_le hpt_le rfl rfl rfl rfl rfl rfl rfl
        (by split <;> rfl) (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl, rfl⟩)
        (fun h => by cases h) hm
    · have hlen_le2 : len.toNat ≤ 2 := by c0_bv_omega
      have hqn_lt : s.qn.toNat < s.qcap.toNat := by c0_bv_omega
      have hpt_cap : s.ptop.toNat + len.toNat + 1 ≤ s.pcap.toNat := by c0_bv_omega
      have hpt_len : s.ptop.toNat < srcPool.length := by omega
      have hl_s : ArCtxLengthsOk s := arCtx_lengths
        (by framecalc using hm : (arCtxMem cx s ⋆ (array (t := i32) s.partner partnerArr ⋆
          tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
          array (t := i32) s.qm qm ⋆ array64 s.qs qs ⋆
          array64 s.ql ql ⋆ array64 s.qh qh ⋆ R)) m)
      have hpool_pc : s.pool[s.pc.toNat]'(by rw [hl_s.pool]; exact hpc) =
          s.pool.getD s.pc.toNat 0#64 :=
        (getD_eq_getElem s.pool 0#64 (by rw [hl_s.pool]; exact hpc)).symm
      let Rq := arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆
        array (t := i32) s.qm qm ⋆ array64 s.qs qs ⋆ array64 s.ql ql ⋆
        array64 s.qh qh ⋆ restT ⋆ R
      refine wp_store_arr32_abs (base := s.pool.getD s.pc.toNat 0#64) (xs := srcPool)
        (idx := s.ptop) (R := Rq) rfl (by dsimp only [Arg.val]; rw [hpool_pc]; simp)
        hpt_len (by dsimp only [Rq]; framecalc using hm_u) ?_
      intro m1 hm1
      dsimp only [Rq, Arg.val] at hm1
      ar_hsteps_nogrp
      refine wp_join_group (fun (_ : Tup Val []) m2 =>
        ∃ pA : List (BitVec 32), pA.length = srcPool.length ∧
          (∀ idx < s.ptop.toNat, pA.getD idx 0#32 = srcPool.getD idx 0#32) ∧
          pA.getD s.ptop.toNat 0#32 = len ∧
          (1 ≤ len.toNat → pA.getD (s.ptop.toNat + 1) 0#32 = s0) ∧
          (arCtxMem cx s ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) pA ⋆
            array (t := i32) s.partner partnerArr ⋆ array (t := i32) s.qm qm ⋆
            array64 s.qs qs ⋆ array64 s.ql ql ⋆ array64 s.qh qh ⋆ (restT ⋆ R)) m2) ?_ ?_
      · intro J2 _ m2 ⟨pA, hp1_len', hpref1, hp1_0, hp1_1, hm2⟩
        ar_hsteps_nogrp
        refine wp_join_group (fun (_ : Tup Val []) m3 =>
          ∃ pB : List (BitVec 32), pB.length = srcPool.length ∧
            (∀ idx < s.ptop.toNat, pB.getD idx 0#32 = srcPool.getD idx 0#32) ∧
            pB.getD s.ptop.toNat 0#32 = len ∧
            (1 ≤ len.toNat → pB.getD (s.ptop.toNat + 1) 0#32 = s0) ∧
            (2 ≤ len.toNat → pB.getD (s.ptop.toNat + 2) 0#32 = s1) ∧
            (arCtxMem cx s ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) pB ⋆
              array (t := i32) s.partner partnerArr ⋆ array (t := i32) s.qm qm ⋆
              array64 s.qs qs ⋆ array64 s.ql ql ⋆ array64 s.qh qh ⋆ (restT ⋆ R)) m3) ?_ ?_
        · intro J3 _ m3 ⟨pB, hp2_len', hpref2, hp2_0, hp2_1, hp2_2, hm3⟩
          ar_hsteps_nogrp
          have houtPtr : (s.pool[s.pc.toNat]'(by rw [hl_s.pool]; exact hpc)) + s.ptop * 4 =
              s.pool.getD s.pc.toNat 0#64 + BitVec.ofNat 64 (4 * s.ptop.toNat) := by
            rw [hpool_pc]; congr 1; c0_bv_omega
          have hmo2 : MonoSliceOk pB s.ptop.toNat pB.length := by
            refine ⟨by omega, ?_⟩; rw [hp2_0]; omega
          let Rvan := array (t := i32) s.qm qm ⋆ array64 s.qs qs ⋆ array64 s.ql ql ⋆
            array64 s.qh qh ⋆ restT ⋆ R
          have hm3_van : (arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆
              array (t := i32) (s.pool.getD s.pc.toNat 0#64) pB ⋆ Rvan) m3 := by
            dsimp only [Rvan]; framecalc using hm3
          have hdst_eq : (if s.pc.toNat = 0 then (if s.pc.toNat = 0 then pB else pool0)
              else (if s.pc.toNat = 0 then pool1 else pB)) = pB := by split <;> rfl
          have hQm2 : ∀ i < s.qn.toNat,
              MonoSliceOk pB (qm.getD i 0#32).toNat s.ptop.toNat ∧
              (pB.getD (qm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32 := fun i hi => by
            have ho := hQmOk i hi
            refine ⟨⟨ho.1.1, by rw [hpref2 _ ho.1.1]; exact ho.1.2⟩, by
              rw [hpref2 _ ho.1.1]; exact ho.2⟩
          have hSyEq : ∀ i < s.qn.toNat,
              symListAt pB (qm.getD i 0#32).toNat =
                symListAt srcPool (qm.getD i 0#32).toNat := fun i hi => by
            have ho := (hQmOk i hi).1
            simp only [symListAt, hpref2 _ ho.1]
            exact List.map_congr_left fun r hr => congrArg BitVec.toNat (hpref2 _ (by
              have h2 : (qm.getD i 0#32).toNat + 1 +
                  (srcPool.getD (qm.getD i 0#32).toNat 0#32).toNat ≤ s.ptop.toNat := ho.2
              have := List.mem_range.mp hr; omega))
          have hQmSorted2 : ∀ i < s.qn.toNat, MonoSorted pB (qm.getD i 0#32).toNat :=
            fun i hi => monoSorted_congr (hSyEq i hi).symm (hQmSorted i hi)
          have hQmSig2 : SigOk pB qm qs s.qn.toNat := fun i hi x hx => by
            rw [hSyEq i hi] at hx; exact hQmSig i hi x hx
          have hWords2 : monoTotalWords pB qm s.qn.toNat ≤ s.ptop.toNat := by
            rw [monoTotalWords_congr_prefix (fun i hi => (hQmOk i hi).1) hpref2 (fun _ _ => rfl)]
            exact hQwords
          have hEval2 : ∀ σ, Valid σ →
              polyEval s.modW σ pB qm ql qh s.qn.toNat =
                polyEval s.modW σ srcPool qm ql qh s.qn.toNat := fun σ _ =>
            polyEval_congr_prefix s.modW σ (fun i hi => (hQmOk i hi).1) hpref2
              (fun _ _ => ⟨rfl, rfl, rfl⟩)
          refine wp_call_of_spec _ _ ?_
          refine arMvanish_forall_of_spec Γ hMvan houtPtr hmo2 (by rw [hp2_0]; omega)
            (by omega) hNonEmpty hPart hm3_van fun ok hvan => ?_
          dsimp only [Rvan] at hm3_van
          ar_hsteps_nogrp
          · have hsy : symListAt pB s.ptop.toNat = addQSyms len.toNat s0.toNat s1.toNat :=
              addQSyms_symListAt pB s.ptop.toNat len s0 s1 hlen_le2 hp2_0 hp2_1 hp2_2
            have htP := htBack s pB rfl rfl rfl rfl rfl hp2_len'
            have hm3_back : (arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆
                tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1
                  (if s.pc.toNat = 0 then pB else pool0)
                  (if s.pc.toNat = 0 then pool1 else pB) ⋆
                array (t := i32) s.qm qm ⋆ array64 s.qs qs ⋆ array64 s.ql ql ⋆
                array64 s.qh qh ⋆ R) m3 := by
              rw [htP]; framecalc using hm3
            refine hQ true s (if s.pc.toNat = 0 then pB else pool0)
              (if s.pc.toNat = 0 then pool1 else pB) qm qs ql qh m3 hqn_le hpt_le rfl
              (by by_cases h0 : s.pc.toNat = 0 <;> simp [srcPool, h0, hp2_len'])
              (by by_cases h0 : s.pc.toNat = 0 <;> simp [srcPool, h0, hp2_len'])
              rfl rfl rfl rfl (by split <;> rfl) (by rw [hdst_eq]; exact hpref2)
              (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ => ?_) hm3_back
            rw [hdst_eq]
            refine ⟨hQm2, hQmSorted2, hQmSig2, hWords2, fun σ hV => ?_⟩
            have hvan0 : monoValL σ (addQSyms len.toNat s0.toNat s1.toNat) = false := by
              rw [← hsy]; exact hvan hc σ hV
            have hev := hEval2 σ hV
            dsimp only [srcPool] at hev
            simp [hvan0, hev]
          · let qm1 := qm.set (BitVec.setWidth 64 s.qn).toNat (s.ptop.setWidth 32)
            let Rsig := arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆
              array (t := i32) s.qm qm1 ⋆ array64 s.qs qs ⋆ array64 s.ql ql ⋆
              array64 s.qh qh ⋆ restT ⋆ R
            have hm_sig : (array (t := i32) (s.pool.getD s.pc.toNat 0#64) pB ⋆ Rsig) m := by
              dsimp only [Rsig]; framecalc using hm
            refine wp_call_of_spec _ _ (hMsig (s.pool[s.pc.toNat]'(by rw [hl_s.pool]; exact hpc) +
                s.ptop * 4, ⟨⟩)
              m _ _ ⟨s.pool.getD s.pc.toNat 0#64, pB, s.ptop.toNat, Rsig,
              houtPtr, hmo2, by rw [hp2_0]; omega, hm_sig, fun sig hsig => ?_⟩)
            dsimp only [Rsig] at hm_sig
            have hqm_len' : (BitVec.setWidth 64 s.qn).toNat < qm.length := by c0_bv_omega
            have hqs_len' : (BitVec.setWidth 64 s.qn).toNat < qs.length := by c0_bv_omega
            have hql_len' : (BitVec.setWidth 64 s.qn).toNat < ql.length := by c0_bv_omega
            have hqh_len' : (BitVec.setWidth 64 s.qn).toNat < qh.length := by c0_bv_omega
            have hpt_add : (s.ptop + (BitVec.setWidth 64 len + 1#64)).toNat =
                s.ptop.toNat + len.toNat + 1 := by c0_bv_omega
            have hqn_add : (s.qn + 1#32).toNat = s.qn.toNat + 1 := by c0_bv_omega
            ar_hsteps_nogrp
            let s' : ArCtxState :=
              { s with qn := s.qn + 1#32, ptop := s.ptop + (BitVec.setWidth 64 len + 1#64) }
            let qm' := qm.set s.qn.toNat (s.ptop.setWidth 32)
            let qs' := qs.set s.qn.toNat sig
            let ql' := ql.set s.qn.toNat l
            let qh' := qh.set s.qn.toNat h
            have hsw_qn : (BitVec.setWidth 64 s.qn).toNat = s.qn.toNat := by c0_bv_omega
            have hsw_pt : (s.ptop.setWidth 32).toNat = s.ptop.toNat := by c0_bv_omega
            have htP := htBack s' pB rfl rfl rfl rfl rfl hp2_len'
            have hm'_cast : (arCtxMem cx s' ⋆ array (t := i32) s'.partner partnerArr ⋆
                tMem s' tm0 tm1 ts0 tl0 th0 ts1 tl1 th1
                  (if s.pc.toNat = 0 then pB else pool0)
                  (if s.pc.toNat = 0 then pool1 else pB) ⋆
                array (t := i32) s'.qm qm' ⋆ array64 s'.qs qs' ⋆ array64 s'.ql ql' ⋆
                array64 s'.qh qh' ⋆ R) m := by
              rw [htP]; dsimp only [qm1] at hm; rw [hsw_qn] at hm
              try rw [BitVec.add_assoc s.ptop (BitVec.setWidth 64 len) 1] at hm
              try rw [BitVec.add_comm 1#64 (BitVec.setWidth 64 len)] at hm
              framecalc using hm
            refine hQ true s' (if s.pc.toNat = 0 then pB else pool0)
              (if s.pc.toNat = 0 then pool1 else pB) qm' qs' ql' qh' m
              (by dsimp only [s']; rw [hqn_add]; omega)
              (by dsimp only [s']; rw [hpt_add]; exact hpt_cap) rfl
              (by by_cases h0 : s.pc.toNat = 0 <;> simp [srcPool, h0, hp2_len'])
              (by by_cases h0 : s.pc.toNat = 0 <;> simp [srcPool, h0, hp2_len'])
              (by simp [qm']) (by simp [qs']) (by simp [ql']) (by simp [qh'])
              (by split <;> rfl) (by rw [hdst_eq]; exact hpref2)
              (fun i hi => ⟨by
                  dsimp only [qm']; rw [getD_set_eq qm 0#32 _ (by omega), ite_eq_right (by omega)],
                by dsimp only [ql']; rw [getD_set_eq ql 0#64 _ (by omega), ite_eq_right (by omega)],
                by
                  dsimp only [qh']; rw [getD_set_eq qh 0#64 _ (by omega), ite_eq_right (by omega)]⟩)
              (fun _ => ?_) hm'_cast
            rw [hdst_eq]
            refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi x hx => ?_, ?_, fun σ hV => ?_⟩
            · dsimp only [s', qm']; rw [hpt_add, getD_set_eq qm 0#32 _ (by omega)]
              by_cases hiq : i = s.qn.toNat
              · subst hiq; simp only [↓reduceIte, hsw_pt]
                refine ⟨⟨by omega, by rw [hp2_0]; omega⟩, by rw [hp2_0]; omega⟩
              · simp only [hiq, ↓reduceIte]
                have hi_lt : i < s.qn.toNat := by
                  dsimp only [s'] at hi; rw [hqn_add] at hi
                  exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hiq
                have hq := hQm2 i hi_lt
                exact ⟨⟨by have := hq.1.1; omega, by have := hq.1.2; omega⟩, hq.2⟩
            · dsimp only [s', qm']
              rw [getD_set_eq qm 0#32 _ (by omega)]
              by_cases hiq : i = s.qn.toNat
              · subst hiq; simp only [↓reduceIte, hsw_pt]
                by_cases h2 : len.toNat = 2
                · refine monoSorted_two (by rw [hp2_0, h2]) ?_
                  rw [hp2_1 (by omega), hp2_2 (by omega)]
                  exact hs01_lt h2
                · apply monoSorted_of_le1
                  rw [hp2_0]; omega
              · simp only [hiq, ↓reduceIte]
                have hi_lt : i < s.qn.toNat := by
                  dsimp only [s'] at hi; rw [hqn_add] at hi
                  exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hiq
                exact hQmSorted2 i hi_lt
            · dsimp only [s', qm', qs'] at hi hx ⊢
              rw [getD_set_eq qm 0#32 _ (by omega)] at hx
              rw [getD_set_eq qs 0#64 _ (by omega)]
              by_cases hiq : i = s.qn.toNat
              · subst hiq; simp only [↓reduceIte, hsw_pt] at hx ⊢
                exact hsig x hx
              · simp only [hiq, ↓reduceIte] at hx ⊢
                have hi_lt : i < s.qn.toNat := by rw [hqn_add] at hi; omega
                exact hQmSig2 i hi_lt x hx
            · dsimp only [s', qm']
              rw [hqn_add, hpt_add, monoTotalWords_succ]
              have hcongr : monoTotalWords pB (qm.set s.qn.toNat (s.ptop.setWidth 32)) s.qn.toNat =
                  monoTotalWords pB qm s.qn.toNat := by
                apply monoTotalWords_congr_prefix (fun i hi => (hQm2 i hi).1) (fun _ _ => rfl)
                intro i hi; rw [getD_set_eq qm 0#32 _ (by omega), ite_eq_right (by omega)]
              rw [hcongr, getD_set_eq qm 0#32 _ (by omega), ite_eq_left rfl, hsw_pt, hp2_0]
              omega
            · dsimp only [s']
              rw [hqn_add, polyEval_succ]
              have hprev : polyEval s.modW σ pB qm' ql' qh' s.qn.toNat =
                  polyEval s.modW σ srcPool qm ql qh s.qn.toNat := by
                rw [← hEval2 σ hV]
                refine polyEval_congr_prefix s.modW σ (fun i hi => (hQm2 i hi).1)
                  (fun _ _ => rfl) fun i hi => ?_
                exact ⟨by
                    dsimp only [qm']
                    rw [getD_set_eq qm 0#32 _ (by omega), ite_eq_right (by omega)],
                  by
                    dsimp only [ql']
                    rw [getD_set_eq ql 0#64 _ (by omega), ite_eq_right (by omega)],
                  by
                    dsimp only [qh']
                    rw [getD_set_eq qh 0#64 _ (by omega), ite_eq_right (by omega)]⟩
              have hsy : symListAt pB (qm'.getD s.qn.toNat 0#32).toNat =
                  addQSyms len.toNat s0.toNat s1.toNat := by
                dsimp only [qm']; rw [getD_set_eq qm 0#32 _ (by omega), ite_eq_left rfl, hsw_pt]
                exact addQSyms_symListAt pB s.ptop.toNat len s0 s1 hlen_le2 hp2_0 hp2_1 hp2_2
              have hql_n : ql'.getD s.qn.toNat 0#64 = l := by
                dsimp only [ql']; rw [getD_set_eq ql 0#64 _ (by omega), ite_eq_left rfl]
              have hqh_n : qh'.getD s.qn.toNat 0#64 = h := by
                dsimp only [qh']; rw [getD_set_eq qh 0#64 _ (by omega), ite_eq_left rfl]
              rw [hprev]; dsimp only [srcPool]
              exact congrArg (_ + ·) (by simp only [termEval, hsy, hql_n, hqh_n])
        · intro Jc hJc
          ar_hsteps_nogrp
          · have h2le : 2 ≤ len.toNat := by c0_bv_omega
            have hpt2 : (s.ptop + 2#64).toNat = s.ptop.toNat + 2 := by c0_bv_omega
            refine wp_store_arr32_abs (base := s.pool.getD s.pc.toNat 0#64) (xs := pA)
              (idx := s.ptop + 2#64) (R := Rq) rfl
              (by dsimp only [Arg.val]; rw [hpool_pc, BitVec.add_mul, BitVec.add_assoc])
              (by omega) (by dsimp only [Rq]; framecalc using hm2) ?_
            intro m3 hm3
            dsimp only [Rq, Arg.val] at hm3
            ar_hsteps
            refine hJc ⟨⟩ m3 ⟨pA.set (s.ptop + 2#64).toNat s1, by simp [hp1_len'],
              fun idx hidx => by
                rw [getD_set_eq _ 0#32 s1 (by omega), ite_eq_right (by omega)]
                exact hpref1 idx hidx,
              by rw [getD_set_eq _ 0#32 s1 (by omega), ite_eq_right (by omega)]; exact hp1_0,
              fun h1 => by
                rw [getD_set_eq _ 0#32 s1 (by omega), ite_eq_right (by omega)]; exact hp1_1 h1,
              fun _ => by rw [hpt2, getD_set_eq _ 0#32 s1 (by omega), ite_eq_left rfl],
              by framecalc using hm3⟩
          · have hn2 : ¬ 2 ≤ len.toNat := by c0_bv_omega
            ar_hsteps
            exact hJc ⟨⟩ m2 ⟨pA, hp1_len', hpref1, hp1_0, hp1_1, fun h2 => absurd h2 hn2, hm2⟩
      · intro J1 hJ1
        ar_hsteps_nogrp
        · have h1le : 1 ≤ len.toNat := by c0_bv_omega
          have hpt1 : (s.ptop + 1#64).toNat = s.ptop.toNat + 1 := by c0_bv_omega
          refine wp_store_arr32_abs (base := s.pool.getD s.pc.toNat 0#64)
            (xs := srcPool.set s.ptop.toNat len) (idx := s.ptop + 1#64) (R := Rq) rfl
            (by dsimp only [Arg.val]; rw [hpool_pc, BitVec.add_mul, BitVec.add_assoc])
            (by simp; omega) (by dsimp only [Rq]; framecalc using hm1) ?_
          intro m2 hm2
          dsimp only [Rq, Arg.val] at hm2
          ar_hsteps
          refine hJ1 ⟨⟩ m2 ⟨(srcPool.set s.ptop.toNat len).set (s.ptop + 1#64).toNat s0,
            by simp,
            fun idx hidx => by
              rw [getD_set_eq _ 0#32 s0 (by simp; omega), ite_eq_right (by omega),
                getD_set_eq _ 0#32 len hpt_len, ite_eq_right (by omega)],
            by rw [getD_set_eq _ 0#32 s0 (by simp; omega), ite_eq_right (by omega),
                getD_set_eq _ 0#32 len hpt_len, ite_eq_left rfl],
            fun _ => by rw [hpt1, getD_set_eq _ 0#32 s0 (by simp; omega), ite_eq_left rfl],
            by framecalc using hm2⟩
        · have hn1 : ¬ 1 ≤ len.toNat := by c0_bv_omega
          ar_hsteps
          refine hJ1 ⟨⟩ m1 ⟨srcPool.set s.ptop.toNat len, by simp,
            fun idx hidx => by rw [getD_set_eq _ 0#32 len hpt_len, ite_eq_right (by omega)],
            by rw [getD_set_eq _ 0#32 len hpt_len, ite_eq_left rfl],
            fun h1 => absurd h1 hn1, by framecalc using hm1⟩
  · intro Js hJs
    ar_hsteps_nogrp
    · have hl0 : l = 0#64 := ‹l = 0#64›
      have hh0 : h = 0#64 := hc
      ar_hsteps
      refine hQ true s pool0 pool1 qm qs ql qh m hqn_le hpt_le rfl rfl rfl rfl rfl rfl rfl
        (by split <;> rfl) (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ => ?_) hm
      refine ⟨hQmOk, hQmSorted, hQmSig, hQwords, fun σ _ => ?_⟩
      simp [hl0, hh0, coeff128]
    · ar_hsteps; exact hJs ⟨⟩ m ⟨rfl, fun ⟨_, hh0⟩ => hc hh0⟩
    · ar_hsteps; exact hJs ⟨⟩ m ⟨rfl, fun ⟨hl0, _⟩ => hc hl0⟩

end LeanQbe.T.Examples.Arisca.Proofs.Poly
