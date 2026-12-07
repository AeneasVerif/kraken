/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_load_rule
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_msig
public import LeanQbe.T.Examples.Arisca.Src.Poly
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Ctx
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Sem
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.Basic
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.Poly1Helpers
import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_add_q
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# WP Soundness Proof for `ar_load_rule` (`Arisca.Proofs.Poly.ar_load_rule`)

`XPost`-polymorphic (`noExit = true`, `<= std3`) `Γ`-parametric FrameCalc proof for
`ar_load_rule_wp` against `arLoadRuleSpec`, plus shared `tMem_focus_cur` / `rsMem_unfold` /
`polyEvalRange_congr_prefix` helpers.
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

/-! ## 1. Shared `tMem` / `rsMem` Focus & Slice-Congruence Helpers -/

public theorem tMem_focus_cur (s : ArCtxState) (tm0 tm1 : List (BitVec 32))
    (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)) (pool0 pool1 : List (BitVec 32))
    (hpc : s.pc.toNat < 2) (htc : s.tc.toNat < 2) :
    let srcPool := if s.pc.toNat = 0 then pool0 else pool1
    let srcTm := if s.tc.toNat = 0 then tm0 else tm1
    let srcTs := if s.tc.toNat = 0 then ts0 else ts1
    let srcTl := if s.tc.toNat = 0 then tl0 else tl1
    let srcTh := if s.tc.toNat = 0 then th0 else th1
    ∃ rest : Mem 64 → Prop,
      (tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 =
        (array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
         array (t := i32) (s.tm.getD s.tc.toNat 0#64) srcTm ⋆
         array64 (s.ts.getD s.tc.toNat 0#64) srcTs ⋆
         array64 (s.tl.getD s.tc.toNat 0#64) srcTl ⋆
         array64 (s.th.getD s.tc.toNat 0#64) srcTh ⋆ rest)) ∧
      (∀ (s' : ArCtxState) (tm' : List (BitVec 32)) (ts' tl' th' : List (BitVec 64))
          (pool' : List (BitVec 32)),
        s'.tm = s.tm → s'.ts = s.ts → s'.tl = s.tl → s'.th = s.th → s'.pool = s.pool →
        tm'.length = srcTm.length → ts'.length = srcTs.length →
        tl'.length = srcTl.length → th'.length = srcTh.length → pool'.length = srcPool.length →
        tMem s' (if s.tc.toNat = 0 then tm' else tm0) (if s.tc.toNat = 0 then tm1 else tm')
            (if s.tc.toNat = 0 then ts' else ts0) (if s.tc.toNat = 0 then tl' else tl0)
            (if s.tc.toNat = 0 then th' else th0) (if s.tc.toNat = 0 then ts1 else ts')
            (if s.tc.toNat = 0 then tl1 else tl') (if s.tc.toNat = 0 then th1 else th')
            (if s.pc.toNat = 0 then pool' else pool0)
            (if s.pc.toNat = 0 then pool1 else pool') =
          (array (t := i32) (s.pool.getD s.pc.toNat 0#64) pool' ⋆
           array (t := i32) (s.tm.getD s.tc.toNat 0#64) tm' ⋆
           array64 (s.ts.getD s.tc.toNat 0#64) ts' ⋆
           array64 (s.tl.getD s.tc.toNat 0#64) tl' ⋆
           array64 (s.th.getD s.tc.toNat 0#64) th' ⋆ rest)) := by
  have hpc' := bv32_lt2_cases hpc; have htc' := bv32_lt2_cases htc; have hu := arrayPad_u32_unfold
  rcases hpc' with h0 | h1 <;> rcases htc' with ht0 | ht1
  · have hpc0 : s.pc.toNat = 0 := by rw [h0]; rfl
    have htc0 : s.tc.toNat = 0 := by rw [ht0]; rfl
    refine ⟨arrayPad i32 (s.tm.getD 1 0#64) tm1 ⋆ array64 (s.ts.getD 1 0#64) ts1 ⋆
      array64 (s.tl.getD 1 0#64) tl1 ⋆ array64 (s.th.getD 1 0#64) th1 ⋆
      u32PadTail (s.pool.getD 0 0#64) pool0.length ⋆ u32PadTail (s.tm.getD 0 0#64) tm0.length ⋆
      arrayPad i32 (s.pool.getD 1 0#64) pool1,
      by simp only [tMem, hpc0, htc0, ↓reduceIte, hu]; ac_rfl,
      fun s' tm' ts' tl' th' pool' htm hts htl hth hpool h1 _ _ _ h5 => by
        simp only [tMem, hpc0, htc0, ↓reduceIte, hu, htm, hts, htl, hth, hpool, h1, h5]; ac_rfl⟩
  · have hpc0 : s.pc.toNat = 0 := by rw [h0]; rfl
    have htc1 : s.tc.toNat = 1 := by rw [ht1]; rfl
    refine ⟨arrayPad i32 (s.tm.getD 0 0#64) tm0 ⋆ array64 (s.ts.getD 0 0#64) ts0 ⋆
      array64 (s.tl.getD 0 0#64) tl0 ⋆ array64 (s.th.getD 0 0#64) th0 ⋆
      u32PadTail (s.pool.getD 0 0#64) pool0.length ⋆ u32PadTail (s.tm.getD 1 0#64) tm1.length ⋆
      arrayPad i32 (s.pool.getD 1 0#64) pool1,
      by simp only [tMem, hpc0, htc1, show ¬ (1 : Nat) = 0 by decide, ↓reduceIte, hu]; ac_rfl,
      fun s' tm' ts' tl' th' pool' htm hts htl hth hpool h1 _ _ _ h5 => by
        simp only [tMem, hpc0, htc1, show ¬ (1 : Nat) = 0 by decide, ↓reduceIte, hu, htm, hts,
          htl, hth, hpool, h1, h5]; ac_rfl⟩
  · have hpc1 : s.pc.toNat = 1 := by rw [h1]; rfl
    have htc0 : s.tc.toNat = 0 := by rw [ht0]; rfl
    refine ⟨arrayPad i32 (s.tm.getD 1 0#64) tm1 ⋆ array64 (s.ts.getD 1 0#64) ts1 ⋆
      array64 (s.tl.getD 1 0#64) tl1 ⋆ array64 (s.th.getD 1 0#64) th1 ⋆
      u32PadTail (s.pool.getD 1 0#64) pool1.length ⋆ u32PadTail (s.tm.getD 0 0#64) tm0.length ⋆
      arrayPad i32 (s.pool.getD 0 0#64) pool0,
      by simp only [tMem, hpc1, htc0, show ¬ (1 : Nat) = 0 by decide, ↓reduceIte, hu]; ac_rfl,
      fun s' tm' ts' tl' th' pool' htm hts htl hth hpool h1 _ _ _ h5 => by
        simp only [tMem, hpc1, htc0, show ¬ (1 : Nat) = 0 by decide, ↓reduceIte, hu, htm, hts,
          htl, hth, hpool, h1, h5]; ac_rfl⟩
  · have hpc1 : s.pc.toNat = 1 := by rw [h1]; rfl
    have htc1 : s.tc.toNat = 1 := by rw [ht1]; rfl
    refine ⟨arrayPad i32 (s.tm.getD 0 0#64) tm0 ⋆ array64 (s.ts.getD 0 0#64) ts0 ⋆
      array64 (s.tl.getD 0 0#64) tl0 ⋆ array64 (s.th.getD 0 0#64) th0 ⋆
      u32PadTail (s.pool.getD 1 0#64) pool1.length ⋆ u32PadTail (s.tm.getD 1 0#64) tm1.length ⋆
      arrayPad i32 (s.pool.getD 0 0#64) pool0,
      by simp only [tMem, hpc1, htc1, show ¬ (1 : Nat) = 0 by decide, ↓reduceIte, hu]; ac_rfl,
      fun s' tm' ts' tl' th' pool' htm hts htl hth hpool h1 _ _ _ h5 => by
        simp only [tMem, hpc1, htc1, show ¬ (1 : Nat) = 0 by decide, ↓reduceIte, hu, htm, hts,
          htl, hth, hpool, h1, h5]; ac_rfl⟩

public theorem rsMem_unfold (s : ArCtxState) (rsM : List (BitVec 32))
    (rsL rsH : List (BitVec 64)) (rsPool : List (BitVec 32)) :
    rsMem s rsM rsL rsH rsPool =
      (array (t := i32) s.rs_m rsM ⋆ array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆
       array (t := i32) s.rs_pool rsPool ⋆
       u32PadTail s.rs_m rsM.length ⋆ u32PadTail s.rs_pool rsPool.length) := by
  simp only [rsMem, arrayPad_u32_unfold]; ac_rfl

public theorem polyEvalRange_congr_prefix (nOut : Nat) (σ : Nat → Bool)
    {pool1 pool2 mOff1 mOff2 : List (BitVec 32)} {cl1 ch1 cl2 ch2 : List (BitVec 64)}
    {bd lo len : Nat}
    (hSl : ∀ t < len, MonoSliceOk pool1 (mOff1.getD (lo + t) 0#32).toNat bd)
    (hP : ∀ idx < bd, pool2.getD idx 0#32 = pool1.getD idx 0#32)
    (hM : ∀ t < len, mOff2.getD (lo + t) 0#32 = mOff1.getD (lo + t) 0#32 ∧
      cl2.getD (lo + t) 0#64 = cl1.getD (lo + t) 0#64 ∧
      ch2.getD (lo + t) 0#64 = ch1.getD (lo + t) 0#64) :
    polyEvalRange nOut σ pool2 mOff2 cl2 ch2 lo len =
      polyEvalRange nOut σ pool1 mOff1 cl1 ch1 lo len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    rw [polyEvalRange_succ, polyEvalRange_succ,
      ih (fun t ht => hSl t (by omega)) (fun t ht => hM t (by omega))]
    congr 1
    have hmn := hM len (Nat.lt_succ_self len)
    have hsn := hSl len (Nat.lt_succ_self len)
    have hsy : symListAt pool2 (mOff2.getD (lo + len) 0#32).toNat =
        symListAt pool1 (mOff1.getD (lo + len) 0#32).toNat := by
      have hlen_p : (pool2.getD (mOff1.getD (lo + len) 0#32).toNat 0#32).toNat =
          (pool1.getD (mOff1.getD (lo + len) 0#32).toNat 0#32).toNat := by
        rw [hP _ hsn.1]
      rw [hmn.1]
      simp only [symListAt, hlen_p]
      apply List.map_congr_left; intro i hi
      have hil := List.mem_range.mp hi; have hbd := hsn.2; rw [hP _ (by omega)]
    simp only [termEval, hsy, hmn.2.1, hmn.2.2]

public theorem polyEval_eq_polyEvalRange_of_prefix (nOut : Nat) (σ : Nat → Bool)
    {pool1 tm1 pool2 mOff2 : List (BitVec 32)} {tl1 th1 cl2 ch2 : List (BitVec 64)}
    {off n : Nat}
    (h : ∀ t < n,
      symListAt pool1 (tm1.getD t 0#32).toNat = symListAt pool2 (mOff2.getD (off + t) 0#32).toNat ∧
      tl1.getD t 0#64 = cl2.getD (off + t) 0#64 ∧
      th1.getD t 0#64 = ch2.getD (off + t) 0#64) :
    polyEval nOut σ pool1 tm1 tl1 th1 n = polyEvalRange nOut σ pool2 mOff2 cl2 ch2 off n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [polyEval_succ, polyEvalRange_succ, ih (fun t ht => h t (by omega))]
    congr 1
    have hn := h n (Nat.lt_succ_self n)
    simp only [termEval, hn.1, hn.2.1, hn.2.2]

public theorem symListAt_congr_slice {p1 p2 : List (BitVec 32)} {o1 o2 : Nat}
    (hlen : (p1.getD o1 0#32).toNat = (p2.getD o2 0#32).toNat)
    (heq : ∀ r ≤ (p2.getD o2 0#32).toNat, p1.getD (o1 + r) 0#32 = p2.getD (o2 + r) 0#32) :
    symListAt p1 o1 = symListAt p2 o2 := by
  simp only [symListAt, hlen]
  apply List.map_congr_left
  intro r hr
  have hrl := List.mem_range.mp hr
  rw [Nat.add_assoc, Nat.add_assoc, heq (1 + r) (by omega)]

/-! ## 2. Step Invariants & Exit Packers for `ar_load_rule` -/

private theorem loadRule_step_inv {srcPool dstPool rsPool dstTm rsM : List (BitVec 32)}
    {dstTl dstTh rsL rsH : List (BitVec 64)}
    {i off mOff mlen pt : Nat}
    (hPrev : ∀ k < i,
      MonoSliceOk srcPool (dstTm.getD k 0#32).toNat pt ∧
      (srcPool.getD (dstTm.getD k 0#32).toNat 0#32).toNat + 1 < 2 ^ 32 ∧
      symListAt srcPool (dstTm.getD k 0#32).toNat =
        symListAt rsPool (rsM.getD (off + k) 0#32).toNat ∧
      dstTl.getD k 0#64 = rsL.getD (off + k) 0#64 ∧
      dstTh.getD k 0#64 = rsH.getD (off + k) 0#64)
    (hWords : monoTotalWords srcPool dstTm i ≤ pt)
    (hi_tm : i < dstTm.length) (hi_tl : i < dstTl.length) (hi_th : i < dstTh.length)
    (hm_eq : (rsM.getD (off + i) 0#32).toNat = mOff)
    (hm_len : (rsPool.getD mOff 0#32).toNat = mlen)
    (hmlen32 : mlen + 1 < 2 ^ 32) (hpt32 : pt < 2 ^ 32)
    (hOld : ∀ q < pt, dstPool.getD q 0#32 = srcPool.getD q 0#32)
    (hCopied : ∀ r ≤ mlen, dstPool.getD (pt + r) 0#32 = rsPool.getD (mOff + r) 0#32)
    {lNew hNew : BitVec 64}
    (hlNew : lNew = rsL.getD (off + i) 0#64) (hhNew : hNew = rsH.getD (off + i) 0#64) :
    let tm' := dstTm.set i (BitVec.ofNat 32 pt)
    let tl' := dstTl.set i lNew
    let th' := dstTh.set i hNew
    let pt' := pt + mlen + 1
    (∀ k < i + 1,
      MonoSliceOk dstPool (tm'.getD k 0#32).toNat pt' ∧
      (dstPool.getD (tm'.getD k 0#32).toNat 0#32).toNat + 1 < 2 ^ 32 ∧
      symListAt dstPool (tm'.getD k 0#32).toNat =
        symListAt rsPool (rsM.getD (off + k) 0#32).toNat ∧
      tl'.getD k 0#64 = rsL.getD (off + k) 0#64 ∧
      th'.getD k 0#64 = rsH.getD (off + k) 0#64) ∧
    monoTotalWords dstPool tm' (i + 1) ≤ pt' := by
  intro tm' tl' th' pt'
  have hpt_toNat : (BitVec.ofNat 32 pt).toNat = pt := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpt32]
  have hpt0 : dstPool.getD pt 0#32 = rsPool.getD mOff 0#32 := by
    have := hCopied 0 (Nat.zero_le mlen); simpa only [Nat.add_zero] using this
  have hpt0_nat : (dstPool.getD pt 0#32).toNat = mlen := by rw [hpt0, hm_len]
  have hWords_eq : monoTotalWords dstPool dstTm i = monoTotalWords srcPool dstTm i :=
    monoTotalWords_congr_prefix (fun k hk => (hPrev k hk).1) hOld (fun _ _ => rfl)
  refine ⟨fun k hk => ?_, ?_⟩
  · by_cases hki : k = i
    · subst hki
      have htm_k : (tm'.getD k 0#32).toNat = pt := by
        dsimp only [tm']; rw [getD_set_eq dstTm 0#32 _ hi_tm, ite_eq_left rfl, hpt_toNat]
      rw [htm_k]
      refine ⟨⟨by omega, by rw [hpt0_nat]; dsimp only [pt']; omega⟩,
        by rw [hpt0_nat]; exact hmlen32, ?_, ?_, ?_⟩
      · rw [hm_eq]
        exact symListAt_congr_slice (by rw [hpt0_nat, hm_len]) (fun r hr => by
          rw [hm_len] at hr; exact hCopied r hr)
      · dsimp only [tl']; rw [getD_set_eq dstTl 0#64 _ hi_tl, ite_eq_left rfl, hlNew]
      · dsimp only [th']; rw [getD_set_eq dstTh 0#64 _ hi_th, ite_eq_left rfl, hhNew]
    · have hk_lt : k < i := by omega
      obtain ⟨hsl, h32, hsy, htl, hth⟩ := hPrev k hk_lt
      have htm_k : tm'.getD k 0#32 = dstTm.getD k 0#32 := by
        dsimp only [tm']; rw [getD_set_eq dstTm 0#32 _ hi_tm, ite_eq_right hki]
      rw [htm_k]
      have hlen_keep : dstPool.getD (dstTm.getD k 0#32).toNat 0#32 =
          srcPool.getD (dstTm.getD k 0#32).toNat 0#32 := hOld _ hsl.1
      have hsl1 := hsl.1
      have hsl2 := hsl.2
      dsimp only [pt']
      refine ⟨⟨by omega, by rw [hlen_keep]; omega⟩,
        by rw [hlen_keep]; exact h32, ?_, ?_, ?_⟩
      · rw [← hsy]
        exact symListAt_congr_slice (by rw [hlen_keep]) (fun r hr => hOld _ (by omega))
      · dsimp only [tl']; rw [getD_set_eq dstTl 0#64 _ hi_tl, ite_eq_right hki]; exact htl
      · dsimp only [th']; rw [getD_set_eq dstTh 0#64 _ hi_th, ite_eq_right hki]; exact hth
  · rw [monoTotalWords_succ]
    have hpref : monoTotalWords dstPool tm' i = monoTotalWords dstPool dstTm i :=
      monoTotalWords_congr_prefix (fun k hk => ⟨(hPrev k hk).1.1,
        by rw [hOld _ (hPrev k hk).1.1]; exact (hPrev k hk).1.2⟩) (fun _ _ => rfl)
        (fun k hk => by
          dsimp only [tm']; rw [getD_set_eq dstTm 0#32 _ hi_tm, ite_eq_right (by omega)])
    rw [hpref, hWords_eq]
    dsimp only [tm']
    rw [getD_set_eq dstTm 0#32 _ hi_tm, ite_eq_left rfl, hpt_toNat, hpt0_nat]
    dsimp only [pt']; omega

private theorem loadRule_pack_mem {cx : BitVec 64} {s s' : ArCtxState}
    {ruleOff ruleN rsM rsPool tm0 tm1 pool0 pool1 tmC poolC : List (BitVec 32)}
    {rsL rsH ts0 tl0 th0 ts1 tl1 th1 tsC tlC thC : List (BitVec 64)}
    {restT R : Mem 64 → Prop} {m : Mem 64}
    (htms : s'.tm = s.tm) (htss : s'.ts = s.ts) (htls : s'.tl = s.tl) (hths : s'.th = s.th)
    (hpools : s'.pool = s.pool) (hro : s'.rule_off = s.rule_off) (hrn : s'.rule_n = s.rule_n)
    (hrsm : s'.rs_m = s.rs_m) (hrsl : s'.rs_l = s.rs_l) (hrsh : s'.rs_h = s.rs_h)
    (hrsp : s'.rs_pool = s.rs_pool)
    (htmC_len : tmC.length = (if s.tc.toNat = 0 then tm0 else tm1).length)
    (htsC_len : tsC.length = (if s.tc.toNat = 0 then ts0 else ts1).length)
    (htlC_len : tlC.length = (if s.tc.toNat = 0 then tl0 else tl1).length)
    (hthC_len : thC.length = (if s.tc.toNat = 0 then th0 else th1).length)
    (hpoolC_len : poolC.length = (if s.pc.toNat = 0 then pool0 else pool1).length)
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
    (hmF : (arCtxMem cx s' ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) poolC ⋆
      array (t := i32) (s.tm.getD s.tc.toNat 0#64) tmC ⋆
      array64 (s.ts.getD s.tc.toNat 0#64) tsC ⋆ array64 (s.tl.getD s.tc.toNat 0#64) tlC ⋆
      array64 (s.th.getD s.tc.toNat 0#64) thC ⋆
      (array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
        array (t := i32) s.rs_m rsM ⋆ array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆
        array (t := i32) s.rs_pool rsPool ⋆
        u32PadTail s.rs_m rsM.length ⋆ u32PadTail s.rs_pool rsPool.length ⋆ restT ⋆ R)) m) :
    (arCtxMem cx s' ⋆ array (t := i32) s'.rule_off ruleOff ⋆ array (t := i32) s'.rule_n ruleN ⋆
      rsMem s' rsM rsL rsH rsPool ⋆
      tMem s' (if s.tc.toNat = 0 then tmC else tm0) (if s.tc.toNat = 0 then tm1 else tmC)
        (if s.tc.toNat = 0 then tsC else ts0) (if s.tc.toNat = 0 then tlC else tl0)
        (if s.tc.toNat = 0 then thC else th0) (if s.tc.toNat = 0 then ts1 else tsC)
        (if s.tc.toNat = 0 then tl1 else tlC) (if s.tc.toNat = 0 then th1 else thC)
        (if s.pc.toNat = 0 then poolC else pool0) (if s.pc.toNat = 0 then pool1 else poolC) ⋆
      R) m := by
  have htC := htBack s' tmC tsC tlC thC poolC htms htss htls hths hpools
    htmC_len htsC_len htlC_len hthC_len hpoolC_len
  rw [htC, rsMem_unfold, hro, hrn, hrsm, hrsl, hrsh, hrsp]
  framecalc using hmF

private theorem loadRule_false_exit {cx : BitVec 64} {s s0 : ArCtxState}
    {ruleOff ruleN rsM : List (BitVec 32)} {rsL rsH : List (BitVec 64)}
    {rsPool tm0 tm1 : List (BitVec 32)} {ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)}
    {pool0 pool1 srcTm srcPool : List (BitVec 32)} {srcTs srcTl srcTh : List (BitVec 64)}
    {restT R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]}
    (hm : (arCtxMem cx s0 ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
      array (t := i32) (s.tm.getD s.tc.toNat 0#64) srcTm ⋆
      array64 (s.ts.getD s.tc.toNat 0#64) srcTs ⋆
      array64 (s.tl.getD s.tc.toNat 0#64) srcTl ⋆
      array64 (s.th.getD s.tc.toNat 0#64) srcTh ⋆
      array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
      array (t := i32) s.rs_m rsM ⋆ array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆
      array (t := i32) s.rs_pool rsPool ⋆
      (u32PadTail s.rs_m rsM.length ⋆ u32PadTail s.rs_pool rsPool.length ⋆ restT ⋆ R)) m)
    (hs0 : s0 = { s with tn := 0#32, ptop := 0#64, qn := 0#32 })
    (hsrc : srcTm = (if s.tc.toNat = 0 then tm0 else tm1) ∧
      srcTs = (if s.tc.toNat = 0 then ts0 else ts1) ∧
      srcTl = (if s.tc.toNat = 0 then tl0 else tl1) ∧
      srcTh = (if s.tc.toNat = 0 then th0 else th1) ∧
      srcPool = (if s.pc.toNat = 0 then pool0 else pool1))
    (ht0 : tMem s0 (if s.tc.toNat = 0 then srcTm else tm0) (if s.tc.toNat = 0 then tm1 else srcTm)
        (if s.tc.toNat = 0 then srcTs else ts0) (if s.tc.toNat = 0 then srcTl else tl0)
        (if s.tc.toNat = 0 then srcTh else th0) (if s.tc.toNat = 0 then ts1 else srcTs)
        (if s.tc.toNat = 0 then tl1 else srcTl) (if s.tc.toNat = 0 then th1 else srcTh)
        (if s.pc.toNat = 0 then srcPool else pool0) (if s.pc.toNat = 0 then pool1 else srcPool) =
      array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
        array (t := i32) (s.tm.getD s.tc.toNat 0#64) srcTm ⋆
        array64 (s.ts.getD s.tc.toNat 0#64) srcTs ⋆ array64 (s.tl.getD s.tc.toNat 0#64) srcTl ⋆
        array64 (s.th.getD s.tc.toNat 0#64) srcTh ⋆ restT)
    (hQ : ∀ (ok : Bool) (s' : ArCtxState)
        (tm0' tm1' : List (BitVec 32)) (ts0' tl0' th0' ts1' tl1' th1' : List (BitVec 64))
        (pool0' pool1' : List (BitVec 32)) (m' : Mem 64),
      s'.tn.toNat ≤ s.tcap.toNat → s'.ptop.toNat ≤ s.pcap.toNat →
      s' = { s with tn := s'.tn, ptop := s'.ptop, qn := 0#32 } →
      tm0'.length = tm0.length → tm1'.length = tm1.length →
      ts0'.length = ts0.length → tl0'.length = tl0.length → th0'.length = th0.length →
      ts1'.length = ts1.length → tl1'.length = tl1.length → th1'.length = th1.length →
      pool0'.length = pool0.length → pool1'.length = pool1.length →
      (ok = true → False) →
      (arCtxMem cx s' ⋆ array (t := i32) s'.rule_off ruleOff ⋆
        array (t := i32) s'.rule_n ruleN ⋆ rsMem s' rsM rsL rsH rsPool ⋆
        tMem s' tm0' tm1' ts0' tl0' th0' ts1' tl1' th1' pool0' pool1' ⋆ R) m' →
      Q (ok, ⟨⟩) m') :
    Q (false, ⟨⟩) m := by
  have hm_back : (arCtxMem cx s0 ⋆ array (t := i32) s0.rule_off ruleOff ⋆
      array (t := i32) s0.rule_n ruleN ⋆ rsMem s0 rsM rsL rsH rsPool ⋆
      tMem s0 tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆ R) m := by
    rw [rsMem_unfold]
    have hm_eq : (if s.tc.toNat = 0 then srcTm else tm0) = tm0 ∧
        (if s.tc.toNat = 0 then tm1 else srcTm) = tm1 ∧
        (if s.tc.toNat = 0 then srcTs else ts0) = ts0 ∧
        (if s.tc.toNat = 0 then srcTl else tl0) = tl0 ∧
        (if s.tc.toNat = 0 then srcTh else th0) = th0 ∧
        (if s.tc.toNat = 0 then ts1 else srcTs) = ts1 ∧
        (if s.tc.toNat = 0 then tl1 else srcTl) = tl1 ∧
        (if s.tc.toNat = 0 then th1 else srcTh) = th1 ∧
        (if s.pc.toNat = 0 then srcPool else pool0) = pool0 ∧
        (if s.pc.toNat = 0 then pool1 else srcPool) = pool1 := by
      rcases hsrc with ⟨h1, h2, h3, h4, h5⟩
      rw [h1, h2, h3, h4, h5]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> split <;> rfl
    rw [← hm_eq.1, ← hm_eq.2.1, ← hm_eq.2.2.1, ← hm_eq.2.2.2.1, ← hm_eq.2.2.2.2.1,
      ← hm_eq.2.2.2.2.2.1, ← hm_eq.2.2.2.2.2.2.1, ← hm_eq.2.2.2.2.2.2.2.1,
      ← hm_eq.2.2.2.2.2.2.2.2.1, ← hm_eq.2.2.2.2.2.2.2.2.2, ht0]
    have hfields : s0.rule_off = s.rule_off ∧ s0.rule_n = s.rule_n ∧ s0.rs_m = s.rs_m ∧
        s0.rs_l = s.rs_l ∧ s0.rs_h = s.rs_h ∧ s0.rs_pool = s.rs_pool := by
      rw [hs0]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1,
      hfields.2.2.2.2.1, hfields.2.2.2.2.2]
    framecalc using hm
  exact hQ false s0 tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 m
    (by simp [hs0]) (by simp [hs0]) (by rw [hs0]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun h => by cases h) hm_back

private theorem loadRule_pt_add {pt : Nat} {s : ArCtxState} {rsPool : List (BitVec 32)}
    {mOff32 mlen : BitVec 32} (hm_lt : mOff32.toNat < rsPool.length)
    (hml_eq : (rsPool[mOff32.toNat]'hm_lt).toNat = mlen.toNat)
    (hpt_le : pt ≤ s.pcap.toNat) (hpcap32 : s.pcap.toNat < 2 ^ 32)
    (hmlen32 : mlen.toNat + 1 < 2 ^ 32)
    (hc' : ¬ (2 ^ 64 - pt % 2 ^ 64 + s.pcap.toNat) % 2 ^ 64 <
      ((rsPool[mOff32.toNat]'hm_lt).toNat + BitVec.toNat (1 : BitVec 64)) % 2 ^ 64) :
    pt + mlen.toNat + 1 ≤ s.pcap.toNat := by
  rw [hml_eq, show BitVec.toNat (1 : BitVec 64) = 1 from rfl,
    Nat.mod_eq_of_lt (by omega : pt < 2 ^ 64),
    show 2 ^ 64 - pt + s.pcap.toNat = 2 ^ 64 + (s.pcap.toNat - pt) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : s.pcap.toNat - pt < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : mlen.toNat + 1 < 2 ^ 64)] at hc'
  exact Nat.le_of_not_lt fun hlt => hc' (by omega)

private theorem loadRule_step_pack
    {s : ArCtxState} {rsM rsPool tmC poolC poolJ : List (BitVec 32)}
    {rsL rsH tsC tlC thC : List (BitVec 64)}
    {off iV mlen : BitVec 32} {pt mOff : Nat} {sig : BitVec 64}
    (hPrev : ∀ k < iV.toNat,
      MonoSliceOk poolC (tmC.getD k 0#32).toNat pt ∧
      (poolC.getD (tmC.getD k 0#32).toNat 0#32).toNat + 1 < 2 ^ 32 ∧
      symListAt poolC (tmC.getD k 0#32).toNat =
        symListAt rsPool (rsM.getD (off.toNat + k) 0#32).toNat ∧
      tlC.getD k 0#64 = rsL.getD (off.toNat + k) 0#64 ∧
      thC.getD k 0#64 = rsH.getD (off.toNat + k) 0#64)
    (hSigC : SigOk poolC tmC tsC iV.toNat) (hWords : monoTotalWords poolC tmC iV.toNat ≤ pt)
    (hi_tm : iV.toNat < tmC.length) (hi_ts : iV.toNat < tsC.length)
    (hi_tl : iV.toNat < tlC.length) (hi_th : iV.toNat < thC.length)
    (hmOff_eq : mOff = (rsM.getD (off.toNat + iV.toNat) 0#32).toNat)
    (hmlen_eq : mlen.toNat = (rsPool.getD mOff 0#32).toNat)
    (hmlen32 : mlen.toNat + 1 < 2 ^ 32) (hpt_add : pt + mlen.toNat + 1 ≤ s.pcap.toNat)
    (hpcap32 : s.pcap.toNat < 2 ^ 32)
    (hOld : ∀ q < pt, poolJ.getD q 0#32 = poolC.getD q 0#32)
    (hCopied' : ∀ r ≤ mlen.toNat, poolJ.getD (pt + r) 0#32 = rsPool.getD (mOff + r) 0#32)
    (hofi_rsl : (off + iV).toNat < rsL.length) (hofi_rsh : (off + iV).toNat < rsH.length)
    (hofi_eq : (off + iV).toNat = off.toNat + iV.toNat)
    (hsig : ∀ x ∈ symListAt rsPool mOff, (sig &&& sigBit (BitVec.ofNat 32 x)) ≠ 0#64) :
    let tmN := tmC.set iV.toNat (BitVec.ofNat 32 pt)
    let tsN := tsC.set iV.toNat sig
    let tlN := tlC.set iV.toNat (rsL[(off + iV).toNat]'hofi_rsl)
    let thN := thC.set iV.toNat (rsH[(off + iV).toNat]'hofi_rsh)
    (∀ k < iV.toNat + 1,
      MonoSliceOk poolJ (tmN.getD k 0#32).toNat (pt + mlen.toNat + 1) ∧
      (poolJ.getD (tmN.getD k 0#32).toNat 0#32).toNat + 1 < 2 ^ 32 ∧
      symListAt poolJ (tmN.getD k 0#32).toNat =
        symListAt rsPool (rsM.getD (off.toNat + k) 0#32).toNat ∧
      tlN.getD k 0#64 = rsL.getD (off.toNat + k) 0#64 ∧
      thN.getD k 0#64 = rsH.getD (off.toNat + k) 0#64) ∧
    SigOk poolJ tmN tsN (iV.toNat + 1) ∧
    monoTotalWords poolJ tmN (iV.toNat + 1) ≤ pt + mlen.toNat + 1 := by
  have hstep := loadRule_step_inv hPrev hWords hi_tm hi_tl hi_th hmOff_eq.symm
    hmlen_eq.symm hmlen32 (by omega) hOld hCopied'
    (show rsL[(off + iV).toNat]'hofi_rsl = rsL.getD (off.toNat + iV.toNat) 0#64 by
      rw [← getD_eq_getElem rsL 0#64 hofi_rsl, hofi_eq])
    (show rsH[(off + iV).toNat]'hofi_rsh = rsH.getD (off.toNat + iV.toNat) 0#64 by
      rw [← getD_eq_getElem rsH 0#64 hofi_rsh, hofi_eq])
  refine ⟨hstep.1, fun k hk x hx => ?_, hstep.2⟩
  rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hklt
  · rw [getD_set_eq tsC 0#64 sig hi_ts, ite_eq_left rfl]
    have hsy_new := (hstep.1 iV.toNat (Nat.lt_succ_self _)).2.2.1
    rw [hsy_new, ← hmOff_eq] at hx
    exact hsig x hx
  · rw [getD_set_eq tsC 0#64 sig (by omega), ite_eq_right (by omega)]
    have hsy_old := (hstep.1 k (by omega)).2.2.1.trans (hPrev k hklt).2.2.1.symm
    rw [getD_set_eq tmC 0#32 _ (by omega), ite_eq_right (by omega)] at hx hsy_old
    rw [hsy_old] at hx
    exact hSigC k hklt x hx

private theorem loadRule_done_inv {s : ArCtxState} {v cnt : BitVec 32}
    {ruleOff ruleN rsM rsPool tm0 tm1 pool0 pool1 tmC poolC : List (BitVec 32)}
    {rsL rsH ts0 tl0 th0 ts1 tl1 th1 tsC tlC thC : List (BitVec 64)}
    {Valid : (Nat → Bool) → Prop} {pt : Nat} {iV : BitVec 32}
    (hv_lt : v.toNat < s.n_nets.toNat) (hvn_ne : ruleN.getD v.toNat 0#32 ≠ cNone32)
    (_hpc : s.pc.toNat < 2) (_htc : s.tc.toNat < 2)
    (hcnt_def : cnt = ruleN.getD v.toNat 0#32)
    (hoff_cnt : (ruleOff.getD v.toNat 0#32).toNat + cnt.toNat ≤ s.rs_n.toNat)
    (hi_done : iV.toNat = cnt.toNat)
    (hpt_toNat : (BitVec.ofNat 64 pt).toNat = pt)
    (hPrev : ∀ k < iV.toNat,
      MonoSliceOk poolC (tmC.getD k 0#32).toNat pt ∧
      (poolC.getD (tmC.getD k 0#32).toNat 0#32).toNat + 1 < 2 ^ 32 ∧
      symListAt poolC (tmC.getD k 0#32).toNat =
        symListAt rsPool (rsM.getD ((ruleOff.getD v.toNat 0#32).toNat + k) 0#32).toNat ∧
      tlC.getD k 0#64 = rsL.getD ((ruleOff.getD v.toNat 0#32).toNat + k) 0#64 ∧
      thC.getD k 0#64 = rsH.getD ((ruleOff.getD v.toNat 0#32).toNat + k) 0#64)
    (hSigC : SigOk poolC tmC tsC iV.toNat) (hWords : monoTotalWords poolC tmC iV.toNat ≤ pt)
    (hRules : ∀ σ : Nat → Bool, Valid σ →
      RulesRep s.modW σ s ruleOff ruleN rsM rsL rsH rsPool)
    (hRulesSorted : RulesSorted rsPool rsM s.rs_n.toNat) :
    let s' : ArCtxState := { s with tn := cnt, ptop := BitVec.ofNat 64 pt, qn := 0#32 }
    let dstPool := if s'.pc.toNat = 0 then (if s.pc.toNat = 0 then poolC else pool0)
      else (if s.pc.toNat = 0 then pool1 else poolC)
    let dstTm := if s'.tc.toNat = 0 then (if s.tc.toNat = 0 then tmC else tm0)
      else (if s.tc.toNat = 0 then tm1 else tmC)
    let dstTs := if s'.tc.toNat = 0 then (if s.tc.toNat = 0 then tsC else ts0)
      else (if s.tc.toNat = 0 then ts1 else tsC)
    let dstTl := if s'.tc.toNat = 0 then (if s.tc.toNat = 0 then tlC else tl0)
      else (if s.tc.toNat = 0 then tl1 else tlC)
    let dstTh := if s'.tc.toNat = 0 then (if s.tc.toNat = 0 then thC else th0)
      else (if s.tc.toNat = 0 then th1 else thC)
    (∀ k < s'.tn.toNat,
      MonoSliceOk dstPool (dstTm.getD k 0#32).toNat s'.ptop.toNat ∧
      (dstPool.getD (dstTm.getD k 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
    (∀ k < s'.tn.toNat, MonoSorted dstPool (dstTm.getD k 0#32).toNat) ∧
    SigOk dstPool dstTm dstTs s'.tn.toNat ∧
    monoTotalWords dstPool dstTm s'.tn.toNat ≤ s'.ptop.toNat ∧
    (∀ (bd : Nat), SymsBound rsPool rsM s.rs_n.toNat bd →
      SymsBound dstPool dstTm s'.tn.toNat bd) ∧
    (∀ σ : Nat → Bool, Valid σ →
      polyEval s'.modW σ dstPool dstTm dstTl dstTh s'.tn.toNat =
        bv s'.modW (σ (2 * v.toNat))) := by
  intro s' dstPool dstTm dstTs dstTl dstTh
  have hdst_p : dstPool = poolC := by dsimp only [dstPool, s']; split <;> rfl
  have hdst_m : dstTm = tmC := by dsimp only [dstTm, s']; split <;> rfl
  have hdst_s : dstTs = tsC := by dsimp only [dstTs, s']; split <;> rfl
  have hdst_l : dstTl = tlC := by dsimp only [dstTl, s']; split <;> rfl
  have hdst_h : dstTh = thC := by dsimp only [dstTh, s']; split <;> rfl
  rw [hdst_p, hdst_m, hdst_s, hdst_l, hdst_h]; dsimp only [s']; rw [hpt_toNat]
  refine ⟨fun k hk => ⟨(hPrev k (by omega)).1, (hPrev k (by omega)).2.1⟩,
    fun k hk => monoSorted_congr (hPrev k (by omega)).2.2.1.symm
      (hRulesSorted ((ruleOff.getD v.toNat 0#32).toNat + k)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hoff_cnt)),
    by rw [← hi_done]; exact hSigC, by rw [← hi_done]; exact hWords,
    fun bd hSb k hk x hx => by
      have hk_lt : k < cnt.toNat := by omega
      have hsym := (hPrev k (by omega)).2.2.1
      rw [hsym] at hx
      exact hSb ((ruleOff.getD v.toNat 0#32).toNat + k)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt _) hoff_cnt) x hx,
    fun σ hV => ?_⟩
  have hs'_modW : s'.modW = s.modW := rfl
  rw [hs'_modW, polyEval_eq_polyEvalRange_of_prefix s.modW σ (fun k hk =>
    ⟨(hPrev k (by omega)).2.2.1, (hPrev k (by omega)).2.2.2.1, (hPrev k (by omega)).2.2.2.2⟩),
    hcnt_def]
  exact ((hRules σ hV).2.2.2.2.2.2.2.2.2 v.toNat hv_lt hvn_ne).2.symm

private theorem loadRule_true_exit {cx : BitVec 64} {s : ArCtxState} {v : BitVec 32}
    {ruleOff ruleN rsM rsPool tm0 tm1 pool0 pool1 tmC poolC : List (BitVec 32)}
    {rsL rsH ts0 tl0 th0 ts1 tl1 th1 tsC tlC thC : List (BitVec 64)}
    {Valid : (Nat → Bool) → Prop} {restT R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]}
    {pt : Nat} {iV : BitVec 32}
    (hpc : s.pc.toNat < 2) (htc : s.tc.toNat < 2)
    (hv_lt : v.toNat < s.n_nets.toNat) (hvn_ne : ruleN.getD v.toNat 0#32 ≠ cNone32)
    (hoff_cnt : (ruleOff.getD v.toNat 0#32).toNat + (ruleN.getD v.toNat 0#32).toNat ≤ s.rs_n.toNat)
    (hcnt_le : (ruleN.getD v.toNat 0#32).toNat ≤ s.tcap.toNat) (hpt_le : pt ≤ s.pcap.toNat)
    (hpcap32 : s.pcap.toNat < 2 ^ 32) (hi_done : iV.toNat = (ruleN.getD v.toNat 0#32).toNat)
    (htmC_len : tmC.length = (if s.tc.toNat = 0 then tm0 else tm1).length)
    (htsC_len : tsC.length = (if s.tc.toNat = 0 then ts0 else ts1).length)
    (htlC_len : tlC.length = (if s.tc.toNat = 0 then tl0 else tl1).length)
    (hthC_len : thC.length = (if s.tc.toNat = 0 then th0 else th1).length)
    (hpoolC_len : poolC.length = (if s.pc.toNat = 0 then pool0 else pool1).length)
    (hPrev : ∀ k < iV.toNat,
      MonoSliceOk poolC (tmC.getD k 0#32).toNat pt ∧
      (poolC.getD (tmC.getD k 0#32).toNat 0#32).toNat + 1 < 2 ^ 32 ∧
      symListAt poolC (tmC.getD k 0#32).toNat =
        symListAt rsPool (rsM.getD ((ruleOff.getD v.toNat 0#32).toNat + k) 0#32).toNat ∧
      tlC.getD k 0#64 = rsL.getD ((ruleOff.getD v.toNat 0#32).toNat + k) 0#64 ∧
      thC.getD k 0#64 = rsH.getD ((ruleOff.getD v.toNat 0#32).toNat + k) 0#64)
    (hSigC : SigOk poolC tmC tsC iV.toNat) (hWords : monoTotalWords poolC tmC iV.toNat ≤ pt)
    (hRules : ∀ σ : Nat → Bool, Valid σ →
      RulesRep s.modW σ s ruleOff ruleN rsM rsL rsH rsPool)
    (hRulesSorted : RulesSorted rsPool rsM s.rs_n.toNat)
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
        { s with tn := ruleN.getD v.toNat 0#32, ptop := BitVec.ofNat 64 pt, qn := 0#32 } ⋆
      array (t := i32) (s.pool.getD s.pc.toNat 0#64) poolC ⋆
      array (t := i32) (s.tm.getD s.tc.toNat 0#64) tmC ⋆
      array64 (s.ts.getD s.tc.toNat 0#64) tsC ⋆
      array64 (s.tl.getD s.tc.toNat 0#64) tlC ⋆
      array64 (s.th.getD s.tc.toNat 0#64) thC ⋆
      array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
      array (t := i32) s.rs_m rsM ⋆ array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆
      array (t := i32) s.rs_pool rsPool ⋆
      u32PadTail s.rs_m rsM.length ⋆ u32PadTail s.rs_pool rsPool.length ⋆ restT ⋆ R) m)
    (hQ : ∀ (ok : Bool) (s' : ArCtxState) (tm0' tm1' : List (BitVec 32))
        (ts0' tl0' th0' ts1' tl1' th1' : List (BitVec 64)) (pool0' pool1' : List (BitVec 32))
        (m' : Mem 64),
      let dstPool := if s'.pc.toNat = 0 then pool0' else pool1'
      let dstTm := if s'.tc.toNat = 0 then tm0' else tm1'
      let dstTs := if s'.tc.toNat = 0 then ts0' else ts1'
      let dstTl := if s'.tc.toNat = 0 then tl0' else tl1'
      let dstTh := if s'.tc.toNat = 0 then th0' else th1'
      s'.tn.toNat ≤ s.tcap.toNat → s'.ptop.toNat ≤ s.pcap.toNat →
      s' = { s with tn := s'.tn, ptop := s'.ptop, qn := 0#32 } →
      tm0'.length = tm0.length → tm1'.length = tm1.length →
      ts0'.length = ts0.length → tl0'.length = tl0.length → th0'.length = th0.length →
      ts1'.length = ts1.length → tl1'.length = tl1.length → th1'.length = th1.length →
      pool0'.length = pool0.length → pool1'.length = pool1.length →
      (ok = true →
        (∀ i < s'.tn.toNat,
          MonoSliceOk dstPool (dstTm.getD i 0#32).toNat s'.ptop.toNat ∧
          (dstPool.getD (dstTm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
        (∀ i < s'.tn.toNat, MonoSorted dstPool (dstTm.getD i 0#32).toNat) ∧
        SigOk dstPool dstTm dstTs s'.tn.toNat ∧
        monoTotalWords dstPool dstTm s'.tn.toNat ≤ s'.ptop.toNat ∧
        (∀ bd : Nat, SymsBound rsPool rsM s.rs_n.toNat bd →
          SymsBound dstPool dstTm s'.tn.toNat bd) ∧
        (∀ σ, Valid σ →
          polyEval s.modW σ dstPool dstTm dstTl dstTh s'.tn.toNat =
            bv s.modW (σ (2 * v.toNat)))) →
      (arCtxMem cx s' ⋆ array (t := i32) s'.rule_off ruleOff ⋆ array (t := i32) s'.rule_n ruleN ⋆
        rsMem s' rsM rsL rsH rsPool ⋆
        tMem s' tm0' tm1' ts0' tl0' th0' ts1' tl1' th1' pool0' pool1' ⋆ R) m' →
      Q (ok, ⟨⟩) m') :
    Q (true, ⟨⟩) m := by
  have hpt_toNat : (BitVec.ofNat 64 pt).toNat = pt := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let s' : ArCtxState :=
    { s with tn := ruleN.getD v.toNat 0#32, ptop := BitVec.ofNat 64 pt, qn := 0#32 }
  have hm'_cast := loadRule_pack_mem (cx := cx) (s := s) (s' := s') (ruleOff := ruleOff)
    (ruleN := ruleN) (rsM := rsM) (rsL := rsL) (rsH := rsH) (rsPool := rsPool)
    (tm0 := tm0) (tm1 := tm1) (ts0 := ts0) (tl0 := tl0) (th0 := th0)
    (ts1 := ts1) (tl1 := tl1) (th1 := th1) (pool0 := pool0) (pool1 := pool1)
    (tmC := tmC) (tsC := tsC) (tlC := tlC) (thC := thC) (poolC := poolC)
    (restT := restT) (R := R) (m := m)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    htmC_len htsC_len htlC_len hthC_len hpoolC_len htBack (by dsimp only [s']; framecalc using hm)
  exact hQ true s'
    (if s.tc.toNat = 0 then tmC else tm0) (if s.tc.toNat = 0 then tm1 else tmC)
    (if s.tc.toNat = 0 then tsC else ts0) (if s.tc.toNat = 0 then tlC else tl0)
    (if s.tc.toNat = 0 then thC else th0) (if s.tc.toNat = 0 then ts1 else tsC)
    (if s.tc.toNat = 0 then tl1 else tlC) (if s.tc.toNat = 0 then th1 else thC)
    (if s.pc.toNat = 0 then poolC else pool0) (if s.pc.toNat = 0 then pool1 else poolC)
    m hcnt_le (by simp [s', hpt_toNat, hpt_le]) rfl
    (by by_cases h0 : s.tc.toNat = 0 <;> simp [h0, htmC_len])
    (by by_cases h0 : s.tc.toNat = 0 <;> simp [h0, htmC_len])
    (by by_cases h0 : s.tc.toNat = 0 <;> simp [h0, htsC_len])
    (by by_cases h0 : s.tc.toNat = 0 <;> simp [h0, htlC_len])
    (by by_cases h0 : s.tc.toNat = 0 <;> simp [h0, hthC_len])
    (by by_cases h0 : s.tc.toNat = 0 <;> simp [h0, htsC_len])
    (by by_cases h0 : s.tc.toNat = 0 <;> simp [h0, htlC_len])
    (by by_cases h0 : s.tc.toNat = 0 <;> simp [h0, hthC_len])
    (by by_cases h0 : s.pc.toNat = 0 <;> simp [h0, hpoolC_len])
    (by by_cases h0 : s.pc.toNat = 0 <;> simp [h0, hpoolC_len])
    (fun _ => loadRule_done_inv hv_lt hvn_ne hpc htc rfl hoff_cnt hi_done hpt_toNat
      hPrev hSigC hWords hRules hRulesSorted)
    hm'_cast

/-! ## 3. WP Proof: `ar_load_rule_wp` -/

/-- WP soundness proof for `ar_load_rule` against `arLoadRuleSpec`. -/
public theorem ar_load_rule_wp (Γ : T.Env)
    (hMsig : Γ.Has "ar_msig" arMsigSpec) :
    ∀ xs m Q X, arLoadRuleSpec xs m Q X → Func.wp Γ ar_load_rule_body xs m Q X := by
  rintro ⟨cx, v, ⟨⟩⟩ m Q X
    ⟨s, ruleOff, ruleN, rsM, rsL, rsH, rsPool, tm0, tm1, ts0, tl0, th0, ts1, tl1, th1,
      pool0, pool1, Valid, R, hpc, htc, hv_lt, hvn_ne, htcap30, hpcap32, hrspcap32,
      htm0_len, htm1_len, hts0_len, htl0_len, hth0_len, hts1_len, htl1_len, hth1_len,
      hp0_len, hp1_len, hNonEmpty, hRules, hRulesSorted, hrsOk32, hm, hQ⟩
  obtain ⟨σ₀, hV₀⟩ := hNonEmpty
  obtain ⟨hroff_len, hrn_len, hrsn_le, hrspt_le, hrsm_len, hrsl_len, hrsh_len, hrsp_len,
    hrsSlices, hRuleMap₀⟩ := hRules σ₀ hV₀
  obtain ⟨hoff_cnt, _⟩ := hRuleMap₀ v.toNat hv_lt hvn_ne
  let off := ruleOff.getD v.toNat 0#32
  let cnt := ruleN.getD v.toNat 0#32
  let srcPool := if s.pc.toNat = 0 then pool0 else pool1
  let srcTm := if s.tc.toNat = 0 then tm0 else tm1
  let srcTs := if s.tc.toNat = 0 then ts0 else ts1
  let srcTl := if s.tc.toNat = 0 then tl0 else tl1
  let srcTh := if s.tc.toNat = 0 then th0 else th1
  have hpool_len : s.pcap.toNat ≤ srcPool.length := by dsimp only [srcPool]; split <;> assumption
  have htm_len : s.tcap.toNat ≤ srcTm.length := by dsimp only [srcTm]; split <;> assumption
  have hts_len : s.tcap.toNat ≤ srcTs.length := by dsimp only [srcTs]; split <;> assumption
  have htl_len : s.tcap.toNat ≤ srcTl.length := by dsimp only [srcTl]; split <;> assumption
  have hth_len : s.tcap.toNat ≤ srcTh.length := by dsimp only [srcTh]; split <;> assumption
  obtain ⟨restT, htEq, htBack⟩ :=
    tMem_focus_cur s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 hpc htc
  have hm_u : (arCtxMem cx s ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
      array (t := i32) (s.tm.getD s.tc.toNat 0#64) srcTm ⋆
      array64 (s.ts.getD s.tc.toNat 0#64) srcTs ⋆
      array64 (s.tl.getD s.tc.toNat 0#64) srcTl ⋆
      array64 (s.th.getD s.tc.toNat 0#64) srcTh ⋆
      array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
      array (t := i32) s.rs_m rsM ⋆ array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆
      array (t := i32) s.rs_pool rsPool ⋆
      (u32PadTail s.rs_m rsM.length ⋆ u32PadTail s.rs_pool rsPool.length ⋆ restT ⋆ R)) m := by
    have hm0 := hm; rw [rsMem_unfold, htEq] at hm0; exact sep_cast hm0 (by ac_rfl)
  have hl_s : ArCtxLengthsOk s :=
    arCtx_lengths (R := array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
      rsMem s rsM rsL rsH rsPool ⋆ tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆ R)
      (sep_cast hm (by ac_rfl))
  have hv_sw : (BitVec.setWidth 64 v).toNat = v.toNat := by c0_bv_omega
  have hro_eq : ruleOff[v.toNat]'(by omega) = off := (getD_eq_getElem ruleOff 0#32 (by omega)).symm
  have hrn_eq : ruleN[v.toNat]'(by omega) = cnt := (getD_eq_getElem ruleN 0#32 (by omega)).symm
  ar_hsteps_nogrp
  · exact loadRule_false_exit (s := s) (R := R) (sep_cast hm (by ac_rfl)) rfl
      ⟨rfl, rfl, rfl, rfl, rfl⟩
      (htBack _ srcTm srcTs srcTl srcTh srcPool rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      (fun ok s' tm0' tm1' ts0' tl0' th0' ts1' tl1' th1' pool0' pool1' m'
          h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hok hm' =>
        hQ ok s' tm0' tm1' ts0' tl0' th0' ts1' tl1' th1' pool0' pool1' m'
          h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 (fun h => absurd h hok) hm')
  · dsimp only
    have hcnt_le : cnt.toNat ≤ s.tcap.toNat := by c0_bv_omega
    have hpool_pc : s.pool[s.pc.toNat]'(by rw [hl_s.pool]; exact hpc) =
        s.pool.getD s.pc.toNat 0#64 :=
      (getD_eq_getElem s.pool 0#64 (by rw [hl_s.pool]; exact hpc)).symm
    have htm_tc : s.tm[s.tc.toNat]'(by rw [hl_s.tm]; exact htc) =
        s.tm.getD s.tc.toNat 0#64 :=
      (getD_eq_getElem s.tm 0#64 (by rw [hl_s.tm]; exact htc)).symm
    have hts_tc : s.ts[s.tc.toNat]'(by rw [hl_s.ts]; exact htc) =
        s.ts.getD s.tc.toNat 0#64 :=
      (getD_eq_getElem s.ts 0#64 (by rw [hl_s.ts]; exact htc)).symm
    have htl_tc : s.tl[s.tc.toNat]'(by rw [hl_s.tl]; exact htc) =
        s.tl.getD s.tc.toNat 0#64 :=
      (getD_eq_getElem s.tl 0#64 (by rw [hl_s.tl]; exact htc)).symm
    have hth_tc : s.th[s.tc.toNat]'(by rw [hl_s.th]; exact htc) =
        s.th.getD s.tc.toNat 0#64 :=
      (getD_eq_getElem s.th 0#64 (by rw [hl_s.th]; exact htc)).symm
    let Rloop := array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
      array (t := i32) s.rs_m rsM ⋆ array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆
      array (t := i32) s.rs_pool rsPool ⋆
      u32PadTail s.rs_m rsM.length ⋆ u32PadTail s.rs_pool rsPool.length ⋆ restT ⋆ R
    refine wp_loop_group (fun rem ⟨iV, ⟨⟩⟩ mL =>
        iV.toNat ≤ cnt.toNat ∧ rem = cnt.toNat - iV.toNat ∧
        ∃ (pt : Nat) (tmC poolC : List (BitVec 32)) (tsC tlC thC : List (BitVec 64)),
          pt ≤ s.pcap.toNat ∧
          tmC.length = srcTm.length ∧ tsC.length = srcTs.length ∧
          tlC.length = srcTl.length ∧ thC.length = srcTh.length ∧ poolC.length = srcPool.length ∧
          (∀ k < iV.toNat,
            MonoSliceOk poolC (tmC.getD k 0#32).toNat pt ∧
            (poolC.getD (tmC.getD k 0#32).toNat 0#32).toNat + 1 < 2 ^ 32 ∧
            symListAt poolC (tmC.getD k 0#32).toNat =
              symListAt rsPool (rsM.getD (off.toNat + k) 0#32).toNat ∧
            tlC.getD k 0#64 = rsL.getD (off.toNat + k) 0#64 ∧
            thC.getD k 0#64 = rsH.getD (off.toNat + k) 0#64) ∧
          SigOk poolC tmC tsC iV.toNat ∧
          monoTotalWords poolC tmC iV.toNat ≤ pt ∧
          (arCtxMem cx { s with tn := 0#32, ptop := BitVec.ofNat 64 pt, qn := 0#32 } ⋆
            array (t := i32) (s.pool.getD s.pc.toNat 0#64) poolC ⋆
            array (t := i32) (s.tm.getD s.tc.toNat 0#64) tmC ⋆
            array64 (s.ts.getD s.tc.toNat 0#64) tsC ⋆
            array64 (s.tl.getD s.tc.toNat 0#64) tlC ⋆
            array64 (s.th.getD s.tc.toNat 0#64) thC ⋆ Rloop) mL) ?_ ?_
    · intro J rem ⟨iV, ⟨⟩⟩ mL hrec
        ⟨hi_le, _, pt, tmC, poolC, tsC, tlC, thC, hpt_le, htmC_len, htsC_len, htlC_len, hthC_len,
          hpoolC_len, hPrev, hSigC, hWords, hmL⟩
      let sC : ArCtxState := { s with tn := 0#32, ptop := BitVec.ofNat 64 pt, qn := 0#32 }
      have hpt_toNat : (BitVec.ofNat 64 pt).toNat = pt := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      ar_hsteps_nogrp
      · have hi_lt : iV.toNat < cnt.toNat := by rw [← hrn_eq]; exact hc
        have hro_cnt : off.toNat + cnt.toNat ≤ s.rs_n.toNat := hoff_cnt
        have hrs_i : off.toNat + iV.toNat < s.rs_n.toNat := by omega
        have hofi_32 : off.toNat + iV.toNat < 2 ^ 32 := by have := s.rs_cap.isLt; omega
        have hofi_eq : (off + iV).toNat = off.toNat + iV.toNat := by c0_bv_omega
        let Rrsm := arCtxMem cx sC ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) poolC ⋆
          array (t := i32) (s.tm.getD s.tc.toNat 0#64) tmC ⋆
          array64 (s.ts.getD s.tc.toNat 0#64) tsC ⋆
          array64 (s.tl.getD s.tc.toNat 0#64) tlC ⋆
          array64 (s.th.getD s.tc.toNat 0#64) thC ⋆
          array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
          array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆
          array (t := i32) s.rs_pool rsPool ⋆
          u32PadTail s.rs_m rsM.length ⋆ u32PadTail s.rs_pool rsPool.length ⋆ restT ⋆ R
        refine wp_load_arr32_idx (base := s.rs_m) (off := 0) (i := off + iV) (xs := rsM)
          (R := Rrsm) (by simp only [Arg.val, hv_sw, hro_eq]; simp) (by simp; omega)
          (sep_cast hmL (by dsimp only [sC, Rrsm, Rloop]; ac_rfl)) ?_
        let mOff32 := rsM[0 + (off + iV).toNat]'(by simp; omega)
        let mOff := mOff32.toNat
        have hmOff_eq : mOff = (rsM.getD (off.toNat + iV.toNat) 0#32).toNat := by
          dsimp only [mOff, mOff32]
          rw [← getD_eq_getElem rsM 0#32 (by simp; omega), Nat.zero_add, hofi_eq]
        have hmSlice := hrsSlices (off.toNat + iV.toNat) hrs_i
        have hmOk32 := hrsOk32 (off.toNat + iV.toNat) hrs_i
        rw [← hmOff_eq] at hmSlice hmOk32
        have hm_len_pool : mOff < rsPool.length := by have := hmSlice.1; omega
        have hm_sw : (BitVec.setWidth 64 mOff32).toNat = mOff := by c0_bv_omega
        ar_hsteps_nogrp
        let Rrsp := arCtxMem cx sC ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) poolC ⋆
          array (t := i32) (s.tm.getD s.tc.toNat 0#64) tmC ⋆
          array64 (s.ts.getD s.tc.toNat 0#64) tsC ⋆
          array64 (s.tl.getD s.tc.toNat 0#64) tlC ⋆
          array64 (s.th.getD s.tc.toNat 0#64) thC ⋆
          array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
          array (t := i32) s.rs_m rsM ⋆ array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆
          u32PadTail s.rs_m rsM.length ⋆ u32PadTail s.rs_pool rsPool.length ⋆ restT ⋆ R
        refine wp_load_arr32_abs (base := s.rs_pool) (xs := rsPool)
          (i := BitVec.setWidth 64 mOff32) (R := Rrsp)
          (by dsimp only [Arg.val, sC, mOff32]; simp) (by rw [hm_sw]; exact hm_len_pool)
          (sep_cast hmL (by dsimp only [sC, Rrsp, Rloop]; ac_rfl)) ?_
        let mlen := rsPool[(BitVec.setWidth 64 mOff32).toNat]'(by rw [hm_sw]; exact hm_len_pool)
        have hmlen_eq : mlen.toNat = (rsPool.getD mOff 0#32).toNat := by
          dsimp only [mlen]
          rw [← getD_eq_getElem rsPool 0#32 (by rw [hm_sw]; exact hm_len_pool), hm_sw]
        have hmlen32 : mlen.toNat + 1 < 2 ^ 32 := by rw [hmlen_eq]; exact hmOk32
        have hfail_pack : ∀ {mF : Mem 64} (sF : ArCtxState),
            sF = { s with tn := 0#32, ptop := BitVec.ofNat 64 pt, qn := 0#32 } →
            (arCtxMem cx sF ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) poolC ⋆
              array (t := i32) (s.tm.getD s.tc.toNat 0#64) tmC ⋆
              array64 (s.ts.getD s.tc.toNat 0#64) tsC ⋆
              array64 (s.tl.getD s.tc.toNat 0#64) tlC ⋆
              array64 (s.th.getD s.tc.toNat 0#64) thC ⋆ Rloop) mF →
            Q (false, ⟨⟩) mF := fun {mF} sF hsF hmF =>
          hQ false sF _ _ _ _ _ _ _ _ _ _ mF
            (by subst sF; simp) (by subst sF; simp [hpt_toNat, hpt_le])
            (by subst sF; rfl)
            (by by_cases h0 : s.tc.toNat = 0 <;> simp [h0, srcTm, htmC_len])
            (by by_cases h0 : s.tc.toNat = 0 <;> simp [h0, srcTm, htmC_len])
            (by by_cases h0 : s.tc.toNat = 0 <;> simp [h0, srcTs, htsC_len])
            (by by_cases h0 : s.tc.toNat = 0 <;> simp [h0, srcTl, htlC_len])
            (by by_cases h0 : s.tc.toNat = 0 <;> simp [h0, srcTh, hthC_len])
            (by by_cases h0 : s.tc.toNat = 0 <;> simp [h0, srcTs, htsC_len])
            (by by_cases h0 : s.tc.toNat = 0 <;> simp [h0, srcTl, htlC_len])
            (by by_cases h0 : s.tc.toNat = 0 <;> simp [h0, srcTh, hthC_len])
            (by by_cases h0 : s.pc.toNat = 0 <;> simp [h0, srcPool, hpoolC_len])
            (by by_cases h0 : s.pc.toNat = 0 <;> simp [h0, srcPool, hpoolC_len])
            (fun h => by cases h)
            (loadRule_pack_mem (by subst sF; rfl) (by subst sF; rfl) (by subst sF; rfl)
              (by subst sF; rfl) (by subst sF; rfl) (by subst sF; rfl) (by subst sF; rfl)
              (by subst sF; rfl) (by subst sF; rfl) (by subst sF; rfl) (by subst sF; rfl)
              htmC_len htsC_len htlC_len hthC_len hpoolC_len htBack
              (by dsimp only [Rloop] at hmF; exact hmF))
        ar_hsteps_nogrp
        · exact hfail_pack sC rfl hmL
        · have hpt_add : pt + mlen.toNat + 1 ≤ s.pcap.toNat := by
            have hi_eq : (BitVec.setWidth 64 mOff32).toNat = mOff32.toNat := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := mOff32.isLt; omega)]
            exact loadRule_pt_add (hm_lt := by dsimp only [mOff] at hm_len_pool; exact hm_len_pool)
              (mlen := mlen) (by simp only [mlen, hi_eq]) hpt_le hpcap32 (by omega)
              (by simp only [← hi_eq]; exact hc)
          refine wp_loop_group (fun remj ⟨jV, ⟨⟩⟩ mJ =>
              jV.toNat ≤ mlen.toNat + 1 ∧ remj = mlen.toNat + 1 - jV.toNat ∧
              ∃ poolJ : List (BitVec 32), poolJ.length = poolC.length ∧
                (∀ q < pt, poolJ.getD q 0#32 = poolC.getD q 0#32) ∧
                (∀ r < jV.toNat, poolJ.getD (pt + r) 0#32 = rsPool.getD (mOff + r) 0#32) ∧
                (arCtxMem cx sC ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) poolJ ⋆
                  array (t := i32) (s.tm.getD s.tc.toNat 0#64) tmC ⋆
                  array64 (s.ts.getD s.tc.toNat 0#64) tsC ⋆
                  array64 (s.tl.getD s.tc.toNat 0#64) tlC ⋆
                  array64 (s.th.getD s.tc.toNat 0#64) thC ⋆ Rloop) mJ) ?_ ?_
          · intro Jj remj ⟨jV, ⟨⟩⟩ mJ hrecj ⟨hj_le, _, poolJ, hpoolJ_len, hOld, hCopied, hmJ⟩
            ar_hsteps_nogrp
            · have hj_ml : jV.toNat ≤ mlen.toNat := hc
              have hj_rs : mOff + jV.toNat < rsPool.length := by
                have := hmSlice.2; rw [← hmlen_eq] at this; omega
              have hj_dst : pt + jV.toNat < poolJ.length := by omega
              have hj_ptr : s.rs_pool + BitVec.setWidth 64 mOff32 * 4 +
                  BitVec.setWidth 64 jV * 4 =
                  s.rs_pool + BitVec.ofNat 64 (4 * mOff) + BitVec.setWidth 64 jV * 4 := by
                apply congrArg (· + BitVec.setWidth 64 jV * 4)
                apply congrArg (s.rs_pool + ·)
                apply BitVec.eq_of_toNat_eq
                simp [BitVec.toNat_mul, BitVec.toNat_ofNat, hm_sw, Nat.mul_comm _ 4]
              let Rrsp2 := arCtxMem cx sC ⋆
                array (t := i32) (s.pool.getD s.pc.toNat 0#64) poolJ ⋆
                array (t := i32) (s.tm.getD s.tc.toNat 0#64) tmC ⋆
                array64 (s.ts.getD s.tc.toNat 0#64) tsC ⋆
                array64 (s.tl.getD s.tc.toNat 0#64) tlC ⋆
                array64 (s.th.getD s.tc.toNat 0#64) thC ⋆
                array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
                array (t := i32) s.rs_m rsM ⋆ array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆
                u32PadTail s.rs_m rsM.length ⋆ u32PadTail s.rs_pool rsPool.length ⋆ restT ⋆ R
              refine wp_load_arr32_idx (base := s.rs_pool) (off := mOff) (i := jV) (xs := rsPool)
                (R := Rrsp2) hj_ptr hj_rs (sep_cast hmJ (by dsimp only [Rrsp2, Rloop]; ac_rfl)) ?_
              have hptj_toNat : (BitVec.ofNat 64 pt + BitVec.setWidth 64 jV).toNat =
                  pt + jV.toNat := by
                rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by have := jV.isLt; omega),
                  Nat.mod_eq_of_lt (by omega)]
              let Rcopy := arCtxMem cx sC ⋆ array (t := i32) (s.tm.getD s.tc.toNat 0#64) tmC ⋆
                array64 (s.ts.getD s.tc.toNat 0#64) tsC ⋆
                array64 (s.tl.getD s.tc.toNat 0#64) tlC ⋆
                array64 (s.th.getD s.tc.toNat 0#64) thC ⋆ Rloop
              refine wp_store_arr32_abs (base := s.pool.getD s.pc.toNat 0#64) (xs := poolJ)
                (idx := BitVec.ofNat 64 pt + BitVec.setWidth 64 jV)
                (val := rsPool[mOff + jV.toNat]'hj_rs) (R := Rcopy)
                rfl (by dsimp only [Arg.val]; rw [hpool_pc, BitVec.add_mul])
                (by rw [hptj_toNat]; exact hj_dst)
                (sep_cast hmJ (by dsimp only [Rcopy]; ac_rfl)) ?_
              intro mJ' hmJ'
              dsimp only [Rcopy, Rloop] at hmJ'
              have hjp1 : (jV + 1#32).toNat = jV.toNat + 1 := bv32_succ_toNat (by omega)
              ar_hsteps
              refine hrecj (mlen.toNat + 1 - (jV + 1#32).toNat) (jV + 1#32, ⟨⟩) mJ' (by omega)
                ⟨by rw [hjp1]; omega, rfl,
                  poolJ.set (pt + jV.toNat) (rsPool[mOff + jV.toNat]'hj_rs),
                  by simp [hpoolJ_len], fun q hq => ?_, fun r hr => ?_, ?_⟩
              · rw [getD_set_eq poolJ 0#32 _ hj_dst, ite_eq_right (by omega)]
                exact hOld q hq
              · rw [getD_set_eq poolJ 0#32 _ hj_dst]
                by_cases hrj : r = jV.toNat
                · subst hrj; rw [ite_eq_left rfl, getD_eq_getElem rsPool 0#32 hj_rs]
                · rw [ite_eq_right (by omega)]; exact hCopied r (by rw [hjp1] at hr; omega)
              · rw [hptj_toNat] at hmJ'; exact sep_cast hmJ' (by dsimp only [Rloop]; ac_rfl)
            · have hj_done : jV.toNat = mlen.toNat + 1 := by
                have hc' : ¬ jV.toNat ≤ mlen.toNat := hc; omega
              have hCopied' : ∀ r ≤ mlen.toNat,
                  poolJ.getD (pt + r) 0#32 = rsPool.getD (mOff + r) 0#32 :=
                fun r hr => hCopied r (by omega)
              have hmPtr : s.rs_pool + BitVec.setWidth 64 mOff32 * 4 =
                  s.rs_pool + BitVec.ofNat 64 (4 * mOff) := by
                apply congrArg (s.rs_pool + ·); apply BitVec.eq_of_toNat_eq
                simp [BitVec.toNat_mul, BitVec.toNat_ofNat, hm_sw, Nat.mul_comm _ 4]
              have hi_tm : iV.toNat < tmC.length := by omega
              have hi_ts : iV.toNat < tsC.length := by omega
              have hi_tl : iV.toNat < tlC.length := by omega
              have hi_th : iV.toNat < thC.length := by omega
              have hofi_rsl : (off + iV).toNat < rsL.length := by rw [hofi_eq]; omega
              have hofi_rsh : (off + iV).toNat < rsH.length := by rw [hofi_eq]; omega
              let RtmJ := arCtxMem cx sC ⋆
                array (t := i32) (s.pool.getD s.pc.toNat 0#64) poolJ ⋆
                array64 (s.ts.getD s.tc.toNat 0#64) tsC ⋆
                array64 (s.tl.getD s.tc.toNat 0#64) tlC ⋆
                array64 (s.th.getD s.tc.toNat 0#64) thC ⋆ Rloop
              refine wp_store_arr32_idx (base := s.tm.getD s.tc.toNat 0#64) (idx := iV)
                (xs := tmC) (val := BitVec.ofNat 32 pt) (R := RtmJ)
                (by dsimp only [Arg.val, sC]; apply BitVec.eq_of_toNat_eq
                    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : pt < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : pt < 2 ^ 32)])
                (by dsimp only [Arg.val]; rw [htm_tc]) hi_tm
                (sep_cast hmJ (by dsimp only [RtmJ]; ac_rfl)) ?_
              intro m1 hm1
              dsimp only [RtmJ] at hm1
              ar_hsteps_nogrp
              let RsigJ := arCtxMem cx sC ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) poolJ ⋆
                array (t := i32) (s.tm.getD s.tc.toNat 0#64)
                  (tmC.set iV.toNat (BitVec.ofNat 32 pt)) ⋆
                array64 (s.ts.getD s.tc.toNat 0#64) tsC ⋆ array64 (s.tl.getD s.tc.toNat 0#64) tlC ⋆
                array64 (s.th.getD s.tc.toNat 0#64) thC ⋆ array (t := i32) s.rule_off ruleOff ⋆
                array (t := i32) s.rule_n ruleN ⋆ array (t := i32) s.rs_m rsM ⋆
                array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆
                u32PadTail s.rs_m rsM.length ⋆ u32PadTail s.rs_pool rsPool.length ⋆ restT ⋆ R
              refine wp_call_of_spec _ _ (hMsig (s.rs_pool + BitVec.setWidth 64 mOff32 * 4, ⟨⟩)
                m1 _ _ ⟨s.rs_pool, rsPool, mOff, RsigJ, hmPtr,
                  ⟨hm_len_pool, by have := hmSlice.2; omega⟩, hmOk32,
                  sep_cast hm1 (by dsimp only [RsigJ, Rloop]; ac_rfl), fun sig hsig => ?_⟩)
              let RtsJ := arCtxMem cx sC ⋆
                array (t := i32) (s.pool.getD s.pc.toNat 0#64) poolJ ⋆
                array (t := i32) (s.tm.getD s.tc.toNat 0#64)
                  (tmC.set iV.toNat (BitVec.ofNat 32 pt)) ⋆
                array64 (s.tl.getD s.tc.toNat 0#64) tlC ⋆
                array64 (s.th.getD s.tc.toNat 0#64) thC ⋆ Rloop
              refine wp_store_arr64_idx (base := s.ts.getD s.tc.toNat 0#64) (idx := iV)
                (xs := tsC) (val := sig) (R := RtsJ) rfl
                (by dsimp only [Arg.val]; rw [hts_tc]) hi_ts
                (sep_cast hm1 (by dsimp only [RtsJ]; ac_rfl)) ?_
              intro m2 hm2
              dsimp only [RtsJ] at hm2
              ar_hsteps_nogrp
              let Rrsl := arCtxMem cx sC ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) poolJ ⋆
                array (t := i32) (s.tm.getD s.tc.toNat 0#64)
                  (tmC.set iV.toNat (BitVec.ofNat 32 pt)) ⋆
                array64 (s.ts.getD s.tc.toNat 0#64) (tsC.set iV.toNat sig) ⋆
                array64 (s.tl.getD s.tc.toNat 0#64) tlC ⋆
                array64 (s.th.getD s.tc.toNat 0#64) thC ⋆ array (t := i32) s.rule_off ruleOff ⋆
                array (t := i32) s.rule_n ruleN ⋆ array (t := i32) s.rs_m rsM ⋆
                array64 s.rs_h rsH ⋆ array (t := i32) s.rs_pool rsPool ⋆
                u32PadTail s.rs_m rsM.length ⋆ u32PadTail s.rs_pool rsPool.length ⋆ restT ⋆ R
              refine wp_load_arr64_idx (base := s.rs_l) (i := off + iV) (xs := rsL) (R := Rrsl)
                (by dsimp only [Arg.val, sC]; simp only [hv_sw, hro_eq]) hofi_rsl
                (sep_cast hm2 (by dsimp only [Rrsl, Rloop]; ac_rfl)) ?_
              let RtlJ := arCtxMem cx sC ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) poolJ ⋆
                array (t := i32) (s.tm.getD s.tc.toNat 0#64)
                  (tmC.set iV.toNat (BitVec.ofNat 32 pt)) ⋆
                array64 (s.ts.getD s.tc.toNat 0#64) (tsC.set iV.toNat sig) ⋆
                array64 (s.th.getD s.tc.toNat 0#64) thC ⋆ Rloop
              refine wp_store_arr64_idx (base := s.tl.getD s.tc.toNat 0#64) (idx := iV)
                (xs := tlC) (val := rsL[(off + iV).toNat]'hofi_rsl) (R := RtlJ) rfl
                (by dsimp only [Arg.val]; rw [htl_tc]) hi_tl
                (sep_cast hm2 (by dsimp only [RtlJ]; ac_rfl)) ?_
              intro m3 hm3
              dsimp only [RtlJ] at hm3
              ar_hsteps_nogrp
              let Rrsh := arCtxMem cx sC ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) poolJ ⋆
                array (t := i32) (s.tm.getD s.tc.toNat 0#64)
                  (tmC.set iV.toNat (BitVec.ofNat 32 pt)) ⋆
                array64 (s.ts.getD s.tc.toNat 0#64) (tsC.set iV.toNat sig) ⋆
                array64 (s.tl.getD s.tc.toNat 0#64)
                  (tlC.set iV.toNat (rsL[(off + iV).toNat]'hofi_rsl)) ⋆
                array64 (s.th.getD s.tc.toNat 0#64) thC ⋆ array (t := i32) s.rule_off ruleOff ⋆
                array (t := i32) s.rule_n ruleN ⋆ array (t := i32) s.rs_m rsM ⋆
                array64 s.rs_l rsL ⋆ array (t := i32) s.rs_pool rsPool ⋆
                u32PadTail s.rs_m rsM.length ⋆ u32PadTail s.rs_pool rsPool.length ⋆ restT ⋆ R
              refine wp_load_arr64_idx (base := s.rs_h) (i := off + iV) (xs := rsH) (R := Rrsh)
                (by dsimp only [Arg.val, sC]; simp only [hv_sw, hro_eq]) hofi_rsh
                (sep_cast hm3 (by dsimp only [Rrsh, Rloop]; ac_rfl)) ?_
              let RthJ := arCtxMem cx sC ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) poolJ ⋆
                array (t := i32) (s.tm.getD s.tc.toNat 0#64)
                  (tmC.set iV.toNat (BitVec.ofNat 32 pt)) ⋆
                array64 (s.ts.getD s.tc.toNat 0#64) (tsC.set iV.toNat sig) ⋆
                array64 (s.tl.getD s.tc.toNat 0#64)
                  (tlC.set iV.toNat (rsL[(off + iV).toNat]'hofi_rsl)) ⋆ Rloop
              refine wp_store_arr64_idx (base := s.th.getD s.tc.toNat 0#64) (idx := iV)
                (xs := thC) (val := rsH[(off + iV).toNat]'hofi_rsh) (R := RthJ) rfl
                (by dsimp only [Arg.val]; rw [hth_tc]) hi_th
                (sep_cast hm3 (by dsimp only [RthJ]; ac_rfl)) ?_
              intro m4 hm4
              dsimp only [RthJ] at hm4
              have hpt'_eq : BitVec.ofNat 64 pt + BitVec.setWidth 64 mlen + (1 : BitVec 64) =
                  BitVec.ofNat 64 (pt + mlen.toNat + 1) := by
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                  show ((1 : BitVec 64)).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega : pt < 2 ^ 64),
                  Nat.mod_eq_of_lt (by have := mlen.isLt; omega : mlen.toNat < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : pt + mlen.toNat < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : pt + mlen.toNat + 1 < 2 ^ 64)]
              have hip1 : (iV + 1#32).toNat = iV.toNat + 1 := bv32_succ_toNat (by omega)
              ar_hsteps
              have hstep := loadRule_step_pack hPrev hSigC hWords hi_tm hi_ts hi_tl hi_th
                hmOff_eq hmlen_eq hmlen32 hpt_add hpcap32 hOld hCopied' hofi_rsl hofi_rsh
                hofi_eq hsig
              refine hrec (cnt.toNat - (iV + 1#32).toNat) (iV + 1#32, ⟨⟩) _ (by omega)
                ⟨by omega, rfl, pt + mlen.toNat + 1, tmC.set iV.toNat (BitVec.ofNat 32 pt),
                  poolJ, tsC.set iV.toNat sig,
                  tlC.set iV.toNat (rsL[(off + iV).toNat]'hofi_rsl),
                  thC.set iV.toNat (rsH[(off + iV).toNat]'hofi_rsh),
                  by omega, by simp [htmC_len], by simp [htsC_len], by simp [htlC_len],
                  by simp [hthC_len], hpoolJ_len.trans hpoolC_len,
                  by rw [hip1]; exact hstep.1, by rw [hip1]; exact hstep.2.1,
                  by rw [hip1]; exact hstep.2.2, ?_⟩
              · dsimp only [mlen] at hpt'_eq; rw [hpt'_eq] at hm
                exact sep_cast hm (by dsimp only [sC, Rloop]; ac_rfl)
          · intro Jj hJj
            ar_hsteps
            exact hJj (mlen.toNat + 1) (0#32, ⟨⟩) mL
              ⟨Nat.zero_le _, rfl, poolC, rfl, fun _ _ => rfl,
                fun _ hr => absurd hr (Nat.not_lt_zero _), hmL⟩
      · have hi_done : iV.toNat = cnt.toNat := by simp only [hrn_eq] at hc; c0_bv_omega
        ar_hsteps
        simp only [hv_sw, hrn_eq] at hm
        have hm_exit : (arCtxMem cx
            { s with tn := ruleN.getD v.toNat 0#32, ptop := BitVec.ofNat 64 pt, qn := 0#32 } ⋆
            array (t := i32) (s.pool.getD s.pc.toNat 0#64) poolC ⋆
            array (t := i32) (s.tm.getD s.tc.toNat 0#64) tmC ⋆
            array64 (s.ts.getD s.tc.toNat 0#64) tsC ⋆
            array64 (s.tl.getD s.tc.toNat 0#64) tlC ⋆
            array64 (s.th.getD s.tc.toNat 0#64) thC ⋆
            array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
            array (t := i32) s.rs_m rsM ⋆ array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆
            array (t := i32) s.rs_pool rsPool ⋆
            u32PadTail s.rs_m rsM.length ⋆ u32PadTail s.rs_pool rsPool.length ⋆ restT ⋆ R) m :=
          sep_cast hm (by dsimp only [Rloop]; ac_rfl)
        exact loadRule_true_exit hpc htc hv_lt hvn_ne hoff_cnt hcnt_le hpt_le hpcap32 hi_done
          htmC_len htsC_len htlC_len hthC_len hpoolC_len hPrev hSigC hWords hRules hRulesSorted
          htBack hm_exit hQ
    · intro J hJ
      ar_hsteps
      have hm_init : (arCtxMem cx { s with tn := 0#32, ptop := BitVec.ofNat 64 0, qn := 0#32 } ⋆
          array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
          array (t := i32) (s.tm.getD s.tc.toNat 0#64) srcTm ⋆
          array64 (s.ts.getD s.tc.toNat 0#64) srcTs ⋆
          array64 (s.tl.getD s.tc.toNat 0#64) srcTl ⋆
          array64 (s.th.getD s.tc.toNat 0#64) srcTh ⋆ Rloop) m := by
        try rw [rsMem_unfold] at hm
        try rw [htEq] at hm
        exact sep_cast hm (by dsimp only [Rloop]; ac_rfl)
      exact hJ cnt.toNat (0#32, ⟨⟩) m
        ⟨Nat.zero_le _, rfl, 0, srcTm, srcPool, srcTs, srcTl, srcTh,
          Nat.zero_le _, rfl, rfl, rfl, rfl, rfl,
          fun _ hk => absurd hk (Nat.not_lt_zero _), sigOk_empty _ _ _,
          by simp [monoTotalWords], hm_init⟩

end LeanQbe.T.Examples.Arisca.Proofs.Poly
