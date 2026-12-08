/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_load_rule
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_msig
public import LeanQbe.T.Examples.Arisca.Src.Poly
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.Basic
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.Poly1Helpers
import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_add_q
import LeanQbe.T.Examples.Arisca.Proofs.Lib.ProofPrelude

/-!
# WP Soundness Proof for `ar_load_rule` (`Arisca.Proofs.Poly.ar_load_rule`)

`XPost`-polymorphic (`noExit = true`, `<= std3`) `Γ`-parametric FrameCalc proof for
`ar_load_rule_wp` against `arLoadRuleSpec`, plus shared `tMem_focus_cur` / `rsMem_unfold` /
`polyEvalRange_congr_prefix` helpers.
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
  have hu := arrayPad_u32_unfold
  rcases bv32_lt2_cases hpc with h0 | h1 <;> rcases bv32_lt2_cases htc with ht0 | ht1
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
      rw [hmn.1]
      simp only [symListAt, hP _ hsn.1]
      exact List.map_congr_left fun i hi =>
        by have := List.mem_range.mp hi; have := hsn.2; rw [hP _ (by omega)]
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
  exact List.map_congr_left fun r hr => by
    have := List.mem_range.mp hr; rw [Nat.add_assoc, Nat.add_assoc, heq (1 + r) (by omega)]

public theorem arCtx_tm_slice (r : ArCtx) (i : Nat) (hi : i < 2) :
    BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop (8 * i + 344) r.toBytes))) =
      r.tm.get i := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [ArCtx.slice_tm_0]; exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl _
  · rw [ArCtx.slice_tm_1]; exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl _

public theorem arCtx_ts_slice (r : ArCtx) (i : Nat) (hi : i < 2) :
    BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop (8 * i + 360) r.toBytes))) =
      r.ts.get i := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [ArCtx.slice_ts_0]; exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl _
  · rw [ArCtx.slice_ts_1]; exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl _

public theorem arCtx_tl_slice (r : ArCtx) (i : Nat) (hi : i < 2) :
    BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop (8 * i + 376) r.toBytes))) =
      r.tl.get i := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [ArCtx.slice_tl_0]; exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl _
  · rw [ArCtx.slice_tl_1]; exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl _

public theorem arCtx_th_slice (r : ArCtx) (i : Nat) (hi : i < 2) :
    BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop (8 * i + 392) r.toBytes))) =
      r.th.get i := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [ArCtx.slice_th_0]; exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl _
  · rw [ArCtx.slice_th_1]; exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl _

public theorem arCtx_pool_slice (r : ArCtx) (i : Nat) (hi : i < 2) :
    BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop (8 * i + 408) r.toBytes))) =
      r.pool.get i := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [ArCtx.slice_pool_0]; exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl _
  · rw [ArCtx.slice_pool_1]; exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl _

/-! ## 2. Pure Step & Done Invariants for `ar_load_rule` -/

private theorem loadRule_step_pack
    {s : ArCtxState} {rsM rsPool tmC poolC poolJ : List (BitVec 32)}
    {rsL rsH tsC tlC thC : List (BitVec 64)}
    {off iV mlen : BitVec 32} {pt : BitVec 64} {mOff : Nat} {sig : BitVec 64}
    (hPrev : ∀ k < iV.toNat,
      MonoSliceOk poolC (tmC.getD k 0#32).toNat pt.toNat ∧
      (poolC.getD (tmC.getD k 0#32).toNat 0#32).toNat + 1 < 2 ^ 32 ∧
      symListAt poolC (tmC.getD k 0#32).toNat =
        symListAt rsPool (rsM.getD (off.toNat + k) 0#32).toNat ∧
      tlC.getD k 0#64 = rsL.getD (off.toNat + k) 0#64 ∧
      thC.getD k 0#64 = rsH.getD (off.toNat + k) 0#64)
    (hSigC : SigOk poolC tmC tsC iV.toNat) (hWords : monoTotalWords poolC tmC iV.toNat ≤ pt.toNat)
    (hi_tm : iV.toNat < tmC.length) (hi_ts : iV.toNat < tsC.length)
    (hi_tl : iV.toNat < tlC.length) (hi_th : iV.toNat < thC.length)
    (hmOff_eq : mOff = (rsM.getD (off.toNat + iV.toNat) 0#32).toNat)
    (hmlen_eq : mlen.toNat = (rsPool.getD mOff 0#32).toNat)
    (hmlen32 : mlen.toNat + 1 < 2 ^ 32) (hpt_add : pt.toNat + mlen.toNat + 1 ≤ s.pcap.toNat)
    (hpcap32 : s.pcap.toNat < 2 ^ 32)
    (hOld : ∀ q < pt.toNat, poolJ.getD q 0#32 = poolC.getD q 0#32)
    (hCopied : ∀ r ≤ mlen.toNat, poolJ.getD (pt.toNat + r) 0#32 = rsPool.getD (mOff + r) 0#32)
    (hofi_rsl : (off + iV).toNat < rsL.length) (hofi_rsh : (off + iV).toNat < rsH.length)
    (hofi_eq : (off + iV).toNat = off.toNat + iV.toNat)
    (hsig : ∀ x ∈ symListAt rsPool mOff, (sig &&& sigBit (BitVec.ofNat 32 x)) ≠ 0#64) :
    let tmN := tmC.set iV.toNat (pt.setWidth 32)
    let tsN := tsC.set iV.toNat sig
    let tlN := tlC.set iV.toNat (rsL[(off + iV).toNat]'hofi_rsl)
    let thN := thC.set iV.toNat (rsH[(off + iV).toNat]'hofi_rsh)
    let pt' := pt.toNat + mlen.toNat + 1
    (∀ k < iV.toNat + 1,
      MonoSliceOk poolJ (tmN.getD k 0#32).toNat pt' ∧
      (poolJ.getD (tmN.getD k 0#32).toNat 0#32).toNat + 1 < 2 ^ 32 ∧
      symListAt poolJ (tmN.getD k 0#32).toNat =
        symListAt rsPool (rsM.getD (off.toNat + k) 0#32).toNat ∧
      tlN.getD k 0#64 = rsL.getD (off.toNat + k) 0#64 ∧
      thN.getD k 0#64 = rsH.getD (off.toNat + k) 0#64) ∧
    SigOk poolJ tmN tsN (iV.toNat + 1) ∧
    monoTotalWords poolJ tmN (iV.toNat + 1) ≤ pt' := by
  intro tmN tsN tlN thN pt'
  have hpt32 : (pt.setWidth 32).toNat = pt.toNat := by bv_omega
  have hpt0 : poolJ.getD pt.toNat 0#32 = rsPool.getD mOff 0#32 := by
    simpa only [Nat.add_zero] using hCopied 0 (Nat.zero_le _)
  have hpt0_nat : (poolJ.getD pt.toNat 0#32).toNat = mlen.toNat := by rw [hpt0, ← hmlen_eq]
  have hWords_eq : monoTotalWords poolJ tmC iV.toNat = monoTotalWords poolC tmC iV.toNat :=
    monoTotalWords_congr_prefix (fun k hk => (hPrev k hk).1) hOld (fun _ _ => rfl)
  have hInv : ∀ k < iV.toNat + 1,
      MonoSliceOk poolJ (tmN.getD k 0#32).toNat pt' ∧
      (poolJ.getD (tmN.getD k 0#32).toNat 0#32).toNat + 1 < 2 ^ 32 ∧
      symListAt poolJ (tmN.getD k 0#32).toNat =
        symListAt rsPool (rsM.getD (off.toNat + k) 0#32).toNat ∧
      tlN.getD k 0#64 = rsL.getD (off.toNat + k) 0#64 ∧
      thN.getD k 0#64 = rsH.getD (off.toNat + k) 0#64 := fun k hk => by
    by_cases hki : k = iV.toNat
    · subst hki
      have htm_k : (tmN.getD iV.toNat 0#32).toNat = pt.toNat := by
        dsimp only [tmN]; rw [getD_set_eq tmC 0#32 _ hi_tm, ite_eq_left rfl, hpt32]
      rw [htm_k]
      refine ⟨⟨by omega, by rw [hpt0_nat]; dsimp only [pt']; omega⟩,
        by rw [hpt0_nat]; exact hmlen32, ?_,
        by dsimp only [tlN]; rw [getD_set_eq tlC 0#64 _ hi_tl, ite_eq_left rfl,
            ← getD_eq_getElem rsL 0#64 hofi_rsl, hofi_eq],
        by dsimp only [thN]; rw [getD_set_eq thC 0#64 _ hi_th, ite_eq_left rfl,
            ← getD_eq_getElem rsH 0#64 hofi_rsh, hofi_eq]⟩
      rw [← hmOff_eq]
      exact symListAt_congr_slice (by rw [hpt0_nat, hmlen_eq])
        (fun r hr => hCopied r (by rw [hmlen_eq]; exact hr))
    · obtain ⟨hsl, h32, hsy, htl, hth⟩ := hPrev k (by omega)
      have htm_k : tmN.getD k 0#32 = tmC.getD k 0#32 := by
        dsimp only [tmN]; rw [getD_set_eq tmC 0#32 _ hi_tm, ite_eq_right hki]
      rw [htm_k]
      have hlen_keep : poolJ.getD (tmC.getD k 0#32).toNat 0#32 =
          poolC.getD (tmC.getD k 0#32).toNat 0#32 := hOld _ hsl.1
      have := hsl.1; have := hsl.2; dsimp only [pt']
      exact ⟨⟨by omega, by rw [hlen_keep]; omega⟩, by rw [hlen_keep]; exact h32,
        by rw [← hsy]
           exact symListAt_congr_slice (by rw [hlen_keep]) (fun r hr => hOld _ (by omega)),
        by dsimp only [tlN]; rw [getD_set_eq tlC 0#64 _ hi_tl, ite_eq_right hki]; exact htl,
        by dsimp only [thN]; rw [getD_set_eq thC 0#64 _ hi_th, ite_eq_right hki]; exact hth⟩
  refine ⟨hInv, fun k hk x hx => ?_, ?_⟩
  · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hklt
    · rw [getD_set_eq tsC 0#64 sig hi_ts, ite_eq_left rfl]
      rw [(hInv iV.toNat (Nat.lt_succ_self _)).2.2.1, ← hmOff_eq] at hx
      exact hsig x hx
    · rw [getD_set_eq tsC 0#64 sig hi_ts, ite_eq_right (by omega)]
      have hsy_old := (hInv k (by omega)).2.2.1.trans (hPrev k hklt).2.2.1.symm
      rw [getD_set_eq tmC 0#32 _ hi_tm, ite_eq_right (by omega)] at hx hsy_old
      rw [hsy_old] at hx; exact hSigC k hklt x hx
  · rw [monoTotalWords_succ]
    have hpref : monoTotalWords poolJ tmN iV.toNat = monoTotalWords poolJ tmC iV.toNat :=
      monoTotalWords_congr_prefix (fun k hk => ⟨(hPrev k hk).1.1,
        by rw [hOld _ (hPrev k hk).1.1]; exact (hPrev k hk).1.2⟩) (fun _ _ => rfl)
        (fun k hk => by
          dsimp only [tmN]; rw [getD_set_eq tmC 0#32 _ hi_tm, ite_eq_right (by omega)])
    rw [hpref, hWords_eq]
    dsimp only [tmN]; rw [getD_set_eq tmC 0#32 _ hi_tm, ite_eq_left rfl, hpt32, hpt0_nat]
    dsimp only [pt']; omega

private theorem loadRule_done_inv {s : ArCtxState} {v cnt iV : BitVec 32} {pt : BitVec 64}
    {ruleOff ruleN rsM rsPool tm0 tm1 pool0 pool1 tmC poolC : List (BitVec 32)}
    {rsL rsH ts0 tl0 th0 ts1 tl1 th1 tsC tlC thC : List (BitVec 64)}
    {Valid : (Nat → Bool) → Prop}
    (hv_lt : v.toNat < s.n_nets.toNat) (hvn_ne : ruleN.getD v.toNat 0#32 ≠ cNone32)
    (hcnt_def : cnt = ruleN.getD v.toNat 0#32)
    (hoff_cnt : (ruleOff.getD v.toNat 0#32).toNat + cnt.toNat ≤ s.rs_n.toNat)
    (hi_done : iV.toNat = cnt.toNat)
    (hPrev : ∀ k < iV.toNat,
      MonoSliceOk poolC (tmC.getD k 0#32).toNat pt.toNat ∧
      (poolC.getD (tmC.getD k 0#32).toNat 0#32).toNat + 1 < 2 ^ 32 ∧
      symListAt poolC (tmC.getD k 0#32).toNat =
        symListAt rsPool (rsM.getD ((ruleOff.getD v.toNat 0#32).toNat + k) 0#32).toNat ∧
      tlC.getD k 0#64 = rsL.getD ((ruleOff.getD v.toNat 0#32).toNat + k) 0#64 ∧
      thC.getD k 0#64 = rsH.getD ((ruleOff.getD v.toNat 0#32).toNat + k) 0#64)
    (hSigC : SigOk poolC tmC tsC iV.toNat) (hWords : monoTotalWords poolC tmC iV.toNat ≤ pt.toNat)
    (hRules : ∀ σ : Nat → Bool, Valid σ →
      RulesRep s.modW σ s ruleOff ruleN rsM rsL rsH rsPool)
    (hRulesSorted : RulesSorted rsPool rsM s.rs_n.toNat) :
    let s' : ArCtxState := { s with tn := cnt, ptop := pt, qn := 0#32 }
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
    (∀ bd : Nat, SymsBound rsPool rsM s.rs_n.toNat bd →
      SymsBound dstPool dstTm s'.tn.toNat bd) ∧
    (∀ σ : Nat → Bool, Valid σ →
      polyEval s.modW σ dstPool dstTm dstTl dstTh s'.tn.toNat =
        bv s.modW (σ (2 * v.toNat))) := by
  intro s' dstPool dstTm dstTs dstTl dstTh
  have hdst_p : dstPool = poolC := by dsimp only [dstPool, s']; split <;> rfl
  have hdst_m : dstTm = tmC := by dsimp only [dstTm, s']; split <;> rfl
  have hdst_s : dstTs = tsC := by dsimp only [dstTs, s']; split <;> rfl
  have hdst_l : dstTl = tlC := by dsimp only [dstTl, s']; split <;> rfl
  have hdst_h : dstTh = thC := by dsimp only [dstTh, s']; split <;> rfl
  rw [hdst_p, hdst_m, hdst_s, hdst_l, hdst_h]; dsimp only [s']
  refine ⟨fun k hk => ⟨(hPrev k (by omega)).1, (hPrev k (by omega)).2.1⟩,
    fun k hk => monoSorted_congr (hPrev k (by omega)).2.2.1.symm
      (hRulesSorted ((ruleOff.getD v.toNat 0#32).toNat + k)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hoff_cnt)),
    by rw [← hi_done]; exact hSigC, by rw [← hi_done]; exact hWords,
    fun bd hSb k hk x hx => by
      rw [(hPrev k (by omega)).2.2.1] at hx
      exact hSb ((ruleOff.getD v.toNat 0#32).toNat + k)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hoff_cnt) x hx,
    fun σ hV => ?_⟩
  rw [polyEval_eq_polyEvalRange_of_prefix s.modW σ (fun k hk =>
    ⟨(hPrev k (by omega)).2.2.1, (hPrev k (by omega)).2.2.2.1, (hPrev k (by omega)).2.2.2.2⟩),
    hcnt_def]
  exact ((hRules σ hV).2.2.2.2.2.2.2.2.2 v.toNat hv_lt hvn_ne).2.symm

/-! ## 3. WP Proof: `ar_load_rule_wp` -/

private c0_subexpr! loadRuleOuterExpr from ar_load_rule_body at [to_jnz 1, jnzF, to_group 1]

private c0_subexpr! loadRuleCopyExpr from ar_load_rule_body at
  [to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1]

private theorem loadRule_copy_loop_wp (Γ : T.Env)
    (hMsig : Γ.Has "ar_msig" arMsigSpec)
    {cx mPtr : BitVec 64} {s : ArCtxState}
    {rsPool tmC poolC : List (BitVec 32)} {rsL rsH tsC tlC thC : List (BitVec 64)}
    {Rro : Mem 64 → Prop} {J : Cont [i32]} {off iV mlen : BitVec 32} {pt : BitVec 64}
    {mOff : Nat} {Q : Post [.bool]} {X : XPost} {m0 : Mem 64}
    (hpcap32 : s.pcap.toNat < 2 ^ 32)
    (hpt_le : pt.toNat ≤ s.pcap.toNat)
    (hpt_add : pt.toNat + mlen.toNat + 1 ≤ s.pcap.toNat)
    (hpool_cap : s.pcap.toNat ≤ poolC.length)
    (hm_len_pool : mOff < rsPool.length)
    (hm_end : mOff + (mlen.toNat + 1) ≤ rsPool.length)
    (hmlen_eq : mlen.toNat = (rsPool.getD mOff 0#32).toNat)
    (hmlen32 : mlen.toNat + 1 < 2 ^ 32)
    (hi_tm : iV.toNat < tmC.length) (hi_ts : iV.toNat < tsC.length)
    (hi_tl : iV.toNat < tlC.length) (hi_th : iV.toNat < thC.length)
    (hofi_eq : (off + iV).toNat = off.toNat + iV.toNat)
    (hofi_rsl : (off + iV).toNat < rsL.length) (hofi_rsh : (off + iV).toNat < rsH.length)
    (hmPtr : mPtr = s.rs_pool + BitVec.ofNat 64 (4 * mOff))
    (hm0 : (arCtxMem cx { s with tn := 0#32, ptop := pt, qn := 0#32 } ⋆
      array (t := i32) (s.pool.getD s.pc.toNat 0#64) poolC ⋆
      array (t := i32) (s.tm.getD s.tc.toNat 0#64) tmC ⋆
      array64 (s.ts.getD s.tc.toNat 0#64) tsC ⋆
      array64 (s.tl.getD s.tc.toNat 0#64) tlC ⋆
      array64 (s.th.getD s.tc.toNat 0#64) thC ⋆
      array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆ array (t := i32) s.rs_pool rsPool ⋆ Rro) m0)
    (hDone : ∀ (poolJ : List (BitVec 32)) (sig : BitVec 64) (m' : Mem 64),
      poolJ.length = poolC.length →
      (∀ q < pt.toNat, poolJ.getD q 0#32 = poolC.getD q 0#32) →
      (∀ r ≤ mlen.toNat, poolJ.getD (pt.toNat + r) 0#32 = rsPool.getD (mOff + r) 0#32) →
      (∀ x ∈ symListAt rsPool mOff, (sig &&& sigBit (BitVec.ofNat 32 x)) ≠ 0#64) →
      (arCtxMem cx { s with tn := 0#32, ptop := pt + BitVec.setWidth 64 mlen + 1#64, qn := 0#32 } ⋆
        array (t := i32) (s.pool.getD s.pc.toNat 0#64) poolJ ⋆
        array (t := i32) (s.tm.getD s.tc.toNat 0#64) (tmC.set iV.toNat (pt.setWidth 32)) ⋆
        array64 (s.ts.getD s.tc.toNat 0#64) (tsC.set iV.toNat sig) ⋆
        array64 (s.tl.getD s.tc.toNat 0#64) (tlC.set iV.toNat (rsL[(off + iV).toNat]'hofi_rsl)) ⋆
        array64 (s.th.getD s.tc.toNat 0#64) (thC.set iV.toNat (rsH[(off + iV).toNat]'hofi_rsh)) ⋆
        array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆ array (t := i32) s.rs_pool rsPool ⋆ Rro) m' →
      J (iV + 1#32, ⟨⟩) m') :
    wp Γ Q X (loadRuleCopyExpr cx off
      (s.pool.getD s.pc.toNat 0#64) (s.tm.getD s.tc.toNat 0#64)
      (s.ts.getD s.tc.toNat 0#64) (s.tl.getD s.tc.toNat 0#64)
      (s.th.getD s.tc.toNat 0#64) (J, ()) iV mPtr mlen) m0 := by
  subst hmPtr
  let sC : ArCtxState := { s with tn := 0#32, ptop := pt, qn := 0#32 }
  delta loadRuleCopyExpr
  refine wp_loop_group (fun remj ⟨jV, ⟨⟩⟩ mJ =>
      jV.toNat ≤ mlen.toNat + 1 ∧ remj = mlen.toNat + 1 - jV.toNat ∧
      ∃ poolJ : List (BitVec 32), poolJ.length = poolC.length ∧
        (∀ q < pt.toNat, poolJ.getD q 0#32 = poolC.getD q 0#32) ∧
        (∀ r < jV.toNat, poolJ.getD (pt.toNat + r) 0#32 = rsPool.getD (mOff + r) 0#32) ∧
        (arCtxMem cx sC ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) poolJ ⋆
          array (t := i32) (s.tm.getD s.tc.toNat 0#64) tmC ⋆
          array64 (s.ts.getD s.tc.toNat 0#64) tsC ⋆
          array64 (s.tl.getD s.tc.toNat 0#64) tlC ⋆
          array64 (s.th.getD s.tc.toNat 0#64) thC ⋆
          array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆
          array (t := i32) s.rs_pool rsPool ⋆ Rro) mJ) ?_ ?_
  · intro Jj remj ⟨jV, ⟨⟩⟩ mJ hrecj ⟨hj_le, _, poolJ, hpoolJ_len, hOld, hCopied, hmJ⟩
    sym =>
      peel_blocks; fstep; fstep
      · ftactic =>
          have hj_ml : jV.toNat ≤ mlen.toNat := by omega
          have hj_rs : mOff + jV.toNat < rsPool.length := by omega
          have hj_dst : pt.toNat + jV.toNat < poolJ.length := by omega
          have hptj : (pt + BitVec.setWidth 64 jV).toNat = pt.toNat + jV.toNat := by bv_omega
          have hjp1 : (jV + 1#32).toNat = jV.toNat + 1 := by bv_omega
        fsteps_nogrp
        ftactic =>
          refine hrecj (mlen.toNat + 1 - (jV + 1#32).toNat) (jV + 1#32, ⟨⟩) _ (by omega)
            ⟨by omega, rfl, poolJ.set (pt.toNat + jV.toNat) (rsPool[mOff + jV.toNat]'hj_rs),
              by simp [hpoolJ_len], fun q hq => ?_, fun r hr => ?_, by framecalc⟩
          · rw [getD_set_eq poolJ 0#32 _ hj_dst, ite_eq_right (by omega)]
            exact hOld q hq
          · rw [getD_set_eq poolJ 0#32 _ hj_dst]
            by_cases hrj : r = jV.toNat
            · subst hrj; rw [ite_eq_left rfl, getD_eq_getElem rsPool 0#32 hj_rs]
            · rw [ite_eq_right (by omega)]; exact hCopied r (by rw [hjp1] at hr; omega)
      · ftactic =>
          have hj_done : jV.toNat = mlen.toNat + 1 := by omega
          have hCopied' : ∀ r ≤ mlen.toNat,
              poolJ.getD (pt.toNat + r) 0#32 = rsPool.getD (mOff + r) 0#32 :=
            fun r hr => hCopied r (by omega)
        fsteps_nogrp
        ftactic =>
          let RsigJ := arCtxMem cx sC ⋆
            array (t := i32) (s.pool.getD s.pc.toNat 0#64) poolJ ⋆
            array (t := i32) (s.tm.getD s.tc.toNat 0#64) (tmC.set iV.toNat (pt.setWidth 32)) ⋆
            array64 (s.ts.getD s.tc.toNat 0#64) tsC ⋆
            array64 (s.tl.getD s.tc.toNat 0#64) tlC ⋆
            array64 (s.th.getD s.tc.toNat 0#64) thC ⋆
            array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆ Rro
          refine wp_call_of_spec _ _ (hMsig _ _ _ _
            ⟨s.rs_pool, rsPool, mOff, RsigJ, rfl, ⟨hm_len_pool, by rw [← hmlen_eq]; omega⟩,
              (by rw [← hmlen_eq]; exact hmlen32),
              by dsimp only [vals, Arg.val, RsigJ]; framecalc, ?_⟩)
          intro sig hsig
        fsteps_nogrp
        ftactic =>
          try refine FC.Head.head_wp_jump rfl rfl ?_
          refine hDone poolJ sig _ hpoolJ_len hOld hCopied' hsig ?_
          dsimp only [sC] at *
          try rw [BitVec.add_assoc pt _ 1#64] at *
          try rw [BitVec.add_comm 1#64 (BitVec.setWidth 64 _)] at *
          framecalc
  · intro Jj hJj
    exact FC.Head.head_wp_jump rfl rfl (hJj (mlen.toNat + 1) (0#32, ⟨⟩) m0
      ⟨Nat.zero_le _, rfl, poolC, rfl, fun _ _ => rfl,
        fun _ hr => absurd hr (Nat.not_lt_zero _), hm0⟩)

private theorem loadRule_outer_loop_wp (Γ : T.Env)
    (hMsig : Γ.Has "ar_msig" arMsigSpec)
    {cx : BitVec 64} {s : ArCtxState}
    {rsM rsPool srcTm srcPool : List (BitVec 32)}
    {rsL rsH srcTs srcTl srcTh : List (BitVec 64)}
    {Rro : Mem 64 → Prop} {off cnt : BitVec 32}
    {Q : Post [.bool]} {X : XPost} {m0 : Mem 64}
    (hpcap32 : s.pcap.toNat < 2 ^ 32)
    (hoff_cnt : off.toNat + cnt.toNat ≤ s.rs_n.toNat)
    (hcnt_le : cnt.toNat ≤ s.tcap.toNat)
    (hrsn_m : s.rs_n.toNat ≤ rsM.length)
    (hrsn_l : s.rs_n.toNat ≤ rsL.length)
    (hrsn_h : s.rs_n.toNat ≤ rsH.length)
    (htcap_m : s.tcap.toNat ≤ srcTm.length) (htcap_s : s.tcap.toNat ≤ srcTs.length)
    (htcap_l : s.tcap.toNat ≤ srcTl.length) (htcap_h : s.tcap.toNat ≤ srcTh.length)
    (hpcap_p : s.pcap.toNat ≤ srcPool.length)
    (hrsSlices : ∀ i < s.rs_n.toNat, MonoSliceOk rsPool (rsM.getD i 0#32).toNat s.rs_ptop.toNat)
    (hrsOk32 : ∀ i < s.rs_n.toNat,
      (rsPool.getD (rsM.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hrs_ptop_le : s.rs_ptop.toNat ≤ rsPool.length)
    (hm0 : (arCtxMem cx { s with tn := 0#32, ptop := 0#64, qn := 0#32 } ⋆
      array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
      array (t := i32) (s.tm.getD s.tc.toNat 0#64) srcTm ⋆
      array64 (s.ts.getD s.tc.toNat 0#64) srcTs ⋆
      array64 (s.tl.getD s.tc.toNat 0#64) srcTl ⋆
      array64 (s.th.getD s.tc.toNat 0#64) srcTh ⋆
      array (t := i32) s.rs_m rsM ⋆ array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆
      array (t := i32) s.rs_pool rsPool ⋆ Rro) m0)
    (hFail : ∀ {pt : BitVec 64} {tmC poolC : List (BitVec 32)}
        {tsC tlC thC : List (BitVec 64)} {m' : Mem 64},
      pt.toNat ≤ s.pcap.toNat →
      tmC.length = srcTm.length → tsC.length = srcTs.length →
      tlC.length = srcTl.length → thC.length = srcTh.length → poolC.length = srcPool.length →
      (arCtxMem cx { s with tn := 0#32, ptop := pt, qn := 0#32 } ⋆
        array (t := i32) (s.pool.getD s.pc.toNat 0#64) poolC ⋆
        array (t := i32) (s.tm.getD s.tc.toNat 0#64) tmC ⋆
        array64 (s.ts.getD s.tc.toNat 0#64) tsC ⋆
        array64 (s.tl.getD s.tc.toNat 0#64) tlC ⋆
        array64 (s.th.getD s.tc.toNat 0#64) thC ⋆
        array (t := i32) s.rs_m rsM ⋆ array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆
        array (t := i32) s.rs_pool rsPool ⋆ Rro) m' →
      Q (false, ⟨⟩) m')
    (hExit : ∀ (iV : BitVec 32) (pt : BitVec 64) (tmC poolC : List (BitVec 32))
        (tsC tlC thC : List (BitVec 64)) (mE : Mem 64),
      iV.toNat = cnt.toNat → pt.toNat ≤ s.pcap.toNat →
      tmC.length = srcTm.length → tsC.length = srcTs.length →
      tlC.length = srcTl.length → thC.length = srcTh.length → poolC.length = srcPool.length →
      (∀ k < iV.toNat,
        MonoSliceOk poolC (tmC.getD k 0#32).toNat pt.toNat ∧
        (poolC.getD (tmC.getD k 0#32).toNat 0#32).toNat + 1 < 2 ^ 32 ∧
        symListAt poolC (tmC.getD k 0#32).toNat =
          symListAt rsPool (rsM.getD (off.toNat + k) 0#32).toNat ∧
        tlC.getD k 0#64 = rsL.getD (off.toNat + k) 0#64 ∧
        thC.getD k 0#64 = rsH.getD (off.toNat + k) 0#64) →
      SigOk poolC tmC tsC iV.toNat →
      monoTotalWords poolC tmC iV.toNat ≤ pt.toNat →
      (arCtxMem cx { s with tn := cnt, ptop := pt, qn := 0#32 } ⋆
        array (t := i32) (s.pool.getD s.pc.toNat 0#64) poolC ⋆
        array (t := i32) (s.tm.getD s.tc.toNat 0#64) tmC ⋆
        array64 (s.ts.getD s.tc.toNat 0#64) tsC ⋆
        array64 (s.tl.getD s.tc.toNat 0#64) tlC ⋆
        array64 (s.th.getD s.tc.toNat 0#64) thC ⋆
        array (t := i32) s.rs_m rsM ⋆ array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆
        array (t := i32) s.rs_pool rsPool ⋆ Rro) mE →
      Q (true, ⟨⟩) mE) :
    wp Γ Q X (loadRuleOuterExpr cx off cnt
      (s.pool.getD s.pc.toNat 0#64) (s.tm.getD s.tc.toNat 0#64)
      (s.ts.getD s.tc.toNat 0#64) (s.tl.getD s.tc.toNat 0#64)
      (s.th.getD s.tc.toNat 0#64)) m0 := by
  delta loadRuleOuterExpr
  refine wp_loop_group (fun rem ⟨iV, ⟨⟩⟩ mL =>
      iV.toNat ≤ cnt.toNat ∧ rem = cnt.toNat - iV.toNat ∧
      ∃ (pt : BitVec 64) (tmC poolC : List (BitVec 32)) (tsC tlC thC : List (BitVec 64)),
        pt.toNat ≤ s.pcap.toNat ∧
        tmC.length = srcTm.length ∧ tsC.length = srcTs.length ∧
        tlC.length = srcTl.length ∧ thC.length = srcTh.length ∧
        poolC.length = srcPool.length ∧
        (∀ k < iV.toNat,
          MonoSliceOk poolC (tmC.getD k 0#32).toNat pt.toNat ∧
          (poolC.getD (tmC.getD k 0#32).toNat 0#32).toNat + 1 < 2 ^ 32 ∧
          symListAt poolC (tmC.getD k 0#32).toNat =
            symListAt rsPool (rsM.getD (off.toNat + k) 0#32).toNat ∧
          tlC.getD k 0#64 = rsL.getD (off.toNat + k) 0#64 ∧
          thC.getD k 0#64 = rsH.getD (off.toNat + k) 0#64) ∧
        SigOk poolC tmC tsC iV.toNat ∧
        monoTotalWords poolC tmC iV.toNat ≤ pt.toNat ∧
        (arCtxMem cx { s with tn := 0#32, ptop := pt, qn := 0#32 } ⋆
          array (t := i32) (s.pool.getD s.pc.toNat 0#64) poolC ⋆
          array (t := i32) (s.tm.getD s.tc.toNat 0#64) tmC ⋆
          array64 (s.ts.getD s.tc.toNat 0#64) tsC ⋆
          array64 (s.tl.getD s.tc.toNat 0#64) tlC ⋆
          array64 (s.th.getD s.tc.toNat 0#64) thC ⋆
          array (t := i32) s.rs_m rsM ⋆ array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆
          array (t := i32) s.rs_pool rsPool ⋆ Rro) mL) ?_ ?_
  · intro J rem ⟨iV, ⟨⟩⟩ mL hrec
      ⟨hi_le, _, pt, tmC, poolC, tsC, tlC, thC, hpt_le, htmC_len, htsC_len, htlC_len,
        hthC_len, hpoolC_len, hPrev, hSigC, hWords, hmL⟩
    sym =>
      peel_blocks; fstep; fstep
      · ftactic =>
          have hi_lt : iV.toNat < cnt.toNat := by bv_omega
          have hrs_i : off.toNat + iV.toNat < s.rs_n.toNat := by omega
          have hofi_eq : (off + iV).toNat = off.toNat + iV.toNat := by
            have := s.rs_n.isLt; bv_omega
          have hofi_rsm : off.toNat + iV.toNat < rsM.length := by omega
          let mOff32 := rsM[off.toNat + iV.toNat]'hofi_rsm
          have hmOff_eq : mOff32.toNat = (rsM.getD (off.toNat + iV.toNat) 0#32).toNat := by
            dsimp only [mOff32]; rw [← getD_eq_getElem rsM 0#32 hofi_rsm]
          have hmSlice := hrsSlices (off.toNat + iV.toNat) hrs_i
          have hmOk32 := hrsOk32 (off.toNat + iV.toNat) hrs_i
          rw [← hmOff_eq] at hmSlice hmOk32
          have hm_len_pool : mOff32.toNat < rsPool.length := by
            have := hmSlice.1; omega
          let mlen := rsPool[mOff32.toNat]'hm_len_pool
          have hmlen_eq : mlen.toNat = (rsPool.getD mOff32.toNat 0#32).toNat := by
            dsimp only [mlen]; rw [← getD_eq_getElem rsPool 0#32 hm_len_pool]
          have hmlen32 : mlen.toNat + 1 < 2 ^ 32 := by rw [hmlen_eq]; exact hmOk32
          have hm_end : mOff32.toNat + (mlen.toNat + 1) ≤ rsPool.length := by
            have := hmSlice.2; rw [← hmlen_eq] at this; omega
        fsteps_nogrp
        · ftactic =>
            exact hFail hpt_le htmC_len htsC_len htlC_len hthC_len hpoolC_len (by framecalc)
        · ftactic =>
            have hpt_add : pt.toNat + mlen.toNat + 1 ≤ s.pcap.toNat := by
              dsimp only [mlen, mOff32]; bv_omega
            have hi_tm : iV.toNat < tmC.length := by omega
            have hi_ts : iV.toNat < tsC.length := by omega
            have hi_tl : iV.toNat < tlC.length := by omega
            have hi_th : iV.toNat < thC.length := by omega
            have hofi_rsl : (off + iV).toNat < rsL.length := by rw [hofi_eq]; omega
            have hofi_rsh : (off + iV).toNat < rsH.length := by rw [hofi_eq]; omega
            have hmPtr : s.rs_pool + BitVec.setWidth 64 mOff32 * 4 =
                s.rs_pool + BitVec.ofNat 64 (4 * mOff32.toNat) := by
              congr 1; bv_omega
            clear hmL
            refine FC.Ext.wp_congr_expr rfl ?_
            refine loadRule_copy_loop_wp Γ hMsig (poolC := poolC)
              (Rro := array (t := i32) s.rs_m rsM ⋆ Rro)
              hpcap32 hpt_le hpt_add (by omega : s.pcap.toNat ≤ poolC.length)
              hm_len_pool hm_end hmlen_eq hmlen32
              hi_tm hi_ts hi_tl hi_th hofi_eq hofi_rsl hofi_rsh hmPtr
              (by framecalc) ?_
            intro poolJ sig m' hpoolJ_len hOld hCopied hsig hm'
            have hip1 : (iV + 1#32).toNat = iV.toNat + 1 := by bv_omega
            have hpt'_nat : (pt + BitVec.setWidth 64 mlen + 1#64).toNat =
                pt.toNat + mlen.toNat + 1 := by bv_omega
            have hstep := loadRule_step_pack hPrev hSigC hWords hi_tm hi_ts
              hi_tl hi_th hmOff_eq hmlen_eq hmlen32 hpt_add hpcap32
              hOld hCopied hofi_rsl hofi_rsh hofi_eq hsig
            refine hrec (cnt.toNat - (iV + 1#32).toNat) (iV + 1#32, ⟨⟩) m' (by omega)
              ⟨by omega, rfl, pt + BitVec.setWidth 64 mlen + 1#64,
                tmC.set iV.toNat (pt.setWidth 32), poolJ, tsC.set iV.toNat sig,
                tlC.set iV.toNat (rsL[(off + iV).toNat]'hofi_rsl),
                thC.set iV.toNat (rsH[(off + iV).toNat]'hofi_rsh),
                by rw [hpt'_nat]; exact hpt_add,
                by simp [htmC_len], by simp [htsC_len], by simp [htlC_len],
                by simp [hthC_len], hpoolJ_len.trans hpoolC_len,
                by rw [hip1, hpt'_nat]; exact hstep.1,
                by rw [hip1]; exact hstep.2.1,
                by rw [hip1, hpt'_nat]; exact hstep.2.2,
                by framecalc using hm'⟩
      · ftactic =>
          have hi_done : iV.toNat = cnt.toNat := by bv_omega
        fsteps_nogrp
        ftactic =>
          exact hExit iV pt tmC poolC tsC tlC thC _ hi_done hpt_le
            htmC_len htsC_len htlC_len hthC_len hpoolC_len hPrev hSigC hWords
            (by framecalc)
  · intro J hJ
    exact FC.Head.head_wp_jump rfl rfl (hJ cnt.toNat (0#32, ⟨⟩) m0
      ⟨Nat.zero_le _, rfl, 0#64, srcTm, srcPool, srcTs, srcTl, srcTh,
        Nat.zero_le _, rfl, rfl, rfl, rfl, rfl,
        fun _ hk => absurd hk (Nat.not_lt_zero _), sigOk_empty _ _ _,
        by simp [monoTotalWords], hm0⟩)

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
  have hv_ro : v.toNat < ruleOff.length := by omega
  have hv_rn : v.toNat < ruleN.length := by omega
  have hro_eq : ruleOff[v.toNat]'hv_ro = off := (getD_eq_getElem ruleOff 0#32 hv_ro).symm
  have hrn_eq : ruleN[v.toNat]'hv_rn = cnt := (getD_eq_getElem ruleN 0#32 hv_rn).symm
  let Rro : Mem 64 → Prop := u32PadTail s.rs_m rsM.length ⋆
    u32PadTail s.rs_pool rsPool.length ⋆ restT ⋆ R
  have hm_full :
      (arCtxMem cx s ⋆
        array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
        array (t := i32) (s.tm.getD s.tc.toNat 0#64) srcTm ⋆
        array64 (s.ts.getD s.tc.toNat 0#64) srcTs ⋆
        array64 (s.tl.getD s.tc.toNat 0#64) srcTl ⋆
        array64 (s.th.getD s.tc.toNat 0#64) srcTh ⋆
        array (t := i32) s.rs_m rsM ⋆ array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆
        array (t := i32) s.rs_pool rsPool ⋆
        array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆ Rro) m := by
    rw [rsMem_unfold, htEq] at hm; dsimp only [Rro]; framecalc using hm
  clear hm htEq
  have packMem : ∀ {s' : ArCtxState} {tmC poolC : List (BitVec 32)}
      {tsC tlC thC : List (BitVec 64)} {m' : Mem 64},
      s' = { s with tn := s'.tn, ptop := s'.ptop, qn := 0#32 } →
      tmC.length = srcTm.length → tsC.length = srcTs.length →
      tlC.length = srcTl.length → thC.length = srcTh.length → poolC.length = srcPool.length →
      (arCtxMem cx s' ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) poolC ⋆
        array (t := i32) (s.tm.getD s.tc.toNat 0#64) tmC ⋆
        array64 (s.ts.getD s.tc.toNat 0#64) tsC ⋆
        array64 (s.tl.getD s.tc.toNat 0#64) tlC ⋆
        array64 (s.th.getD s.tc.toNat 0#64) thC ⋆
        array (t := i32) s.rs_m rsM ⋆ array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆
        array (t := i32) s.rs_pool rsPool ⋆
        (array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆ Rro)) m' →
      (arCtxMem cx s' ⋆ array (t := i32) s'.rule_off ruleOff ⋆ array (t := i32) s'.rule_n ruleN ⋆
        rsMem s' rsM rsL rsH rsPool ⋆
        tMem s' (if s.tc.toNat = 0 then tmC else tm0) (if s.tc.toNat = 0 then tm1 else tmC)
          (if s.tc.toNat = 0 then tsC else ts0) (if s.tc.toNat = 0 then tlC else tl0)
          (if s.tc.toNat = 0 then thC else th0) (if s.tc.toNat = 0 then ts1 else tsC)
          (if s.tc.toNat = 0 then tl1 else tlC) (if s.tc.toNat = 0 then th1 else thC)
          (if s.pc.toNat = 0 then poolC else pool0) (if s.pc.toNat = 0 then pool1 else poolC) ⋆
        R) m' :=
    fun {s' tmC poolC tsC tlC thC m'} hs' h1 h2 h3 h4 h5 hmF => by
      have htC := htBack s' tmC tsC tlC thC poolC
        (by rw [hs']) (by rw [hs']) (by rw [hs']) (by rw [hs']) (by rw [hs']) h1 h2 h3 h4 h5
      have hptr : s'.rule_off = s.rule_off ∧ s'.rule_n = s.rule_n ∧ s'.rs_m = s.rs_m ∧
          s'.rs_l = s.rs_l ∧ s'.rs_h = s.rs_h ∧ s'.rs_pool = s.rs_pool := by
        rw [hs']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [htC, rsMem_unfold, hptr.1, hptr.2.1, hptr.2.2.1, hptr.2.2.2.1,
        hptr.2.2.2.2.1, hptr.2.2.2.2.2]
      dsimp only [Rro] at hmF; framecalc using hmF
  have failExit : ∀ {pt : BitVec 64} {tmC poolC : List (BitVec 32)}
      {tsC tlC thC : List (BitVec 64)} {m' : Mem 64},
      pt.toNat ≤ s.pcap.toNat →
      tmC.length = srcTm.length → tsC.length = srcTs.length →
      tlC.length = srcTl.length → thC.length = srcTh.length → poolC.length = srcPool.length →
      (arCtxMem cx { s with tn := 0#32, ptop := pt, qn := 0#32 } ⋆
        array (t := i32) (s.pool.getD s.pc.toNat 0#64) poolC ⋆
        array (t := i32) (s.tm.getD s.tc.toNat 0#64) tmC ⋆
        array64 (s.ts.getD s.tc.toNat 0#64) tsC ⋆
        array64 (s.tl.getD s.tc.toNat 0#64) tlC ⋆
        array64 (s.th.getD s.tc.toNat 0#64) thC ⋆
        array (t := i32) s.rs_m rsM ⋆ array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆
        array (t := i32) s.rs_pool rsPool ⋆
        (array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆ Rro)) m' →
      Q (false, ⟨⟩) m' :=
    fun {pt tmC poolC tsC tlC thC m'} hpt h1 h2 h3 h4 h5 hmF =>
      hQ false { s with tn := 0#32, ptop := pt, qn := 0#32 } _ _ _ _ _ _ _ _ _ _ m'
        (by simp) hpt rfl
        (by dsimp only [srcTm] at h1; by_cases h0 : s.tc.toNat = 0 <;>
          simp [h0] at h1 ⊢ <;> assumption)
        (by dsimp only [srcTm] at h1; by_cases h0 : s.tc.toNat = 0 <;>
          simp [h0] at h1 ⊢ <;> assumption)
        (by dsimp only [srcTs] at h2; by_cases h0 : s.tc.toNat = 0 <;>
          simp [h0] at h2 ⊢ <;> assumption)
        (by dsimp only [srcTl] at h3; by_cases h0 : s.tc.toNat = 0 <;>
          simp [h0] at h3 ⊢ <;> assumption)
        (by dsimp only [srcTh] at h4; by_cases h0 : s.tc.toNat = 0 <;>
          simp [h0] at h4 ⊢ <;> assumption)
        (by dsimp only [srcTs] at h2; by_cases h0 : s.tc.toNat = 0 <;>
          simp [h0] at h2 ⊢ <;> assumption)
        (by dsimp only [srcTl] at h3; by_cases h0 : s.tc.toNat = 0 <;>
          simp [h0] at h3 ⊢ <;> assumption)
        (by dsimp only [srcTh] at h4; by_cases h0 : s.tc.toNat = 0 <;>
          simp [h0] at h4 ⊢ <;> assumption)
        (by dsimp only [srcPool] at h5; by_cases h0 : s.pc.toNat = 0 <;>
          simp [h0] at h5 ⊢ <;> assumption)
        (by dsimp only [srcPool] at h5; by_cases h0 : s.pc.toNat = 0 <;>
          simp [h0] at h5 ⊢ <;> assumption)
        (by simp) (packMem rfl h1 h2 h3 h4 h5 hmF)
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact failExit (pt := 0#64) (Nat.zero_le _) rfl rfl rfl rfl rfl (by framecalc)
    · ftactic =>
        have hcnt_le : cnt.toNat ≤ s.tcap.toNat := by
          dsimp only [cnt]; rw [getD_eq_getElem ruleN 0#32 hv_rn]; omega
        dsimp +zetaDelta only []
        repeat (first
          | (rename_i _x; have _ : BitVec 64 := _x; clear this _x)
          | (rename_i _x; have _ : BitVec 32 := _x; clear this _x))
        repeat rw [arCtx_pool_slice _ s.pc.toNat hpc]
        repeat rw [arCtx_tm_slice _ s.tc.toNat htc]
        repeat rw [arCtx_ts_slice _ s.tc.toNat htc]
        repeat rw [arCtx_tl_slice _ s.tc.toNat htc]
        repeat rw [arCtx_th_slice _ s.tc.toNat htc]
        dsimp only [ArCtxState.toArCtx, ArCtx.set_rule_off, ArCtx.set_rule_n,
          ArCtx.set_tn, ArCtx.set_ptop, ArCtx.set_qn, ArCtx.set_pc, ArCtx.set_tc]
        repeat rw [mkC0Arr_get _ _ _ _ hpc]
        repeat rw [mkC0Arr_get _ _ _ _ htc]
        repeat rw [hro_eq]
        repeat rw [hrn_eq]
        refine FC.Ext.wp_congr_expr rfl ?_
        refine loadRule_outer_loop_wp Γ hMsig
          (Rro := array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆ Rro)
          hpcap32 hoff_cnt hcnt_le
          (Nat.le_trans hrsn_le hrsm_len) (Nat.le_trans hrsn_le hrsl_len)
          (Nat.le_trans hrsn_le hrsh_len) htm_len hts_len htl_len hth_len hpool_len
          hrsSlices hrsOk32 (Nat.le_trans hrspt_le hrsp_len) (by framecalc) failExit ?_
        intro iV pt tmC poolC tsC tlC thC mE hi_done hpt_le
          htmC_len htsC_len htlC_len hthC_len hpoolC_len hPrev hSigC hWords hmE
        let s' : ArCtxState := { s with tn := cnt, ptop := pt, qn := 0#32 }
        refine hQ true s'
          (if s.tc.toNat = 0 then tmC else tm0) (if s.tc.toNat = 0 then tm1 else tmC)
          (if s.tc.toNat = 0 then tsC else ts0) (if s.tc.toNat = 0 then tlC else tl0)
          (if s.tc.toNat = 0 then thC else th0) (if s.tc.toNat = 0 then ts1 else tsC)
          (if s.tc.toNat = 0 then tl1 else tlC) (if s.tc.toNat = 0 then th1 else thC)
          (if s.pc.toNat = 0 then poolC else pool0) (if s.pc.toNat = 0 then pool1 else poolC)
          _ hcnt_le hpt_le rfl
          (by dsimp only [srcTm] at htmC_len; by_cases h0 : s.tc.toNat = 0 <;>
            simp only [h0, ↓reduceIte] at htmC_len ⊢ <;> try exact htmC_len)
          (by dsimp only [srcTm] at htmC_len; by_cases h0 : s.tc.toNat = 0 <;>
            simp only [h0, ↓reduceIte] at htmC_len ⊢ <;> try exact htmC_len)
          (by dsimp only [srcTs] at htsC_len; by_cases h0 : s.tc.toNat = 0 <;>
            simp only [h0, ↓reduceIte] at htsC_len ⊢ <;> try exact htsC_len)
          (by dsimp only [srcTl] at htlC_len; by_cases h0 : s.tc.toNat = 0 <;>
            simp only [h0, ↓reduceIte] at htlC_len ⊢ <;> try exact htlC_len)
          (by dsimp only [srcTh] at hthC_len; by_cases h0 : s.tc.toNat = 0 <;>
            simp only [h0, ↓reduceIte] at hthC_len ⊢ <;> try exact hthC_len)
          (by dsimp only [srcTs] at htsC_len; by_cases h0 : s.tc.toNat = 0 <;>
            simp only [h0, ↓reduceIte] at htsC_len ⊢ <;> try exact htsC_len)
          (by dsimp only [srcTl] at htlC_len; by_cases h0 : s.tc.toNat = 0 <;>
            simp only [h0, ↓reduceIte] at htlC_len ⊢ <;> try exact htlC_len)
          (by dsimp only [srcTh] at hthC_len; by_cases h0 : s.tc.toNat = 0 <;>
            simp only [h0, ↓reduceIte] at hthC_len ⊢ <;> try exact hthC_len)
          (by dsimp only [srcPool] at hpoolC_len; by_cases h0 : s.pc.toNat = 0 <;>
            simp only [h0, ↓reduceIte] at hpoolC_len ⊢ <;> try exact hpoolC_len)
          (by dsimp only [srcPool] at hpoolC_len; by_cases h0 : s.pc.toNat = 0 <;>
            simp only [h0, ↓reduceIte] at hpoolC_len ⊢ <;> try exact hpoolC_len)
          (fun _ => loadRule_done_inv hv_lt hvn_ne rfl hoff_cnt hi_done
            hPrev hSigC hWords hRules hRulesSorted)
          (packMem rfl htmC_len htsC_len htlC_len hthC_len hpoolC_len hmE)

end LeanQbe.T.Examples.Arisca.Proofs.Poly
