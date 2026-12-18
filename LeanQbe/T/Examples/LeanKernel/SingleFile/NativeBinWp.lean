/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Native.RoPortable
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelSound
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.OpsLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertInlineProof
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Mem
import Kraken.Separation

/-!
# Parametric Multi-Binary Dispatch WPs & Soundness (`SingleFile/NativeBinWp`)

100% architecture-free (`0` ISA imports, `set_option framecalc.check true`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`, `#assert_std3`) verification of `SingleFile/NativeBinCb.lean`, proved **ONCE
parametrically over ANY `bins : List VerifiedNativeBin`** (extending `NativeBinWpCore`):

1. **Remaining `5` FrameCalc V2.10 WPs (`lk_sf_nb_alloc_copy_buf_wp` .. `lk_sf_native_bin_cb_wp`)**
   completing `16/16` coverage across `lkSfNativeBin_fns`.
2. **Zero-Leak `MultiHeapInv` Preservation (`lk_sf_nb_run_bin_preserves_multiHeapInv`):**
   Instantiates `c0MheapMallocSpec` / `c0MheapFreeSpec` to prove that `lk_sf_nb_run_bin` never
   corrupts `MultiHeapInv rt` and restores the exact live `AllocMap` (`0` leaks on every path!).
3. **Parametric `CodeSpecOk` & `LinkedCert` Lifter (`codeSpecOk_lkSfNativeBins`):**
   Lifts ANY `bins : List VerifiedNativeBin` whose entries satisfy `bin.unit`'s `FnSpecGen` into
   `T.CodeSpecOk h ro (lkSfNativeBinsCodeSpec ro bins) indBound 0` in one universal induction.
4. **Parametric `Qbe3WpKernelSound` + `IsDefEq` Soundness (PROVED ONCE FOR ALL `bins`!):**
   - `lk_sf_native_bin_cb_sound_bounded8` (`Sort 0..8`, `0` extra hyps beyond `std3`, `WFStd3B`)
   - `lk_sf_native_bin_cb_sound_unbounded` (parametric ONLY in `OmegaInaccessible`)
   - `lk_sf_native_bin_whnf_conservative_{bounded8,unbounded}` (reusing `Qbe3WpKernelSound`!)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp

open _root_.Std _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64
open LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.NativeBinWp leaked arch imports: {arch.toList}"

public section

private theorem roLoad_cell64 {ro : RoState} {m : Mem 64} {p v : BitVec 64} {R : Mem 64 → Prop}
    (hm : (cell64 p v ⋆ R) (roLoadMem ro.mem m)) : loadVal (roLoadMem ro.mem m) i64 p = some v :=
  loadVal_cell64 hm

private theorem wpRoInd_callInd_m_nb {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {f : Arg Val i64} {as bs : List Ty} {xs : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {P : Post bs}
    (h : Ψ f.val as bs (vals xs) m P (fun _ _ _ _ => False))
    (hk : ∀ r m', P r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (Expr.callInd f xs k) m :=
  ⟨P, fun _ _ _ _ => False, h, hk, fun _ _ _ _ hf => False.elim hf⟩

/-! ### 2.5 Heap Allocators, `lk_sf_nb_run_bin`, `lk_sf_nb_cb_gates`, & `lk_sf_native_bin_cb` -/

@[expose] def lkSfNbAllocCopyBufSpec
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_copy : Spec [i64, i64, i64, i64] [i32]) : Spec [i64, i64, i64] [i64] :=
  fun (rt, sbNat, lenSlot, ()) m Q _ =>
    ∃ (blen : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 lenSlot blen ⋆ R0) m ∧
      let cap := if (0#64 : BitVec 64).ult blen then blen else 1#64
      lkCps S_mal (rt, cap, ()) (fun (raw, ()) m1 =>
        if raw = 0#64 then Q (0#64, ()) m1
        else lkCps S_copy (sbNat, raw, cap, lenSlot, ()) (fun (ok, ()) m2 =>
          if ok = 0#32 then lkCps S_free (rt, raw, ()) (fun () m3 => Q (0#64, ()) m3) m2
          else ∃ (gotLen : BitVec 64) (R2 : Mem 64 → Prop),
            (cell64 lenSlot gotLen ⋆ R2) m2 ∧
            if gotLen ≠ blen then lkCps S_free (rt, raw, ()) (fun () m3 => Q (0#64, ()) m3) m2
            else Q (raw, ()) m2) m1) m

theorem lk_sf_nb_alloc_copy_buf_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_copy : Spec [i64, i64, i64, i64] [i32]}
    (hMaM : SpecMono S_mal) (hFrM : SpecMono S_free) (hCpM : SpecMono S_copy)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hCopy : Γ.Has "lk_ro_sized_bytes_copy" S_copy) :
    ∀ xs m Q X, lkSfNbAllocCopyBufSpec S_mal S_free S_copy xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_nb_alloc_copy_buf.body xs m Q X := by
  dsimp [lk_sf_nb_alloc_copy_buf]; rintro ⟨rt, sbNat, lenSlot, ⟨⟩⟩ m Q X ⟨blen, R0, hm0, hmal⟩
  unfold Func.wpRoInd lk_sf_nb_alloc_copy_buf_body; dsimp only at hmal
  by_cases hgt : (0#64 : BitVec 64).ult blen = true
  · rw [ite_eq_left hgt] at hmal; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hMal hMaM hmal fun ⟨raw, ⟨⟩⟩ m1 h1 => ?_
      clear hm0; dsimp only at h1 ⊢
      by_cases hr0 : raw = 0#64; · rw [ite_eq_left hr0] at h1; subst hr0; sym => fsteps
      rw [ite_eq_right hr0] at h1; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hCopy hCpM h1 fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
      dsimp only at h2 ⊢
      by_cases hok : ok = 0#32
      · rw [ite_eq_left hok] at h2; subst hok; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hFree hFrM h2 fun () _ hq => by sym => fsteps
      · rw [ite_eq_right hok] at h2; rcases h2 with ⟨gotLen, R2, hm2, h2b⟩
        by_cases hne : gotLen ≠ blen
        · rw [ite_eq_left hne] at h2b; sym => fsteps; ftactic =>
            exact wpRoInd_call_m hFree hFrM h2b fun () _ hq => by sym => fsteps
        · rw [ite_eq_right hne] at h2b
          have hge : gotLen = blen := Classical.not_not.mp hne; subst hge; sym => fsteps
  · rw [ite_eq_right hgt] at hmal
    have hgtF : (0#64 : BitVec 64).ult blen = false := Bool.eq_false_iff.mpr hgt
    sym => fsteps; ftactic =>
      refine wpRoInd_call_m hMal hMaM hmal fun ⟨raw, ⟨⟩⟩ m1 h1 => ?_
      clear hm0; dsimp only at h1 ⊢
      by_cases hr0 : raw = 0#64; · rw [ite_eq_left hr0] at h1; subst hr0; sym => fsteps
      rw [ite_eq_right hr0] at h1; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hCopy hCpM h1 fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
      dsimp only at h2 ⊢
      by_cases hok : ok = 0#32
      · rw [ite_eq_left hok] at h2; subst hok; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hFree hFrM h2 fun () _ hq => by sym => fsteps
      · rw [ite_eq_right hok] at h2; rcases h2 with ⟨gotLen, R2, hm2, h2b⟩
        by_cases hne : gotLen ≠ blen
        · rw [ite_eq_left hne] at h2b; sym => fsteps; ftactic =>
            exact wpRoInd_call_m hFree hFrM h2b fun () _ hq => by sym => fsteps
        · rw [ite_eq_right hne] at h2b
          have hge : gotLen = blen := Classical.not_not.mp hne; subst hge; sym => fsteps

@[expose] def lkSfNbAllocZeroWorkSpec
    (S_mal : Spec [i64, i64] [i64]) (S_zero : Spec [i64, i64] []) :
    Spec [i64, i64] [i64] :=
  fun (rt, wcap, ()) m Q _ =>
    let cap := if (0#64 : BitVec 64).ult wcap then wcap else 1#64
    lkCps S_mal (rt, cap, ()) (fun (raw, ()) m1 =>
      if raw = 0#64 then Q (0#64, ()) m1
      else lkCps S_zero (raw, wcap, ()) (fun () m2 => Q (raw, ()) m2) m1) m

theorem lk_sf_nb_alloc_zero_work_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mal : Spec [i64, i64] [i64]} {S_zero : Spec [i64, i64] []}
    (hMaM : SpecMono S_mal) (hZrM : SpecMono S_zero)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hZero : Γ.Has "lk_sf_nb_zero_bytes" S_zero) :
    ∀ xs m Q X, lkSfNbAllocZeroWorkSpec S_mal S_zero xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_nb_alloc_zero_work.body xs m Q X := by
  dsimp [lk_sf_nb_alloc_zero_work]; rintro ⟨rt, wcap, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_nb_alloc_zero_work_body; dsimp only [lkSfNbAllocZeroWorkSpec] at h
  by_cases hgt : (0#64 : BitVec 64).ult wcap = true
  · rw [ite_eq_left hgt] at h; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hMal hMaM h fun ⟨raw, ⟨⟩⟩ m1 h1 => ?_
      dsimp only at h1 ⊢
      by_cases hr0 : raw = 0#64; · rw [ite_eq_left hr0] at h1; subst hr0; sym => fsteps
      rw [ite_eq_right hr0] at h1; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hZero hZrM h1 fun () _ hq => by sym => fsteps
  · rw [ite_eq_right hgt] at h
    have hgtF : (0#64 : BitVec 64).ult wcap = false := Bool.eq_false_iff.mpr hgt
    sym => fsteps; ftactic =>
      refine wpRoInd_call_m hMal hMaM h fun ⟨raw, ⟨⟩⟩ m1 h1 => ?_
      dsimp only at h1 ⊢
      by_cases hr0 : raw = 0#64; · rw [ite_eq_left hr0] at h1; subst hr0; sym => fsteps
      rw [ite_eq_right hr0] at h1; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hZero hZrM h1 fun () _ hq => by sym => fsteps

/-- Complete CPS contract for `lk_sf_nb_run_bin(rt, wctx, nctx)`: allocates `b0`, `b1`, and zeroed
`work` inside `rt->mh`, invokes `entry->fn_ptr(b0, l0, b1, l1, work, wcap)` via verified `callInd`
under `Ψ`, immediately frees `work`, `b1`, `b0` (`0` leaks on EVERY path!), and builds the compact
`UInt64` literal `Expr` for `rc`! -/
@[expose] def lkSfNbRunBinSpec (ro : RoState) (Ψ : CodeSpecEnv)
    (S_allocCp : Spec [i64, i64, i64] [i64]) (S_allocWork : Spec [i64, i64] [i64])
    (S_free : Spec [i64, i64] []) (S_mkU64 : Spec [i64, i64, i64] [i64]) :
    Spec [i64, i64, i64] [i64] :=
  fun (rt, wctx, nctx, ()) m Q _ =>
    ∃ (trBuf tbl idx b0N b0L b1L wcap : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆
       cell64 (trBuf + 24#64) b0L ⋆ cell64 (trBuf + 32#64) b1L ⋆
       cell64 (trBuf + 40#64) wcap ⋆ R0) m ∧
      lkCps S_allocCp (rt, b0N, trBuf + 24#64, ()) (fun (b0Raw, ()) m1 =>
        if b0Raw = 0#64 then sfPropOomToWctx wctx 15#32 m1 fun m2 => Q (0#64, ()) m2
        else ∃ (b1N : BitVec 64) (R1 : Mem 64 → Prop),
          (cell64 (trBuf + 16#64) b1N ⋆ R1) m1 ∧
          lkCps S_allocCp (rt, b1N, trBuf + 32#64, ()) (fun (b1Raw, ()) m2 =>
            if b1Raw = 0#64 then
              lkCps S_free (rt, b0Raw, ()) (fun () m3 =>
                sfPropOomToWctx wctx 15#32 m3 fun m4 => Q (0#64, ()) m4) m2
            else lkCps S_allocWork (rt, wcap, ()) (fun (workRaw, ()) m3 =>
              if workRaw = 0#64 then
                lkCps S_free (rt, b1Raw, ()) (fun () m4 =>
                lkCps S_free (rt, b0Raw, ()) (fun () m5 =>
                  sfPropOomToWctx wctx 15#32 m5 fun m6 => Q (0#64, ()) m6) m4) m3
              else ∃ (fnPtr : BitVec 64) (Rf : Mem 64 → Prop),
                (cell64 (tbl + idx * 40#64 + 16#64) fnPtr ⋆ Rf) (roLoadMem ro.mem m3) ∧
                Ψ fnPtr qbe3Sig [i64] (b0Raw, b0L, b1Raw, b1L, workRaw, wcap, ()) m3
                  (fun (rc, ()) m4 =>
                    lkCps S_free (rt, workRaw, ()) (fun () m5 =>
                    lkCps S_free (rt, b1Raw, ()) (fun () m6 =>
                    lkCps S_free (rt, b0Raw, ()) (fun () m7 =>
                      ∃ (u64H : BitVec 64) (Ru : Mem 64 → Prop),
                        (cell64 (nctx + 72#64) u64H ⋆ Ru) m7 ∧
                        lkCps S_mkU64 (rt, u64H, rc, ()) (fun (outE, ()) m8 =>
                          if outE = 0#64 then
                            sfPropOomToWctx wctx 15#32 m8 fun m9 => Q (0#64, ()) m9
                          else Q (outE, ()) m8) m7) m6) m5) m4)
                  (fun _ _ _ _ => False)) m2) m1) m

theorem lk_sf_nb_run_bin_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_allocCp : Spec [i64, i64, i64] [i64]} {S_allocWork : Spec [i64, i64] [i64]}
    {S_free : Spec [i64, i64] []} {S_mkU64 : Spec [i64, i64, i64] [i64]}
    (hAcM : SpecMono S_allocCp) (hAwM : SpecMono S_allocWork)
    (hFrM : SpecMono S_free) (hU6M : SpecMono S_mkU64)
    (hAc : Γ.Has "lk_sf_nb_alloc_copy_buf" S_allocCp)
    (hAw : Γ.Has "lk_sf_nb_alloc_zero_work" S_allocWork)
    (hFree : Γ.Has "c0_mheap_free" S_free)
    (hU6 : Γ.Has "lk_sf_nb_mk_u64_expr" S_mkU64) :
    ∀ xs m Q X, lkSfNbRunBinSpec ro Ψ S_allocCp S_allocWork S_free S_mkU64 xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_nb_run_bin.body xs m Q X := by
  dsimp [lk_sf_nb_run_bin]
  rintro ⟨rt, wctx, nctx, ⟨⟩⟩ m Q X ⟨trBuf, tbl, idx, b0N, b0L, b1L, wcap, R0, hm0, hAc0⟩
  unfold Func.wpRoInd lk_sf_nb_run_bin_body
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hAc hAcM hAc0 fun ⟨b0Raw, ⟨⟩⟩ m1 h1 => ?_
  clear hm0; dsimp only at h1 ⊢
  by_cases hb0 : b0Raw = 0#64
  · rw [ite_eq_left hb0] at h1; subst hb0
    dsimp only [sfPropOomToWctx] at h1; simp only [↓reduceIte] at h1
    rcases h1 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
  rw [ite_eq_right hb0] at h1; rcases h1 with ⟨b1N, R1, hm1, hAc1⟩
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hAc hAcM hAc1 fun ⟨b1Raw, ⟨⟩⟩ m2 h2 => ?_
  clear hm1; dsimp only at h2 ⊢
  by_cases hb1 : b1Raw = 0#64
  · rw [ite_eq_left hb1] at h2; subst hb1; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hFree hFrM h2 fun () m3 h3 => ?_
      dsimp only [sfPropOomToWctx] at h3; simp only [↓reduceIte] at h3
      rcases h3 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
  rw [ite_eq_right hb1] at h2; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hAw hAwM h2 fun ⟨workRaw, ⟨⟩⟩ m3 h3 => ?_
  dsimp only at h3 ⊢
  by_cases hw0 : workRaw = 0#64
  · rw [ite_eq_left hw0] at h3; subst hw0; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hFree hFrM h3 fun () m4 h4 => ?_
      sym => fsteps; ftactic =>
      refine wpRoInd_call_m hFree hFrM h4 fun () m5 h5 => ?_
      dsimp only [sfPropOomToWctx] at h5; simp only [↓reduceIte] at h5
      rcases h5 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
  rw [ite_eq_right hw0] at h3; rcases h3 with ⟨fnPtr, Rf, hfnRo, hPsi⟩
  have hfnLoad : loadVal (roLoadMem ro.mem m3) i64 (tbl + idx * 40#64 + 16#64) = some fnPtr :=
    roLoad_cell64 hfnRo
  clear hAc hAw hAcM hAwM
  sym => fsteps; ftactic =>
    refine FC.Head.head_wpRoInd_load rfl hfnLoad ?_
    refine wpRoInd_callInd_m_nb hPsi fun ⟨rc, ⟨⟩⟩ m4 h4 => ?_
    sym => fsteps; ftactic =>
    refine wpRoInd_call_m hFree hFrM h4 fun () m5 h5 => ?_
    sym => fsteps; ftactic =>
    refine wpRoInd_call_m hFree hFrM h5 fun () m6 h6 => ?_
    sym => fsteps; ftactic =>
    refine wpRoInd_call_m hFree hFrM h6 fun () m7 ⟨u64H, Ru, hmu, hU6c⟩ => ?_
    sym => fsteps; ftactic =>
    refine wpRoInd_call_m hU6 hU6M hU6c fun ⟨outE, ⟨⟩⟩ m8 h8 => ?_
    clear hmu; dsimp only at h8 ⊢
    by_cases ho0 : outE = 0#64
    · rw [ite_eq_left ho0] at h8; subst ho0
      dsimp only [sfPropOomToWctx] at h8; simp only [↓reduceIte] at h8
      rcases h8 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
    · rw [ite_eq_right ho0] at h8; sym => fsteps

@[expose] def lkSfNbCbGatesSpec
    (S_std3 : Spec [i64, i64, i64] [i32]) (S_pin : Spec [i64, i64, i64, i64] [i32])
    (S_chkPrf : Spec [i64, i64, i64] [i32]) (S_runBin : Spec [i64, i64, i64] [i64]) :
    Spec [i64, i64, i64] [i64] :=
  fun (rt, wctx, nctx, ()) m Q _ =>
    ∃ (env trBuf proofE : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 wctx env ⋆ cell64 (nctx + 40#64) trBuf ⋆ cell64 (trBuf + 48#64) proofE ⋆ R0) m ∧
      lkCps S_std3 (rt, env, proofE, ()) (fun (stdOk, ()) m1 =>
        if stdOk = 0#32 then Q (0#64, ()) m1
        else ∃ (pins numPins : BitVec 64) (R1 : Mem 64 → Prop),
          (cell64 (nctx + 8#64) pins ⋆ cell64 (nctx + 16#64) numPins ⋆ R1) m1 ∧
          lkCps S_pin (rt, env, pins, numPins, ()) (fun (pinOk, ()) m2 =>
            if pinOk = 0#32 then Q (0#64, ()) m2
            else lkCps S_chkPrf (rt, wctx, nctx, ()) (fun (prfOk, ()) m3 =>
              if prfOk = 0#32 then Q (0#64, ()) m3
              else lkCps S_runBin (rt, wctx, nctx, ()) Q m3) m2) m1) m

theorem lk_sf_nb_cb_gates_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_std3 : Spec [i64, i64, i64] [i32]} {S_pin : Spec [i64, i64, i64, i64] [i32]}
    {S_chkPrf : Spec [i64, i64, i64] [i32]} {S_runBin : Spec [i64, i64, i64] [i64]}
    (hStM : SpecMono S_std3) (hPnM : SpecMono S_pin)
    (hCpM : SpecMono S_chkPrf) (hRbM : SpecMono S_runBin)
    (hStd3 : Γ.Has "lk_sf_check_expr_std3" S_std3)
    (hPin : Γ.Has "lk_sf_verify_env_pinned" S_pin)
    (hChk : Γ.Has "lk_sf_nb_check_proof" S_chkPrf)
    (hRun : Γ.Has "lk_sf_nb_run_bin" S_runBin) :
    ∀ xs m Q X, lkSfNbCbGatesSpec S_std3 S_pin S_chkPrf S_runBin xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_nb_cb_gates.body xs m Q X := by
  dsimp [lk_sf_nb_cb_gates]; rintro ⟨rt, wctx, nctx, ⟨⟩⟩ m Q X ⟨env, trBuf, proofE, R0, hm0, hStd⟩
  unfold Func.wpRoInd lk_sf_nb_cb_gates_body
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hStd3 hStM hStd fun ⟨stdOk, ⟨⟩⟩ m1 h1 => ?_
  clear hm0; dsimp only at h1 ⊢
  by_cases hso : stdOk = 0#32; · rw [ite_eq_left hso] at h1; subst hso; sym => fsteps
  rw [ite_eq_right hso] at h1; rcases h1 with ⟨pins, numPins, R1, hm1, hPn⟩
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hPin hPnM hPn fun ⟨pinOk, ⟨⟩⟩ m2 h2 => ?_
  clear hm1; dsimp only at h2 ⊢
  by_cases hpo : pinOk = 0#32; · rw [ite_eq_left hpo] at h2; subst hpo; sym => fsteps
  rw [ite_eq_right hpo] at h2; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hChk hCpM h2 fun ⟨prfOk, ⟨⟩⟩ m3 h3 => ?_
  dsimp only at h3 ⊢
  by_cases hco : prfOk = 0#32; · rw [ite_eq_left hco] at h3; subst hco; sym => fsteps
  rw [ite_eq_right hco] at h3; sym => fsteps; ftactic =>
  exact wpRoInd_call_m hRun hRbM h3 fun _ _ hq => hq

/-- Complete all-branch CPS contract for `lk_sf_native_bin_cb(rt, wctx, e, cb_ctx)`. -/
@[expose] def lkSfNativeBinCbSpec
    (S_recog : Spec [i64, i64, i64, i64] [i32])
    (S_gates : Spec [i64, i64, i64] [i64]) : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, wctx, e, cbCtx, ()) m Q _ =>
    if rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64 then Q (0#64, ()) m
    else ∃ (env upEnv : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 wctx env ⋆ (if env = 0#64 then emp else cell64 (env + 48#64) upEnv) ⋆ R0) m ∧
      if env = 0#64 ∨ upEnv ≠ 0#64 then Q (0#64, ()) m
      else ∃ (tcSt pins nPins tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv : BitVec 64)
          (Rm : Mem 64 → Prop),
        (lkSfNativeBinCtxMem cbCtx tcSt pins nPins tbl nEnt trBuf singH sbaH zbaH u64H
          mrd fl rsv ⋆ Rm) m ∧
        if tcSt = 0#64 ∨ pins = 0#64 ∨ nPins = 0#64 ∨ tbl = 0#64 ∨ nEnt = 0#64 ∨
            (1024#64 : BitVec 64).ult nEnt = true ∨ trBuf = 0#64 ∨ singH = 0#64 ∨
            sbaH = 0#64 ∨ zbaH = 0#64 ∨ u64H = 0#64 then
          Q (0#64, ()) m
        else lkCps S_recog (e, tbl, nEnt, trBuf, ()) (fun (ok, ()) m1 =>
          if ok = 0#32 then Q (0#64, ()) m1
          else ∃ (singH1 idx shVal : BitVec 64) (Rs1 : Mem 64 → Prop),
            (cell64 (cbCtx + 48#64) singH1 ⋆ cell64 trBuf idx ⋆
             cell64 (singH1 + idx * 8#64) shVal ⋆ Rs1) m1 ∧
            if shVal = 0#64 then Q (0#64, ()) m1
            else lkCps S_gates (rt, wctx, cbCtx, ()) Q m1) m

private theorem lk_sf_native_bin_cb_null_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {rt wctx e cbCtx : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h0 : rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64) (hq : Q (0#64, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_native_bin_cb.body (rt, wctx, e, cbCtx, ()) m Q X := by
  dsimp [lk_sf_native_bin_cb]; unfold Func.wpRoInd lk_sf_native_bin_cb_body
  by_cases hrt : rt = 0#64; · subst hrt; sym => fsteps
  by_cases hw : wctx = 0#64; · subst hw; sym => fsteps
  by_cases hc : cbCtx = 0#64; · subst hc; sym => fsteps
  have he : e = 0#64 := ((h0.resolve_left hrt).resolve_left hw).resolve_left hc; subst he
  sym => fsteps

private theorem lk_sf_native_bin_cb_ctx_bad1_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {rt wctx e cbCtx env tcSt pins nPins tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv : BitVec 64}
    {R0 Rm : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hrt0 : rt ≠ 0#64) (hw0 : wctx ≠ 0#64) (hc0 : cbCtx ≠ 0#64) (he0 : e ≠ 0#64)
    (henv0 : env ≠ 0#64)
    (hm0 : (cell64 wctx env ⋆ cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (hmM : (lkSfNativeBinCtxMem cbCtx tcSt pins nPins tbl nEnt trBuf singH sbaH zbaH u64H
      mrd fl rsv ⋆ Rm) m)
    (hbad : tcSt = 0#64 ∨ pins = 0#64 ∨ nPins = 0#64 ∨ tbl = 0#64 ∨ nEnt = 0#64 ∨
      (1024#64 : BitVec 64).ult nEnt = true)
    (hq : Q (0#64, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_native_bin_cb.body (rt, wctx, e, cbCtx, ()) m Q X := by
  dsimp [lk_sf_native_bin_cb]; unfold Func.wpRoInd lk_sf_native_bin_cb_body
  unfold lkSfNativeBinCtxMem at hmM
  by_cases h1 : tcSt = 0#64; · subst h1; clear hbad; sym => fsteps
  by_cases h2 : pins = 0#64; · subst h2; clear hbad; sym => fsteps
  by_cases h3 : nPins = 0#64; · subst h3; clear hbad; sym => fsteps
  by_cases h4 : tbl = 0#64; · subst h4; clear hbad; sym => fsteps
  by_cases h5 : nEnt = 0#64; · subst h5; clear hbad; sym => fsteps
  have h6 : (1024#64 : BitVec 64).ult nEnt = true :=
    ((((hbad.resolve_left h1).resolve_left h2).resolve_left h3).resolve_left h4).resolve_left h5
  clear hbad; sym => fsteps

private theorem lk_sf_native_bin_cb_ctx_bad2_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {rt wctx e cbCtx env tcSt pins nPins tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv : BitVec 64}
    {R0 Rm : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hrt0 : rt ≠ 0#64) (hw0 : wctx ≠ 0#64) (hc0 : cbCtx ≠ 0#64) (he0 : e ≠ 0#64)
    (henv0 : env ≠ 0#64)
    (h1 : tcSt ≠ 0#64) (h2 : pins ≠ 0#64) (h3 : nPins ≠ 0#64) (h4 : tbl ≠ 0#64)
    (h5 : nEnt ≠ 0#64) (h6F : (1024#64 : BitVec 64).ult nEnt = false)
    (hm0 : (cell64 wctx env ⋆ cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (hmM : (lkSfNativeBinCtxMem cbCtx tcSt pins nPins tbl nEnt trBuf singH sbaH zbaH u64H
      mrd fl rsv ⋆ Rm) m)
    (hbad : trBuf = 0#64 ∨ singH = 0#64 ∨ sbaH = 0#64 ∨ zbaH = 0#64 ∨ u64H = 0#64)
    (hq : Q (0#64, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_native_bin_cb.body (rt, wctx, e, cbCtx, ()) m Q X := by
  dsimp [lk_sf_native_bin_cb]; unfold Func.wpRoInd lk_sf_native_bin_cb_body
  unfold lkSfNativeBinCtxMem at hmM
  by_cases h7 : trBuf = 0#64; · subst h7; clear hbad; sym => fsteps
  by_cases h8 : singH = 0#64; · subst h8; clear hbad; sym => fsteps
  by_cases h9 : sbaH = 0#64; · subst h9; clear hbad; sym => fsteps
  by_cases h10 : zbaH = 0#64; · subst h10; clear hbad; sym => fsteps
  have h11 : u64H = 0#64 :=
    (((hbad.resolve_left h7).resolve_left h8).resolve_left h9).resolve_left h10
  subst h11; clear hbad; sym => fsteps

private theorem lk_sf_native_bin_cb_ctx_bad_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {rt wctx e cbCtx env tcSt pins nPins tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv : BitVec 64}
    {R0 Rm : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hrt0 : rt ≠ 0#64) (hw0 : wctx ≠ 0#64) (hc0 : cbCtx ≠ 0#64) (he0 : e ≠ 0#64)
    (henv0 : env ≠ 0#64)
    (hm0 : (cell64 wctx env ⋆ cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (hmM : (lkSfNativeBinCtxMem cbCtx tcSt pins nPins tbl nEnt trBuf singH sbaH zbaH u64H
      mrd fl rsv ⋆ Rm) m)
    (hbad : tcSt = 0#64 ∨ pins = 0#64 ∨ nPins = 0#64 ∨ tbl = 0#64 ∨ nEnt = 0#64 ∨
      (1024#64 : BitVec 64).ult nEnt = true ∨ trBuf = 0#64 ∨ singH = 0#64 ∨
      sbaH = 0#64 ∨ zbaH = 0#64 ∨ u64H = 0#64)
    (hq : Q (0#64, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_native_bin_cb.body (rt, wctx, e, cbCtx, ()) m Q X := by
  by_cases hb1 : tcSt = 0#64 ∨ pins = 0#64 ∨ nPins = 0#64 ∨ tbl = 0#64 ∨ nEnt = 0#64 ∨
      (1024#64 : BitVec 64).ult nEnt = true
  · exact lk_sf_native_bin_cb_ctx_bad1_wp ro Γ Ψ hrt0 hw0 hc0 he0 henv0 hm0 hmM hb1 hq
  · have ⟨h1, r1⟩ := not_or.mp hb1; have ⟨h2, r2⟩ := not_or.mp r1
    have ⟨h3, r3⟩ := not_or.mp r2; have ⟨h4, r4⟩ := not_or.mp r3
    have ⟨h5, h6⟩ := not_or.mp r4
    have h6F : (1024#64 : BitVec 64).ult nEnt = false := Bool.eq_false_iff.mpr h6
    have hb2 : trBuf = 0#64 ∨ singH = 0#64 ∨ sbaH = 0#64 ∨ zbaH = 0#64 ∨ u64H = 0#64 :=
      (((((hbad.resolve_left h1).resolve_left h2).resolve_left h3).resolve_left h4).resolve_left
        h5).resolve_left h6
    exact lk_sf_native_bin_cb_ctx_bad2_wp ro Γ Ψ hrt0 hw0 hc0 he0 henv0
      h1 h2 h3 h4 h5 h6F hm0 hmM hb2 hq

theorem lk_sf_native_bin_cb_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_recog : Spec [i64, i64, i64, i64] [i32]}
    {S_gates : Spec [i64, i64, i64] [i64]}
    (hRcM : SpecMono S_recog) (hGtM : SpecMono S_gates)
    (hRecog : Γ.Has "lk_sf_nb_recognize_trigger" S_recog)
    (hGates : Γ.Has "lk_sf_nb_cb_gates" S_gates) :
    ∀ xs m Q X, lkSfNativeBinCbSpec S_recog S_gates xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_native_bin_cb.body xs m Q X := by
  rintro ⟨rt, wctx, e, cbCtx, ⟨⟩⟩ m Q X h
  dsimp only [lkSfNativeBinCbSpec] at h
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0] at h; exact lk_sf_native_bin_cb_null_wp ro Γ Ψ h0 h
  rw [ite_eq_right h0] at h
  have ⟨hrt0, h01⟩ := not_or.mp h0; have ⟨hw0, h02⟩ := not_or.mp h01
  have ⟨hc0, he0⟩ := not_or.mp h02
  rcases h with ⟨env, upEnv, R0, hm0, hbr⟩
  by_cases henv : env = 0#64 ∨ upEnv ≠ 0#64
  · rw [ite_eq_left henv] at hbr
    dsimp [lk_sf_native_bin_cb]; unfold Func.wpRoInd lk_sf_native_bin_cb_body
    by_cases hez : env = 0#64
    · subst hez; simp only [↓reduceIte] at hm0; sym => fsteps
    · have hup : upEnv ≠ 0#64 := henv.resolve_left hez
      simp only [hez, ↓reduceIte] at hm0; sym => fsteps
  rw [ite_eq_right henv] at hbr
  have ⟨henv0, hupn⟩ := not_or.mp henv
  have hup0 : upEnv = 0#64 := Classical.not_not.mp hupn; subst hup0
  simp only [henv0, ↓reduceIte] at hm0
  rcases hbr with ⟨tcSt, pins, nPins, tbl, nEnt, trBuf, singH, sbaH, zbaH, u64H, mrd, fl, rsv,
    Rm, hmM, hbr2⟩
  by_cases hmBad : tcSt = 0#64 ∨ pins = 0#64 ∨ nPins = 0#64 ∨ tbl = 0#64 ∨ nEnt = 0#64 ∨
      (1024#64 : BitVec 64).ult nEnt = true ∨ trBuf = 0#64 ∨ singH = 0#64 ∨
      sbaH = 0#64 ∨ zbaH = 0#64 ∨ u64H = 0#64
  · rw [ite_eq_left hmBad] at hbr2
    exact lk_sf_native_bin_cb_ctx_bad_wp ro Γ Ψ hrt0 hw0 hc0 he0 henv0 hm0 hmM hmBad hbr2
  rw [ite_eq_right hmBad] at hbr2
  dsimp [lk_sf_native_bin_cb]; unfold Func.wpRoInd lk_sf_native_bin_cb_body
  unfold lkSfNativeBinCtxMem at hmM
  have ⟨h1, r1⟩ := not_or.mp hmBad; have ⟨h2, r2⟩ := not_or.mp r1
  have ⟨h3, r3⟩ := not_or.mp r2; have ⟨h4, r4⟩ := not_or.mp r3
  have ⟨h5, r5⟩ := not_or.mp r4; have ⟨h6, r6⟩ := not_or.mp r5
  have ⟨h7, r7⟩ := not_or.mp r6; have ⟨h8, r8⟩ := not_or.mp r7
  have ⟨h9, r9⟩ := not_or.mp r8; have ⟨h10, h11⟩ := not_or.mp r9
  have h6F : (1024#64 : BitVec 64).ult nEnt = false := Bool.eq_false_iff.mpr h6
  clear h0 h01 h02 henv hmBad r1 r2 r3 r4 r5 r6 r7 r8 r9
  sym => fsteps_nogrp; ftactic =>
    refine wpRoInd_call_m hRecog hRcM hbr2 fun ⟨ok, ⟨⟩⟩ m1 h1r => ?_
    clear hm0 hmM hRecog hRcM
    dsimp only at h1r ⊢
    by_cases hok : ok = 0#32; · rw [ite_eq_left hok] at h1r; subst hok; sym => fsteps
    rw [ite_eq_right hok] at h1r; rcases h1r with ⟨singH1, idx, shVal, Rs1, hms1, hsh⟩
    by_cases hsv : shVal = 0#64
    · rw [ite_eq_left hsv] at hsh; subst hsv; sym => fsteps
    · rw [ite_eq_right hsv] at hsh; sym => fsteps; ftactic =>
        exact wpRoInd_call_m hGates hGtM hsh fun _ _ hq => hq

/-! ## 3. Exact `MultiHeapInv` Zero-Leak Preservation (`lk_sf_nb_run_bin`) -/

private theorem allocMap_erase_insert_self (live : AllocMap) (p : BitVec 64) (cap : Nat)
    (hnone : live p = none) : (live.insert p cap).erase p = live := by
  funext q
  unfold AllocMap.erase AllocMap.insert
  by_cases hq : q = p
  · subst hq; simp [hnone]
  · simp [hq]

/-- Native binary 6-arg contract parameterized over ANY `bin : VerifiedNativeBin` and ANY disjoint
non-null 8-byte-aligned non-wrapping heap-allocated placements `(p0, p1, p2)` (preserving arbitrary
frame `R` including `MultiHeapInv rt`!). -/
@[expose] def nativeBinRcSpec (bin : VerifiedNativeBin) : Spec qbe3Sig [i64] :=
  fun (p0, l0, p1, l1, p2, l2, ()) m Q _ =>
    ∃ (b0 b1 : ByteArray) (workCap : Nat) (hwp : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1
        (zeroByteArray workCap)) (R : Mem 64 → Prop),
      l0 = BitVec.ofNat 64 b0.size ∧ l1 = BitVec.ofNat 64 b1.size ∧
      l2 = BitVec.ofNat 64 workCap ∧
      p0 ≠ 0#64 ∧ p1 ≠ 0#64 ∧ p2 ≠ 0#64 ∧ p2.toNat % 8 = 0 ∧
      b0.size + b1.size + workCap ≤ qbe3MaxBytes ∧
      workCap ≤ bin.maxWorkCap ∧
      ArenaNoWrap [(p0, b0.data.toList), (p1, b1.data.toList),
                   (p2, (zeroByteArray workCap).data.toList)] ∧
      (bytes p0 b0.data.toList ⋆ bytes p1 b1.data.toList ⋆
       bytes p2 (zeroByteArray workCap).data.toList ⋆ R) m ∧
      ∀ m', (region p0 b0.size ⋆ region p1 b1.size ⋆ region p2 workCap ⋆ R) m' →
        Q ((evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp).toBitVec, ()) m'

/-- **Zero-Leak `MultiHeapInv` Preservation Theorem (`<= std3`):**
For ANY `bin : VerifiedNativeBin` whose `fn_ptr` satisfies `nativeBinRcSpec bin` in `Ψ`, running
`lk_sf_nb_run_bin` with `c0MheapMallocSpec` / `c0MheapFreeSpec`:
1. Allocates fresh `(b0, b1, work)` inside `rt->mh`,
2. Invokes `fn_ptr(b0, l0, b1, l1, work, workCap)` framing `MultiHeapInv rt` untouched,
3. Frees `work`, `b1`, `b0` in LIFO order restoring the **exact initial live `AllocMap` `live`**
   (`0` leaks on BOTH success AND every OOM rollback path!), and
4. Passes exact `rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp` to
   `lk_sf_nb_mk_u64_expr`!
-/
theorem lk_sf_nb_run_bin_preserves_multiHeapInv
    {ro : RoState} {Ψ : CodeSpecEnv} {bin : VerifiedNativeBin}
    {S_allocCp : Spec [i64, i64, i64] [i64]} {S_mkU64 : Spec [i64, i64, i64] [i64]}
    {rt wctx nctx trBuf tbl idx b0N b1N u64H fnPtr : BitVec 64}
    {b0 b1 : ByteArray} {workCap : Nat}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hwLe : workCap ≤ bin.maxWorkCap)
    (hwp : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap))
    {regs : List RegionEntry} {live : AllocMap} {R_caller R_ro : Mem 64 → Prop} {m : Mem 64}
    (hPsi : ∀ xs m0 P, nativeBinRcSpec bin xs m0 P (fun _ _ _ _ => False) →
      Ψ fnPtr qbe3Sig [i64] xs m0 P (fun _ _ _ _ => False))
    (hfnRo : ∀ m', (cell64 (tbl + idx * 40#64 + 16#64) fnPtr ⋆ R_ro) (roLoadMem ro.mem m'))
    (hm0 : (MultiHeapInv rt regs live ⋆
            cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
            cell64 (nctx + 72#64) u64H ⋆
            cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
            cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
            cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
            cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ R_caller) m)
    (hAllocCp : ∀ (sbNat lenSlot : BitVec 64) (bs : ByteArray) (rgs : List RegionEntry)
        (lv : AllocMap) (Rf : Mem 64 → Prop) (m0 : Mem 64) (K : Post [i64]),
      bs.size ≤ qbe3MaxBytes →
      (MultiHeapInv rt rgs lv ⋆ cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆ Rf) m0 →
      (∀ m1, (MultiHeapInv rt rgs lv ⋆ cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆ Rf) m1 →
        K (0#64, ()) m1) →
      (∀ p rgs' cap m1, SameRegionsGeom rgs rgs' →
        p ≠ 0#64 → bs.size ≤ cap → p.toNat + cap < 2 ^ 64 → lv p = none →
        (MultiHeapInv rt rgs' (lv.insert p cap) ⋆ bytes p bs.data.toList ⋆
         region (p + BitVec.ofNat 64 bs.size) (cap - bs.size) ⋆
         cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆ Rf) m1 → K (p, ()) m1) →
      lkCps S_allocCp (rt, sbNat, lenSlot, ()) K m0)
    (Q : Post [i64])
    (hOom : ∀ rgs' m', SameRegionsGeom regs rgs' →
      (MultiHeapInv rt rgs' live ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
       cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ R_caller) m' →
      sfPropOomToWctx wctx 15#32 m' fun m'' => Q (0#64, ()) m'')
    (hOk : ∀ rgs' m', SameRegionsGeom regs rgs' →
      (MultiHeapInv rt rgs' live ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
       cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ R_caller) m' →
      lkCps S_mkU64 (rt, u64H, (evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp).toBitVec, ())
        (fun (outE, ()) m8 =>
          if outE = 0#64 then sfPropOomToWctx wctx 15#32 m8 fun m9 => Q (0#64, ()) m9
          else Q (outE, ()) m8) m') :
    lkSfNbRunBinSpec ro Ψ S_allocCp (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec)
      c0MheapFreeSpec S_mkU64 (rt, wctx, nctx, ()) m Q (fun _ _ _ _ => False) := by
  have hGeomRefl : ∀ r : List RegionEntry, SameRegionsGeom r r :=
    fun _ => ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  have hGeomTrans : ∀ {r1 r2 r3 : List RegionEntry},
      SameRegionsGeom r1 r2 → SameRegionsGeom r2 r3 → SameRegionsGeom r1 r3 := by
    intro r1 r2 r3 ⟨hl1, h1⟩ ⟨hl2, h2⟩
    refine ⟨hl2.trans hl1, fun i hi hi3 => ?_⟩
    have hi2 : i < r2.length := by omega
    have ⟨a1, b1, c1⟩ := h1 i hi hi2; have ⟨a2, b2, c2⟩ := h2 i hi2 hi3
    exact ⟨a2.trans a1, b2.trans b1, c2.trans c1⟩
  have hQbeLt : qbe3MaxBytes < 2 ^ 64 := by decide
  have hwToNat : (BitVec.ofNat 64 workCap).toNat = workCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨trBuf, tbl, idx, b0N, BitVec.ofNat 64 b0.size, BitVec.ofNat 64 b1.size,
    BitVec.ofNat 64 workCap, MultiHeapInv rt regs live ⋆ cell64 (nctx + 72#64) u64H ⋆
      cell64 (trBuf + 16#64) b1N ⋆ R_caller, by framecalc using hm0, ?_⟩
  refine hAllocCp b0N (trBuf + 24#64) b0 regs live _ m _ (by omega)
    (by framecalc using hm0) (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact hOom regs m1 (hGeomRefl regs) (by framecalc using hm1))
    fun p0 rgs1 cap0 m1 hG01 hp0 hle0 hnw0 hlv0 hm1 => ?_
  dsimp only; rw [ite_eq_right hp0]
  refine ⟨b1N, MultiHeapInv rt rgs1 (live.insert p0 cap0) ⋆ bytes p0 b0.data.toList ⋆
    region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆ cell64 (nctx + 40#64) trBuf ⋆
    cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆ cell64 trBuf idx ⋆
    cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
    cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
    cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ R_caller, by framecalc using hm1, ?_⟩
  refine hAllocCp b1N (trBuf + 32#64) b1 rgs1 (live.insert p0 cap0) _ m1 _ (by omega)
    (by framecalc using hm1)
    (fun m2 hm2 => by
      dsimp only; rw [ite_eq_left rfl]
      dsimp only [lkCps, c0MheapFreeSpec]
      have hreg0 : (region p0 cap0 ⋆ (MultiHeapInv rt rgs1 (live.insert p0 cap0) ⋆
          cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
          cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
          cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
          cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
          cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ R_caller)) m2 := by
        have hsp : region p0 cap0 =
            (region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size)) := by
          have h := region_split (a := p0) (n1 := b0.size) (n2 := cap0 - b0.size) (by omega)
          rwa [Nat.add_sub_of_le hle0] at h
        rw [hsp]
        have hb0r : (region p0 b0.size ⋆ (region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
            MultiHeapInv rt rgs1 (live.insert p0 cap0) ⋆ cell64 (nctx + 40#64) trBuf ⋆
            cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆ cell64 trBuf idx ⋆
            cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
            cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
            cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
            cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ R_caller)) m2 :=
          sep_mono (P := bytes p0 b0.data.toList) (P' := region p0 b0.size)
            (fun _ hb => by have h := bytes_to_region hb; simpa [Array.length_toList] using h)
            (by framecalc using hm2)
        framecalc using hb0r
      refine ⟨rgs1, live.insert p0 cap0,
        cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
        cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
        cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
        cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
        cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ R_caller, ?_⟩
      rw [ite_eq_right hp0]
      refine ⟨cap0, by simp [AllocMap.insert], by framecalc using hreg0, fun rgs2 m3 hG12 hm3 => ?_⟩
      rw [allocMap_erase_insert_self live p0 cap0 hlv0] at hm3
      exact hOom rgs2 m3 (hGeomTrans hG01 hG12) (by framecalc using hm3))
    fun p1 rgs2 cap1 m2 hG12 hp1 hle1 hnw1 hlv1 hm2 => ?_
  dsimp only; rw [ite_eq_right hp1]
  -- Now allocate zeroed work buffer via `c0MheapMallocSpec` + `lkSfNbZeroBytesSpec`.
  dsimp only [lkCps, lkSfNbAllocZeroWorkSpec, c0MheapMallocSpec]
  let capReq : BitVec 64 := if (0#64 : BitVec 64).ult (BitVec.ofNat 64 workCap)
    then BitVec.ofNat 64 workCap else 1#64
  have hcapReqLe : workCap ≤ capReq.toNat := by
    dsimp only [capReq]
    by_cases hw0 : (0#64 : BitVec 64).ult (BitVec.ofNat 64 workCap) = true
    · rw [ite_eq_left hw0, hwToNat]; exact Nat.le_refl _
    · rw [ite_eq_right hw0]
      have hz0 : (0#64 : BitVec 64).toNat = 0 := rfl
      simp only [BitVec.ult, hwToNat, hz0, decide_eq_true_eq] at hw0; omega
  refine ⟨rgs2, (live.insert p0 cap0).insert p1 cap1, _, by framecalc using hm2, ?_⟩
  rintro p2 m3 (⟨rfl, _, hm3⟩ | ⟨rgs3, cap2, hG23, hp2, hAl2, hleReq, _, _, _, hnw2, hlv2, hm3⟩)
  · simp only [↓reduceIte]
    -- Free p1 then p0, exact zero-leak rollback!
    have hsp1 : region p1 cap1 =
        (region p1 b1.size ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size)) := by
      have h := region_split (a := p1) (n1 := b1.size) (n2 := cap1 - b1.size) (by omega)
      rwa [Nat.add_sub_of_le hle1] at h
    have hm3' : (MultiHeapInv rt rgs2 ((live.insert p0 cap0).insert p1 cap1) ⋆ region p1 cap1 ⋆
        (bytes p0 b0.data.toList ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
         cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
         cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
         cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
         cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
         cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ R_caller)) m3 := by
      rw [hsp1]
      have hb1r : (region p1 b1.size ⋆ (region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆
          MultiHeapInv rt rgs2 ((live.insert p0 cap0).insert p1 cap1) ⋆
          bytes p0 b0.data.toList ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
          cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
          cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
          cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
          cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
          cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ R_caller)) m3 :=
        sep_mono (P := bytes p1 b1.data.toList) (P' := region p1 b1.size)
          (fun _ hb => by have h := bytes_to_region hb; simpa [Array.length_toList] using h)
          (by framecalc using hm3)
      framecalc using hb1r
    refine ⟨rgs2, (live.insert p0 cap0).insert p1 cap1,
      bytes p0 b0.data.toList ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
      cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
      cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
      cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
      cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
      cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ R_caller, ?_⟩
    rw [ite_eq_right hp1]
    refine ⟨cap1, by simp [AllocMap.insert], hm3', fun rgs3 m4 hG23 hm4 => ?_⟩
    rw [allocMap_erase_insert_self _ p1 cap1 hlv1] at hm4
    have hsp0 : region p0 cap0 =
        (region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size)) := by
      have h := region_split (a := p0) (n1 := b0.size) (n2 := cap0 - b0.size) (by omega)
      rwa [Nat.add_sub_of_le hle0] at h
    have hm4' : (MultiHeapInv rt rgs3 (live.insert p0 cap0) ⋆ region p0 cap0 ⋆
        (cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
         cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
         cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
         cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
         cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ R_caller)) m4 := by
      rw [hsp0]
      have hb0r : (region p0 b0.size ⋆ (region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
          MultiHeapInv rt rgs3 (live.insert p0 cap0) ⋆ cell64 (nctx + 40#64) trBuf ⋆
          cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆ cell64 trBuf idx ⋆
          cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
          cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
          cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
          cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ R_caller)) m4 :=
        sep_mono (P := bytes p0 b0.data.toList) (P' := region p0 b0.size)
          (fun _ hb => by have h := bytes_to_region hb; simpa [Array.length_toList] using h)
          (by framecalc using hm4)
      framecalc using hb0r
    refine ⟨rgs3, live.insert p0 cap0,
      cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
      cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
      cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
      cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
      cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ R_caller, ?_⟩
    rw [ite_eq_right hp0]
    refine ⟨cap0, by simp [AllocMap.insert], hm4', fun rgs4 m5 hG34 hm5 => ?_⟩
    rw [allocMap_erase_insert_self live p0 cap0 hlv0] at hm5
    exact hOom rgs4 m5 (hGeomTrans hG01 (hGeomTrans hG12 (hGeomTrans hG23 hG34)))
      (by framecalc using hm5)
  · rw [ite_eq_right hp2]
    have hle2 : workCap ≤ cap2 := Nat.le_trans hcapReqLe hleReq
    have hsp2 : region p2 cap2 =
        (region p2 workCap ⋆ region (p2 + BitVec.ofNat 64 workCap) (cap2 - workCap)) := by
      have h := region_split (a := p2) (n1 := workCap) (n2 := cap2 - workCap) (by omega)
      rwa [Nat.add_sub_of_le hle2] at h
    dsimp only [lkCps, lkSfNbZeroBytesSpec]
    refine ⟨MultiHeapInv rt rgs3 (((live.insert p0 cap0).insert p1 cap1).insert p2 cap2) ⋆
      region (p2 + BitVec.ofNat 64 workCap) (cap2 - workCap) ⋆
      bytes p0 b0.data.toList ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
      bytes p1 b1.data.toList ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆
      cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
      cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
      cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
      cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
      cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ R_caller,
      by omega, ?_, fun m3z hm3z => ?_⟩
    · rw [hwToNat]; rw [hsp2] at hm3; framecalc using hm3
    · rw [hwToNat] at hm3z
      rw [ite_eq_right hp2]
      refine ⟨fnPtr, R_ro, hfnRo m3z, hPsi _ m3z _ ?_⟩
      -- Apply `nativeBinRcSpec bin`, framing `MultiHeapInv rt` untouched!
      let R_bin :=
        MultiHeapInv rt rgs3 (((live.insert p0 cap0).insert p1 cap1).insert p2 cap2) ⋆
        region (p2 + BitVec.ofNat 64 workCap) (cap2 - workCap) ⋆
        region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
        region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆
        cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
        cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
        cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
        cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
        cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ R_caller
      refine ⟨b0, b1, workCap, hwp, R_bin, rfl, rfl, rfl, hp0, hp1, hp2, by omega, hfit, hwLe,
        ?_, ?_, fun m4 hm4 => ?_⟩
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · change p0.toNat + b0.data.toList.length < 2 ^ 64
          rw [Array.length_toList]; change p0.toNat + b0.size < 2 ^ 64; omega
        · change p1.toNat + b1.data.toList.length < 2 ^ 64
          rw [Array.length_toList]; change p1.toNat + b1.size < 2 ^ 64; omega
        · change p2.toNat + (zeroByteArray workCap).data.toList.length < 2 ^ 64
          rw [zeroByteArray_data_toList, List.length_replicate]; omega
      · rw [zeroByteArray_data_toList]; dsimp only [R_bin]; framecalc using hm3z
      · -- LIFO free: work (`p2`), then `b1` (`p1`), then `b0` (`p0`) => exact `live` restored!
        dsimp only [R_bin] at hm4
        let Rf0 :=
          cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
          cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
          cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
          cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
          cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ R_caller
        let Rf1 := region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆ Rf0
        let Rf2 := region p1 b1.size ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Rf1
        have hm4_2 : (MultiHeapInv rt rgs3 (((live.insert p0 cap0).insert p1 cap1).insert p2 cap2) ⋆
            region p2 cap2 ⋆ Rf2) m4 := by
          rw [hsp2]; dsimp only [Rf2, Rf1, Rf0]; framecalc using hm4
        refine ⟨rgs3, ((live.insert p0 cap0).insert p1 cap1).insert p2 cap2, Rf2, ?_⟩
        rw [ite_eq_right hp2]
        refine ⟨cap2, by simp [AllocMap.insert], hm4_2, fun rgs4 m5 hG34 hm5 => ?_⟩
        rw [allocMap_erase_insert_self _ p2 cap2 hlv2] at hm5
        have hsp1 : region p1 cap1 =
            (region p1 b1.size ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size)) := by
          have h := region_split (a := p1) (n1 := b1.size) (n2 := cap1 - b1.size) (by omega)
          rwa [Nat.add_sub_of_le hle1] at h
        have hm5_1 : (MultiHeapInv rt rgs4 ((live.insert p0 cap0).insert p1 cap1) ⋆
            region p1 cap1 ⋆ Rf1) m5 := by
          rw [hsp1]; dsimp only [Rf2] at hm5; framecalc using hm5
        refine ⟨rgs4, (live.insert p0 cap0).insert p1 cap1, Rf1, ?_⟩
        rw [ite_eq_right hp1]
        refine ⟨cap1, by simp [AllocMap.insert], hm5_1, fun rgs5 m6 hG45 hm6 => ?_⟩
        rw [allocMap_erase_insert_self _ p1 cap1 hlv1] at hm6
        have hsp0 : region p0 cap0 =
            (region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size)) := by
          have h := region_split (a := p0) (n1 := b0.size) (n2 := cap0 - b0.size) (by omega)
          rwa [Nat.add_sub_of_le hle0] at h
        have hm6_0 : (MultiHeapInv rt rgs5 (live.insert p0 cap0) ⋆ region p0 cap0 ⋆ Rf0) m6 := by
          rw [hsp0]; dsimp only [Rf1] at hm6; framecalc using hm6
        refine ⟨rgs5, live.insert p0 cap0, Rf0, ?_⟩
        rw [ite_eq_right hp0]
        refine ⟨cap0, by simp [AllocMap.insert], hm6_0, fun rgs6 m7 hG56 hm7 => ?_⟩
        rw [allocMap_erase_insert_self live p0 cap0 hlv0] at hm7
        have hG06 := hGeomTrans hG01 (hGeomTrans hG12 (hGeomTrans hG23
          (hGeomTrans hG34 (hGeomTrans hG45 hG56))))
        dsimp only [Rf0] at hm7
        exact ⟨u64H, _, by framecalc using hm7, hOk rgs6 m7 hG06 (by framecalc using hm7)⟩

/-! ## 4. Parametric `CodeSpecEnv` & `CodeSpecOk` Over ANY `bins : List VerifiedNativeBin` -/

/-- Parametric indirect-call code-spec binding every registered `bin ∈ bins` at `ro.codeAddr bin.fn`
to `nativeBinRcSpec bin`. Proved ONCE for ANY `bins`! -/
@[expose] def lkSfNativeBinsCodeSpec (ro : RoState) (bins : List VerifiedNativeBin) :
    CodeSpecEnv :=
  fun p as bs xs m Q X =>
    ∃ bin ∈ bins, ∃ (ha : as = qbe3Sig) (hb : bs = [i64]),
      ro.codeAddr bin.fn = some p ∧ nativeBinRcSpec bin (ha ▸ xs) m (hb ▸ Q) X

/-- **Universal Parametric `CodeSpecOk` Theorem (`<= std3`):**
For ANY `bins : List VerifiedNativeBin`, if every `bin ∈ bins` satisfies `T.FnSpecRo h ro bin.fn
(nativeBinRcSpec bin) indBound 0` and `T.CodeAddrOk h ro`, then `T.CodeSpecOk h ro
(lkSfNativeBinsCodeSpec ro bins) indBound 0` holds! -/
theorem codeSpecOk_lkSfNativeBins {T : Target} {h : T.mach.Host} {ro : RoState}
    {bins : List VerifiedNativeBin} {indBound : Nat}
    (hca : T.CodeAddrOk h ro)
    (hbins : ∀ bin ∈ bins, T.FnSpecRo h ro bin.fn (nativeBinRcSpec bin) indBound 0) :
    T.CodeSpecOk h ro (lkSfNativeBinsCodeSpec ro bins) indBound 0 := by
  intro p as bs xs m Q X ⟨bin, hmem, ha, hb, haddr, hsp⟩ s ra R
  subst ha; subst hb
  have hpc : T.mach.ofBits p = T.mach.labelAddr h bin.fn := by
    rw [← hca bin.fn p haddr, T.mach.ofBits_addrBits (T.mach.addrValid_labelAddr h bin.fn)]
  rw [hpc]
  exact hbins bin hmem xs m Q X hsp s ra R

/-- Core unframed 3-buffer contract for `bin : VerifiedNativeBin` (framed into `nativeBinRcSpec`
automatically via `Target.FnSpecRo`'s built-in frame `R`). -/
@[expose] def nativeBinRcSpecCore (bin : VerifiedNativeBin) : Spec qbe3Sig [i64] :=
  fun (p0, l0, p1, l1, p2, l2, ()) m Q _ =>
    ∃ (b0 b1 : ByteArray) (workCap : Nat) (hwp : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1
        (zeroByteArray workCap)),
      l0 = BitVec.ofNat 64 b0.size ∧ l1 = BitVec.ofNat 64 b1.size ∧
      l2 = BitVec.ofNat 64 workCap ∧
      p0 ≠ 0#64 ∧ p1 ≠ 0#64 ∧ p2 ≠ 0#64 ∧ p2.toNat % 8 = 0 ∧
      b0.size + b1.size + workCap ≤ qbe3MaxBytes ∧
      workCap ≤ bin.maxWorkCap ∧
      ArenaNoWrap [(p0, b0.data.toList), (p1, b1.data.toList),
                   (p2, (zeroByteArray workCap).data.toList)] ∧
      (bytes p0 b0.data.toList ⋆ bytes p1 b1.data.toList ⋆
       bytes p2 (zeroByteArray workCap).data.toList) m ∧
      ∀ m', (region p0 b0.size ⋆ region p1 b1.size ⋆ region p2 workCap) m' →
        Q ((evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp).toBitVec, ()) m'

/-- Lift `T.FnSpecRo h ro bin.fn (nativeBinRcSpecCore bin)` to full caller-framed
`T.FnSpecRo h ro bin.fn (nativeBinRcSpec bin)` using `Target.FnSpecRo`'s built-in frame `R`. -/
theorem fnSpecRo_nativeBinRcSpec_of_core {T : Target} {h : T.mach.Host} {ro : RoState}
    {bin : VerifiedNativeBin} {n nX : Nat}
    (hf : T.FnSpecRo h ro bin.fn (nativeBinRcSpecCore bin) n nX) :
    T.FnSpecRo h ro bin.fn (nativeBinRcSpec bin) n nX := by
  rintro ⟨p0, l0, p1, l1, p2, l2, ⟨⟩⟩ m Q X
    ⟨b0, b1, workCap, hwp, R, rfl, rfl, rfl, hp0, hp1, hp2, hal2, hfit, hwLe, hnw, hm, hQ⟩
    s ra R_out hargs hra hsp hmem
  have hmS : ((bytes p0 b0.data.toList ⋆ bytes p1 b1.data.toList ⋆
      bytes p2 (zeroByteArray workCap).data.toList) ⋆ R) m := by framecalc using hm
  rcases sep_iff.mp hmS with ⟨mA, mR, rfl, hdisj, hmA, hmR⟩
  have hmem' : (Eq mA ⋆ T.Entry (T.mach.getGpr s T.frame.sp) ra n ⋆
      (Eq ro.mem ⋆ (Eq mR ⋆ R_out))) (T.mach.mem s) := by
    have hEq : Eq (mA.union mR) = (Eq mA ⋆ Eq mR) := by
      funext x; apply propext; rw [sep_iff]
      exact ⟨fun hx => ⟨mA, mR, hx, hdisj, rfl, rfl⟩,
        fun ⟨_, _, hu, _, h1, h2⟩ => h1 ▸ h2 ▸ hu⟩
    rw [hEq] at hmem; framecalc using hmem
  have hev := hf (p0, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size,
      p2, BitVec.ofNat 64 workCap, ()) mA
    (fun r mA' => r = ((evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp).toBitVec, ()) ∧
      (region p0 b0.size ⋆ region p1 b1.size ⋆ region p2 workCap) mA')
    (fun _ _ _ _ => False)
    ⟨b0, b1, workCap, hwp, rfl, rfl, rfl, hp0, hp1, hp2, hal2, hfit, hwLe, hnw, hmA,
      fun mA' hreg => ⟨rfl, hreg⟩⟩
    s ra (Eq mR ⋆ R_out) hargs hra hsp hmem'
  refine eventually_weaken _ _ _ _ ?_ hev
  rintro st (⟨hpc, rets, mA', ⟨rfl, hreg⟩, hrets, hrest, hmm⟩ | ⟨_, _, _, _, hF, _⟩)
  · have hsep_all : ((Eq mA' ⋆ Eq mR) ⋆ (T.Exit (T.mach.getGpr s T.frame.sp) n ⋆
        (Eq ro.mem ⋆ R_out))) (T.mach.mem (T.mach.data st)) := by framecalc using hmm
    rcases sep_iff.mp hsep_all with ⟨mFull, _, hU, hD, hFull, hTail⟩
    rcases sep_iff.mp hFull with ⟨mA'', mR'', hFullU, hFullD, hEqA, hEqR⟩
    change mA' = mA'' at hEqA; change mR = mR'' at hEqR; subst hEqA; subst hEqR
    have hmFullReg : (region p0 b0.size ⋆ region p1 b1.size ⋆ region p2 workCap ⋆ R) mFull := by
      have h1 : ((region p0 b0.size ⋆ region p1 b1.size ⋆ region p2 workCap) ⋆ R) mFull :=
        sep_iff.mpr ⟨mA', mR, hFullU, hFullD, hreg, hmR⟩
      framecalc using h1
    refine Or.inl ⟨hpc, _, mFull, hQ mFull hmFullReg, hrets, hrest, ?_⟩
    have hmOut : (Eq mFull ⋆ (T.Exit (T.mach.getGpr s T.frame.sp) n ⋆
        (Eq ro.mem ⋆ R_out))) (T.mach.mem (T.mach.data st)) :=
      sep_iff.mpr ⟨mFull, _, hU, hD, rfl, hTail⟩
    framecalc using hmOut
  · exact False.elim hF

private theorem mem_storeMem_iff {m : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    (hok : (m.loadInt a t.bytes).isSome = true) (k : BitVec 64) :
    k ∈ storeMem m t a v ↔ k ∈ m := by
  dsimp only [storeMem]
  rw [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  constructor
  · rintro (hm | hAt)
    · exact hm
    · rw [mem_At_iff] at hAt
      rcases hAt with ⟨i, hi, rfl⟩
      rw [Int.toBytes_length] at hi
      cases hl : m.loadInt a t.bytes with
      | none => rw [hl] at hok; cases hok
      | some _ =>
        rw [mem_loadInt_def] at hl
        cases hlb : m.loadBytes a t.bytes with
        | none => rw [hlb] at hl; cases hl
        | some bs =>
          rw [mem_loadBytes_def] at hlb
          have hmem_get : (m.get? (a + BitVec.ofNat 64 i)).isSome = true := by
            have hrec : ∀ (xs : List Nat) (r : List UInt8),
                (xs.map fun j => m.get? (a + BitVec.ofNat 64 j)).mapM id = some r →
                ∀ x ∈ xs, (m.get? (a + BitVec.ofNat 64 x)).isSome = true := by
              intro xs
              induction xs with
              | nil => intro _ _ _ hx; cases hx
              | cons x xs ih =>
                intro r hr y hy
                simp only [List.map_cons, List.mapM_cons, id_eq, Option.bind_eq_bind] at hr
                cases hg : m.get? (a + BitVec.ofNat 64 x) with
                | none => rw [hg] at hr; simp at hr
                | some b =>
                  rw [hg] at hr; simp only [Option.bind_some] at hr
                  cases htl : (xs.map fun j => m.get? (a + BitVec.ofNat 64 j)).mapM id with
                  | none => rw [htl] at hr; simp at hr
                  | some tl =>
                    rcases List.mem_cons.mp hy with rfl | hy'
                    · rw [hg]; rfl
                    · exact ih tl htl y hy'
            exact hrec (List.range t.bytes) bs hlb i (List.mem_range.mpr hi)
          rwa [ExtHashMap.mem_iff_isSome_getElem?, ← ExtHashMap.get?_eq_getElem?]
  · exact Or.inl

private theorem interpFlat_mem_dom_eq {M : Module} :
    ∀ (fuel : Nat) {rs : List Ty} (ls : List (GroupFrame rs))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (m m' : Mem 64) (rets : Tup Val rs),
      interpFlat M fuel ls vs tf m = .ok rets m' →
      ∀ k, k ∈ m' ↔ k ∈ m
  | 0, _, _, _, _, _, _, _, h => by cases h
  | fuel + 1, _, ls, vs, tf, m, m', rets, h => by
    cases tf with
    | let_ op k =>
      dsimp only [interpFlat] at h
      cases hop : evalOp vs op with
      | none => rw [hop] at h; cases h
      | some r => rw [hop] at h; exact interpFlat_mem_dom_eq fuel ls (pushTup r vs) k m m' rets h
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ | stackalloc _ _ _ _ _ | hlt => cases h
    | exit _ args =>
      dsimp only [interpFlat] at h; cases ha : evalArgs vs args <;> rw [ha] at h <;> cases h
    | load t a k =>
      dsimp only [interpFlat] at h
      cases ha : evalArg vs a with
      | none => rw [ha] at h; cases h
      | some av =>
        rw [ha] at h; dsimp only at h
        cases hl : loadVal m t av with
        | none => rw [hl] at h; cases h
        | some v => rw [hl] at h; exact interpFlat_mem_dom_eq fuel ls (⟨t, v⟩ :: vs) k m m' rets h
    | store v a k =>
      dsimp only [interpFlat] at h
      cases hv : evalArg vs v with
      | none => rw [hv] at h; cases h
      | some vv =>
        cases ha : evalArg vs a with
        | none => rw [hv, ha] at h; cases h
        | some av =>
          rw [hv, ha] at h; dsimp only at h
          cases hl : m.loadInt av _ with
          | none => rw [hl] at h; cases h
          | some _ =>
            rw [hl] at h
            intro addr
            have h1 := interpFlat_mem_dom_eq fuel ls vs k (storeMem m _ av vv) m' rets h addr
            have h2 := mem_storeMem_iff (t := _) (a := av) (v := vv) (by rw [hl]; rfl) addr
            exact h1.trans h2
    | call f bs args k =>
      dsimp only [interpFlat] at h
      cases ha : evalArgs vs args with
      | none => rw [ha] at h; cases h
      | some vargs =>
        rw [ha] at h; dsimp only at h
        cases hl : lookupFn M f _ bs with
        | none => rw [hl] at h; cases h
        | some calleeBody =>
          rw [hl] at h; dsimp only at h
          cases hc : interpFlat M fuel [] (pushTup vargs []) (reifyFunc calleeBody) m with
          | outOfFuel | ub | exit _ _ _ => rw [hc] at h; cases h
          | ok rc m1 =>
            rw [hc] at h; intro addr
            exact (interpFlat_mem_dom_eq fuel ls (pushTup rc vs) k m1 m' rets h addr).trans
              (interpFlat_mem_dom_eq fuel [] (pushTup vargs [])
                (reifyFunc calleeBody) m m1 rc hc addr)
    | callTable tbl bs idx args k =>
      dsimp only [interpFlat] at h
      cases hi : evalArg vs idx with
      | none => rw [hi] at h; cases h
      | some vidx =>
        cases ha : evalArgs vs args with
        | none => rw [hi, ha] at h; cases h
        | some vargs =>
          rw [hi, ha] at h; dsimp only at h
          cases ht : tbl.targets[vidx.toNat]? with
          | none => rw [ht] at h; cases h
          | some f =>
            rw [ht] at h; dsimp only at h
            cases hl : lookupFn M f _ bs with
            | none => rw [hl] at h; cases h
            | some calleeBody =>
              rw [hl] at h; dsimp only at h
              cases hc : interpFlat M fuel [] (pushTup vargs []) (reifyFunc calleeBody) m with
              | outOfFuel | ub | exit _ _ _ => rw [hc] at h; cases h
              | ok rc m1 =>
                rw [hc] at h; intro addr
                exact (interpFlat_mem_dom_eq fuel ls (pushTup rc vs) k m1 m' rets h addr).trans
                  (interpFlat_mem_dom_eq fuel [] (pushTup vargs [])
                    (reifyFunc calleeBody) m m1 rc hc addr)
    | jnz c t e =>
      dsimp only [interpFlat] at h
      cases hc : evalArg vs c with
      | none => rw [hc] at h; cases h
      | some b =>
        rw [hc] at h
        cases b
        · exact interpFlat_mem_dom_eq fuel ls vs e m m' rets h
        · exact interpFlat_mem_dom_eq fuel ls vs t m m' rets h
    | jump j args =>
      dsimp only [interpFlat] at h
      cases ha : evalArgs vs args with
      | none => rw [ha] at h; cases h
      | some vargs =>
        rw [ha] at h; dsimp only at h
        cases hl : lookupLabel ls j with
        | none => rw [hl] at h; cases h
        | some entry =>
          rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
          rw [hl] at h; dsimp only at h
          cases hd : listTyDecEq ts' _ with
          | isFalse _ => rw [hd] at h; cases h
          | isTrue hts =>
            rw [hd] at h; dsimp only at h
            exact interpFlat_mem_dom_eq fuel ls_tgt (pushTup (hts ▸ vargs) vs_tgt) b m m' rets h
    | ret vs' =>
      dsimp only [interpFlat] at h
      cases ha : evalArgs vs vs' with
      | none => rw [ha] at h; cases h
      | some _ => rw [ha] at h; cases h; intro _; exact Iff.rfl
    | group bodies k =>
      dsimp only [interpFlat] at h
      exact interpFlat_mem_dom_eq fuel (GroupFrame.ofTBlocks bodies vs :: ls) vs k m m' rets h

private theorem loadBytes_getElem?_eq {m : Mem 64} {a : BitVec 64} {n : Nat} {bs : List UInt8}
    (h : m.loadBytes a n = some bs) :
    ∃ hlen : bs.length = n,
      ∀ i (hi : i < n), m[a + BitVec.ofNat 64 i]? = some (bs[i]'(hlen.symm ▸ hi)) := by
  rw [mem_loadBytes_def] at h
  have hrec : ∀ (xs : List Nat) (r : List UInt8),
      (xs.map fun j => m.get? (a + BitVec.ofNat 64 j)).mapM id = some r →
      ∃ hlen : r.length = xs.length,
        ∀ k (hk : k < xs.length),
          m[a + BitVec.ofNat 64 (xs[k]'hk)]? = some (r[k]'(hlen.symm ▸ hk)) := by
    intro xs
    induction xs with
    | nil => intro r hr; cases hr; exact ⟨rfl, fun _ hk => nomatch hk⟩
    | cons x xs ih =>
      intro r hr
      simp only [List.map_cons, List.mapM_cons, id_eq, Option.bind_eq_bind] at hr
      cases hg : m.get? (a + BitVec.ofNat 64 x) with
      | none => rw [hg] at hr; simp at hr
      | some b =>
        rw [hg] at hr; simp only [Option.bind_some] at hr
        cases htl : (xs.map fun j => m.get? (a + BitVec.ofNat 64 j)).mapM id with
        | none => rw [htl] at hr; simp at hr
        | some tl =>
          rw [htl] at hr; cases hr
          obtain ⟨hlen, hget⟩ := ih tl htl
          refine ⟨by simp [hlen], fun k hk => ?_⟩
          cases k with
          | zero => simpa [← ExtHashMap.get?_eq_getElem?] using hg
          | succ k' => exact hget k' (Nat.lt_of_succ_lt_succ hk)
  obtain ⟨hlen, hget⟩ := hrec (List.range n) bs h
  rw [List.length_range] at hlen
  refine ⟨hlen, fun i hi => ?_⟩
  have h1 := hget i (by rw [List.length_range]; exact hi)
  simpa [List.getElem_range] using h1

private theorem mem_at_same_dom_disj {p0 p1 : BitVec 64} {a0 b0 a1 b1 : List UInt8}
    (hlen0 : a0.length = b0.length) (hlen1 : a1.length = b1.length)
    (hd : (a0.At p0).inter (a1.At p1) = ∅) :
    (b0.At p0).inter (b1.At p1) = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hd ⊢
  intro k hk
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, mem_At_iff, mem_At_iff] at hk
  rcases hk with ⟨⟨i, hi, rfl⟩, ⟨j, hj, hij⟩⟩
  refine hd (p0 + BitVec.ofNat 64 i) ?_
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, mem_At_iff, mem_At_iff]
  exact ⟨⟨i, by omega, rfl⟩, ⟨j, by omega, hij⟩⟩

private theorem at_getElem?_eq_of_lt {p : BitVec 64} {ys : List UInt8} (hfit : ys.length ≤ 2 ^ 64)
    (j : Nat) (hj : j < ys.length) :
    (ys.At p)[p + BitVec.ofNat 64 j]? = some (ys[j]'hj) := by
  have h := get?_At_idx ys p j (by omega) hfit
  rw [get?_eq_getElem?, List.getElem?_eq_getElem hj] at h
  exact h

private theorem regions3_of_dom_eq {p0 p1 p2 : BitVec 64} {a0 a1 a2 b0 b1 b2 : List UInt8}
    {m m' : Mem 64}
    (hfit0 : a0.length ≤ 2 ^ 64) (hfit1 : a1.length ≤ 2 ^ 64) (hfit2 : a2.length ≤ 2 ^ 64)
    (hm : (bytes p0 a0 ⋆ bytes p1 a1 ⋆ bytes p2 a2) m)
    (hdom : ∀ k, k ∈ m' ↔ k ∈ m)
    (hl0 : m'.loadBytes p0 a0.length = some b0)
    (hl1 : m'.loadBytes p1 a1.length = some b1)
    (hl2 : m'.loadBytes p2 a2.length = some b2) :
    (region p0 a0.length ⋆ region p1 a1.length ⋆ region p2 a2.length) m' := by
  have hmAssoc : (bytes p0 a0 ⋆ (bytes p1 a1 ⋆ bytes p2 a2)) m :=
    sep_cast hm (sep_assoc _ _ _)
  rcases sep_iff.mp hmAssoc with ⟨m0, m12, rfl, hd0_12, hm0Eq, hm12⟩
  rcases sep_iff.mp hm12 with ⟨m1, m2, rfl, hd12, hm1Eq, hm2Eq⟩
  dsimp only [bytes] at hm0Eq hm1Eq hm2Eq
  have h0e : a0.At p0 = m0 := hm0Eq
  have h1e : a1.At p1 = m1 := hm1Eq
  have h2e : a2.At p2 = m2 := hm2Eq
  subst h0e; subst h1e; subst h2e
  obtain ⟨hb0Len, hb0Get⟩ := loadBytes_getElem?_eq hl0
  obtain ⟨hb1Len, hb1Get⟩ := loadBytes_getElem?_eq hl1
  obtain ⟨hb2Len, hb2Get⟩ := loadBytes_getElem?_eq hl2
  have hd01 : (a0.At p0).inter (a1.At p1) = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hd0_12 ⊢
    intro k hk; rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
    refine hd0_12 k ?_
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff]
    exact ⟨hk.1, Or.inl hk.2⟩
  have hd02 : (a0.At p0).inter (a2.At p2) = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hd0_12 ⊢
    intro k hk; rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
    refine hd0_12 k ?_
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff]
    exact ⟨hk.1, Or.inr hk.2⟩
  have hbd12 : (b1.At p1).inter (b2.At p2) = ∅ :=
    mem_at_same_dom_disj hb1Len.symm hb2Len.symm hd12
  have hbd01 : (b0.At p0).inter (b1.At p1) = ∅ :=
    mem_at_same_dom_disj hb0Len.symm hb1Len.symm hd01
  have hbd02 : (b0.At p0).inter (b2.At p2) = ∅ :=
    mem_at_same_dom_disj hb0Len.symm hb2Len.symm hd02
  have hbd0_12 : (b0.At p0).inter ((b1.At p1).union (b2.At p2)) = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem]
    intro k hk
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff] at hk
    rcases hk with ⟨h0, h1 | h2⟩
    · exact ExtHashMap.eq_empty_iff_forall_not_mem.mp hbd01 k
        (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h0, h1⟩)
    · exact ExtHashMap.eq_empty_iff_forall_not_mem.mp hbd02 k
        (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h0, h2⟩)
  have hm'Eq : m' = (b0.At p0).union ((b1.At p1).union (b2.At p2)) := by
    apply ExtHashMap.ext_getElem?
    intro k
    have hAtEq : ∀ {p : BitVec 64} {xs : List UInt8}, xs.length ≤ 2 ^ 64 →
        (∀ i (hi : i < xs.length), m'[p + BitVec.ofNat 64 i]? = some (xs[i]'hi)) →
        k ∈ xs.At p → (xs.At p)[k]? = m'[k]? := by
      intro p xs hfl hget hmem
      obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hmem
      rw [at_getElem?_eq_of_lt hfl i hi, hget i hi]
    simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    by_cases h2 : k ∈ b2.At p2
    · have hg2 := hAtEq (by omega) (fun i hi => by
        simpa [hb2Len] using hb2Get i (by omega)) h2
      have hsome2 : ((b2.At p2)[k]?).isSome = true :=
        ExtHashMap.mem_iff_isSome_getElem?.mp h2
      cases hv : (b2.At p2)[k]? with
      | none => rw [hv] at hsome2; cases hsome2
      | some v =>
        rw [hv] at hg2; simp only [Option.some_or]
        exact hg2.symm
    · have hnone2 : (b2.At p2)[k]? = none := ExtHashMap.getElem?_eq_none h2
      rw [hnone2, Option.none_or]
      by_cases h1 : k ∈ b1.At p1
      · have hg1 := hAtEq (by omega) (fun i hi => by
          simpa [hb1Len] using hb1Get i (by omega)) h1
        have hsome1 : ((b1.At p1)[k]?).isSome = true :=
          ExtHashMap.mem_iff_isSome_getElem?.mp h1
        cases hv : (b1.At p1)[k]? with
        | none => rw [hv] at hsome1; cases hsome1
        | some v =>
          rw [hv] at hg1; simp only [Option.some_or]
          exact hg1.symm
      · have hnone1 : (b1.At p1)[k]? = none := ExtHashMap.getElem?_eq_none h1
        rw [hnone1, Option.none_or]
        by_cases h0 : k ∈ b0.At p0
        · exact (hAtEq (by omega) (fun i hi => by
            simpa [hb0Len] using hb0Get i (by omega)) h0).symm
        · have hnone0 : (b0.At p0)[k]? = none := ExtHashMap.getElem?_eq_none h0
          rw [hnone0]
          apply ExtHashMap.getElem?_eq_none
          intro hkm'
          have hkm := (hdom k).mp hkm'
          simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hkm
          rcases hkm with ha0 | ha1 | ha2
          · exact h0 ((mem_At_iff _ _ _).mpr (by
              obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp ha0; exact ⟨i, by omega, rfl⟩))
          · exact h1 ((mem_At_iff _ _ _).mpr (by
              obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp ha1; exact ⟨i, by omega, rfl⟩))
          · exact h2 ((mem_At_iff _ _ _).mpr (by
              obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp ha2; exact ⟨i, by omega, rfl⟩))
  rw [hm'Eq]
  have hR1 : (region p0 a0.length ⋆ (region p1 a1.length ⋆ region p2 a2.length))
      ((b0.At p0).union ((b1.At p1).union (b2.At p2))) :=
    sep_iff.mpr ⟨b0.At p0, (b1.At p1).union (b2.At p2), rfl, hbd0_12,
      ⟨b0, hb0Len, rfl⟩, sep_iff.mpr ⟨b1.At p1, b2.At p2, rfl, hbd12,
        ⟨b1, hb1Len, rfl⟩, ⟨b2, hb2Len, rfl⟩⟩⟩
  exact sep_cast hR1 (sep_assoc _ _ _).symm

private theorem fn_eq_of_mem_nodup : ∀ {fns : List Fn}, (fns.map Fn.name).Nodup →
    ∀ {f g : Fn}, f ∈ fns → g ∈ fns → f.name = g.name → f = g
  | [], _, _, _, hf, _, _ => nomatch hf
  | _ :: _, hnd, f, g, hf, hg, hnm => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hf with rfl | hf' <;> rcases List.mem_cons.mp hg with rfl | hg'
    · rfl
    · exact absurd (hnm ▸ List.mem_map_of_mem hg') hnd.1
    · exact absurd (hnm.symm ▸ List.mem_map_of_mem hf') hnd.1
    · exact fn_eq_of_mem_nodup hnd.2 hf' hg' hnm

private theorem loadBytes_isSome_of_forall_mem {m' : Mem 64} {p : BitVec 64} {n : Nat}
    (hmem : ∀ i, i < n → p + BitVec.ofNat 64 i ∈ m') :
    ∃ bs : List UInt8, m'.loadBytes p n = some bs := by
  rw [mem_loadBytes_def]
  have hrec : ∀ xs : List Nat, (∀ x ∈ xs, p + BitVec.ofNat 64 x ∈ m') →
      ∃ bs : List UInt8, (xs.map fun j => m'.get? (p + BitVec.ofNat 64 j)).mapM id = some bs := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons x xs ih =>
      intro hxs
      have hx : p + BitVec.ofNat 64 x ∈ m' := hxs x List.mem_cons_self
      have hsome : (m'.get? (p + BitVec.ofNat 64 x)).isSome = true := by
        rw [ExtHashMap.get?_eq_getElem?]; exact ExtHashMap.mem_iff_isSome_getElem?.mp hx
      cases hg : m'.get? (p + BitVec.ofNat 64 x) with
      | none => rw [hg] at hsome; cases hsome
      | some b =>
        obtain ⟨tl, htl⟩ := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        refine ⟨b :: tl, ?_⟩
        simp only [List.map_cons, List.mapM_cons, id_eq, Option.bind_eq_bind, hg, htl,
          Option.bind_some]; rfl
  exact hrec (List.range n) (fun i hi => hmem i (List.mem_range.mp hi))

private theorem loadBytes_isSome_of_bytes_sep {m m' : Mem 64} {p : BitVec 64} {xs : List UInt8}
    {R : Mem 64 → Prop} (hm : (bytes p xs ⋆ R) m) (hdom : ∀ k, k ∈ m' ↔ k ∈ m) :
    ∃ bs : List UInt8, m'.loadBytes p xs.length = some bs := by
  refine loadBytes_isSome_of_forall_mem fun i hi => (hdom _).mpr ?_
  rcases sep_iff.mp hm with ⟨m0, mR, rfl, _, hm0, _⟩
  dsimp only [bytes] at hm0; subst hm0
  rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  exact Or.inl ((mem_At_iff _ _ _).mpr ⟨i, hi, rfl⟩)

private theorem qbe3P0_ne_zero : qbe3P0 ≠ 0#64 := by
  decide

private theorem qbe3P1_ne_zero {b0 b1 : ByteArray} {workCap : Nat}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes) : qbe3P1 b0 ≠ 0#64 := by
  intro hz
  have htn := congrArg BitVec.toNat hz
  dsimp only [qbe3P1, arenaStride, qbe3BaseAddr, qbe3MaxBytes] at htn hfit ⊢
  rw [BitVec.toNat_ofNat] at htn
  have hmod : (0x1000000000 + (b0.size / 4096 + 1) * 4096) % 2 ^ 64 =
      0x1000000000 + (b0.size / 4096 + 1) * 4096 := Nat.mod_eq_of_lt (by omega)
  rw [hmod] at htn; simp at htn

private theorem qbe3P2_ne_zero {b0 b1 : ByteArray} {workCap : Nat}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes) : qbe3P2 b0 b1 ≠ 0#64 := by
  intro hz
  have htn := congrArg BitVec.toNat hz
  dsimp only [qbe3P2, arenaStride, qbe3BaseAddr, qbe3MaxBytes] at htn hfit ⊢
  rw [BitVec.toNat_ofNat] at htn
  have hmod : (0x1000000000 + (b0.size / 4096 + 1) * 4096 + (b1.size / 4096 + 1) * 4096) %
      2 ^ 64 = 0x1000000000 + (b0.size / 4096 + 1) * 4096 + (b1.size / 4096 + 1) * 4096 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hmod] at htn; simp at htn

private theorem qbe3P2_mod8 {b0 b1 : ByteArray} {workCap : Nat}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes) : (qbe3P2 b0 b1).toNat % 8 = 0 := by
  dsimp only [qbe3P2, arenaStride, qbe3BaseAddr, qbe3MaxBytes] at hfit ⊢
  rw [BitVec.toNat_ofNat]
  have hmod : (0x1000000000 + (b0.size / 4096 + 1) * 4096 + (b1.size / 4096 + 1) * 4096) %
      2 ^ 64 = 0x1000000000 + (b0.size / 4096 + 1) * 4096 + (b1.size / 4096 + 1) * 4096 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hmod]; omega

/-- Non-vacuous, `rc`-only, non-null 8-byte-aligned placement-polymorphic return-code
specification for `bin : VerifiedNativeBin` (existential over ANY sound `ModuleOk Γ bin.unit.mod`
— such as `Env.orRun bin.unit.env bin.unit.mod` — so internal pointer-bearing `b2'` is NOT pinned
and 8-byte alignment of `work_ptr` matches `c0MheapMallocSpec`!). -/
@[expose] def NativeBinAlignedSlabIndep (bin : VerifiedNativeBin) (b0 b1 : ByteArray)
    (workCap : Nat) (rc : UInt64) : Prop :=
  b0.size + b1.size + workCap ≤ qbe3MaxBytes ∧
  ∃ (Γ : Env) (body : Func qbe3Sig [i64]),
    ModuleOk Γ bin.unit.mod ∧
    (⟨bin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bin.unit.mod.fns ∧
    ∀ (p0 p1 p2 : BitVec 64) (m : Mem 64),
      p0 ≠ 0#64 → p1 ≠ 0#64 → p2 ≠ 0#64 → p2.toNat % 8 = 0 →
      ArenaNoWrap [(p0, b0.data.toList), (p1, b1.data.toList),
                   (p2, (zeroByteArray workCap).data.toList)] →
      (bytes p0 b0.data.toList ⋆ bytes p1 b1.data.toList ⋆
       bytes p2 (zeroByteArray workCap).data.toList) m →
      Func.wp Γ body
        (p0, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size,
         p2, BitVec.ofNat 64 workCap, ()) m
        (fun rets _ => rets.1 = rc.toBitVec)
        (fun _ _ _ _ => False)

/-- Bridge from `SingleFile/NativeBinSpec.NativeBinSlabIndep` into `NativeBinAlignedSlabIndep`. -/
theorem NativeBinAlignedSlabIndep.of_specSlabIndep {stackBound : Nat} {bin : VerifiedNativeBin}
    {b0 b1 : ByteArray} {workCap : Nat} {rc : UInt64}
    (h : SingleFile.NativeBinSpec.NativeBinSlabIndep (bin.toSpecBin stackBound) b0 b1 workCap rc) :
    NativeBinAlignedSlabIndep bin b0 b1 workCap rc := by
  rcases h with ⟨hfit, body, hmem, hall⟩
  refine ⟨hfit, bin.unit.env, body, bin.unit.modOk, hmem, ?_⟩
  intro p0 p1 p2 m _ _ _ _ hnw hm
  have hnwIn : ArenaNoWrap [(p0, b0.data.toList), (p1, b1.data.toList)] := by
    intro x hx; apply hnw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hnwScr : ArenaNoWrap [(p2, List.replicate workCap 0)] := by
    intro x hx; simp only [List.mem_singleton] at hx; subst hx
    rw [← zeroByteArray_data_toList workCap]; exact hnw _ (by simp)
  have hmSplit : (arenaMem [(p0, b0.data.toList), (p1, b1.data.toList)] ⋆
      arenaMem [(p2, List.replicate workCap 0)]) m := by
    simp only [arenaMem, sep_emp, ← zeroByteArray_data_toList workCap]
    dsimp only [bytes] at hm
    exact hm
  exact hall p0 p1 p2 m hnwIn hnwScr hmSplit

/-- Any `NativeBinAlignedSlabIndep` witness pins `evalNativeBinRc ... hwp = rc`! -/
theorem evalNativeBinRc_eq_of_alignedSlabIndep {bin : VerifiedNativeBin} {b0 b1 : ByteArray}
    {workCap : Nat} {rc : UInt64}
    (hsi : NativeBinAlignedSlabIndep bin b0 b1 workCap rc)
    (hwp : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap)) :
    evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp = rc := by
  rcases hsi with ⟨hfit, Γ1, body, hMod1, hmem, hall⟩
  have hfit' : b0.size + b1.size + (zeroByteArray workCap).size ≤ qbe3MaxBytes := by
    rwa [zeroByteArray_size]
  have hnwAll : ArenaNoWrap (qbe3Bufs b0 b1 (zeroByteArray workCap)) := qbe3Bufs_noWrap hfit'
  have hmAll : (bytes qbe3P0 b0.data.toList ⋆ bytes (qbe3P1 b0) b1.data.toList ⋆
      bytes (qbe3P2 b0 b1) (zeroByteArray workCap).data.toList)
      (qbe3InitMem b0 b1 (zeroByteArray workCap)) := by
    have hm0 := qbe3InitMem_arenaMem hfit'
    dsimp only [qbe3Bufs, arenaMem] at hm0; rw [sep_emp] at hm0
    dsimp only [bytes]
    exact sep_cast hm0 (sep_assoc _ _ _).symm
  have hbody := hall qbe3P0 (qbe3P1 b0) (qbe3P2 b0 b1)
    (qbe3InitMem b0 b1 (zeroByteArray workCap))
    qbe3P0_ne_zero (qbe3P1_ne_zero hfit) (qbe3P2_ne_zero hfit) (qbe3P2_mod8 hfit) hnwAll hmAll
  have hargsEq : (qbe3P0, BitVec.ofNat 64 b0.size, qbe3P1 b0, BitVec.ofNat 64 b1.size,
      qbe3P2 b0 b1, BitVec.ofNat 64 workCap, ()) =
      qbe3Args b0 b1 (zeroByteArray workCap) := by
    simp [qbe3Args, zeroByteArray_size]
  rw [hargsEq] at hbody
  have hwp_all : Func.wp (Env.ofModule bin.unit.mod Γ1) body
      (qbe3Args b0 b1 (zeroByteArray workCap))
      (qbe3InitMem b0 b1 (zeroByteArray workCap))
      (fun rets _ => rets.1 = rc.toBitVec) (fun _ _ _ _ => False) := by
    rcases List.mem_iff_append.mp hmem with ⟨pre, post', hsplit⟩
    have ⟨hwf, hcalls, _⟩ := hMod1.fnsOk pre ⟨bin.fn, qbe3Sig, [i64], body⟩ post' hsplit
    refine wp_env_agree_of_callsOk
      (hwf Val (fun _ => Unit) Cont (fun _ => Unit) _ (Tup.units _))
      hcalls (fun g as bs hmem_g _ _ _ _ hg => ⟨?_, hg⟩) _ hbody
    rcases List.mem_append.mp hmem_g with hp | he
    · exact List.mem_append_left _
        (by rw [hsplit, List.map_append]; exact List.mem_append_left _ hp)
    · simp [bin.externs_nil] at he
  haveI : ModuleNoStackAlloc bin.unit.mod := ModuleNoStackAlloc.of_opsDet bin.opsDet
  obtain ⟨e, hrun⟩ := evalQbe3Wp_witness bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) hwp
  have hlook := lookupFnLinear_of_mem (FlatModule.ofModule_refines bin.unit.mod) hMod1.nodup hmem
  unfold interpQbe3Call at hrun
  rw [hlook] at hrun; dsimp only at hrun
  have hwfB : body.Wf := hMod1.wf_mem hmem
  have hrenorm := Func.renorm_spec hwfB hwp_all
  dsimp only [Func.wp, Func.renorm, denoteFunc] at hrenorm
  have hEnv := flatEnv_sound_of_moduleOk hMod1 bin.externs_nil
    (FlatModule.ofModule_refines bin.unit.mod)
  have hok := specInterpFlat_sound (FlatModule.ofModule bin.unit.mod)
    (Env.ofModule bin.unit.mod Γ1) hEnv (2 ^ e) _ _ [] []
    (pushTup (qbe3Args b0 b1 (zeroByteArray workCap)) []) (reifyFunc body)
    (qbe3InitMem b0 b1 (zeroByteArray workCap)) .nil hrenorm
  rw [evalNativeBinRc_eq_fst]
  cases hs : specInterpFlat (FlatModule.ofModule bin.unit.mod) (2 ^ e) []
      (pushTup (qbe3Args b0 b1 (zeroByteArray workCap)) []) (reifyFunc body)
      (qbe3InitMem b0 b1 (zeroByteArray workCap)) with
  | outOfFuel | ub | exit _ _ _ => rw [hs] at hrun; cases hrun
  | ok rets' m'' =>
    rw [hs] at hrun hok
    dsimp only [SpecOk] at hok
    unfold qbe3ReadOut at hrun
    cases h0 : m''.loadBytes qbe3P0 b0.size <;>
      cases h1 : m''.loadBytes (qbe3P1 b0) b1.size <;>
      cases h2 : m''.loadBytes (qbe3P2 b0 b1) (zeroByteArray workCap).size <;>
      simp only [h0, h1, h2] at hrun
    · cases hrun
    · cases hrun
    · cases hrun
    · cases hrun
    · cases hrun
    · cases hrun
    · cases hrun
    · have h1eq := congrArg Prod.fst (Option.some.inj hrun)
      have hbv : (evalQbe3Wp bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) hwp).1.toBitVec =
          rc.toBitVec := by
        rw [← h1eq]; simpa using hok
      exact UInt64.eq_of_toBitVec_eq hbv

/-- Non-vacuous placement-polymorphic `rc` bridge: whenever `bin : VerifiedNativeBin` has an
`rc`-only non-null 8-byte-aligned placement-polymorphic witness (`NativeBinAlignedSlabIndep`),
`Env.orRun bin.unit.env bin.unit.mod` satisfies `ModuleOk` and realizes `nativeBinRcSpecCore bin`
for `bin.fn`! -/
theorem nativeBinRcSpecCore_of_alignedSlabIndep (bin : VerifiedNativeBin)
    (hpoly : ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc)
    {body : Func qbe3Sig [i64]} (hmem : (⟨bin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bin.unit.mod.fns) :
    ∃ Γ : Env, ModuleOk Γ bin.unit.mod ∧
      ∀ xs m Q X, nativeBinRcSpecCore bin xs m Q X → Func.wp Γ body xs m Q X := by
  refine ⟨Env.orRun bin.unit.env bin.unit.mod, bin.unit.modOk.orRun bin.opsDet, ?_⟩
  rintro ⟨p0, l0, p1, l1, p2, l2, ⟨⟩⟩ m Q X
    ⟨b0, b1, workCap, hwp, rfl, rfl, rfl, hp0, hp1, hp2, hal2, hfit, _, hnw, hm, hQ⟩
  obtain ⟨rc, hsi⟩ := hpoly b0 b1 workCap hwp
  have hevalRc : evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp = rc :=
    evalNativeBinRc_eq_of_alignedSlabIndep hsi hwp
  rcases hsi with ⟨_, Γ1, body', hMod1, hmem', hall⟩
  have hbodyEq : body' = body := by
    have hfnEq := fn_eq_of_mem_nodup (List.nodup_append.mp bin.unit.modOk.nodup).1 hmem' hmem rfl
    cases hfnEq; rfl
  subst hbodyEq
  have hwpA := hall p0 p1 p2 m hp0 hp1 hp2 hal2 hnw hm
  haveI : ModuleNoStackAlloc bin.unit.mod := ModuleNoStackAlloc.of_opsDet bin.opsDet
  rcases List.mem_iff_append.mp hmem with ⟨pre, post', hsplit⟩
  have ⟨hwf, hcalls, _⟩ := hMod1.fnsOk pre ⟨bin.fn, qbe3Sig, [i64], body'⟩ post' hsplit
  have hwp_mod : Func.wp (Env.ofModule bin.unit.mod Γ1) body'
      (p0, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size,
       p2, BitVec.ofNat 64 workCap, ()) m
      (fun rets _ => rets.1 = rc.toBitVec) (fun _ _ _ _ => False) := by
    refine wp_env_agree_of_callsOk
      (hwf Val (fun _ => Unit) Cont (fun _ => Unit) _ (Tup.units _))
      hcalls (fun g as bs hmem_g _ _ _ _ hg => ⟨?_, hg⟩) _ hwpA
    rcases List.mem_append.mp hmem_g with hp | he
    · exact List.mem_append_left _
        (by rw [hsplit, List.map_append]; exact List.mem_append_left _ hp)
    · simp [bin.externs_nil] at he
  obtain ⟨fuel, rets, m', hrun, hrcEq⟩ :=
    interpFn_terminates_of_wp hMod1 bin.externs_nil hmem hwp_mod
  have hdom := interpFlat_mem_dom_eq fuel [] _ (reifyFunc body') m m' rets hrun
  obtain ⟨b0', hl0⟩ := loadBytes_isSome_of_bytes_sep (p := p0) (xs := b0.data.toList)
    (by framecalc using hm) hdom
  obtain ⟨b1', hl1⟩ := loadBytes_isSome_of_bytes_sep (p := p1) (xs := b1.data.toList)
    (by framecalc using hm) hdom
  obtain ⟨b2', hl2⟩ := loadBytes_isSome_of_bytes_sep (p := p2)
    (xs := (zeroByteArray workCap).data.toList) (by framecalc using hm) hdom
  have hrc : rets.1 = (evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp).toBitVec := by
    rw [hevalRc]; exact hrcEq
  have hreg' : (region p0 b0.size ⋆ region p1 b1.size ⋆ region p2 workCap) m' := by
    have hqMax : qbe3MaxBytes ≤ 2 ^ 64 := by decide
    have hb0l : b0.data.toList.length = b0.size := Array.length_toList
    have hb1l : b1.data.toList.length = b1.size := Array.length_toList
    have hb2l : (zeroByteArray workCap).data.toList.length = workCap := by
      rw [zeroByteArray_data_toList, List.length_replicate]
    have h0 := regions3_of_dom_eq
      (by rw [hb0l]; omega) (by rw [hb1l]; omega) (by rw [hb2l]; omega)
      hm hdom hl0 hl1 hl2
    simpa [hb0l, hb1l, hb2l] using h0
  have hrun_ok : runEnv bin.unit.mod bin.fn qbe3Sig [i64]
      (p0, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size,
       p2, BitVec.ofNat 64 workCap, ()) m Q X :=
    ⟨body', fuel, .ok rets m', lookupFn_of_mem bin.unit.modOk.nodup hmem, hrun,
      (fun hc => by cases hc), by
        have hr1 : rets = (rets.1, ()) := rfl
        rw [hr1, hrc]; exact hQ m' hreg'⟩
  exact runEnv_wp_of_mem bin.unit.modOk.nodup bin.opsDet
    (fun _ _ _ _ _ _ _ hr => Or.inr hr) hmem hwf _ m Q X hrun_ok

/-! ## 5. Parametric `Qbe3WpKernelSound` + `IsDefEq` Soundness (PROVED ONCE FOR ALL `bins`!) -/

/-- Parse a dotted ASCII trigger string (e.g. `"Native.evalNativeBinRc.bv_solve_bytes_buf"`) into
a Lean `LkName`. -/
@[expose] def lkNameOfDotted (s : String) : LkName :=
  (s.splitOn ".").foldl (fun acc seg => .str acc seg.toUTF8.toList) .anonymous

/-- Syntactic codec extending `Qbe3WpKernelSound.Qbe3SyntaxCodec` with bare packed-`Nat` byte
literals (`lkSizedBytesNat`, matching `lk_sf_nb_extract_args`), `sized_to_ba_head` / `zero_ba_head`
wrapper heads (matching `lk_sf_nb_mk_expected_type`), and compact `Nat`/`UInt64` literals (`0` ISA
imports, `<= std3`). -/
structure NativeBinSyntaxCodec where
  base                   : Qbe3SyntaxCodec
  lkSizedBytesNat        : ByteArray → LkExpr
  vSizedBytesNat         : ByteArray → VExpr
  lkSizedToBaHead        : LkExpr
  vSizedToBaHead         : VExpr
  lkZeroBaHead           : LkExpr
  vZeroBaHead            : VExpr
  lkNat                  : Nat → LkExpr
  vNat                   : Nat → VExpr
  lkUInt64               : UInt64 → LkExpr
  vUInt64                : UInt64 → VExpr
  vUInt64Type            : VExpr
  lkSizedBytesNat_ground : ∀ b, lkExprIsGround (lkSizedBytesNat b) = true
  lkSizedBytesNat_inj    : ∀ {a b}, lkSizedBytesNat a = lkSizedBytesNat b → a = b
  vSizedBytesNat_wf      : ∀ b, (vSizedBytesNat b).WF 0 0
  lkSizedToBaHead_ground : lkExprIsGround lkSizedToBaHead = true
  vSizedToBaHead_wf      : vSizedToBaHead.WF 0 0
  lkZeroBaHead_ground    : lkExprIsGround lkZeroBaHead = true
  vZeroBaHead_wf         : vZeroBaHead.WF 0 0
  lkNat_ground           : ∀ n, lkExprIsGround (lkNat n) = true
  vNat_wf                : ∀ n, (vNat n).WF 0 0
  lkUInt64_ground        : ∀ rc, lkExprIsGround (lkUInt64 rc) = true
  lkUInt64_inj           : ∀ {a b}, lkUInt64 a = lkUInt64 b → a = b
  vUInt64_wf             : ∀ rc, (vUInt64 rc).WF 0 0
  vUInt64Type_wf         : vUInt64Type.WF 0 0
  tr_sizedBytesNat       : ∀ env lkenv b e',
    TrExprS env lkenv [] .empty (lkSizedBytesNat b) e' → e' = vSizedBytesNat b
  tr_sizedToBaHead       : ∀ env lkenv e',
    TrExprS env lkenv [] .empty lkSizedToBaHead e' → e' = vSizedToBaHead
  tr_zeroBaHead          : ∀ env lkenv e',
    TrExprS env lkenv [] .empty lkZeroBaHead e' → e' = vZeroBaHead
  tr_nat                 : ∀ env lkenv n e',
    TrExprS env lkenv [] .empty (lkNat n) e' → e' = vNat n
  tr_uint64              : ∀ env lkenv rc e',
    TrExprS env lkenv [] .empty (lkUInt64 rc) e' → e' = vUInt64 rc

/-- Ground `LkExpr` trigger `((((Const trigName []) b0_nat) b1_nat) workCap) hwp` with bare
`NatLit` arguments matching `lk_sf_nb_extract_args`. -/
@[expose] def lkMkEvalNativeBinRcApp (C : NativeBinSyntaxCodec) (bin : VerifiedNativeBin)
    (b0 b1 : ByteArray) (workCap : Nat) (hwp : LkExpr) : LkExpr :=
  lkMkAppSpine (.const (lkNameOfDotted bin.triggerName) [])
    [C.lkSizedBytesNat b0, C.lkSizedBytesNat b1, C.lkNat workCap, hwp]

/-- Layer 1A `VExpr` trigger for `evalNativeBinRc` with bare `Nat` byte encodings matching
`lk_sf_nb_extract_args`. -/
@[expose] def vMkEvalNativeBinRcApp (C : NativeBinSyntaxCodec) (bin : VerifiedNativeBin)
    (b0 b1 : ByteArray) (workCap : Nat) (hwp' : VExpr) : VExpr :=
  VExpr.apps (.const (lkNameToVName (lkNameOfDotted bin.triggerName)) [])
    [C.vSizedBytesNat b0, C.vSizedBytesNat b1, C.vNat workCap, hwp']

/-- Ground `LkExpr` expected proof-gate type matching `lk_sf_nb_mk_expected_type`:
`Qbe3WpSingleton bin.unit.mod bin.fn (sized_to_ba b0_nat) (sized_to_ba b1_nat) (zero_ba wcap)`. -/
@[expose] def lkMkNbExpectedSingletonType (ns : Qbe3KernelNames) (C : NativeBinSyntaxCodec)
    (bin : VerifiedNativeBin) (b0 b1 : ByteArray) (workCap : Nat) : LkExpr :=
  lkMkAppSpine (.const ns.qbe3WpSingletonName [])
    [C.base.lkMod bin.unit.mod, C.base.lkSym bin.fn,
     .app C.lkSizedToBaHead (C.lkSizedBytesNat b0),
     .app C.lkSizedToBaHead (C.lkSizedBytesNat b1),
     .app C.lkZeroBaHead (C.lkNat workCap)]

/-- Layer 1A `VExpr` expected proof-gate type matching `lk_sf_nb_mk_expected_type`. -/
@[expose] def vMkNbExpectedSingletonApp (ns : Qbe3KernelNames) (C : NativeBinSyntaxCodec)
    (bin : VerifiedNativeBin) (b0 b1 : ByteArray) (workCap : Nat) : VExpr :=
  VExpr.apps (.const (lkNameToVName ns.qbe3WpSingletonName) [])
    [C.base.vMod bin.unit.mod, C.base.vSym bin.fn,
     .app C.vSizedToBaHead (C.vSizedBytesNat b0),
     .app C.vSizedToBaHead (C.vSizedBytesNat b1),
     .app C.vZeroBaHead (C.vNat workCap)]

theorem trExprS_nbExpectedSingletonType_inv {env : SpecVEnv} {lkenv : LkEnv}
    {ns : Qbe3KernelNames} {C : NativeBinSyntaxCodec} {bin : VerifiedNativeBin}
    {b0 b1 : ByteArray} {workCap : Nat} {ty' : VExpr}
    (h : TrExprS env lkenv [] .empty
      (lkMkNbExpectedSingletonType ns C bin b0 b1 workCap) ty') :
    ty' = vMkNbExpectedSingletonApp ns C bin b0 b1 workCap := by
  unfold lkMkNbExpectedSingletonType lkMkAppSpine at h
  dsimp only [List.foldl] at h
  cases h with | app h4 ha5 =>
  cases h4 with | app h3 ha4 =>
  cases h3 with | app h2 ha3 =>
  cases h2 with | app h1 ha2 =>
  cases h1 with | app h0 ha1 =>
  cases ha3 with | app hs0 hb0 =>
  cases ha4 with | app hs1 hb1 =>
  cases ha5 with | app hz0 hwc =>
  cases h0 with | const hus =>
  cases hus
  rw [C.base.tr_mod _ _ _ _ ha1, C.base.tr_sym _ _ _ _ ha2,
    C.tr_sizedToBaHead _ _ _ hs0, C.tr_sizedBytesNat _ _ _ _ hb0,
    C.tr_sizedToBaHead _ _ _ hs1, C.tr_sizedBytesNat _ _ _ _ hb1,
    C.tr_zeroBaHead _ _ _ hz0, C.tr_nat _ _ _ _ hwc]
  rfl

private theorem vMkEvalNativeBinRcApp_wf (C : NativeBinSyntaxCodec) (bin : VerifiedNativeBin)
    (b0 b1 : ByteArray) (workCap : Nat) {hwp' : VExpr} (hh : hwp'.WF 0 0) :
    (vMkEvalNativeBinRcApp C bin b0 b1 workCap hwp').WF 0 0 := by
  unfold vMkEvalNativeBinRcApp VExpr.apps
  dsimp only [List.foldl]
  have hc : (VExpr.const (lkNameToVName (lkNameOfDotted bin.triggerName)) []).WF 0 0 :=
    ⟨(fun _ h => nomatch h), trivial⟩
  have h1 : (VExpr.app _ (C.vSizedBytesNat b0)).WF 0 0 :=
    ⟨⟨hc.1, (C.vSizedBytesNat_wf b0).1⟩, ⟨hc.2, (C.vSizedBytesNat_wf b0).2⟩⟩
  have h2 : (VExpr.app _ (C.vSizedBytesNat b1)).WF 0 0 :=
    ⟨⟨h1.1, (C.vSizedBytesNat_wf b1).1⟩, ⟨h1.2, (C.vSizedBytesNat_wf b1).2⟩⟩
  have h3 : (VExpr.app _ (C.vNat workCap)).WF 0 0 :=
    ⟨⟨h2.1, (C.vNat_wf workCap).1⟩, ⟨h2.2, (C.vNat_wf workCap).2⟩⟩
  exact ⟨⟨h3.1, hh.1⟩, ⟨h3.2, hh.2⟩⟩

private theorem qbe3WpSingleton_of_hasTypeB.{u} {InBound : Nat → Prop}
    (H : SemHierarchy.{u} InBound)
    {ns : Qbe3KernelNames} {C : Qbe3SyntaxCodec} {bud : VBudget} {env : SpecVEnv}
    (hwf : WFStd3B InBound bud env) (hfaith : VEnvFaithfulQbe3.{u} InBound ns C bud env)
    {mod : Module} {fn : Sym} {b0 b1 b2 : ByteArray} {h' : VExpr}
    (hwfMod : ModuleWf mod)
    (hty : HasTypeB InBound bud env 0 (fun _ => 0) [] h'
      (vMkQbe3WpSingletonApp ns C mod fn b0 b1 b2)) :
    Qbe3WpSingleton mod fn b0 b1 b2 := by
  obtain ⟨hcl, _, M, hM, _, hhooks⟩ := wfStd3B_model_exists H hwf
  have hCanEq : HasCanonicalEq H M := (hhooks.1 hfaith.has_eq).1
  by_cases hOk : Qbe3WpSingleton mod fn b0 b1 b2
  · exact hOk
  · have hsd := hty.sound hcl hM .nil
    have hmem := hsd.2.1.sEq_mem_left hsd.2.2
    exact False.elim
      (hfaith.singleton_uninhabited_of_not hcl hM hCanEq mod fn b0 b1 b2 hwfMod hOk ⟨_, hmem⟩)

/-- Parametric `EnvPinned` contract over ANY `bins : List VerifiedNativeBin` extending
`LkEnvPinnedForQbe3`. -/
structure LkEnvPinnedForNativeBins (ns : Qbe3KernelNames) (C : NativeBinSyntaxCodec)
    (bins : List VerifiedNativeBin) (typed : LkExpr → LkExpr → Prop) (lkenv : LkEnv) : Prop where
  qbe3_pinned : LkEnvPinnedForQbe3 ns C.base typed lkenv
  bin_trigger_pinned :
    ∀ bin ∈ bins, ∃ dv : LkDefinitionVal,
      lkenv.findDefn? (lkNameOfDotted bin.triggerName) = some dv ∧
      dv.safety = .safeDef ∧ dv.toConstantVal.levelParams = []
  evalNativeBinRc_defEq :
    ∀ bin ∈ bins, ∀ (b0 b1 : ByteArray) (workCap : Nat)
      (hwp : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap)) (h : LkExpr),
      lkExprIsGround h = true →
      typed h (lkMkNbExpectedSingletonType ns C bin b0 b1 workCap) →
      LkDefEqRel lkenv (lkMkEvalNativeBinRcApp C bin b0 b1 workCap h)
        (C.lkUInt64 (evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp))

/-- Parametric declarative `SpecVEnv` faithfulness over ANY `bins : List VerifiedNativeBin`
extending `VEnvFaithfulQbe3`, including definitional equivalence between the C0-constructed
expected type (`App sized_to_ba_head b0_nat`, `App zero_ba_head workCap`) and canonical
`vMkQbe3WpSingletonApp`. -/
structure VEnvFaithfulNativeBins.{u} (InBound : Nat → Prop) (ns : Qbe3KernelNames)
    (C : NativeBinSyntaxCodec) (bins : List VerifiedNativeBin) (bud : VBudget)
    (env : SpecVEnv) : Prop where
  base : VEnvFaithfulQbe3.{u} InBound ns C.base bud env
  expectedType_defEq :
    ∀ bin ∈ bins, ∀ (b0 b1 : ByteArray) (workCap : Nat),
      IsDefEqB InBound bud env 0 (fun _ => 0) []
        (vMkNbExpectedSingletonApp ns C bin b0 b1 workCap)
        (vMkQbe3WpSingletonApp ns C.base bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap))
        (.sort .zero)
  evalNativeBinRc_defEq :
    ∀ bin ∈ bins, ∀ (b0 b1 : ByteArray) (workCap : Nat)
      (hwp : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap)) (h' : VExpr),
      HasTypeB InBound bud env 0 (fun _ => 0) [] h'
        (vMkNbExpectedSingletonApp ns C bin b0 b1 workCap) →
      ∀ (U : Nat) (v : Nat → Nat),
        IsDefEqB InBound bud env U v []
          (vMkEvalNativeBinRcApp C bin b0 b1 workCap h')
          (C.vUInt64 (evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp))
          C.vUInt64Type

/-- A `VDefEq` whnf-reduction rule for one verified `evalNativeBinRc` dispatch hit. -/
@[expose] def nativeBinWhnfRule (C : NativeBinSyntaxCodec) (bin : VerifiedNativeBin)
    (b0 b1 : ByteArray) (workCap : Nat) (h' : VExpr) (rc : UInt64) : VDefEq :=
  ⟨0, vMkEvalNativeBinRcApp C bin b0 b1 workCap h', C.vUInt64 rc, C.vUInt64Type⟩

/-- **Headline Parametric Soundness Theorem 1 (`lk_sf_native_bin_cb_sound_bounded8`, `Sort 0..8`,
`0` extra hypotheses beyond `std3`, PROVED ONCE FOR ALL `bins : List VerifiedNativeBin`!):**
For ANY `bins : List VerifiedNativeBin`, whenever `lk_sf_native_bin_cb` matches `bin ∈ bins`,
passes the closed empty-`lctx` `hooks = NULL` `<= std3` + `EnvPinned` ProofGate on
`lkMkNbExpectedSingletonType ns C bin b0 b1 workCap` (the exact type constructed by
`lk_sf_nb_mk_expected_type`), and executes `bin.fn` producing `rc = evalNativeBinRc ...`, then:
1. `hwpSem : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap)` holds,
2. `rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem`,
3. `IsDefEqB (fun k => k ≤ 8)` holds between `e` and `C.vUInt64 rc` in `WFStd3B`,
4. `LkDefEqRel lkenv` holds between the `LkExpr` trigger and `C.lkUInt64 rc`,
5. Adding the reduction rule `nativeBinWhnfRule ...` to `whnf` is **strictly conservative** over
   `IsDefEqB` / `EnvModel` and preserves `False` unprovability! -/
theorem lk_sf_native_bin_cb_sound_bounded8
    {ns : Qbe3KernelNames} {C : NativeBinSyntaxCodec}
    {bins : List VerifiedNativeBin}
    {lkenv : LkEnv} {bud : VBudget} {env : SpecVEnv}
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hpin : LkEnvPinnedForNativeBins ns C bins (lkTrSpecGateB8 bud env lkenv) lkenv)
    (hfaith : VEnvFaithfulNativeBins.{10} (fun k => k ≤ 8) ns C bins bud env)
    {bin : VerifiedNativeBin} (hbin : bin ∈ bins)
    {b0 b1 : ByteArray} {workCap : Nat} {h : LkExpr} {rc : UInt64}
    (hgate : lkQbe3ProofGateB8 bud env lkenv true h
      (lkMkNbExpectedSingletonType ns C bin b0 b1 workCap))
    (hrc_exec : ∀ hwpSem : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap),
      rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem)
    (hhWf : ∀ h', TrExprS env lkenv [] .empty h h' → h'.WF 0 0) :
    ∃ (hwpSem : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap)) (h' : VExpr),
      rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem ∧
      TrExprS env lkenv [] .empty h h' ∧
      (∀ U v, IsDefEqB (fun k => k ≤ 8) bud env U v []
        (vMkEvalNativeBinRcApp C bin b0 b1 workCap h') (C.vUInt64 rc) C.vUInt64Type) ∧
      LkDefEqRel lkenv (lkMkEvalNativeBinRcApp C bin b0 b1 workCap h) (C.lkUInt64 rc) ∧
      ValidQbe3WhnfRulesB (fun k => k ≤ 8) bud env
        (fun df => df = nativeBinWhnfRule C bin b0 b1 workCap h' rc) := by
  have hwfMod : ModuleWf bin.unit.mod := moduleWf_of_moduleOk bin.unit.modOk
  have htrGate := hgate.2
  obtain ⟨_, h', ty', htrH, htrTy, htyB, hstd3⟩ := hgate
  rw [trExprS_nbExpectedSingletonType_inv htrTy] at htyB
  have htyQbe : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] h'
      (vMkQbe3WpSingletonApp ns C.base bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap)) :=
    IsDefEqB.defeq (by simp [VLevel.eval]) (hfaith.expectedType_defEq bin hbin b0 b1 workCap) htyB
  have hwpSem := qbe3WpSingleton_of_hasTypeB boundedHierarchy8 hwf hfaith.base hwfMod htyQbe
  have hrcEq : rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem := hrc_exec hwpSem
  have hdef : ∀ U v, IsDefEqB (fun k => k ≤ 8) bud env U v []
      (vMkEvalNativeBinRcApp C bin b0 b1 workCap h') (C.vUInt64 rc) C.vUInt64Type := fun U v => by
    rw [hrcEq]
    exact hfaith.evalNativeBinRc_defEq bin hbin b0 b1 workCap hwpSem h' htyB U v
  have hdefLk :
      LkDefEqRel lkenv (lkMkEvalNativeBinRcApp C bin b0 b1 workCap h) (C.lkUInt64 rc) := by
    rw [hrcEq]
    exact hpin.evalNativeBinRc_defEq bin hbin b0 b1 workCap hwpSem h hstd3.1 htrGate
  refine ⟨hwpSem, h', hrcEq, htrH, hdef, hdefLk, fun df hdf => ?_⟩
  subst hdf
  exact ⟨rfl, vMkEvalNativeBinRcApp_wf C bin b0 b1 workCap (hhWf h' htrH),
    C.vUInt64_wf rc, C.vUInt64Type_wf, hdef⟩

/-- **Headline Parametric Soundness Theorem 2 (`lk_sf_native_bin_cb_sound_unbounded`, parametric
ONLY in `OmegaInaccessible`, PROVED ONCE FOR ALL `bins : List VerifiedNativeBin`!):**
Directly connects `TcCheckRule` (`lctx = []`, `hooks = NULL`, `<= std3`) + `WFStd3StdHooks` +
`TrEnv'` + `Qbe3WpKernelSound` to prove `env.IsDefEq U Γ`, `LkDefEqRel`, and `ValidQbe3WhnfRules`
(feeding `evalQbe3Wp_whnf_preserves_consistency_unbounded`!). -/
theorem lk_sf_native_bin_cb_sound_unbounded.{u} (H : OmegaInaccessible.{u})
    {ns : Qbe3KernelNames} {C : NativeBinSyntaxCodec}
    {bins : List VerifiedNativeBin}
    {lkenv : LkEnv} {env : SpecVEnv}
    (htrEnv : TrEnv' lkenv env)
    (hwf : WFStd3StdHooks env)
    (hpin : LkEnvPinnedForNativeBins ns C bins (lkTrSpecGate env lkenv) lkenv)
    (hfaith : VEnvFaithfulNativeBins.{u} (fun _ => True) ns C bins VBudget.top env)
    {bin : VerifiedNativeBin} (hbin : bin ∈ bins)
    {b0 b1 : ByteArray} {workCap : Nat} {h : LkExpr} {rc : UInt64}
    (hchk : TcCheckRule env lkenv [] .empty h
      (lkMkNbExpectedSingletonType ns C bin b0 b1 workCap))
    (hstd3 : LkExprClosedStd3 lkenv h)
    (hrc_exec : ∀ hwpSem : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap),
      rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem)
    (hhWf : ∀ h', TrExprS env lkenv [] .empty h h' → h'.WF 0 0) :
    ∃ (hwpSem : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap)) (h' : VExpr),
      rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem ∧
      TrExprS env lkenv [] .empty h h' ∧
      (∀ U Γ, env.IsDefEq U Γ
        (vMkEvalNativeBinRcApp C bin b0 b1 workCap h') (C.vUInt64 rc) C.vUInt64Type) ∧
      LkDefEqRel lkenv (lkMkEvalNativeBinRcApp C bin b0 b1 workCap h) (C.lkUInt64 rc) ∧
      ValidQbe3WhnfRules env (fun df => df = nativeBinWhnfRule C bin b0 b1 workCap h' rc) := by
  have hgate := lkQbe3ProofGate_of_tcCheck hchk hstd3
  have hwfMod : ModuleWf bin.unit.mod := moduleWf_of_moduleOk bin.unit.modOk
  have htrGate := hgate.2
  obtain ⟨_, h', ty', htrH, htrTy, hty, _⟩ := hgate
  rw [trExprS_nbExpectedSingletonType_inv htrTy] at hty
  have htyB := isDefEq_to_isDefEqB_unbounded (v := fun _ => 0) hty
  have htyQbe : HasTypeB (fun _ => True) VBudget.top env 0 (fun _ => 0) [] h'
      (vMkQbe3WpSingletonApp ns C.base bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap)) :=
    IsDefEqB.defeq trivial (hfaith.expectedType_defEq bin hbin b0 b1 workCap) htyB
  have hwpSem := qbe3WpSingleton_of_hasTypeB H (wfStd3StdHooks_to_wfStd3B_top hwf).2 hfaith.base
    hwfMod htyQbe
  have hrcEq : rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem := hrc_exec hwpSem
  have hdefB : ∀ U v, IsDefEqB (fun _ => True) VBudget.top env U v []
      (vMkEvalNativeBinRcApp C bin b0 b1 workCap h') (C.vUInt64 rc) C.vUInt64Type := fun U v => by
    rw [hrcEq]
    exact hfaith.evalNativeBinRc_defEq bin hbin b0 b1 workCap hwpSem h' htyB U v
  have hcl : env.Closed := htrEnv.env_wf.closed
  have hdefAll : ∀ U Γ, env.IsDefEq U Γ
      (vMkEvalNativeBinRcApp C bin b0 b1 workCap h') (C.vUInt64 rc) C.vUInt64Type := fun U Γ => by
    have h0 := (hdefB U (fun _ => 0)).toIsDefEq
    have hcl12 := specVEnv_isDefEq_closedN hcl h0
    simp only [List.length_nil] at hcl12
    have hw := Spec.VEnv.IsDefEq.weakenN (Δ := Γ) hcl h0
    simp only [List.append_nil] at hw
    rw [VExpr.liftN_closed hcl12.1, VExpr.liftN_closed hcl12.2,
      VExpr.liftN_closed C.vUInt64Type_wf.2] at hw
    exact hw
  have hdefLk :
      LkDefEqRel lkenv (lkMkEvalNativeBinRcApp C bin b0 b1 workCap h) (C.lkUInt64 rc) := by
    rw [hrcEq]
    exact hpin.evalNativeBinRc_defEq bin hbin b0 b1 workCap hwpSem h hstd3.1 htrGate
  refine ⟨hwpSem, h', hrcEq, htrH, hdefAll, hdefLk, fun df hdf => ?_⟩
  subst hdf
  exact ⟨rfl, vMkEvalNativeBinRcApp_wf C bin b0 b1 workCap (hhWf h' htrH),
    C.vUInt64_wf rc, C.vUInt64Type_wf, hdefAll 0 []⟩

/-- Direct consistency preservation corollary for adding ANY collection `R` of verified
`evalNativeBinRc` reduction rules across ALL `bins` to `whnf` (bounded `Sort 0..8`, `0` extra hyps).
-/
theorem lk_sf_native_bin_whnf_conservative_bounded8
    {bud : VBudget} {env : SpecVEnv} {R : VDefEq → Prop}
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hR : ValidQbe3WhnfRulesB (fun k => k ≤ 8) bud env R)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    (∀ U v Γ e1 e2 A,
      IsDefEqB (fun k => k ≤ 8) (budWithQbe3Rules bud R) (env.addDefEqs R) U v Γ e1 e2 A →
      IsDefEqB (fun k => k ≤ 8) bud env U v Γ e1 e2 A) ∧
    (∀ M : ConstInterp boundedHierarchy8,
      EnvModel boundedHierarchy8 bud env M →
      EnvModel boundedHierarchy8 (budWithQbe3Rules bud R) (env.addDefEqs R) M) ∧
    (¬ ∃ t, HasTypeB (fun k => k ≤ 8) (budWithQbe3Rules bud R) (env.addDefEqs R)
      0 (fun _ => 0) [] t (.const stdFalseName [])) :=
  evalQbe3Wp_whnf_preserves_consistency_bounded8 hwf hR hFalse

/-- Unbounded consistency preservation corollary for adding ANY collection `R` of verified
`evalNativeBinRc` reduction rules across ALL `bins` to `whnf` (parametric ONLY in
`OmegaInaccessible`). -/
theorem lk_sf_native_bin_whnf_conservative_unbounded (H : OmegaInaccessible)
    {lkenv : LkEnv} {env : SpecVEnv} {R : VDefEq → Prop}
    (hwf : WFStd3StdHooks env)
    (hR : ValidQbe3WhnfRules env R)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    (∀ U Γ e1 e2 A, (env.addDefEqs R).IsDefEq U Γ e1 e2 A → env.IsDefEq U Γ e1 e2 A) ∧
    (¬ ∃ t, (env.addDefEqs R).HasType 0 [] t (.const stdFalseName [])) ∧
    (¬ ∃ e : LkExpr,
      TcCheckRule (env.addDefEqs R) lkenv [] .empty e (.const (lkStrName1 "False") [])) :=
  evalQbe3Wp_whnf_preserves_consistency_unbounded H hwf hR hFalse

end

private theorem lkSfNativeBinWp_std3_bundle : True := by
  let _ := @rodataMemAt_extract_nativeBinTable
  let _ := @lk_sf_nb_ro_str_eq_slice_wp
  let _ := @lk_sf_nb_find_seg_start_wp
  let _ := @lk_sf_nb_ro_name_eq_dotted_wp
  let _ := @lk_sf_nb_table_find_wp
  let _ := @lk_sf_nb_zero_bytes_wp
  let _ := @lk_sf_nb_extract_args_wp
  let _ := @lk_sf_nb_recognize_trigger_wp
  let _ := @lk_sf_nb_mk_app_borrowed_nat_wp
  let _ := @lk_sf_nb_mk_u64_expr_wp
  let _ := @lk_sf_nb_mk_expected_type_wp
  let _ := @lk_sf_nb_check_proof_wp
  let _ := @lkSfNbAllocCopyBufSpec
  let _ := @lk_sf_nb_alloc_copy_buf_wp
  let _ := @lkSfNbAllocZeroWorkSpec
  let _ := @lk_sf_nb_alloc_zero_work_wp
  let _ := @lkSfNbRunBinSpec
  let _ := @lk_sf_nb_run_bin_wp
  let _ := @lkSfNbCbGatesSpec
  let _ := @lk_sf_nb_cb_gates_wp
  let _ := @lkSfNativeBinCbSpec
  let _ := @lk_sf_native_bin_cb_wp
  let _ := @nativeBinRcSpec
  let _ := @lk_sf_nb_run_bin_preserves_multiHeapInv
  let _ := @lkSfNativeBinsCodeSpec
  let _ := @codeSpecOk_lkSfNativeBins
  let _ := @nativeBinRcSpecCore
  let _ := @fnSpecRo_nativeBinRcSpec_of_core
  let _ := @NativeBinAlignedSlabIndep
  let _ := @NativeBinAlignedSlabIndep.of_specSlabIndep
  let _ := @evalNativeBinRc_eq_of_alignedSlabIndep
  let _ := @nativeBinRcSpecCore_of_alignedSlabIndep
  let _ := @lkNameOfDotted
  let _ := @NativeBinSyntaxCodec
  let _ := @lkMkEvalNativeBinRcApp
  let _ := @vMkEvalNativeBinRcApp
  let _ := @lkMkNbExpectedSingletonType
  let _ := @vMkNbExpectedSingletonApp
  let _ := @trExprS_nbExpectedSingletonType_inv
  let _ := @LkEnvPinnedForNativeBins
  let _ := @VEnvFaithfulNativeBins.{1}
  let _ := @nativeBinWhnfRule
  let _ := @lk_sf_native_bin_cb_sound_bounded8
  let _ := @lk_sf_native_bin_cb_sound_unbounded.{1}
  let _ := @lk_sf_native_bin_whnf_conservative_bounded8
  let _ := @lk_sf_native_bin_whnf_conservative_unbounded.{1}
  trivial

#assert_std3 lkSfNativeBinWp_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
