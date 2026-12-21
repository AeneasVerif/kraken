/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedTailCloseState
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Nested Tail Close Run: Non-Nested `replace_all_nested` & `elim_run` Composition +
Reduced `SfNestedInner7` Assembly (`SingleFile/UnivIndNestedTailCloseRun`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
composition of `MR 104`'s standalone non-nested walkers
(`lkIsNestedInductiveAppSpec_nonNested_false`, `lkReplaceIfNestedSpec_nonNested`,
`lkNestedGetParamsSpec_err_nz`) directly into real compiled `lkReplaceAllNestedSpec`
(`lkIndNestedPreK 9`) and `lkNestedRunSpec` (`lkIndNestedPreK 11`), plus strict reduction of
`MR 104`'s `SfNestedInner7TailBundle` into `MR 99`'s `SfNestedInner7` &
`LkIndPhase1NestedWrapFaithful`:

1. **Compiled `replace_all_nested` Non-Nested Fast-Path & Error-Nonzero Walkers:**
   - `lkReplaceAllNestedCb_nonNested`: unwraps/enters
     `"lean__elim_nested_inductive_fn__replace_if_nested"` on `lkIndNestedPreK 9 Γext Ψ ro`,
     wiring `MR 104`'s `lkReplaceIfNestedSpec_nonNested` directly into `lkReplaceAllNestedCb` so
     `hasV = true` (nested auxiliary inductive creation) is eliminated as dead code and every error
     writes `err ≠ 0#32`!
   - `lkReplaceAllNestedSpec_err_nz_nonNested`: walks ALL of `lkReplaceAllNestedSpec`
     (`cMalloc(32)`, `mReplaceTplAll` / `mRepLoop` / `mRepUnwind` induction, `cell32` determinism
     at `ctx + 24`, `cFree`), proving `okR = false → errR ≠ 0#32` unconditionally across every exit
     while eliminating the nested-aux substitution branch!
2. **Compiled `elim_nested_inductive_fn::run` Non-Nested & Error-Nonzero Composition:**
   - `lkNestedRunSpec_err_nz_nonNested`: wires `MR 104`'s `lkNestedGetParamsSpec_err_nz` (via
     `lkIndNestedPre11_unwrap/enter_getParams`) AND our `lkReplaceAllNestedSpec_err_nz_nonNested`
     (via `lkIndNestedPre11_unwrap/enter_replaceAll`) + `mLctxMkBinder` (`"lk_lctx_mk_pi"`) +
     `lkRunCtorsLoop` + `lkRunOuterLoop` directly into `lkNestedRunSpec (lkIndNestedPreK 11 Γext Ψ
     ro)`, proving `okR = false → errR ≠ 0#32` across EVERY SINGLE EXIT!
3. **Reduced `SfNestedInner7TailBundle` & Headline `LkIndPhase1NestedWrapFaithful` Assembly:**
   - `SfNestedTailCloseReducedBundle`, `sfNestedInner7TailBundle_of_reduced`,
     `sfNestedInner7_tailClose`, `lkIndPhase1NestedWrapFaithful_tailClose`: discharges `checkUnif`
     error-nonzero (`lkCheckUniformIndOccsSpec_err_nz`), all `6` pre-`lparams_to_levels` CPS steps
     & `pfx = 0` / `gn = 0` OOM exits of `stateNew_postPfx`
     (`lkNestedStateNew_walk_postPfx_to_lvls`), and all `elim_run_body` error-nonzero exits +
     non-nested `replace_all_nested` dead-branch elimination (`lkNestedRunSpec_err_nz_nonNested`),
     retaining `struct_ext_safe`, `noNest_base`, `checkUnif_mem_pres`, `stateNew_lvls_tail`,
     `elim_run_noHit`, and `elim_run_ok_post` in `SfNestedTailCloseReducedBundle`!
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedTailCloseRun

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge (LkTcCallbackAddrs)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
  (lkNestedStateNewLoop lkNestedGetParamsSpec mLctxMkBinder cDecMany mFlag)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeStructBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Nested
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7New
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7Run
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedTailCloseBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedTailCloseLevel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedTailCloseState
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndNestedTailCloseRun leaked arch imports: {arch.toList}"

private theorem cell32_eq_of_mem_r {p : BitVec 64} {v1 v2 : BitVec 32} {F1 F2 : Mem 64 → Prop}
    {m : Mem 64} (h1 : (cell (t := i32) p v1 ⋆ F1) m) (h2 : (cell (t := i32) p v2 ⋆ F2) m) :
    v1 = v2 :=
  Option.some.inj ((loadVal_cell (by decide) h1).symm.trans (loadVal_cell (by decide) h2))

private theorem cDecMany_mono_r {Γc : Env} {rt : BitVec 64} {K1 K2 : Mem 64 → Prop}
    (imp : ∀ m', K1 m' → K2 m') :
    ∀ {os : List (BitVec 64)} {m : Mem 64},
      cDecMany Γc rt os K1 m → cDecMany Γc rt os K2 m
  | [], _, h => imp _ h
  | _ :: _, _, ⟨Q0, hc, hQ0⟩ =>
    ⟨Q0, hc, fun r m' hq => cDecMany_mono_r imp (hQ0 r m' hq)⟩

private theorem mLctxMkBinder_mono_r {Γc : Env} {fn : Sym} {rt lctx n fvars body : BitVec 64}
    {E1 E2 : BitVec 32 → Mem 64 → Prop} {O1 O2 : BitVec 64 → Mem 64 → Prop}
    (impE : ∀ ec m', ec ≠ 0#32 → E1 ec m' → E2 ec m')
    (impO : ∀ raw m', raw ≠ 0#64 → O1 raw m' → O2 raw m') {m : Mem 64}
    (h : mLctxMkBinder Γc fn rt lctx n fvars body E1 O1 m) :
    mLctxMkBinder Γc fn rt lctx n fvars body E2 O2 m := by
  rcases h with ⟨Q1, hc1, hQ1⟩; refine ⟨Q1, hc1, fun ⟨ok, ⟨⟩⟩ m1 h1 => ?_⟩
  have h1' := hQ1 (ok, ()) m1 h1; dsimp only at h1' ⊢
  by_cases hok0 : ok = 0#32
  · rw [ite_eq_left hok0] at h1' ⊢; exact impE 2#32 m1 (by decide) h1'
  rw [ite_eq_right hok0] at h1' ⊢
  rcases h1' with ⟨Q2, hc2, hQ2⟩; refine ⟨Q2, hc2, fun ⟨raw, ⟨⟩⟩ m2 h2 => ?_⟩
  have h2' := hQ2 (raw, ()) m2 h2; dsimp only at h2' ⊢
  by_cases hr0 : raw = 0#64
  · rw [ite_eq_left hr0] at h2' ⊢; exact impE 1#32 m2 (by decide) h2'
  · rw [ite_eq_right hr0] at h2' ⊢; exact impO raw m2 hr0 h2'

private theorem mRepCacheIns_mono_r {Γc : Env} {rt cp node off res : BitVec 64} {sc : BitVec 32}
    {K1 K2 : Mem 64 → Prop} (imp : ∀ m', K1 m' → K2 m') {m : Mem 64}
    (h : mRepCacheIns Γc rt cp node off res sc K1 m) :
    mRepCacheIns Γc rt cp node off res sc K2 m := by
  dsimp only [mRepCacheIns] at h ⊢
  by_cases hsc : sc ≠ 0#32
  · rw [ite_eq_left hsc] at h ⊢
    rcases h with ⟨Q0, hc, hQ0⟩; exact ⟨Q0, hc, fun r m' hq => imp _ (hQ0 r m' hq)⟩
  · rw [ite_eq_right hsc] at h ⊢; exact imp _ h

private theorem mRepUnwind_mono_r {Γc : Env} {rt stk : BitVec 64} {K1 K2 : Mem 64 → Prop}
    (imp : ∀ m', K1 m' → K2 m') :
    ∀ {n : Nat} {top : BitVec 64} {m : Mem 64},
      mRepUnwind Γc rt stk K1 n top m → mRepUnwind Γc rt stk K2 n top m
  | 0, _, _, ⟨hF, hk⟩ => ⟨hF, imp _ hk⟩
  | n + 1, top, m, ⟨hT, st, Rs, hms, hbr⟩ => by
    refine ⟨hT, st, Rs, hms, ?_⟩
    have hk2 : ∀ {mx : Mem 64},
        (if (2#64 : BitVec 64).ule st = true then
          Env.InductiveNestedWp2.mRd64 (stk + ((top - 1#64) * 5#64 + 4#64) * 8#64)
            (fun c1 => Env.InductiveNestedWp2.cDec Γc rt c1
              (mRepUnwind Γc rt stk K1 n (top - 1#64))) mx
         else mRepUnwind Γc rt stk K1 n (top - 1#64) mx) →
        (if (2#64 : BitVec 64).ule st = true then
          Env.InductiveNestedWp2.mRd64 (stk + ((top - 1#64) * 5#64 + 4#64) * 8#64)
            (fun c1 => Env.InductiveNestedWp2.cDec Γc rt c1
              (mRepUnwind Γc rt stk K2 n (top - 1#64))) mx
         else mRepUnwind Γc rt stk K2 n (top - 1#64) mx) := by
      intro mx h2; by_cases h2u : (2#64 : BitVec 64).ule st = true
      · rw [ite_eq_left h2u] at h2 ⊢
        rcases h2 with ⟨c1, Rc, hmc, Qd, hcd, hQd⟩
        exact ⟨c1, Rc, hmc, Qd, hcd, fun r m' hq => mRepUnwind_mono_r imp (hQd r m' hq)⟩
      · rw [ite_eq_right h2u] at h2 ⊢; exact mRepUnwind_mono_r imp h2
    dsimp only at hbr ⊢
    by_cases h1u : (1#64 : BitVec 64).ule st = true
    · rw [ite_eq_left h1u] at hbr ⊢
      rcases hbr with ⟨c0, Rc, hmc, Qd, hcd, hQd⟩
      exact ⟨c0, Rc, hmc, Qd, hcd, fun r m' hq => hk2 (hQd r m' hq)⟩
    · rw [ite_eq_right h1u] at hbr ⊢; exact hk2 hbr

private theorem mRepUpdTail_mono_r {Γc : Env} {rt cp node noff val nn : BitVec 64}
    {sc err : BitVec 32} {K1 K2 : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (imp : ∀ v e m', K1 v e m' → K2 v e m') {m : Mem 64}
    (h : mRepUpdTail Γc rt cp node noff val nn sc err K1 m) :
    mRepUpdTail Γc rt cp node noff val nn sc err K2 m := by
  dsimp only [mRepUpdTail] at h ⊢
  by_cases hn0 : nn = 0#64
  · rw [ite_eq_left hn0] at h ⊢; exact imp _ _ _ h
  · rw [ite_eq_right hn0] at h ⊢; exact mRepCacheIns_mono_r (fun m' hm' => imp _ _ m' hm') h

private theorem mRepLoop_map_r {Γc : Env} {rt cp : BitVec 64}
    {mCb1 mCb2 : BitVec 64 → (BitVec 64 → Mem 64 → Prop) → Mem 64 → Prop}
    {KOut1 KOut2 : BitVec 64 → Mem 64 → Prop}
    (impCb : ∀ cur (K1 K2 : BitVec 64 → Mem 64 → Prop) mx,
      (∀ r m', K1 r m' → K2 r m') → mCb1 cur K1 mx → mCb2 cur K2 mx)
    (impOut : ∀ res m', KOut1 res m' → KOut2 res m') :
    ∀ {n : Nat} {cap stk top cur off : BitVec 64} {up : BitVec 32} {val : BitVec 64}
      {err : BitVec 32} {m : Mem 64},
      mRepLoop Γc rt cp mCb1 KOut1 n cap stk top cur off up val err m →
      mRepLoop Γc rt cp mCb2 KOut2 n cap stk top cur off up val err m := by
  intro n; induction n with
  | zero =>
    intro cap stk top cur off up val err m h
    have hFin : ∀ {res : BitVec 64} {mx : Mem 64},
        Env.InductiveNestedWp2.cFree Γc rt stk
          (Env.InductiveNestedWp2.cCall0 Γc "lk_rep_cache_destroy" ty2 (rt, cp, ())
            (Env.InductiveNestedWp2.cFree Γc rt cp (KOut1 res))) mx →
        Env.InductiveNestedWp2.cFree Γc rt stk
          (Env.InductiveNestedWp2.cCall0 Γc "lk_rep_cache_destroy" ty2 (rt, cp, ())
            (Env.InductiveNestedWp2.cFree Γc rt cp (KOut2 res))) mx := by
      intro res mx ⟨Q1, hc1, hQ1⟩
      refine ⟨Q1, hc1, fun () m1 h1 => ?_⟩
      rcases hQ1 () m1 h1 with ⟨Q2, hc2, hQ2⟩; refine ⟨Q2, hc2, fun () m2 h2 => ?_⟩
      rcases hQ2 () m2 h2 with ⟨Q3, hc3, hQ3⟩
      exact ⟨Q3, hc3, fun () m3 h3 => impOut res m3 (hQ3 () m3 h3)⟩
    have hEx : ∀ {mx : Mem 64},
        (if err ≠ 0#32 then ∃ fu, mRepUnwind Γc rt stk
          (Env.InductiveNestedWp2.cFree Γc rt stk
            (Env.InductiveNestedWp2.cCall0 Γc "lk_rep_cache_destroy" ty2 (rt, cp, ())
              (Env.InductiveNestedWp2.cFree Γc rt cp (KOut1 0#64)))) fu top mx
         else Env.InductiveNestedWp2.cFree Γc rt stk
            (Env.InductiveNestedWp2.cCall0 Γc "lk_rep_cache_destroy" ty2 (rt, cp, ())
              (Env.InductiveNestedWp2.cFree Γc rt cp (KOut1 val))) mx) →
        (if err ≠ 0#32 then ∃ fu, mRepUnwind Γc rt stk
          (Env.InductiveNestedWp2.cFree Γc rt stk
            (Env.InductiveNestedWp2.cCall0 Γc "lk_rep_cache_destroy" ty2 (rt, cp, ())
              (Env.InductiveNestedWp2.cFree Γc rt cp (KOut2 0#64)))) fu top mx
         else Env.InductiveNestedWp2.cFree Γc rt stk
            (Env.InductiveNestedWp2.cCall0 Γc "lk_rep_cache_destroy" ty2 (rt, cp, ())
              (Env.InductiveNestedWp2.cFree Γc rt cp (KOut2 val))) mx) := by
      intro mx hx; by_cases he : err ≠ 0#32
      · rw [ite_eq_left he] at hx ⊢
        rcases hx with ⟨fu, hfu⟩; exact ⟨fu, mRepUnwind_mono_r (fun _ h => hFin h) hfu⟩
      · rw [ite_eq_right he] at hx ⊢; exact hFin hx
    dsimp only [mRepLoop] at h ⊢
    by_cases he0 : err = 0#32
    · rw [ite_eq_left he0] at h ⊢; exact ⟨h.1, h.2.1, hEx h.2.2⟩
    · rw [ite_eq_right he0] at h ⊢; exact hEx h
  | succ n ih =>
    intro cap stk top cur off up val err m h
    dsimp only [mRepLoop] at h ⊢
    rcases h with ⟨he0, hbr⟩; refine ⟨he0, ?_⟩
    by_cases hup : up = 0#32
    · rw [ite_eq_left hup] at hbr ⊢
      rcases hbr with ⟨Q1, hc1, hQ1⟩; refine ⟨Q1, hc1, fun ⟨u, ⟨⟩⟩ m1 h1 => ?_⟩
      have hLook : ∀ {sc : BitVec 32} {hit : BitVec 64} {m2 : Mem 64},
          (if hit ≠ 0#64 then
            Env.InductiveNestedWp2.cInc Γc hit
              (mRepLoop Γc rt cp mCb1 KOut1 n cap stk top cur off 1#32 hit err) m2
           else mCb1 cur (fun r m3 =>
            if r = 2#64 then mRepLoop Γc rt cp mCb1 KOut1 n cap stk top cur off up val 1#32 m3
            else if r ≠ 0#64 then
              mRepCacheIns Γc rt cp cur off r sc
                (mRepLoop Γc rt cp mCb1 KOut1 n cap stk top cur off 1#32 r err) m3
            else Env.InductiveNestedWp2.cTag Γc cur (fun tag m4 =>
              if tag.ule 4#32 = true ∨ tag = 9#32 then
                Env.InductiveNestedWp2.cInc Γc cur
                  (mRepCacheIns Γc rt cp cur off cur sc
                    (mRepLoop Γc rt cp mCb1 KOut1 n cap stk top cur off 1#32 cur err)) m4
              else
                let kPush (cap' stk' : BitVec 64) (m5 : Mem 64) : Prop :=
                  let base := top * 5#64
                  Env.InductiveNestedWp2.mWr64 (stk' + base * 8#64) cur
                    (Env.InductiveNestedWp2.mWr64 (stk' + (base + 1#64) * 8#64) off
                    (Env.InductiveNestedWp2.mWr64 (stk' + (base + 2#64) * 8#64) 0#64
                    (Env.InductiveNestedWp2.mWr64 (stk' + (base + 3#64) * 8#64) 0#64
                    (Env.InductiveNestedWp2.mWr64 (stk' + (base + 4#64) * 8#64) 0#64 (fun m6 =>
                      let top' := top + 1#64
                      let idx : BitVec 32 :=
                        if tag = 5#32 then 0#32
                        else if tag = 6#32 ∨ tag = 7#32 ∨ tag = 8#32 ∨ tag = 10#32 then 1#32
                        else 2#32
                      Env.InductiveNestedWp2.cGet Γc cur idx (fun ch =>
                        mRepLoop Γc rt cp mCb1 KOut1 n cap' stk' top' ch off up val err) m6))))) m5
                if top = cap then
                  let ncap := cap <<< (1 : Nat)
                  if ncap.ule cap = true then
                    mRepLoop Γc rt cp mCb1 KOut1 n cap stk top cur off up val 1#32 m4
                  else if (0x1000000#64 : BitVec 64).ult ncap = true then
                    mRepLoop Γc rt cp mCb1 KOut1 n cap stk top cur off up val 1#32 m4
                  else
                    Env.InductiveNestedWp2.cCall1 Γc "c0_mheap_realloc" ty3 i64
                      (rt, stk, ncap * 40#64, ()) (fun ns m5 =>
                        if ns = 0#64 then
                          mRepLoop Γc rt cp mCb1 KOut1 n cap stk top cur off up val 1#32 m5
                        else kPush ncap ns m5) m4
                else kPush cap stk m4) m3) m2) →
          (if hit ≠ 0#64 then
            Env.InductiveNestedWp2.cInc Γc hit
              (mRepLoop Γc rt cp mCb2 KOut2 n cap stk top cur off 1#32 hit err) m2
           else mCb2 cur (fun r m3 =>
            if r = 2#64 then mRepLoop Γc rt cp mCb2 KOut2 n cap stk top cur off up val 1#32 m3
            else if r ≠ 0#64 then
              mRepCacheIns Γc rt cp cur off r sc
                (mRepLoop Γc rt cp mCb2 KOut2 n cap stk top cur off 1#32 r err) m3
            else Env.InductiveNestedWp2.cTag Γc cur (fun tag m4 =>
              if tag.ule 4#32 = true ∨ tag = 9#32 then
                Env.InductiveNestedWp2.cInc Γc cur
                  (mRepCacheIns Γc rt cp cur off cur sc
                    (mRepLoop Γc rt cp mCb2 KOut2 n cap stk top cur off 1#32 cur err)) m4
              else
                let kPush (cap' stk' : BitVec 64) (m5 : Mem 64) : Prop :=
                  let base := top * 5#64
                  Env.InductiveNestedWp2.mWr64 (stk' + base * 8#64) cur
                    (Env.InductiveNestedWp2.mWr64 (stk' + (base + 1#64) * 8#64) off
                    (Env.InductiveNestedWp2.mWr64 (stk' + (base + 2#64) * 8#64) 0#64
                    (Env.InductiveNestedWp2.mWr64 (stk' + (base + 3#64) * 8#64) 0#64
                    (Env.InductiveNestedWp2.mWr64 (stk' + (base + 4#64) * 8#64) 0#64 (fun m6 =>
                      let top' := top + 1#64
                      let idx : BitVec 32 :=
                        if tag = 5#32 then 0#32
                        else if tag = 6#32 ∨ tag = 7#32 ∨ tag = 8#32 ∨ tag = 10#32 then 1#32
                        else 2#32
                      Env.InductiveNestedWp2.cGet Γc cur idx (fun ch =>
                        mRepLoop Γc rt cp mCb2 KOut2 n cap' stk' top' ch off up val err) m6))))) m5
                if top = cap then
                  let ncap := cap <<< (1 : Nat)
                  if ncap.ule cap = true then
                    mRepLoop Γc rt cp mCb2 KOut2 n cap stk top cur off up val 1#32 m4
                  else if (0x1000000#64 : BitVec 64).ult ncap = true then
                    mRepLoop Γc rt cp mCb2 KOut2 n cap stk top cur off up val 1#32 m4
                  else
                    Env.InductiveNestedWp2.cCall1 Γc "c0_mheap_realloc" ty3 i64
                      (rt, stk, ncap * 40#64, ()) (fun ns m5 =>
                        if ns = 0#64 then
                          mRepLoop Γc rt cp mCb2 KOut2 n cap stk top cur off up val 1#32 m5
                        else kPush ncap ns m5) m4
                else kPush cap stk m4) m3) m2) := by
        intro sc hit m2 hl
        by_cases hhit : hit ≠ 0#64
        · rw [ite_eq_left hhit] at hl ⊢
          rcases hl with ⟨Qi, hci, hQi⟩
          exact ⟨Qi, hci, fun () m3 h3 => ih (hQi () m3 h3)⟩
        rw [ite_eq_right hhit] at hl ⊢
        refine impCb cur _ _ m2 (fun r m3 h3 => ?_) hl
        by_cases hr2 : r = 2#64
        · rw [ite_eq_left hr2] at h3 ⊢; exact ih h3
        rw [ite_eq_right hr2] at h3 ⊢
        by_cases hr0 : r ≠ 0#64
        · rw [ite_eq_left hr0] at h3 ⊢
          exact mRepCacheIns_mono_r (fun _ h => ih h) h3
        rw [ite_eq_right hr0] at h3 ⊢
        rcases h3 with ⟨Qt, hct, hQt⟩; refine ⟨Qt, hct, fun ⟨tag, ⟨⟩⟩ m4 h4 => ?_⟩
        have h4' := hQt (tag, ()) m4 h4; dsimp only at h4' ⊢
        by_cases hlf : tag.ule 4#32 = true ∨ tag = 9#32
        · rw [ite_eq_left hlf] at h4' ⊢
          rcases h4' with ⟨Qi, hci, hQi⟩
          exact ⟨Qi, hci, fun () m5 h5 => mRepCacheIns_mono_r (fun _ h => ih h) (hQi () m5 h5)⟩
        rw [ite_eq_right hlf] at h4' ⊢
        have hPushMap : ∀ {c' s' : BitVec 64} {m5 : Mem 64},
            Env.InductiveNestedWp2.mWr64 (s' + (top * 5#64) * 8#64) cur
              (Env.InductiveNestedWp2.mWr64 (s' + (top * 5#64 + 1#64) * 8#64) off
              (Env.InductiveNestedWp2.mWr64 (s' + (top * 5#64 + 2#64) * 8#64) 0#64
              (Env.InductiveNestedWp2.mWr64 (s' + (top * 5#64 + 3#64) * 8#64) 0#64
              (Env.InductiveNestedWp2.mWr64 (s' + (top * 5#64 + 4#64) * 8#64) 0#64 (fun m6 =>
                let idx : BitVec 32 :=
                  if tag = 5#32 then 0#32
                  else if tag = 6#32 ∨ tag = 7#32 ∨ tag = 8#32 ∨ tag = 10#32 then 1#32 else 2#32
                Env.InductiveNestedWp2.cGet Γc cur idx (fun ch =>
                  mRepLoop Γc rt cp mCb1 KOut1 n c' s' (top + 1#64) ch off up val err) m6))))) m5 →
            Env.InductiveNestedWp2.mWr64 (s' + (top * 5#64) * 8#64) cur
              (Env.InductiveNestedWp2.mWr64 (s' + (top * 5#64 + 1#64) * 8#64) off
              (Env.InductiveNestedWp2.mWr64 (s' + (top * 5#64 + 2#64) * 8#64) 0#64
              (Env.InductiveNestedWp2.mWr64 (s' + (top * 5#64 + 3#64) * 8#64) 0#64
              (Env.InductiveNestedWp2.mWr64 (s' + (top * 5#64 + 4#64) * 8#64) 0#64 (fun m6 =>
                let idx : BitVec 32 :=
                  if tag = 5#32 then 0#32
                  else if tag = 6#32 ∨ tag = 7#32 ∨ tag = 8#32 ∨ tag = 10#32 then 1#32 else 2#32
                Env.InductiveNestedWp2.cGet Γc cur idx (fun ch =>
                  mRepLoop Γc rt cp mCb2 KOut2 n c' s' (top + 1#64) ch off up val err)
                    m6))))) m5 := by
          intro c' s' m5 ⟨o1, R1, hm1, hk1⟩; refine ⟨o1, R1, hm1, fun m6 hm6 => ?_⟩
          rcases hk1 m6 hm6 with ⟨o2, R2, hm2, hk2⟩; refine ⟨o2, R2, hm2, fun m7 hm7 => ?_⟩
          rcases hk2 m7 hm7 with ⟨o3, R3, hm3, hk3⟩; refine ⟨o3, R3, hm3, fun m8 hm8 => ?_⟩
          rcases hk3 m8 hm8 with ⟨o4, R4, hm4, hk4⟩; refine ⟨o4, R4, hm4, fun m9 hm9 => ?_⟩
          rcases hk4 m9 hm9 with ⟨o5, R5, hm5, hk5⟩; refine ⟨o5, R5, hm5, fun m10 hm10 => ?_⟩
          rcases hk5 m10 hm10 with ⟨Qg, hcg, hQg⟩
          exact ⟨Qg, hcg, fun ⟨ch, ⟨⟩⟩ m11 h11 => ih (hQg (ch, ()) m11 h11)⟩
        by_cases htc : top = cap
        · rw [ite_eq_left htc] at h4' ⊢
          by_cases h1 : (cap <<< (1 : Nat)).ule cap = true
          · rw [ite_eq_left h1] at h4' ⊢; exact ih h4'
          rw [ite_eq_right h1] at h4' ⊢
          by_cases h2 : (0x1000000#64 : BitVec 64).ult (cap <<< (1 : Nat)) = true
          · rw [ite_eq_left h2] at h4' ⊢; exact ih h4'
          rw [ite_eq_right h2] at h4' ⊢
          rcases h4' with ⟨Qr, hcr, hQr⟩; refine ⟨Qr, hcr, fun ⟨ns, ⟨⟩⟩ m5 h5 => ?_⟩
          have h5' := hQr (ns, ()) m5 h5; dsimp only at h5' ⊢
          by_cases hns0 : ns = 0#64
          · rw [ite_eq_left hns0] at h5' ⊢; exact ih h5'
          · rw [ite_eq_right hns0] at h5' ⊢; exact hPushMap h5'
        · rw [ite_eq_right htc] at h4' ⊢; exact hPushMap h4'
      have h1' := hQ1 (u, ()) m1 h1; dsimp only at h1' ⊢
      by_cases hu0 : u = 0#32
      · rw [ite_eq_left hu0] at h1' ⊢
        rcases h1' with ⟨Ql, hcl, hQl⟩
        exact ⟨Ql, hcl, fun ⟨hit, ⟨⟩⟩ m2 h2 => hLook (hQl (hit, ()) m2 h2)⟩
      · rw [ite_eq_right hu0] at h1' ⊢; exact hLook h1'
    · rw [ite_eq_right hup] at hbr ⊢
      rcases hbr with ⟨htop, node, R1, hm1, noff, R2, hm2, st, R3, hm3, Qt, hct, hQt⟩
      refine ⟨htop, node, R1, hm1, noff, R2, hm2, st, R3, hm3, Qt, hct, fun ⟨tag, ⟨⟩⟩ m1 h1 => ?_⟩
      have h1' := hQt (tag, ()) m1 h1; dsimp only at h1' ⊢
      by_cases h5 : tag = 5#32
      · rw [ite_eq_left h5] at h1' ⊢
        by_cases hs0 : st = 0#64
        · rw [ite_eq_left hs0] at h1' ⊢
          rcases h1' with ⟨o1, Ra, hma, hka⟩; refine ⟨o1, Ra, hma, fun m2 hm2 => ?_⟩
          rcases hka m2 hm2 with ⟨o2, Rb, hmb, hkb⟩; refine ⟨o2, Rb, hmb, fun m3 hm3 => ?_⟩
          rcases hkb m3 hm3 with ⟨Qg, hcg, hQg⟩
          exact ⟨Qg, hcg, fun ⟨c1, ⟨⟩⟩ m4 h4 => ih (hQg (c1, ()) m4 h4)⟩
        · rw [ite_eq_right hs0] at h1' ⊢
          rcases h1' with ⟨c0, Rc, hmc, Qu, hcu, hQu⟩
          refine ⟨c0, Rc, hmc, Qu, hcu, fun ⟨u, ⟨⟩⟩ m2 h2 => ?_⟩
          rcases hQu (u, ()) m2 h2 with ⟨Qa, hca, hQa⟩
          refine ⟨Qa, hca, fun ⟨nn, ⟨⟩⟩ m3 h3 => ?_⟩
          exact mRepUpdTail_mono_r (fun _ _ _ h => ih h) (hQa (nn, ()) m3 h3)
      rw [ite_eq_right h5] at h1' ⊢
      by_cases h67 : tag = 6#32 ∨ tag = 7#32
      · rw [ite_eq_left h67] at h1' ⊢
        by_cases hs0 : st = 0#64
        · rw [ite_eq_left hs0] at h1' ⊢
          rcases h1' with ⟨o1, Ra, hma, hka⟩; refine ⟨o1, Ra, hma, fun m2 hm2 => ?_⟩
          rcases hka m2 hm2 with ⟨o2, Rb, hmb, hkb⟩; refine ⟨o2, Rb, hmb, fun m3 hm3 => ?_⟩
          rcases hkb m3 hm3 with ⟨Qg, hcg, hQg⟩
          exact ⟨Qg, hcg, fun ⟨c2, ⟨⟩⟩ m4 h4 => ih (hQg (c2, ()) m4 h4)⟩
        · rw [ite_eq_right hs0] at h1' ⊢
          rcases h1' with ⟨c0, Rc, hmc, Qu, hcu, hQu⟩
          refine ⟨c0, Rc, hmc, Qu, hcu, fun ⟨u, ⟨⟩⟩ m2 h2 => ?_⟩
          rcases hQu (u, ()) m2 h2 with ⟨Qa, hca, hQa⟩
          refine ⟨Qa, hca, fun ⟨nn, ⟨⟩⟩ m3 h3 => ?_⟩
          exact mRepUpdTail_mono_r (fun _ _ _ h => ih h) (hQa (nn, ()) m3 h3)
      rw [ite_eq_right h67] at h1' ⊢
      by_cases h8 : tag = 8#32
      · rw [ite_eq_left h8] at h1' ⊢
        by_cases hs0 : st = 0#64
        · rw [ite_eq_left hs0] at h1' ⊢
          rcases h1' with ⟨o1, Ra, hma, hka⟩; refine ⟨o1, Ra, hma, fun m2 hm2 => ?_⟩
          rcases hka m2 hm2 with ⟨o2, Rb, hmb, hkb⟩; refine ⟨o2, Rb, hmb, fun m3 hm3 => ?_⟩
          rcases hkb m3 hm3 with ⟨Qg, hcg, hQg⟩
          exact ⟨Qg, hcg, fun ⟨c2, ⟨⟩⟩ m4 h4 => ih (hQg (c2, ()) m4 h4)⟩
        rw [ite_eq_right hs0] at h1' ⊢
        by_cases hs1 : st = 1#64
        · rw [ite_eq_left hs1] at h1' ⊢
          rcases h1' with ⟨o1, Ra, hma, hka⟩; refine ⟨o1, Ra, hma, fun m2 hm2 => ?_⟩
          rcases hka m2 hm2 with ⟨o2, Rb, hmb, hkb⟩; refine ⟨o2, Rb, hmb, fun m3 hm3 => ?_⟩
          rcases hkb m3 hm3 with ⟨Qg, hcg, hQg⟩
          exact ⟨Qg, hcg, fun ⟨c3, ⟨⟩⟩ m4 h4 => ih (hQg (c3, ()) m4 h4)⟩
        · rw [ite_eq_right hs1] at h1' ⊢
          rcases h1' with ⟨c0, Rc0, hmc0, c1, Rc1, hmc1, Qu, hcu, hQu⟩
          refine ⟨c0, Rc0, hmc0, c1, Rc1, hmc1, Qu, hcu, fun ⟨u, ⟨⟩⟩ m2 h2 => ?_⟩
          rcases hQu (u, ()) m2 h2 with ⟨Qa, hca, hQa⟩
          refine ⟨Qa, hca, fun ⟨nn, ⟨⟩⟩ m3 h3 => ?_⟩
          exact mRepUpdTail_mono_r (fun _ _ _ h => ih h) (hQa (nn, ()) m3 h3)
      · rw [ite_eq_right h8] at h1' ⊢
        rcases h1' with ⟨Qu, hcu, hQu⟩; refine ⟨Qu, hcu, fun ⟨u, ⟨⟩⟩ m2 h2 => ?_⟩
        rcases hQu (u, ()) m2 h2 with ⟨Qa, hca, hQa⟩
        refine ⟨Qa, hca, fun ⟨nn, ⟨⟩⟩ m3 h3 => ?_⟩
        exact mRepUpdTail_mono_r (fun _ _ _ h => ih h) (hQa (nn, ()) m3 h3)

private theorem mReplaceTplAll_map_r {Γc : Env} {rt e : BitVec 64}
    {mCb1 mCb2 : BitVec 64 → (BitVec 64 → Mem 64 → Prop) → Mem 64 → Prop}
    {KOut1 KOut2 : BitVec 64 → Mem 64 → Prop}
    (impCb : ∀ cur (K1 K2 : BitVec 64 → Mem 64 → Prop) mx,
      (∀ r m', K1 r m' → K2 r m') → mCb1 cur K1 mx → mCb2 cur K2 mx)
    (impOut : ∀ res m', KOut1 res m' → KOut2 res m') {m : Mem 64}
    (h : mReplaceTplAll Γc rt e mCb1 KOut1 m) :
    mReplaceTplAll Γc rt e mCb2 KOut2 m := by
  rcases h with ⟨Q1, hc1, hQ1⟩; refine ⟨Q1, hc1, fun ⟨cp, ⟨⟩⟩ m1 h1 => ?_⟩
  have h1' := hQ1 (cp, ()) m1 h1; dsimp only at h1' ⊢
  by_cases hcp0 : cp = 0#64
  · rw [ite_eq_left hcp0] at h1' ⊢; exact impOut 0#64 m1 h1'
  rw [ite_eq_right hcp0] at h1' ⊢
  rcases h1' with ⟨Q2, hc2, hQ2⟩; refine ⟨Q2, hc2, fun () m2 h2 => ?_⟩
  rcases hQ2 () m2 h2 with ⟨Q3, hc3, hQ3⟩; refine ⟨Q3, hc3, fun ⟨stk, ⟨⟩⟩ m3 h3 => ?_⟩
  have h3' := hQ3 (stk, ()) m3 h3; dsimp only at h3' ⊢
  by_cases hstk0 : stk = 0#64
  · rw [ite_eq_left hstk0] at h3' ⊢
    rcases h3' with ⟨Q4, hc4, hQ4⟩; refine ⟨Q4, hc4, fun () m4 h4 => ?_⟩
    rcases hQ4 () m4 h4 with ⟨Q5, hc5, hQ5⟩
    exact ⟨Q5, hc5, fun () m5 h5 => impOut 0#64 m5 (hQ5 () m5 h5)⟩
  · rw [ite_eq_right hstk0] at h3' ⊢
    rcases h3' with ⟨fl, hfl⟩; exact ⟨fl, mRepLoop_map_r impCb impOut hfl⟩

public section

/-! ## 1. Non-Nested Fast-Path Composition into `lkReplaceAllNestedSpec` (`lkIndNestedPreK 9`) -/

/-- **Non-Nested Callback Walker (`lkReplaceAllNestedCb_nonNested`)**:
wires `MR 104`'s `lkReplaceIfNestedSpec_nonNested` (and
`lkIsNestedInductiveAppSpec_nonNested_false`) directly into `lkReplaceAllNestedCb`
(`lkIndNestedPreK 9 Γext Ψ ro`), proving `hasV = false` on every `ok = true` exit (so
`cDec rt 1#64 (K v)` is dead code!) and `err ≠ 0#32` on every `ok = false` exit! -/
theorem lkReplaceAllNestedCb_nonNested {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt ctx cur : BitVec 64} {K1 K2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hNoHit : ∀ {st arg : BitVec 64} {mx : Mem 64} {K : BitVec 64 → Mem 64 → Prop},
      Env.InductiveNestedWp2.mFindNestedInArg (lkIndNestedPreK 6 Γext Ψ ro) rt st arg K mx →
      Env.InductiveNestedWp2.mFindNestedInArg (lkIndNestedPreK 6 Γext Ψ ro) rt st arg
        (fun fnd my => K fnd my ∧ (fnd = 0#64 ∨ fnd = 2#64)) mx)
    (imp : ∀ r m', (r = 0#64 ∨ r = 2#64) → K1 r m' → K2 r m')
    (hCb : lkReplaceAllNestedCb (lkIndNestedPreK 9 Γext Ψ ro) rt ctx cur K1 m) :
    lkReplaceAllNestedCb (lkIndNestedPreK 9 Γext Ψ ro) rt ctx cur K2 m := by
  rcases hCb with ⟨st, R1, hm1, lctx, R2, hm2, asVec, R3, hm3, Q0, hc0, hQ0⟩
  obtain ⟨Q1, hRepIf, hQ1⟩ := lkIndNestedPre9_unwrap_replaceIf hc0
  have hRepIf' := lkReplaceIfNestedSpec_nonNested (hNoHit := fun h => hNoHit h) hRepIf
  refine ⟨st, R1, hm1, lctx, R2, hm2, asVec, R3, hm3, _,
    lkIndNestedPre9_enter_replaceIf hRepIf', ?_⟩
  rintro ⟨ok, hasV, v, err, ⟨⟩⟩ m1 ⟨hq1, rfl, _⟩
  have h1 := hQ0 (ok, false, v, err, ()) m1 (hQ1 _ m1 hq1); dsimp only at h1 ⊢
  cases ok
  · simp only [↓reduceIte] at h1 ⊢
    rcases h1 with ⟨old, Rw, hmw, hkw⟩
    exact ⟨old, Rw, hmw, fun m' hm' => imp 2#64 m' (Or.inr rfl) (hkw m' hm')⟩
  · simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
    exact imp 0#64 m1 (Or.inl rfl) h1

/-- **Compiled `replace_all_nested` Non-Nested Fast-Path & Error-Nonzero Theorem
(`lkReplaceAllNestedSpec_err_nz_nonNested`)**:
walks ALL of real compiled `lkReplaceAllNestedSpec (lkIndNestedPreK 9 Γext Ψ ro)`, wiring
`lkReplaceAllNestedCb_nonNested` directly into `mReplaceTplAll` and proving `okR = false →
errR ≠ 0#32` across EVERY exit (via `cell32` determinism at `ctx + 24`)! -/
theorem lkReplaceAllNestedSpec_err_nz_nonNested {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt st lctx asVec e : BitVec 64} {m : Mem 64} {Q : Post tyExpE}
    (hNoHit : ∀ {st' arg : BitVec 64} {mx : Mem 64} {K : BitVec 64 → Mem 64 → Prop},
      Env.InductiveNestedWp2.mFindNestedInArg (lkIndNestedPreK 6 Γext Ψ ro) rt st' arg K mx →
      Env.InductiveNestedWp2.mFindNestedInArg (lkIndNestedPreK 6 Γext Ψ ro) rt st' arg
        (fun fnd my => K fnd my ∧ (fnd = 0#64 ∨ fnd = 2#64)) mx)
    (hSpec : lkReplaceAllNestedSpec (lkIndNestedPreK 9 Γext Ψ ro)
      (rt, st, lctx, asVec, e, ()) m Q (fun _ _ _ _ => False)) :
    lkReplaceAllNestedSpec (lkIndNestedPreK 9 Γext Ψ ro) (rt, st, lctx, asVec, e, ()) m
      (fun (okR, r, errR, ()) m' => Q (okR, r, errR, ()) m' ∧ (okR = false → errR ≠ 0#32))
      (fun _ _ _ _ => False) := by
  dsimp only [lkReplaceAllNestedSpec] at hSpec ⊢
  rcases hSpec with ⟨Qm, hcm, hQm⟩; refine ⟨Qm, hcm, fun ⟨ctx, ⟨⟩⟩ m1 h1 => ?_⟩
  have h1' := hQm (ctx, ()) m1 h1; dsimp only at h1' ⊢
  by_cases hctx0 : ctx = 0#64
  · rw [ite_eq_left hctx0] at h1' ⊢; exact ⟨h1', fun _ => by decide⟩
  rw [ite_eq_right hctx0] at h1' ⊢
  rcases h1' with ⟨o1, R1, hm1, hk1⟩; refine ⟨o1, R1, hm1, fun m2 hm2 => ?_⟩
  rcases hk1 m2 hm2 with ⟨o2, R2, hm2', hk2⟩; refine ⟨o2, R2, hm2', fun m3 hm3 => ?_⟩
  rcases hk2 m3 hm3 with ⟨o3, R3, hm3', hk3⟩; refine ⟨o3, R3, hm3', fun m4 hm4 => ?_⟩
  rcases hk3 m4 hm4 with ⟨o4, R4, hm4', hk4⟩; refine ⟨o4, R4, hm4', fun m5 hm5 => ?_⟩
  rcases hk4 m5 hm5 with ⟨o5, R5, hm5', hk5⟩; refine ⟨o5, R5, hm5', fun m6 hm6 => ?_⟩
  refine mReplaceTplAll_map_r (Γc := lkIndNestedPreK 9 Γext Ψ ro)
    (mCb1 := lkReplaceAllNestedCb (lkIndNestedPreK 9 Γext Ψ ro) rt ctx)
    (mCb2 := lkReplaceAllNestedCb (lkIndNestedPreK 9 Γext Ψ ro) rt ctx)
    (fun cur K1 K2 mx imp hCb =>
      lkReplaceAllNestedCb_nonNested (hNoHit := fun h => hNoHit h) (fun r m' _ h => imp r m' h) hCb)
    (fun res m7 h7 => ?_) (hk5 m6 hm6)
  by_cases hr0 : res = 0#64
  · rw [ite_eq_left hr0] at h7 ⊢
    rcases h7 with ⟨ec, Rec, hmec, hec⟩; refine ⟨ec, Rec, hmec, ?_⟩
    by_cases hec0 : ec ≠ 0#32
    · rw [ite_eq_left hec0] at hec ⊢
      rcases hec with ⟨ec2, Rec2, hmec2, Qf, hcf, hQf⟩
      have heq : ec2 = ec := cell32_eq_of_mem_r hmec2 hmec
      exact ⟨ec2, Rec2, hmec2, Qf, hcf, fun () m8 h8 => ⟨hQf () m8 h8, fun _ => heq ▸ hec0⟩⟩
    · rw [ite_eq_right hec0] at hec ⊢
      rcases hec with ⟨Qf, hcf, hQf⟩
      exact ⟨Qf, hcf, fun () m8 h8 => ⟨hQf () m8 h8, fun _ => by decide⟩⟩
  · rw [ite_eq_right hr0] at h7 ⊢
    rcases h7 with ⟨Qf, hcf, hQf⟩
    exact ⟨Qf, hcf, fun () m8 h8 => ⟨hQf () m8 h8, fun hf => absurd hf (by decide)⟩⟩

/-! ## 2. Non-Nested Fast-Path Composition into `lkNestedRunSpec` (`lkIndNestedPreK 11`) -/

/-- **Compiled `elim_nested_inductive_fn::run` Non-Nested & Error-Nonzero Mapper
(`lkNestedRunSpec_map_err_nz_nonNested`)**:
composes ALL `3` `MR 104` standalone walkers (`lkIsNestedInductiveAppSpec_nonNested_false`,
`lkReplaceIfNestedSpec_nonNested`, `lkNestedGetParamsSpec_err_nz`) + our
`lkReplaceAllNestedSpec_err_nz_nonNested` + `mLctxMkBinder` (`"lk_lctx_mk_pi"`) directly into real
compiled `lkNestedRunSpec (lkIndNestedPreK 11 Γext Ψ ro)`, lifting ANY postcondition `Q` to `Q2`
with `okR = false → errR ≠ 0#32` across EVERY SINGLE EXIT! -/
theorem lkNestedRunSpec_map_err_nz_nonNested {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt st : BitVec 64} {m : Mem 64} {Q Q2 : Post tyExpE}
    (hNoHit : ∀ {st' arg : BitVec 64} {mx : Mem 64} {K : BitVec 64 → Mem 64 → Prop},
      Env.InductiveNestedWp2.mFindNestedInArg (lkIndNestedPreK 6 Γext Ψ ro) rt st' arg K mx →
      Env.InductiveNestedWp2.mFindNestedInArg (lkIndNestedPreK 6 Γext Ψ ro) rt st' arg
        (fun fnd my => K fnd my ∧ (fnd = 0#64 ∨ fnd = 2#64)) mx)
    (imp : ∀ okR decl' errR m',
      Q (okR, decl', errR, ()) m' → (okR = false → errR ≠ 0#32) → Q2 (okR, decl', errR, ()) m')
    (hSpec : lkNestedRunSpec (lkIndNestedPreK 11 Γext Ψ ro) (rt, st, ()) m Q
      (fun _ _ _ _ => False)) :
    lkNestedRunSpec (lkIndNestedPreK 11 Γext Ψ ro) (rt, st, ()) m Q2
      (fun _ _ _ _ => False) := by
  let Γ11 := lkIndNestedPreK 11 Γext Ψ ro
  have hCtors : ∀ {t0 it newCtors : BitVec 64} {K1 K2 : Mem 64 → Prop} {fuelC : Nat}
      {cs : BitVec 64} {mx : Mem 64},
      (∀ m', K1 m' → K2 m') →
      lkRunCtorsLoop Γ11 rt st t0 it newCtors Q K1 fuelC cs mx →
      lkRunCtorsLoop Γ11 rt st t0 it newCtors Q2 K2 fuelC cs mx := by
    intro t0 it newCtors K1 K2 fuelC
    induction fuelC with
    | zero => intro cs mx impK ⟨hSc, hK⟩; exact ⟨hSc, impK _ hK⟩
    | succ nc ih =>
      intro cs mx impK ⟨hne, hns, Q1, hc1, hQ1⟩
      have hClean : ∀ {ec : BitVec 32} {my : Mem 64}, ec ≠ 0#32 →
          Env.InductiveNestedWp2.cDelVec Γ11 rt newCtors
            (cDecMany Γ11 rt [it, t0] (fun m1 => Q (false, 0#64, ec, ()) m1)) my →
          Env.InductiveNestedWp2.cDelVec Γ11 rt newCtors
            (cDecMany Γ11 rt [it, t0] (fun m1 => Q2 (false, 0#64, ec, ()) m1)) my := by
        intro ec my hec ⟨Qv, hcv, hQv⟩
        exact ⟨Qv, hcv, fun () m1 h1 =>
          cDecMany_mono_r (fun m2 hq => imp false 0#64 ec m2 hq fun _ => hec) (hQv () m1 h1)⟩
      refine ⟨hne, hns, Q1, hc1, fun ⟨cd, ⟨⟩⟩ m1 h1 => ?_⟩
      rcases hQ1 (cd, ()) m1 h1 with ⟨Q2, hc2, hQ2⟩; refine ⟨Q2, hc2, fun ⟨cn, ⟨⟩⟩ m2 h2 => ?_⟩
      rcases hQ2 (cn, ()) m2 h2 with ⟨pool, Rp, hmp, Q3, hc3, hQ3⟩
      refine ⟨pool, Rp, hmp, Q3, hc3, fun ⟨lc, ⟨⟩⟩ m3 h3 => ?_⟩
      have h3' := hQ3 (lc, ()) m3 h3; dsimp only at h3' ⊢
      by_cases hlc0 : lc = 0#64
      · rw [ite_eq_left hlc0] at h3' ⊢
        rcases h3' with ⟨Qd, hcd, hQd⟩
        exact ⟨Qd, hcd, fun r m4 h4 => hClean (by decide) (hQd r m4 h4)⟩
      rw [ite_eq_right hlc0] at h3' ⊢
      rcases h3' with ⟨Q4, hc4, hQ4⟩; refine ⟨Q4, hc4, fun () m4 h4 => ?_⟩
      rcases hQ4 () m4 h4 with ⟨Q5, hc5, hQ5⟩; refine ⟨Q5, hc5, fun ⟨asVec, ⟨⟩⟩ m5 h5 => ?_⟩
      have h5' := hQ5 (asVec, ()) m5 h5; dsimp only at h5' ⊢
      by_cases hav0 : asVec = 0#64
      · rw [ite_eq_left hav0] at h5' ⊢
        rcases h5' with ⟨Ql, hcl, hQl⟩; refine ⟨Ql, hcl, fun () m6 h6 => ?_⟩
        rcases hQl () m6 h6 with ⟨Qd, hcd, hQd⟩
        exact ⟨Qd, hcd, fun r m7 h7 => hClean (by decide) (hQd r m7 h7)⟩
      rw [ite_eq_right hav0] at h5' ⊢
      rcases h5' with ⟨Q6, hc6, hQ6⟩; refine ⟨Q6, hc6, fun ⟨cty, ⟨⟩⟩ m6 h6 => ?_⟩
      rcases hQ6 (cty, ()) m6 h6 with ⟨Qgp, hcgp, hQgp⟩
      obtain ⟨Qgp1, hGP, hQgp1⟩ := lkIndNestedPre11_unwrap_getParams hcgp
      refine ⟨_, lkIndNestedPre11_enter_getParams (lkNestedGetParamsSpec_err_nz hGP), ?_⟩
      rintro ⟨okP, cty1, errP, ⟨⟩⟩ m7 ⟨hgp1, herrP⟩
      have h7 := hQgp (okP, cty1, errP, ()) m7 (hQgp1 _ m7 hgp1); dsimp only at h7 ⊢
      cases okP
      · simp only [↓reduceIte] at h7 ⊢
        rcases h7 with ⟨Qv, hcv, hQv⟩; refine ⟨Qv, hcv, fun () m8 h8 => ?_⟩
        rcases hQv () m8 h8 with ⟨Ql, hcl, hQl⟩; refine ⟨Ql, hcl, fun () m9 h9 => ?_⟩
        rcases hQl () m9 h9 with ⟨Qd, hcd, hQd⟩
        exact ⟨Qd, hcd, fun r m10 h10 => hClean (herrP rfl) (hQd r m10 h10)⟩
      simp only [Bool.true_eq_false, ↓reduceIte] at h7 ⊢
      rcases h7 with ⟨Qra, hcra, hQra⟩
      obtain ⟨Qra1, hRA, hQra1⟩ := lkIndNestedPre11_unwrap_replaceAll hcra
      have hRA' := lkReplaceAllNestedSpec_err_nz_nonNested (hNoHit := fun h => hNoHit h) hRA
      refine ⟨_, lkIndNestedPre11_enter_replaceAll hRA', ?_⟩
      rintro ⟨okR, cty2, errR, ⟨⟩⟩ m8 ⟨hra1, herrR⟩
      have h8 := hQra (okR, cty2, errR, ()) m8 (hQra1 _ m8 hra1); dsimp only at h8 ⊢
      cases okR
      · simp only [↓reduceIte] at h8 ⊢
        rcases h8 with ⟨Qd1, hcd1, hQd1⟩; refine ⟨Qd1, hcd1, fun r1 m9 h9 => ?_⟩
        rcases hQd1 r1 m9 h9 with ⟨Qv, hcv, hQv⟩; refine ⟨Qv, hcv, fun () m10 h10 => ?_⟩
        rcases hQv () m10 h10 with ⟨Ql, hcl, hQl⟩; refine ⟨Ql, hcl, fun () m11 h11 => ?_⟩
        rcases hQl () m11 h11 with ⟨Qd2, hcd2, hQd2⟩
        exact ⟨Qd2, hcd2, fun r2 m12 h12 => hClean (herrR rfl) (hQd2 r2 m12 h12)⟩
      simp only [Bool.true_eq_false, ↓reduceIte] at h8 ⊢
      rcases h8 with ⟨asSz, Rsz, hmsz, asD, Rd, hmd, hBind⟩
      refine ⟨asSz, Rsz, hmsz, asD, Rd, hmd, mLctxMkBinder_mono_r ?_ ?_ hBind⟩
      · intro ec m9 hec hdm
        refine cDecMany_mono_r (fun m10 ⟨Qv, hcv, hQv⟩ =>
          ⟨Qv, hcv, fun () m11 h11 => ?_⟩) hdm
        rcases hQv () m11 h11 with ⟨Ql, hcl, hQl⟩; refine ⟨Ql, hcl, fun () m12 h12 => ?_⟩
        rcases hQl () m12 h12 with ⟨Qd, hcd, hQd⟩
        exact ⟨Qd, hcd, fun r m13 h13 => hClean hec (hQd r m13 h13)⟩
      · intro newCty m9 _ hdm
        refine cDecMany_mono_r (fun m10 ⟨Qv, hcv, hQv⟩ =>
          ⟨Qv, hcv, fun () m11 h11 => ?_⟩) hdm
        rcases hQv () m11 h11 with ⟨Ql, hcl, hQl⟩; refine ⟨Ql, hcl, fun () m12 h12 => ?_⟩
        rcases hQl () m12 h12 with ⟨Qi, hci, hQi⟩; refine ⟨Qi, hci, fun () m13 h13 => ?_⟩
        rcases hQi () m13 h13 with ⟨Qmk, hcmk, hQmk⟩
        refine ⟨Qmk, hcmk, fun ⟨ncd, ⟨⟩⟩ m14 h14 => ?_⟩
        have h14' := hQmk (ncd, ()) m14 h14; dsimp only at h14' ⊢
        by_cases hncd0 : ncd = 0#64
        · rw [ite_eq_left hncd0] at h14' ⊢
          rcases h14' with ⟨Qd, hcd, hQd⟩
          exact ⟨Qd, hcd, fun r m15 h15 => hClean (by decide) (hQd r m15 h15)⟩
        rw [ite_eq_right hncd0] at h14' ⊢
        rcases h14' with ⟨Qp, hcp, hQp⟩; refine ⟨Qp, hcp, fun ⟨okPush, ⟨⟩⟩ m15 h15 => ?_⟩
        have h15' := hQp (okPush, ()) m15 h15; dsimp only at h15' ⊢
        by_cases hokp : okPush = 0#32
        · rw [ite_eq_left hokp] at h15' ⊢
          exact cDecMany_mono_r (fun _ h => hClean (by decide) h) h15'
        · rw [ite_eq_right hokp] at h15' ⊢
          rcases h15' with ⟨Qt, hct, hQt⟩
          exact ⟨Qt, hct, fun ⟨cs', ⟨⟩⟩ m16 h16 =>
            cDecMany_mono_r (fun _ h => ih impK h) (hQt (cs', ()) m16 h16)⟩
  have hOuter : ∀ {t0 : BitVec 64} {fuel : Nat} {idx : BitVec 64} {mx : Mem 64},
      lkRunOuterLoop Γ11 rt st t0 Q fuel idx mx →
      lkRunOuterLoop Γ11 rt st t0 Q2 fuel idx mx := by
    intro t0 fuel; induction fuel with
    | zero =>
      intro idx mx ⟨ntSz, Rsz, hmsz, hF, ntD, Rd, hmd, ntSz2, Rsz2, hmsz2, Qv, hcv, hQv⟩
      refine ⟨ntSz, Rsz, hmsz, hF, ntD, Rd, hmd, ntSz2, Rsz2, hmsz2, Qv, hcv,
        fun ⟨typesList, ⟨⟩⟩ m2 h2 => ?_⟩
      have h2' := hQv (typesList, ()) m2 h2; dsimp only at h2' ⊢
      by_cases htl0 : typesList = 0#64
      · rw [ite_eq_left htl0] at h2' ⊢
        rcases h2' with ⟨Qd, hcd, hQd⟩
        exact ⟨Qd, hcd, fun r m3 h3 => imp false 0#64 1#32 m3 (hQd r m3 h3) fun _ => by decide⟩
      rw [ite_eq_right htl0] at h2' ⊢
      rcases h2' with ⟨lps1, Rl1, hml1, Qi, hci, hQi⟩
      refine ⟨lps1, Rl1, hml1, Qi, hci, fun () m3 h3 => ?_⟩
      rcases hQi () m3 h3 with ⟨lps2, Rl2, hml2, np, Rnp, hmnp, Qb, hcb, hQb⟩
      refine ⟨lps2, Rl2, hml2, np, Rnp, hmnp, Qb, hcb, fun ⟨npBox, ⟨⟩⟩ m4 h4 => ?_⟩
      rcases hQb (npBox, ()) m4 h4 with ⟨isUns, Ru, hmu, Qmk, hcmk, hQmk⟩
      refine ⟨isUns, Ru, hmu, Qmk, hcmk, fun ⟨decl, ⟨⟩⟩ m5 h5 => ?_⟩
      refine cDecMany_mono_r (fun m6 h6 => ?_) (hQmk (decl, ()) m5 h5)
      by_cases hd0 : decl = 0#64
      · rw [ite_eq_left hd0] at h6 ⊢; exact imp false 0#64 1#32 m6 h6 fun _ => by decide
      · rw [ite_eq_right hd0] at h6 ⊢
        exact imp true decl 0#32 m6 h6 fun hf => absurd hf (by decide)
    | succ n ih =>
      intro idx mx ⟨ntSz, Rsz, hmsz, hT, ntD, Rd, hmd, it, Rit, hmit, Qi, hci, hQi⟩
      refine ⟨ntSz, Rsz, hmsz, hT, ntD, Rd, hmd, it, Rit, hmit, Qi, hci, fun () m2 h2 => ?_⟩
      rcases hQi () m2 h2 with ⟨Qn, hcn, hQn⟩; refine ⟨Qn, hcn, fun ⟨newCtors, ⟨⟩⟩ m3 h3 => ?_⟩
      have h3' := hQn (newCtors, ()) m3 h3; dsimp only at h3' ⊢
      by_cases hnc0 : newCtors = 0#64
      · rw [ite_eq_left hnc0] at h3' ⊢
        exact cDecMany_mono_r (fun m4 hq => imp false 0#64 1#32 m4 hq fun _ => by decide) h3'
      rw [ite_eq_right hnc0] at h3' ⊢
      rcases h3' with ⟨Qc, hcc, hQc⟩; refine ⟨Qc, hcc, fun ⟨cs0, ⟨⟩⟩ m4 h4 => ?_⟩
      rcases hQc (cs0, ()) m4 h4 with ⟨fuelC, hC⟩
      refine ⟨fuelC, hCtors (fun m5 ⟨ncD, R1, hm1, ncSz, R2, hm2, Ql, hcl, hQl⟩ => ?_) hC⟩
      refine ⟨ncD, R1, hm1, ncSz, R2, hm2, Ql, hcl, fun ⟨ncList, ⟨⟩⟩ m6 h6 => ?_⟩
      have h6' := hQl (ncList, ()) m6 h6; dsimp only at h6' ⊢
      by_cases hnl0 : ncList = 0#64
      · rw [ite_eq_left hnl0] at h6' ⊢
        rcases h6' with ⟨Qd, hcd, hQd⟩
        exact ⟨Qd, hcd, fun () m7 h7 =>
          cDecMany_mono_r (fun m8 hq => imp false 0#64 1#32 m8 hq fun _ => by decide)
            (hQd () m7 h7)⟩
      rw [ite_eq_right hnl0] at h6' ⊢
      rcases h6' with ⟨Q0, hc0, hQ0⟩; refine ⟨Q0, hc0, fun ⟨f0, ⟨⟩⟩ m7 h7 => ?_⟩
      rcases hQ0 (f0, ()) m7 h7 with ⟨Q1, hc1, hQ1⟩; refine ⟨Q1, hc1, fun ⟨f1, ⟨⟩⟩ m8 h8 => ?_⟩
      rcases hQ1 (f1, ()) m8 h8 with ⟨Q2, hc2, hQ2⟩; refine ⟨Q2, hc2, fun ⟨f2, ⟨⟩⟩ m9 h9 => ?_⟩
      rcases hQ2 (f2, ()) m9 h9 with ⟨Q3, hc3, hQ3⟩; refine ⟨Q3, hc3, fun ⟨f3, ⟨⟩⟩ m10 h10 => ?_⟩
      rcases hQ3 (f3, ()) m10 h10 with ⟨Q4, hc4, hQ4⟩; refine ⟨Q4, hc4, fun ⟨f4, ⟨⟩⟩ m11 h11 => ?_⟩
      rcases hQ4 (f4, ()) m11 h11 with ⟨Qnm, hcnm, hQnm⟩
      refine ⟨Qnm, hcnm, fun ⟨itNm, ⟨⟩⟩ m12 h12 => ?_⟩
      rcases hQnm (itNm, ()) m12 h12 with ⟨Qi1, hci1, hQi1⟩
      refine ⟨Qi1, hci1, fun () m13 h13 => ?_⟩
      rcases hQi1 () m13 h13 with ⟨Qty, hcty, hQty⟩
      refine ⟨Qty, hcty, fun ⟨itTy, ⟨⟩⟩ m14 h14 => ?_⟩
      rcases hQty (itTy, ()) m14 h14 with ⟨Qi2, hci2, hQi2⟩
      refine ⟨Qi2, hci2, fun () m15 h15 => ?_⟩
      rcases hQi2 () m15 h15 with ⟨Qmk, hcmk, hQmk⟩
      refine ⟨Qmk, hcmk, fun ⟨newIt, ⟨⟩⟩ m16 h16 => ?_⟩
      have h16' := hQmk (newIt, ()) m16 h16; dsimp only at h16' ⊢
      by_cases hni0 : newIt = 0#64
      · rw [ite_eq_left hni0] at h16' ⊢
        rcases h16' with ⟨Qd, hcd, hQd⟩; refine ⟨Qd, hcd, fun r m17 h17 => ?_⟩
        rcases hQd r m17 h17 with ⟨Qv, hcv, hQv⟩
        exact ⟨Qv, hcv, fun () m18 h18 =>
          cDecMany_mono_r (fun m19 hq => imp false 0#64 1#32 m19 hq fun _ => by decide)
            (hQv () m18 h18)⟩
      rw [ite_eq_right hni0] at h16' ⊢
      rcases h16' with ⟨d1, Rd1, hmd1, oldIt, Rold, hmold, d2, Rd2, hmd2, ow, Row, hmow, hkow⟩
      refine ⟨d1, Rd1, hmd1, oldIt, Rold, hmold, d2, Rd2, hmd2, ow, Row, hmow, fun m17 hm17 => ?_⟩
      rcases hkow m17 hm17 with ⟨Qd, hcd, hQd⟩; refine ⟨Qd, hcd, fun r m18 h18 => ?_⟩
      refine cDecMany_mono_r (fun m19 ⟨Qv, hcv, hQv⟩ =>
        ⟨Qv, hcv, fun () m20 h20 => ?_⟩) (hQd r m18 h18)
      rcases hQv () m20 h20 with ⟨Qd2, hcd2, hQd2⟩
      exact ⟨Qd2, hcd2, fun r2 m21 h21 => ih (hQd2 r2 m21 h21)⟩
  dsimp only [lkNestedRunSpec] at hSpec ⊢
  rcases hSpec with ⟨ntSz, Rsz, hmsz, hbr⟩; refine ⟨ntSz, Rsz, hmsz, ?_⟩
  by_cases h0 : ntSz = 0#64
  · rw [ite_eq_left h0] at hbr ⊢; exact imp false 0#64 2#32 m hbr fun _ => by decide
  rw [ite_eq_right h0] at hbr ⊢
  rcases hbr with ⟨ntD, Rd, hmd, nt0, R0, hm0, Qt, hct, hQt⟩
  refine ⟨ntD, Rd, hmd, nt0, R0, hm0, Qt, hct, fun ⟨ty0, ⟨⟩⟩ m1 h1 => ?_⟩
  rcases hQt (ty0, ()) m1 h1 with ⟨Qgp, hcgp, hQgp⟩
  obtain ⟨Qgp1, hGP, hQgp1⟩ := lkIndNestedPre11_unwrap_getParams hcgp
  refine ⟨_, lkIndNestedPre11_enter_getParams (lkNestedGetParamsSpec_err_nz hGP), ?_⟩
  rintro ⟨okG, t0, errG, ⟨⟩⟩ m2 ⟨hgp1, herrG⟩
  have h2 := hQgp (okG, t0, errG, ()) m2 (hQgp1 _ m2 hgp1); dsimp only at h2 ⊢
  cases okG
  · simp only [↓reduceIte] at h2 ⊢; exact imp false 0#64 errG m2 h2 fun _ => herrG rfl
  · simp only [Bool.true_eq_false, ↓reduceIte] at h2 ⊢
    rcases h2 with ⟨fuel, hL⟩; exact ⟨fuel, hOuter hL⟩

/-- Direct specialization of `lkNestedRunSpec_map_err_nz_nonNested` producing
`Q (okR, decl', errR, ()) m' ∧ (okR = false → errR ≠ 0#32)`. -/
theorem lkNestedRunSpec_err_nz_nonNested {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st : BitVec 64} {m : Mem 64} {Q : Post tyExpE}
    (hNoHit : ∀ {st' arg : BitVec 64} {mx : Mem 64} {K : BitVec 64 → Mem 64 → Prop},
      Env.InductiveNestedWp2.mFindNestedInArg (lkIndNestedPreK 6 Γext Ψ ro) rt st' arg K mx →
      Env.InductiveNestedWp2.mFindNestedInArg (lkIndNestedPreK 6 Γext Ψ ro) rt st' arg
        (fun fnd my => K fnd my ∧ (fnd = 0#64 ∨ fnd = 2#64)) mx)
    (hSpec : lkNestedRunSpec (lkIndNestedPreK 11 Γext Ψ ro) (rt, st, ()) m Q
      (fun _ _ _ _ => False)) :
    lkNestedRunSpec (lkIndNestedPreK 11 Γext Ψ ro) (rt, st, ()) m
      (fun (okR, decl', errR, ()) m' => Q (okR, decl', errR, ()) m' ∧ (okR = false → errR ≠ 0#32))
      (fun _ _ _ _ => False) :=
  lkNestedRunSpec_map_err_nz_nonNested (hNoHit := fun h => hNoHit h)
    (fun _ _ _ _ hq herr => ⟨hq, herr⟩) hSpec

/-! ## 3. Reduced `SfNestedInner7TailBundle` & Headline `LkIndPhase1NestedWrapFaithful` Assembly -/

/-- **Strictly Reduced Tail Bundle (`SfNestedTailCloseReducedBundle`)**:
eliminates from `MR 104`'s `SfNestedInner7TailBundle`:
- `checkUnif` error-nonzero (`ok = false → err ≠ 0#32`, discharged unconditionally by
  `lkCheckUniformIndOccsSpec_err_nz`),
- all `6` pre-`lparams_to_levels` steps & OOM exits of `stateNew_postPfx` (discharged by
  `lkNestedStateNew_walk_postPfx_to_lvls`),
- all `elim_run_body` error-nonzero exits + non-nested `replace_all_nested` dead-aux-branch
  elimination (discharged by `lkNestedRunSpec_err_nz_nonNested`),
isolating ONLY the remaining legacy-`LkBaseWorld` / post-`lk_decl_mk_induct` preservation leaves! -/
structure SfNestedTailCloseReducedBundle (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : Env.InductiveCicBridge.LkHeapDen) (DenIndDecl : Mem 64 → BitVec 64 → Prop)
    (addrs : LkTcCallbackAddrs) (H0 : LkHeapMap) (Roots : BitVec 64 → Prop)
    (ExtFrameH : LkHeapMap → Mem 64 → Prop) (kept : List (BitVec 64 × BitVec 64))
    (KeepExtra : LkHeapMap → Mem 64 → Prop)
    (rt pool envPtr declPtr opsPtr : BitVec 64)
    (lkenv : LkEnv) (tys : List LkInductiveType) : Prop where
  den_eq : den.denEnv = sfOpsDenEnvFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
    ExtFrameH (fun H mx => KeepExtra H mx ∧ SfScratchOwned (sfScratchOwn rt) kept mx)
  keep_pres : ∀ H m1 m2, KeepExtra H m1 →
    (∃ R1, (LkLiveHeapExtCore rt H ⋆ R1) m1) → (∃ R2, (LkLiveHeapExtCore rt H ⋆ R2) m2) →
    KeepExtra H m2
  struct_ext_safe :
    ∀ {e : BitVec 64} {m : Mem 64} {Q : Post [i32]},
      den.denEnv m envPtr lkenv → DenIndDecl m declPtr →
      Γext "lk_expr_check_structural" ty2 [i32] (rt, e, ()) m Q (fun _ _ _ _ => False) →
      Γext "lk_expr_check_structural" ty2 [i32] (rt, e, ()) m
        (fun r m' => Q r m' ∧ den.denEnv m' envPtr lkenv ∧ DenIndDecl m' declPtr)
        (fun _ _ _ _ => False)
  noNest_base :
    ∀ {m : Mem 64}, den.denEnv m envPtr lkenv → DenIndDecl m declPtr →
      ∃ regs0 live0 rm0 mFix0,
        (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ Eq mFix0) m ∧
        (∀ regs' rm' m1, SameRegionsGeom regs0 regs' →
          (MultiHeapInv rt regs' live0 ⋆ lkRtMetaMem rt rm' ⋆ Eq mFix0) m1 →
          den.denEnv m1 envPtr lkenv ∧ DenIndDecl m1 declPtr) ∧
        (∀ s cap1 regs1 rm1 m1 Q0,
          SameRegionsGeom regs0 regs1 → s ≠ 0#64 → isTaggedScalar s = false → live0 s = none →
          (MultiHeapInv rt regs1 (live0.insert s cap1) ⋆ lkRtMetaMem rt rm1 ⋆
           LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
           cell64 (s + 8#64) (BitVec.ofNat 64 (lkNestedBytes.length + 1)) ⋆
           cell64 (s + 16#64) (BitVec.ofNat 64 (lkNestedBytes.length + 1)) ⋆
           cell64 (s + 24#64) (BitVec.ofNat 64 lkNestedBytes.length) ⋆
           bytes (s + 32#64) (lkNestedBytes ++ [0]) ⋆
           region (s + BitVec.ofNat 64 (32 + (lkNestedBytes.length + 1)))
             (cap1 - (32 + (lkNestedBytes.length + 1))) ⋆ Eq mFix0) m1 →
          lkDecCoreSpec (rt, s, ()) m1 Q0 (fun _ _ _ _ => False) →
          lkDecCoreSpec (rt, s, ()) m1
            (fun r m' => Q0 r m' ∧ den.denEnv m' envPtr lkenv ∧ DenIndDecl m' declPtr)
            (fun _ _ _ _ => False)) ∧
        (∀ s cap1 pfx cap2 preH bs regs2 rm2 m2 Q0,
          SameRegionsGeom regs0 regs2 →
          s ≠ 0#64 → pfx ≠ 0#64 → live0 s = none → (live0.insert s cap1) pfx = none →
          (MultiHeapInv rt regs2 ((live0.insert s cap1).insert pfx cap2) ⋆ lkRtMetaMem rt rm2 ⋆
           LeanObjHdr.bytesRep.atPtr pfx (lkMkCtorHdr 1 2 8) ⋆
           cell64 (pfx + 8#64) 1#64 ⋆ cell64 (pfx + 16#64) s ⋆
           cell64 (pfx + 24#64) (lkMixHash preH (lkHashStrBytes bs 11#64)) ⋆
           region (pfx + 32#64) (cap2 - 32) ⋆
           LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
           cell64 (s + 8#64) (BitVec.ofNat 64 (lkNestedBytes.length + 1)) ⋆
           cell64 (s + 16#64) (BitVec.ofNat 64 (lkNestedBytes.length + 1)) ⋆
           cell64 (s + 24#64) (BitVec.ofNat 64 lkNestedBytes.length) ⋆
           bytes (s + 32#64) (lkNestedBytes ++ [0]) ⋆
           region (s + BitVec.ofNat 64 (32 + (lkNestedBytes.length + 1)))
             (cap1 - (32 + (lkNestedBytes.length + 1))) ⋆ Eq mFix0) m2 →
          lkDecCoreSpec (rt, pfx, ()) m2 Q0 (fun _ _ _ _ => False) →
          lkDecCoreSpec (rt, pfx, ()) m2
            (fun r m' => Q0 r m' ∧ den.denEnv m' envPtr lkenv ∧ DenIndDecl m' declPtr)
            (fun _ _ _ _ => False))
  checkUnif_mem_pres :
    ∀ {m : Mem 64} {Q0 Q1 : Post tyExpV},
      den.denEnv m envPtr lkenv → DenIndDecl m declPtr →
      (∀ r m', Q0 r m' → den.denEnv m' envPtr lkenv → DenIndDecl m' declPtr → Q1 r m') →
      lkCheckUniformIndOccsSpec (lkIndPreK 7 Γext Ψ ro) (rt, pool, declPtr, ()) m Q0
        (fun _ _ _ _ => False) →
      lkCheckUniformIndOccsSpec (lkIndPreK 7 Γext Ψ ro) (rt, pool, declPtr, ()) m Q1
        (fun _ _ _ _ => False)
  stateNew_lvls_tail :
    ∀ {st lps1 : BitVec 64} {m3 : Mem 64} {Q0 : Post ty1},
      Env.InductiveNestedWp2.cCall1 (lkIndNestedPreK 1 Γext Ψ ro)
        "lk_level_lparams_to_levels" ty2 i64 (rt, lps1, ()) (fun lvls m4 =>
          if lvls = 0#64 then
            Env.InductiveNestedWp2.cCall0 (lkIndNestedPreK 1 Γext Ψ ro)
              "lk_nested_state_destroy" [i64, i32] (st, 0#32, ())
              (fun m5 => Q0 (0#64, ()) m5) m4
          else
            Env.InductiveNestedWp2.mWr64 (st + 96#64) lvls
            (Env.InductiveNestedWp2.cCall1 (lkIndNestedPreK 1 Γext Ψ ro)
              "lk_decl_induct_types" ty1 i64 (declPtr, ()) (fun ts0 m5 =>
                ∃ fuel : Nat, lkNestedStateNewLoop (lkIndNestedPreK 1 Γext Ψ ro)
                  rt st Q0 fuel ts0 m5)) m4) m3 →
      Env.InductiveNestedWp2.cCall1 (lkIndNestedPreK 1 Γext Ψ ro)
        "lk_level_lparams_to_levels" ty2 i64 (rt, lps1, ()) (fun lvls m4 =>
          if lvls = 0#64 then
            Env.InductiveNestedWp2.cCall0 (lkIndNestedPreK 1 Γext Ψ ro)
              "lk_nested_state_destroy" [i64, i32] (st, 0#32, ())
              (fun m5 => Q0 (0#64, ()) m5 ∧
                (0#64 ≠ 0#64 → den.denEnv m5 envPtr lkenv ∧
                  SfNestedStateOwned den rt envPtr 0#64 m5)) m4
          else
            Env.InductiveNestedWp2.mWr64 (st + 96#64) lvls
            (Env.InductiveNestedWp2.cCall1 (lkIndNestedPreK 1 Γext Ψ ro)
              "lk_decl_induct_types" ty1 i64 (declPtr, ()) (fun ts0 m5 =>
                ∃ fuel : Nat, lkNestedStateNewLoop (lkIndNestedPreK 1 Γext Ψ ro)
                  rt st
                  (fun (r, ()) mr => Q0 (r, ()) mr ∧
                    (r ≠ 0#64 → den.denEnv mr envPtr lkenv ∧
                      SfNestedStateOwned den rt envPtr r mr))
                  fuel ts0 m5)) m4) m3
  elim_run_noHit :
    lkInductPhase1NonNested tys = true →
    ∀ {st' arg : BitVec 64} {mx : Mem 64} {K : BitVec 64 → Mem 64 → Prop},
      Env.InductiveNestedWp2.mFindNestedInArg (lkIndNestedPreK 6 Γext Ψ ro) rt st' arg K mx →
      Env.InductiveNestedWp2.mFindNestedInArg (lkIndNestedPreK 6 Γext Ψ ro) rt st' arg
        (fun fnd my => K fnd my ∧ (fnd = 0#64 ∨ fnd = 2#64)) mx
  elim_run_ok_post :
    ∀ {st ntSz : BitVec 64} {Rsz : Mem 64 → Prop} {m : Mem 64} {Q : Post tyExpE},
      den.denEnv m envPtr lkenv → SfNestedStateOwned den rt envPtr st m →
      lkInductPhase1NonNested tys = true → ntSz ≠ 0#64 →
      (cell64 (st + 208#64) ntSz ⋆ Rsz) m →
      lkNestedRunSpec (lkIndNestedPreK 11 Γext Ψ ro) (rt, st, ()) m Q (fun _ _ _ _ => False) →
      lkNestedRunSpec (lkIndNestedPreK 11 Γext Ψ ro) (rt, st, ()) m
        (fun (okR, decl', errR, ()) m' =>
          Q (okR, decl', errR, ()) m' ∧
          (okR = true → den.denEnv m' envPtr lkenv ∧ DenIndDecl m' decl' ∧
            SfOwnedIndDecl den rt envPtr st decl' m' ∧
            ∀ nn R, (cell64 (st + 184#64) nn ⋆ R) m' → nn = 0#64))
        (fun _ _ _ _ => False)

/-- Assemble `MR 104`'s `SfNestedInner7TailBundle` from `SfNestedTailCloseReducedBundle`,
discharging `checkUnif` error-nonzero (`lkCheckUniformIndOccsSpec_err_nz`), all `6` pre-`lvls`
steps & OOM exits of `stateNew_postPfx` (`lkNestedStateNew_walk_postPfx_to_lvls`), and all
`elim_run_body` error-nonzero exits + non-nested `replace_all_nested` dead-aux-branch elimination
(`lkNestedRunSpec_err_nz_nonNested`)! -/
theorem sfNestedInner7TailBundle_of_reduced {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {den : Env.InductiveCicBridge.LkHeapDen}
    {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {addrs : LkTcCallbackAddrs} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrameH : LkHeapMap → Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {KeepExtra : LkHeapMap → Mem 64 → Prop}
    {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lkenv : LkEnv} {tys : List LkInductiveType}
    (hR : SfNestedTailCloseReducedBundle Γext Ψ ro den DenIndDecl addrs H0 Roots ExtFrameH kept
      KeepExtra rt pool envPtr declPtr opsPtr lkenv tys) :
    SfNestedInner7TailBundle Γext Ψ ro den DenIndDecl addrs H0 Roots ExtFrameH kept KeepExtra
      rt pool envPtr declPtr opsPtr lkenv tys where
  den_eq := hR.den_eq
  keep_pres := hR.keep_pres
  struct_ext := fun hDen hDecl hCall => hR.struct_ext_safe hDen hDecl hCall
  noNest_base := fun hDen hDecl => hR.noNest_base hDen hDecl
  checkUnif_pres := fun hDen hDecl hCall =>
    hR.checkUnif_mem_pres hDen hDecl
      (fun ⟨_, _, ⟨⟩⟩ _ ⟨hq, herr⟩ hd hdc => ⟨hq, herr, hd, hdc⟩)
      (lkCheckUniformIndOccsSpec_err_nz hCall)
  stateNew_postPfx := fun _ _ hSpec =>
    lkNestedStateNew_walk_postPfx_to_lvls (hTail := fun h => hR.stateNew_lvls_tail h) hSpec
  elim_run_body := fun hDen hSt hNN h0 hSz hRun =>
    lkNestedRunSpec_map_err_nz_nonNested (hNoHit := fun h => hR.elim_run_noHit hNN h)
      (fun _ _ _ _ ⟨hq, hok⟩ herr => ⟨hq, herr, hok⟩)
      (hR.elim_run_ok_post hDen hSt hNN h0 hSz hRun)

/-- **Headline `SfNestedInner7` Assembly (`sfNestedInner7_tailClose`)**:
assembles all `3/3` fields of `MR 99`'s `SfNestedInner7` from `SfNestedTailCloseReducedBundle`! -/
theorem sfNestedInner7_tailClose {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {addrs : LkTcCallbackAddrs} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrameH : LkHeapMap → Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {KeepExtra : LkHeapMap → Mem 64 → Prop}
    {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lkenv : LkEnv} {tys : List LkInductiveType}
    (hR : SfNestedTailCloseReducedBundle Γext Ψ ro den DenIndDecl addrs H0 Roots ExtFrameH kept
      KeepExtra rt pool envPtr declPtr opsPtr lkenv tys) :
    SfNestedInner7 Γext Ψ ro den DenIndDecl rt pool envPtr declPtr opsPtr lkenv tys :=
  sfNestedInner7_compiled (sfNestedInner7TailBundle_of_reduced hR)

/-- **Headline `LkIndPhase1NestedWrapFaithful` Assembly
(`lkIndPhase1NestedWrapFaithful_tailClose`)**:
composes `sfNestedInner7_tailClose` directly into `MR 99`'s
`lkIndPhase1NestedWrapFaithful_compiled`! -/
theorem lkIndPhase1NestedWrapFaithful_tailClose {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {den : Env.InductiveCicBridge.LkHeapDen}
    {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {addrs : LkTcCallbackAddrs} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrameH : LkHeapMap → Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {KeepExtra : LkHeapMap → Mem 64 → Prop}
    {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lkenv : LkEnv} {tys : List LkInductiveType}
    (hR : SfNestedTailCloseReducedBundle Γext Ψ ro den DenIndDecl addrs H0 Roots ExtFrameH kept
      KeepExtra rt pool envPtr declPtr opsPtr lkenv tys) :
    LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 Γext Ψ ro) den DenIndDecl
      (SfNestedStateOwned den rt envPtr) (SfOwnedIndDecl den rt envPtr)
      rt pool envPtr declPtr opsPtr lkenv tys :=
  lkIndPhase1NestedWrapFaithful_compiled (sfNestedInner7_tailClose hR)

end

#assert_std3 lkReplaceAllNestedCb_nonNested
#assert_std3 lkReplaceAllNestedSpec_err_nz_nonNested
#assert_std3 lkNestedRunSpec_map_err_nz_nonNested
#assert_std3 lkNestedRunSpec_err_nz_nonNested
#assert_std3 SfNestedTailCloseReducedBundle
#assert_std3 sfNestedInner7TailBundle_of_reduced
#assert_std3 sfNestedInner7_tailClose
#assert_std3 lkIndPhase1NestedWrapFaithful_tailClose

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedTailCloseRun
