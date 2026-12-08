/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.HareCompileFixture
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.CompileSoundCall
import LeanQbe.T.PrintC
import LeanQbe.T.Legal
import LeanQbe.T.MainCertCore
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.HareCompileFixture
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Legal
meta import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End Hare Core → `LeanQbe.T` Compiler Correctness & Execution Suite

Arch-free M6 leaf test (`0` X64/Arm64 imports, `<= std3`, `0` sorry, `0` unsafe, `0` warnings)
verifying the Hare Core PHOAS-to-PHOAS compiler across all 7 Hare Core program suites:

1. **Architecture-Isolation Guard:** verifies zero `Kraken.{X64,AArch64}` and
   `LeanQbe.T.{Amd64,Arm64}` imports.
2. **`ClosedModule.toT_ok` & `Func.toModule_ok`:** verifies `ModuleOk` for `harePipelineMod.toT`,
   `deferNeverCallMod.toT` (`HF-01`), and standalone compiled Hare modules (`runeRoundTripStore`,
   `wrapAddOne`, `shlSigned`, `sliceSum`, `sliceStoreOobBeforeRhs`, `checkedDiv`,
   `deferScopedYield`, `deferAbort`, `uintptrToPtr`).
3. **`FlatInterp` Concrete Execution & `interpModule_sound`:** kernel-checked and runtime `#guard`
   runs covering normal outputs, surrogate `rune` round-trip (`HF-04`), `sliceStore` OOB before RHS
   (`HF-02`), exact `Mem 64` LIFO `defer` traces (`0→2→25→259`, `0→2→21` before `never` call,
   `*log = 1`), exact `.exit "hare_abort" [code]` for `AbortReason`s (`1, 2, 3, 4, 6, 7`), and
   symbolic `harePipeline_interpModule_sound` + `deferNeverCall_interpModule_sound`.
4. **`FastInterp` Execution & Verified VM Soundness (`compile_wf`, `compile_sound`, `AVM.run`):**
   compiles compiled Hare modules to `FastInterp.Prog`, proves `Prog.wf = true`, and proves
   `AVM.run` soundness via `FastInterp.compile_sound`.
5. **`PrintC` C99 + Header Emission & Multi-Target IL Legality (`x64`, `aarch64`, `scalar64`):**
   verifies `ppTModule` / `ppTHeader` across all 27 compiled Hare modules (dual-arch native
   `compileModule` and closed host-free `byteSem` proofs live in `HareCompileX64Test` and
   `HareCompileArm64Test`).
6. **`#assert_std3` Kernel Axiom Audit** on every headline compiler theorem and test theorem.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.HareCompileSoundTest

open LeanQbe.T (Ty Member Tup TRel Sym cell64 array64 Fn ModuleOk
  interpFn interpModule interpModule_sound ModuleOk.env_sound lookupFn_of_mem
  LegalTarget checkLegalSigAll)
open LeanQbe.T.FastInterp
open LeanQbe.T.PrintC
open LeanQbe.T.Frontend.Hare
open LeanQbeTest.T.HareCompileFixture
open Std.ExtHashMap

-- Arch-isolation guard: arch-free frontend compiler test imports 0 X64/Arm64 modules!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "HareCompileSoundTest leaked arch imports: {arch.toList}"

/-! ## 1. Standalone `Func.toModule_ok` Instantiations (`<= std3`) -/

theorem runeRoundTripStoreMod_ok :
    ModuleOk (fnEnv "rune_roundtrip_store" runeRoundTripStoreFn.wp) runeRoundTripStoreMod :=
  runeRoundTripStoreFn.toModule_ok "rune_roundtrip_store" (by hare_wf) (fun _ _ _ _ h => h)

theorem wrapAddOneMod_ok : ModuleOk (fnEnv "wrap_add_one" wrapAddOneFn.wp) wrapAddOneMod :=
  wrapAddOneFn.toModule_ok "wrap_add_one" (by hare_wf) (fun _ _ _ _ h => h)

theorem shlSignedMod_ok : ModuleOk (fnEnv "shl_i32" shlSignedFn.wp) shlSignedMod :=
  shlSignedFn.toModule_ok "shl_i32" (by hare_wf) (fun _ _ _ _ h => h)

theorem sliceSumMod_ok : ModuleOk (fnEnv "slice_sum" sliceSumFn.wp) sliceSumMod :=
  sliceSumFn.toModule_ok "slice_sum" (by hare_wf) (fun _ _ _ _ h => h)

theorem sliceStoreOobBeforeRhsMod_ok :
    ModuleOk (fnEnv "slice_store_oob_before_rhs" sliceStoreOobBeforeRhsFn.wp)
      sliceStoreOobBeforeRhsMod :=
  sliceStoreOobBeforeRhsFn.toModule_ok "slice_store_oob_before_rhs" (by hare_wf)
    (fun _ _ _ _ h => h)

theorem checkedDivMod_ok : ModuleOk (fnEnv "checked_div" checkedDivFn.wp) checkedDivMod :=
  checkedDivFn.toModule_ok "checked_div" (by hare_wf) (fun _ _ _ _ h => h)

theorem deferScopedYieldMod_ok :
    ModuleOk (fnEnv "defer_scoped_yield" deferScopedYieldFn.wp) deferScopedYieldMod :=
  deferScopedYieldFn.toModule_ok "defer_scoped_yield" (by hare_wf) (fun _ _ _ _ h => h)

theorem deferAbortMod_ok :
    ModuleOk (fnEnv "defer_abort" deferAbortFn.wp) deferAbortMod :=
  deferAbortFn.toModule_ok "defer_abort" (by hare_wf) (fun _ _ _ _ h => h)

theorem uintptrToPtrMod_ok :
    ModuleOk (fnEnv "uintptr_to_ptr" uintptrToPtrFn.wp) uintptrToPtrMod :=
  uintptrToPtrFn.toModule_ok "uintptr_to_ptr" (by hare_wf) (fun _ _ _ _ h => h)

/-! ## 2. `FlatInterp` Execution & End-to-End `interpModule_sound` -/

private def mkCellMem (addr v : BitVec 64) : Mem 64 :=
  LeanQbe.T.storeMem (∅ : Mem 64) qi64 addr v

private def mkArrMem (base : BitVec 64) (xs : List (BitVec 64)) : Mem 64 :=
  (xs.zipIdx 0).foldl (fun acc (v, i) =>
    LeanQbe.T.storeMem acc qi64 (base + BitVec.ofNat 64 (i * 8)) v) (∅ : Mem 64)

private def tupBeq : (ts : List Ty) → Tup QVal ts → Tup QVal ts → Bool
  | [], (), () => true
  | t :: ts, (a, as), (b, bs) =>
    letI := LeanQbe.T.Val.decEq t
    decide (a = b) && tupBeq ts as bs

private theorem tupBeq_eq : {ts : List Ty} → {a b : Tup QVal ts} → tupBeq ts a b = true → a = b
  | [], (), (), _ => rfl
  | t :: ts, (x, xs), (y, ys), h => by
    letI := LeanQbe.T.Val.decEq t
    simp only [tupBeq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, tupBeq_eq h.2]

private def checkInterpOk (M : QMod) (fuel : Nat) (fn : Fn) (args : Tup QVal fn.as)
    (m : Mem 64) (exp : Tup QVal fn.rs) (probe : Mem 64 → Bool := fun _ => true) : Bool :=
  match interpFn M fuel fn args m with
  | .ok r m' => tupBeq fn.rs r exp && probe m'
  | _ => false

private def checkInterpAbort (M : QMod) (fuel : Nat) (fn : Fn) (args : Tup QVal fn.as)
    (m : Mem 64) (reason : AbortReason) (probe : Mem 64 → Bool := fun _ => true) : Bool :=
  match interpFn M fuel fn args m with
  | .exit sym (as := cs) ys m' =>
    match cs, ys with
    | [.bits 32], (c, ()) => sym == hareAbortSym && c == reason.code && probe m'
    | _, _ => false
  | _ => false

private theorem interpFn_of_checkOk {M : QMod} {fuel : Nat} {fn : Fn} {args : Tup QVal fn.as}
    {m : Mem 64} {exp : Tup QVal fn.rs} {probe : Mem 64 → Bool}
    (h : checkInterpOk M fuel fn args m exp probe = true) :
    ∃ m', interpFn M fuel fn args m = .ok exp m' ∧ probe m' = true := by
  dsimp only [checkInterpOk] at h
  cases hres : interpFn M fuel fn args m with
  | outOfFuel | ub | exit _ _ _ => rw [hres] at h; cases h
  | ok r m' =>
    rw [hres] at h
    simp only [Bool.and_eq_true] at h
    have hEq := tupBeq_eq h.1
    subst hEq
    exact ⟨m', rfl, h.2⟩

private def readU64? (m : Mem 64) (addr : BitVec 64) : Option (BitVec 64) :=
  LeanQbe.T.loadVal m LeanQbe.T.i64 addr

private def mkCell32Mem (addr : BitVec 64) (v : BitVec 32) : Mem 64 :=
  LeanQbe.T.storeMem (∅ : Mem 64) qi32 addr v

private def readU32? (m : Mem 64) (addr : BitVec 64) : Option (BitVec 32) :=
  LeanQbe.T.loadVal m LeanQbe.T.i32 addr

-- HF-04: `rune` surrogate `0xD800` cast + store + load + cast round-trip without UB
#guard checkInterpOk runeRoundTripStoreMod 50
  (runeRoundTripStoreFn.toFn "rune_roundtrip_store")
  (0x2000#64, 0xD800#32, ()) (mkCell32Mem 0x2000#64 0#32) (0xD800#32, ())
  (fun m' => readU32? m' 0x2000#64 == some 0xD800#32)

-- Program 1: wrapping math + §6.7.39 negative shift flip
theorem flat_wrapAddOne_intMax :
    checkInterpOk wrapAddOneMod 50 (wrapAddOneFn.toFn "wrap_add_one")
      (0x7fffffff#32, ()) ∅ (0x80000000#32, ()) = true := by decide

theorem flat_shlSigned_neg_flips_arith :
    checkInterpOk shlSignedMod 50 (shlSignedFn.toFn "shl_i32")
      (BitVec.ofInt 32 (-16), BitVec.ofInt 32 (-2), ()) ∅
      (BitVec.ofInt 32 (-4), ()) = true := by decide

theorem flat_shlSigned_pos :
    checkInterpOk shlSignedMod 50 (shlSignedFn.toFn "shl_i32")
      (3#32, 2#32, ()) ∅ (12#32, ()) = true := by decide

theorem flat_shlUnsigned_neg_flips_logical :
    checkInterpOk shlUnsignedMod 50 (shlUnsignedBySignedFn.toFn "shl_u32_by_i32")
      (0x80000000#32, BitVec.ofInt 32 (-2), ()) ∅ (0x20000000#32, ()) = true := by decide

-- Program 2: bounds-checked `sliceSum` + OOB aborts (`.indexOob = 3`, `.sliceOob = 4`)
private def sampleArrMem : Mem 64 := mkArrMem 0x1000#64 [10#64, 20#64, 30#64, 40#64]

#guard checkInterpOk sliceSumMod 200 (sliceSumFn.toFn "slice_sum")
  (0x1000#64, 4#64, 4#64, ()) sampleArrMem (100#64, ())

theorem flat_sliceGetAtLen_aborts_indexOob :
    checkInterpAbort sliceGetAtLenMod 50 (sliceGetAtLenFn.toFn "slice_get_at_len")
      (0x1000#64, 4#64, 4#64, ()) ∅ .indexOob = true := by decide

theorem flat_subsliceBad_aborts_sliceOob :
    checkInterpAbort subsliceBadMod 50 (subsliceBadFn.toFn "subslice_bad")
      (0x1000#64, 4#64, 4#64, ()) ∅ .sliceOob = true := by decide

theorem flat_subsliceCap_harec_cap :
    checkInterpOk subsliceCapMod 50 (subsliceCapFn.toFn "subslice_cap")
      (0x1000#64, 3#64, 5#64, ()) ∅ (0x1010#64, 1#64, 3#64, ()) = true := by decide

-- HF-02: `s[len(s)] = r?` aborts with `.indexOob` BEFORE `r?` propagates `errZero`!
theorem flat_sliceStoreOobBeforeRhs_aborts_indexOob :
    checkInterpAbort sliceStoreOobBeforeRhsMod 50
      (sliceStoreOobBeforeRhsFn.toFn "slice_store_oob_before_rhs")
      (0x1000#64, 4#64, 4#64, false, 0#64, ()) ∅ .indexOob = true := by decide

-- In-bounds `s[1] = r?`: propagates `errZero` when `r` is error, writes `777` when `r` is ok
theorem flat_sliceStoreAt_inbounds_err :
    checkInterpOk sliceStoreAtMod 50 (sliceStoreAtFn.toFn "slice_store_at")
      (0x1000#64, 4#64, 4#64, 1#64, false, 0#64, ()) ∅ (false, ()) = true := by decide

#guard checkInterpOk sliceStoreAtMod 50 (sliceStoreAtFn.toFn "slice_store_at")
  (0x1000#64, 4#64, 4#64, 1#64, true, 777#64, ()) sampleArrMem (true, ())
  (fun m' => readU64? m' 0x1008#64 == some 777#64)

-- Program 3: tagged union `checkedDiv`, `classifyDivRes`, `propagateDiv` (`?`), `assertDiv` (`!`)
theorem flat_checkedDiv_ok :
    checkInterpOk checkedDivMod 50 (checkedDivFn.toFn "checked_div")
      (20#32, 4#32, ()) ∅ (true, 5#32, false, ()) = true := by decide

theorem flat_checkedDiv_zero_err :
    checkInterpOk checkedDivMod 50 (checkedDivFn.toFn "checked_div")
      (20#32, 0#32, ()) ∅ (false, 0#32, true, ()) = true := by decide

theorem flat_checkedDiv_ovf_err :
    checkInterpOk checkedDivMod 50 (checkedDivFn.toFn "checked_div")
      (BitVec.intMin 32, BitVec.allOnes 32, ()) ∅ (false, 0#32, false, ()) = true := by decide

theorem flat_classifyDivRes_arms :
    checkInterpOk classifyDivResMod 50 (classifyDivResFn.toFn "classify_div_res")
      (true, 42#32, false, ()) ∅ (42#32, ()) = true ∧
    checkInterpOk classifyDivResMod 50 (classifyDivResFn.toFn "classify_div_res")
      (false, 0#32, true, ()) ∅ (BitVec.ofInt 32 (-1), ()) = true ∧
    checkInterpOk classifyDivResMod 50 (classifyDivResFn.toFn "classify_div_res")
      (false, 0#32, false, ()) ∅ (BitVec.ofInt 32 (-2), ()) = true :=
  ⟨by decide, by decide, by decide⟩

theorem flat_propagateDiv_ok_and_err :
    checkInterpOk propagateDivMod 50 (propagateDivFn.toFn "propagate_div")
      (true, 5#32, false, ()) ∅ (true, 6#32, false, false, ()) = true ∧
    checkInterpOk propagateDivMod 50 (propagateDivFn.toFn "propagate_div")
      (false, 0#32, true, ()) ∅ (false, 0#32, true, false, ()) = true :=
  ⟨by decide, by decide⟩

theorem flat_assertDiv_ok_and_abort :
    checkInterpOk assertDivMod 50 (assertDivFn.toFn "assert_div")
      (true, 42#32, false, ()) ∅ (42#32, ()) = true ∧
    checkInterpAbort assertDivMod 50 (assertDivFn.toFn "assert_div")
      (false, 0#32, true, ()) ∅ .errorAssertFail = true :=
  ⟨by decide, by decide⟩

-- Program 4: `switch` (no fallthrough) + `forIter` (`done` → `else` vs `break` → skip `else`)
theorem flat_switchClassify_cases :
    checkInterpOk switchClassifyMod 50 (switchClassifyFn.toFn "switch_classify")
      (0#32, ()) ∅ (10#32, ()) = true ∧
    checkInterpOk switchClassifyMod 50 (switchClassifyFn.toFn "switch_classify")
      (1#32, ()) ∅ (20#32, ()) = true ∧
    checkInterpOk switchClassifyMod 50 (switchClassifyFn.toFn "switch_classify")
      (7#32, ()) ∅ (99#32, ()) = true :=
  ⟨by decide, by decide, by decide⟩

theorem flat_iterCountdown_done_and_break :
    checkInterpOk iterCountdownMod 200 (iterCountdownFn.toFn "iter_countdown")
      (3#32, 99#32, ()) ∅ (1006#32, ()) = true ∧
    checkInterpOk iterCountdownMod 200 (iterCountdownFn.toFn "iter_countdown")
      (3#32, 2#32, ()) ∅ (3#32, ()) = true :=
  ⟨by decide, by decide⟩

-- Program 5: ALL FIVE lexical block-scoped LIFO `defer` exit paths (exact `Mem 64` traces!)
#guard checkInterpOk deferLifoNormalMod 100 (deferLifoNormalFn.toFn "defer_lifo_normal")
  (0x2000#64, ()) (mkCellMem 0x2000#64 0#64) (7#64, ())
  (fun m' => readU64? m' 0x2000#64 == some 21#64)

#guard checkInterpOk deferReturnOrderMod 100 (deferReturnOrderFn.toFn "defer_return_order")
  (0x2000#64, ()) (mkCellMem 0x2000#64 42#64) (42#64, ())
  (fun m' => readU64? m' 0x2000#64 == some 99#64)

#guard checkInterpOk deferScopedYieldMod 100 (deferScopedYieldFn.toFn "defer_scoped_yield")
  (0x2000#64, ()) (mkCellMem 0x2000#64 0#64) (10#64, ())
  (fun m' => readU64? m' 0x2000#64 == some 259#64)

#guard checkInterpAbort deferAbortMod 100 (deferAbortFn.toFn "defer_abort")
  (0x2000#64, false, ()) (mkCellMem 0x2000#64 55#64) .assertFail
  (fun m' => readU64? m' 0x2000#64 == some 55#64)

theorem flat_deferAbort_aborts_assertFail :
    checkInterpAbort deferAbortMod 100 (deferAbortFn.toFn "defer_abort")
      (0x2000#64, false, ()) ∅ .assertFail = true := by decide

#guard checkInterpOk deferTryPropMod 100 (deferTryPropFn.toFn "defer_try_prop")
  (0x2000#64, false, 0#64, ()) (mkCellMem 0x2000#64 55#64) (false, 0#64, ())
  (fun m' => readU64? m' 0x2000#64 == some 77#64)

-- HF-01: `never`-returning call evaluates args (`0→2`), unwinds `defer` (`2→21`), then aborts!
private def deferNeverCallerFn : Fn :=
  deferNeverCallTMod.fns[1]'(by decide)

#guard checkInterpAbort deferNeverCallTMod 100 deferNeverCallerFn
  (0x2000#64, ()) (mkCellMem 0x2000#64 0#64) .abortCall
  (fun m' => readU64? m' 0x2000#64 == some 21#64)

/-- Symbolic `HF-01` soundness transfer across `deferNeverCallMod.toT_ok` + `interpModule_sound`:
`caller(p)` evaluates args (`0 → 2`), unwinds `defer` (`2 → 21`) before entering `never` callee
`die`, never UBs or returns normally, and exits at `"hare_abort"` with `.abortCall` at `*p = 21`. -/
theorem deferNeverCall_interpModule_sound
    {p : NonNullPtr} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p.addr 0#64 ⋆ R) m) (fuel : Nat) :
    LeanQbe.T.InterpOk
      (fun _ _ => False)
      (abortToXPost fun a m' => a = .abortCall ∧ (cell64 p.addr 21#64 ⋆ R) m')
      (interpModule deferNeverCallTMod fuel "caller" [qi64] [] (p.addr, ()) m) := by
  obtain ⟨Γ, hModOk, hExps⟩ := deferNeverCallMod_toT_ok
  have hEnv := hModOk.env_sound rfl
  rcases hExps with _ | ⟨hCallerOk, _⟩
  have hmemCaller : deferNeverCallerFn ∈ deferNeverCallTMod.fns := List.getElem_mem _
  have hlook : LeanQbe.T.lookupFn deferNeverCallTMod "caller" [qi64] [] =
      some deferNeverCallerFn.body :=
    lookupFn_of_mem hModOk.nodup hmemCaller
  rcases List.mem_iff_append.mp hmemCaller with ⟨pre, post, hsplit⟩
  have ⟨hwfCaller, _, hwpCaller⟩ := hModOk.ofModule.fnsOk pre deferNeverCallerFn post hsplit
  have hrel : ValRelList [.ptr .u64] (p, ()) (p.addr, ()) := ⟨rfl, trivial⟩
  have hspec : neverCallerSpec (p, ()) m (fun _ _ => False)
      (fun a m' => a = .abortCall ∧ (cell64 p.addr 21#64 ⋆ R) m') :=
    ⟨R, hm, fun _ hm' => ⟨rfl, hm'⟩⟩
  have hΓ := hCallerOk _ _ m _ _ hrel hspec
  have hSigMem : ("caller", [qi64], []) ∈ deferNeverCallTMod.sigs := by
    have hmSig : deferNeverCallerFn.sig ∈ deferNeverCallTMod.sigs := by
      simp [LeanQbe.T.Module.sigs, hsplit]
    exact hmSig
  have hwpRun := hwpCaller (p.addr, ()) m _ _ ⟨hSigMem, hΓ⟩
  have hres := interpModule_sound deferNeverCallTMod
    (LeanQbe.T.Env.ofModule deferNeverCallTMod Γ) hEnv "caller" [qi64] []
    (p.addr, ()) m _ _ deferNeverCallerFn.body hlook hwfCaller hwpRun fuel
  refine LeanQbe.T.InterpOk.mono ?_ ?_ hres
  · intro _ _ ⟨_, _, hF⟩
    exact hF.elim
  · intro _ _ _ _ hx
    exact hx

-- Program 6: `nullable *T`, `matchNull`, & `as *T` null-cast abort (`.nullCastFail = 6`)
theorem flat_nullableDerefOr_null :
    checkInterpOk nullableDerefOrMod 50 (nullableDerefOrFn.toFn "nullable_deref_or")
      (0#64, 77#64, ()) ∅ (77#64, ()) = true := by decide

#guard checkInterpOk nullableDerefOrMod 50 (nullableDerefOrFn.toFn "nullable_deref_or")
  (0x2000#64, 77#64, ()) (mkCellMem 0x2000#64 123#64) (123#64, ())

theorem flat_castNonNullDeref_aborts_nullCastFail :
    checkInterpAbort castNonNullDerefMod 50 (castNonNullDerefFn.toFn "cast_nonnull_deref")
      (0#64, ()) ∅ .nullCastFail = true := by decide

-- HF-03: `uintptr -> *u64` is a zero-cost cast (no runtime null-abort branch!)
theorem flat_uintptrToPtr_nonzero :
    checkInterpOk uintptrToPtrMod 50 (uintptrToPtrFn.toFn "uintptr_to_ptr")
      (0x2000#64, ()) ∅ (0x2000#64, ()) = true := by decide

-- Program 7: 3-function `harePipelineMod.toT` (`entry` in-bounds AND OOB `?` + `defer`)
private def pipelineMem : Mem 64 :=
  LeanQbe.T.storeMem sampleArrMem qi64 0x2000#64 0#64

private def pipelineEntryFn : Fn :=
  harePipelineTMod.fns[2]'(by decide)

#guard checkInterpOk harePipelineTMod 200 pipelineEntryFn
  (0x1000#64, 4#64, 4#64, 1#64, 0x2000#64, ()) pipelineMem (30#64, ())
  (fun m' => readU64? m' 0x2000#64 == some 1#64)

#guard checkInterpOk harePipelineTMod 200 pipelineEntryFn
  (0x1000#64, 4#64, 4#64, 9#64, 0x2000#64, ()) pipelineMem (0#64, ())
  (fun m' => readU64? m' 0x2000#64 == some 1#64)

/-- End-to-end semantic soundness transfer: `harePipelineMod_wp` → `ClosedModule.toT_ok` →
`ModuleOk.env_sound` → `interpModule_sound`! Every FlatInterp run of compiled `"entry"`
on valid slice+log memory NEVER triggers `.ub` and satisfies `entrySpec`. -/
theorem harePipeline_interpModule_sound
    {p log : NonNullPtr} {xs : List (BitVec 64)} {cap i vLog : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : xs.length < 2 ^ 64)
    (hm : (array64 p.addr xs ⋆ cell64 log.addr vLog ⋆ R) m)
    (fuel : Nat) :
    LeanQbe.T.InterpOk
      (fun (rv : Tup QVal [qi64]) m' => (array64 p.addr xs ⋆ cell64 log.addr 1#64 ⋆ R) m' ∧
        rv.1 = (if h : i.toNat < xs.length then xs[i.toNat] + 10#64 else 0#64))
      (fun _ _ _ _ => False)
      (interpModule harePipelineTMod fuel "entry" [qi64, qi64, qi64, qi64, qi64] [qi64]
        (p.addr, BitVec.ofNat 64 xs.length, cap, i, log.addr, ()) m) := by
  obtain ⟨Γ, hModOk, hExps⟩ := harePipelineMod_toT_ok
  have hEnv := hModOk.env_sound rfl
  rcases hExps with _ | ⟨hEntryOk, _⟩
  have hmemEntry : pipelineEntryFn ∈ harePipelineTMod.fns := List.getElem_mem _
  have hlook : LeanQbe.T.lookupFn harePipelineTMod "entry"
      [qi64, qi64, qi64, qi64, qi64] [qi64] = some pipelineEntryFn.body :=
    lookupFn_of_mem hModOk.nodup hmemEntry
  rcases List.mem_iff_append.mp hmemEntry with ⟨pre, post, hsplit⟩
  have ⟨hwfEntry, _, hwpEntry⟩ := hModOk.ofModule.fnsOk pre pipelineEntryFn post hsplit
  have hlenEq : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  have hrel : ValRelList [.slice .u64, .size, .ptr .u64]
      (SliceVal.ofPtr p (BitVec.ofNat 64 xs.length) cap, i, log, ())
      (p.addr, BitVec.ofNat 64 xs.length, cap, i, log.addr, ()) :=
    ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, trivial⟩
  have hspec : entrySpec (SliceVal.ofPtr p (BitVec.ofNat 64 xs.length) cap, i, log, ()) m
      (fun v m' => (array64 p.addr xs ⋆ cell64 log.addr 1#64 ⋆ R) m' ∧
        v = (if h : i.toNat < xs.length then xs[i.toNat] + 10#64 else 0#64))
      (fun _ _ => False) := by
    refine ⟨p, xs, vLog, R, rfl, hlenEq, hm, fun m' hm' => ?_⟩
    by_cases hix : i.toNat < xs.length <;> simp [hix, hm']
  have hΓ := hEntryOk _ _ m _ _ hrel hspec
  have hSigMem : ("entry", [qi64, qi64, qi64, qi64, qi64], [qi64]) ∈ harePipelineTMod.sigs := by
    have hmSig : pipelineEntryFn.sig ∈ harePipelineTMod.sigs := by
      simp [LeanQbe.T.Module.sigs, hsplit]
    exact hmSig
  have hwpRun := hwpEntry (p.addr, BitVec.ofNat 64 xs.length, cap, i, log.addr, ()) m _ _
    ⟨hSigMem, hΓ⟩
  have hres := interpModule_sound harePipelineTMod (LeanQbe.T.Env.ofModule harePipelineTMod Γ)
    hEnv "entry" [qi64, qi64, qi64, qi64, qi64] [qi64]
    (p.addr, BitVec.ofNat 64 xs.length, cap, i, log.addr, ()) m _ _
    pipelineEntryFn.body hlook hwfEntry hwpRun fuel
  refine LeanQbe.T.InterpOk.mono ?_ ?_ hres
  · intro ⟨rv, ⟨⟩⟩ m' ⟨v, hrv, hm', hv⟩
    have hEq : rv = v := hrv
    exact ⟨hm', hEq.trans hv⟩
  · intro _ _ _ _ ⟨_, _, _, hF⟩
    exact hF.elim

/-! ## 3. `FastInterp` Compilation, `compile_wf`, & `compile_sound` (`AVM.run`) -/

private def checkFastOk (M : QMod) (fn : Sym) {as rs : List Ty}
    (args : Tup QVal as) (m : Mem 64) (exp : Tup QVal rs)
    (probe : Mem 64 → Bool := fun _ => true) (steps : Nat := 1000) : Bool :=
  match compile M with
  | .ok P =>
    match AVM.run P steps (AVM.init P fn (encTup args) m) with
    | .done ret m' => ret == encTup exp && probe m'
    | _ => false
  | .error _ => false

#guard checkFastOk harePipelineTMod "entry"
  (as := [qi64, qi64, qi64, qi64, qi64]) (rs := [qi64])
  (0x1000#64, 4#64, 4#64, 1#64, 0x2000#64, ()) pipelineMem (30#64, ())
  (fun m' => readU64? m' 0x2000#64 == some 1#64)

#guard checkFastOk harePipelineTMod "entry"
  (as := [qi64, qi64, qi64, qi64, qi64]) (rs := [qi64])
  (0x1000#64, 4#64, 4#64, 9#64, 0x2000#64, ()) pipelineMem (0#64, ())
  (fun m' => readU64? m' 0x2000#64 == some 1#64)

#guard checkFastOk sliceSumMod "slice_sum"
  (as := [qi64, qi64, qi64]) (rs := [qi64])
  (0x1000#64, 4#64, 4#64, ()) sampleArrMem (100#64, ())

#guard checkFastOk deferScopedYieldMod "defer_scoped_yield"
  (as := [qi64]) (rs := [qi64])
  (0x2000#64, ()) (mkCellMem 0x2000#64 0#64) (10#64, ())
  (fun m' => readU64? m' 0x2000#64 == some 259#64)

#guard checkFastOk runeRoundTripStoreMod "rune_roundtrip_store"
  (as := [qi64, qi32]) (rs := [qi32])
  (0x2000#64, 0xD800#32, ()) (mkCell32Mem 0x2000#64 0#32) (0xD800#32, ())
  (fun m' => readU32? m' 0x2000#64 == some 0xD800#32)

#guard checkFastOk sliceStoreAtMod "slice_store_at"
  (as := [qi64, qi64, qi64, qi64, .bool, qi64]) (rs := [.bool])
  (0x1000#64, 4#64, 4#64, 1#64, true, 777#64, ()) sampleArrMem (true, ())
  (fun m' => readU64? m' 0x1008#64 == some 777#64)

theorem fast_harePipeline_sound_forall :
    ∀ (m m' : Mem 64) (args : Tup QVal pipelineEntryFn.as) (res : Tup QVal pipelineEntryFn.rs),
      interpFn harePipelineTMod 200 pipelineEntryFn args m = .ok res m' →
      ∃ P n, compile harePipelineTMod = .ok P ∧
        Prog.wf P = true ∧
        AVM.run P n (AVM.init P pipelineEntryFn.name (encTup args) m) =
          .done (encTup res) m' := by
  intro m m' args res hinterp
  have hok : (compile harePipelineTMod).isOk = true := by t_kernel_rfl
  cases hc : compile harePipelineTMod with
  | error _ => rw [hc] at hok; cases hok
  | ok P =>
    have hmem : pipelineEntryFn ∈ harePipelineTMod.fns := List.getElem_mem _
    rcases compile_sound hc hmem hinterp with ⟨n, hrun⟩
    exact ⟨P, n, rfl, compile_wf hc, hrun⟩

theorem fast_sliceSum_sound_forall :
    ∀ (m m' : Mem 64) (args : Tup QVal (sliceSumFn.toFn "slice_sum").as)
      (res : Tup QVal (sliceSumFn.toFn "slice_sum").rs),
      interpFn sliceSumMod 200 (sliceSumFn.toFn "slice_sum") args m = .ok res m' →
      ∃ P n, compile sliceSumMod = .ok P ∧
        Prog.wf P = true ∧
        AVM.run P n (AVM.init P "slice_sum" (encTup args) m) = .done (encTup res) m' := by
  intro m m' args res hinterp
  have hok : (compile sliceSumMod).isOk = true := by decide
  cases hc : compile sliceSumMod with
  | error _ => rw [hc] at hok; cases hok
  | ok P =>
    have hmem : sliceSumFn.toFn "slice_sum" ∈ sliceSumMod.fns := List.mem_singleton.mpr rfl
    rcases compile_sound hc hmem hinterp with ⟨n, hrun⟩
    exact ⟨P, n, rfl, compile_wf hc, hrun⟩

theorem fast_deferScopedYield_sound_forall :
    ∀ (m m' : Mem 64) (p : BitVec 64) (res : Tup QVal [qi64]),
      interpFn deferScopedYieldMod 100 (deferScopedYieldFn.toFn "defer_scoped_yield")
        (p, ()) m = .ok res m' →
      ∃ P n, compile deferScopedYieldMod = .ok P ∧
        Prog.wf P = true ∧
        AVM.run P n (AVM.init P "defer_scoped_yield" (encTup (ts := [qi64]) (p, ())) m) =
          .done (encTup res) m' := by
  intro m m' p res hinterp
  have hok : (compile deferScopedYieldMod).isOk = true := by decide
  cases hc : compile deferScopedYieldMod with
  | error _ => rw [hc] at hok; cases hok
  | ok P =>
    have hmem : deferScopedYieldFn.toFn "defer_scoped_yield" ∈ deferScopedYieldMod.fns :=
      List.mem_singleton.mpr rfl
    rcases compile_sound hc hmem hinterp with ⟨n, hrun⟩
    exact ⟨P, n, rfl, compile_wf hc, hrun⟩

theorem fast_iterCountdown_done :
    ∃ P n m', compile iterCountdownMod = .ok P ∧
      Prog.wf P = true ∧
      AVM.run P n (AVM.init P "iter_countdown"
        (encTup (ts := [qi32, qi32]) (3#32, 99#32, ())) ∅) =
        .done (encTup (ts := [qi32]) (1006#32, ())) m' := by
  have hok : (compile iterCountdownMod).isOk = true := by decide
  cases hc : compile iterCountdownMod with
  | error _ => rw [hc] at hok; cases hok
  | ok P =>
    rcases interpFn_of_checkOk flat_iterCountdown_done_and_break.1 with ⟨m', hinterp, _⟩
    have hmem : iterCountdownFn.toFn "iter_countdown" ∈ iterCountdownMod.fns :=
      List.mem_singleton.mpr rfl
    rcases compile_sound hc hmem hinterp with ⟨n, hrun⟩
    exact ⟨P, n, m', rfl, compile_wf hc, hrun⟩

theorem fast_shlSigned_neg_flip :
    ∃ P n m', compile shlSignedMod = .ok P ∧
      Prog.wf P = true ∧
      AVM.run P n (AVM.init P "shl_i32"
        (encTup (ts := [qi32, qi32])
          (BitVec.ofInt 32 (-16), BitVec.ofInt 32 (-2), ())) ∅) =
        .done (encTup (ts := [qi32]) (BitVec.ofInt 32 (-4), ())) m' := by
  have hok : (compile shlSignedMod).isOk = true := by decide
  cases hc : compile shlSignedMod with
  | error _ => rw [hc] at hok; cases hok
  | ok P =>
    rcases interpFn_of_checkOk flat_shlSigned_neg_flips_arith with ⟨m', hinterp, _⟩
    have hmem : shlSignedFn.toFn "shl_i32" ∈ shlSignedMod.fns := List.mem_singleton.mpr rfl
    rcases compile_sound hc hmem hinterp with ⟨n, hrun⟩
    exact ⟨P, n, m', rfl, compile_wf hc, hrun⟩

theorem fast_checkedDiv_ok :
    ∃ P n m', compile checkedDivMod = .ok P ∧
      Prog.wf P = true ∧
      AVM.run P n (AVM.init P "checked_div"
        (encTup (ts := [qi32, qi32]) (20#32, 4#32, ())) ∅) =
        .done (encTup (ts := [.bool, qi32, .bool]) (true, 5#32, false, ())) m' := by
  have hok : (compile checkedDivMod).isOk = true := by decide
  cases hc : compile checkedDivMod with
  | error _ => rw [hc] at hok; cases hok
  | ok P =>
    rcases interpFn_of_checkOk flat_checkedDiv_ok with ⟨m', hinterp, _⟩
    have hmem : checkedDivFn.toFn "checked_div" ∈ checkedDivMod.fns := List.mem_singleton.mpr rfl
    rcases compile_sound hc hmem hinterp with ⟨n, hrun⟩
    exact ⟨P, n, m', rfl, compile_wf hc, hrun⟩

/-! ## 4. `PrintC` C99 + Header Emission & Multi-Target IL Legality Guards -/

#guard allCompiledHareMods.all (fun M => (ppTModule M).isOk && (ppTHeader M).isOk)

#guard match ppTHeader harePipelineTMod with
  | .ok hdr =>
    (hdr.splitOn "safe_read(").length > 1 &&
    (hdr.splitOn "read_and_log(").length > 1 &&
    (hdr.splitOn "entry(").length > 1
  | .error _ => false

theorem legalSig_all_x64_and_arm64 :
    allCompiledHareMods.all (fun M =>
      checkLegalSigAll LegalTarget.x64 M.fns &&
      checkLegalSigAll LegalTarget.aarch64 M.fns &&
      checkLegalSigAll LegalTarget.scalar64 M.fns) = true := by
  decide

/-! ## 5. Kernel `#assert_std3` Axiom Audit (`<= std3`, `0` sorry, `0` unsafe) -/

-- Headline compiler theorems (`CompileTy`, `CompileWf`, `CompileCalls`, `CompileSound`)
#assert_std3 LeanQbe.T.Frontend.Hare.freshSym_not_mem
#assert_std3 LeanQbe.T.Frontend.Hare.Func.toFn_wf
#assert_std3 LeanQbe.T.Frontend.Hare.ClosedModule.toT_fns_wf
#assert_std3 LeanQbe.T.Frontend.Hare.Func.toFn_callsOk
#assert_std3 LeanQbe.T.Frontend.Hare.ClosedModule.toT_namesNodup
#assert_std3 LeanQbe.T.Frontend.Hare.ClosedModule.toT_callsOk
#assert_std3 LeanQbe.T.Frontend.Hare.Expr.Sim.toT_wp
#assert_std3 LeanQbe.T.Frontend.Hare.Expr.toT_wp
#assert_std3 LeanQbe.T.Frontend.Hare.Func.toT_wp
#assert_std3 LeanQbe.T.Frontend.Hare.Func.toModule_ok
#assert_std3 LeanQbe.T.Frontend.Hare.ClosedModule.toT_ok_with
#assert_std3 LeanQbe.T.Frontend.Hare.ClosedModule.toT_ok

-- Fixture & end-to-end verified tests (ModuleOk, FlatInterp, FastInterp, IL Legality)
#assert_std3 LeanQbeTest.T.HareCompileFixture.deferNeverCallMod_toT_ok
#assert_std3 LeanQbeTest.T.HareCompileFixture.harePipelineMod_toT_ok
#assert_std3 LeanQbeTest.T.HareCompileFixture.hareCount64Mod_ok
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.deferNeverCall_interpModule_sound
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.harePipeline_interpModule_sound
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.runeRoundTripStoreMod_ok
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.wrapAddOneMod_ok
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.shlSignedMod_ok
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.sliceSumMod_ok
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.sliceStoreOobBeforeRhsMod_ok
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.checkedDivMod_ok
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.deferScopedYieldMod_ok
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.deferAbortMod_ok
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.uintptrToPtrMod_ok
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.flat_wrapAddOne_intMax
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.flat_shlSigned_neg_flips_arith
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.flat_shlSigned_pos
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.flat_shlUnsigned_neg_flips_logical
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.flat_sliceGetAtLen_aborts_indexOob
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.flat_subsliceBad_aborts_sliceOob
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.flat_subsliceCap_harec_cap
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.flat_sliceStoreOobBeforeRhs_aborts_indexOob
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.flat_sliceStoreAt_inbounds_err
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.flat_checkedDiv_ok
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.flat_checkedDiv_zero_err
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.flat_checkedDiv_ovf_err
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.flat_classifyDivRes_arms
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.flat_propagateDiv_ok_and_err
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.flat_assertDiv_ok_and_abort
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.flat_switchClassify_cases
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.flat_iterCountdown_done_and_break
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.flat_deferAbort_aborts_assertFail
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.flat_nullableDerefOr_null
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.flat_castNonNullDeref_aborts_nullCastFail
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.flat_uintptrToPtr_nonzero
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.fast_harePipeline_sound_forall
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.fast_sliceSum_sound_forall
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.fast_deferScopedYield_sound_forall
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.fast_iterCountdown_done
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.fast_shlSigned_neg_flip
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.fast_checkedDiv_ok
#assert_std3 LeanQbeTest.T.HareCompileSoundTest.legalSig_all_x64_and_arm64

end LeanQbeTest.T.HareCompileSoundTest
