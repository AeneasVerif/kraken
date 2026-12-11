/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.CompileSound
public import LeanQbe.T.Frontend.Hare.Notation
public import LeanQbe.T.Native.Portable
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Arch-Free Hare Compiler Test Fixture (`HareCompileFixture`)

Defines the 7 verified Hare Core program suites (matching `HarePhoasSemTest`), their compiled
`LeanQbe.T.Module`s (`Func.toModule`, `ClosedModule.toT`), end-to-end `ModuleOk` proofs via
`ClosedModule.toT_ok` / `Func.toModule_ok`, and the arch-free `NativeProc` / `QbeUnit`
(`hareCount64Unit`, `hareCount64DoneProc`, `hareCount64BreakProc`) shared across
`HareCompileSoundTest` (FlatInterp / FastInterp / PrintC), `HareCompileX64Test` (SysV x86-64
`compileModule` + `Amd64.Native.byteSem`), and `HareCompileArm64Test` (AAPCS64 AArch64
`compileModule` + `Arm64.Native.byteSem`). Zero X64/Arm64 imports.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.HareCompileFixture

open LeanQbe.T (Member Tup TRel cell64 array64 Fn ModuleOk)
open LeanQbe.T.Native
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Builders
open scoped LeanQbe.T.Frontend.Hare.Notation
open Std.ExtHashMap

public abbrev QMod := LeanQbe.T.Module

@[expose] public section

/-! ## 1. The 7 Verified Hare Core Program Suites -/

def errZero : HareTy := .alias "err_zero" (.err .void)
def errOvf : HareTy := .alias "err_overflow" (.err .void)
def errNeg : HareTy := .alias "err_neg" (.err .void)
def errOob : HareTy := .alias "err_oob" (.err .void)

-- HF-04 (§6.6.9.1, §6.7.36.3): `rune` as 32-bit `u32` codepoint without surrogate/range UB
def runeRoundTripStoreFn : Func [.ptr .rune, .u32] .u32 :=
  fun _ _ _ (p, x, ()) =>
    letₕ r := .cast .u32ToRune (.var x);
    .store (.var p) (.var r) ;ₕ
    .cast .runeToU32 (.deref (.var p))

-- Program 1: Wrapping arithmetic & §6.7.39 negative-shift flip
def wrapAddOneFn : Func [.i32] .i32 :=
  fun _ _ _ (x, ()) => .var x +ₕ i32 1#32

def shlSignedFn : Func [.i32, .i32] .i32 :=
  fun _ _ _ (x, n, ()) => .var x <<ₕ .var n

def shlUnsignedBySignedFn : Func [.u32, .i32] .u32 :=
  fun _ _ _ (x, n, ()) => .var x <<ₕ .var n

-- Program 2: Bounds-checked slice sum & OOB aborts
def sliceSumFn : Func [.slice .u64] .u64 :=
  fun _ _ _ (s, ()) =>
    Expr.forSlice (.var s) (u64 0#64)
      (fun _ _ _ elem acc => .var acc +ₕ .var elem)
      (fun acc => .var acc)

def sliceGetAtLenFn : Func [.slice .u64] .u64 :=
  fun _ _ _ (s, ()) => .sliceIndex (.var s) (.sliceLen (.var s))

def subsliceBadFn : Func [.slice .u64] (.slice .u64) :=
  fun _ _ _ (s, ()) => .subslice (.var s) (size 2#64) (size 1#64)

-- HF-06: `harec`-matching sub-slice capacity `s.cap - lo`
def subsliceCapFn : Func [.slice .u64] (.slice .u64) :=
  fun _ _ _ (s, ()) => .subslice (.var s) (size 2#64) (size 3#64)

-- HF-02 (§6.7.26.6, §6.7.47.12): `s[i] = v` bounds-checks `s[i]` BEFORE evaluating RHS `v`
abbrev VoidOrZeroErrTy : HareTy := .tagged [.void, errZero]

def storeOobRhsPart : ErrPartition [.u64, errZero] [.u64] VoidOrZeroErrTy :=
  .ok rfl (.err rfl (.union (.there .here)) .nil)

def sliceStoreOobBeforeRhsFn :
    Func [.slice .u64, .tagged [.u64, errZero]] VoidOrZeroErrTy :=
  fun _ _ _ (s, r, ()) =>
    .sliceStore (.var s) (.sliceLen (.var s)) (Expr.tryProp storeOobRhsPart (.var r)) ;ₕ
    .mkTagged .here Expr.voidLit

def sliceStoreAtFn :
    Func [.slice .u64, .size, .tagged [.u64, errZero]] VoidOrZeroErrTy :=
  fun _ _ _ (s, i, r, ()) =>
    .sliceStore (.var s) (.var i) (Expr.tryProp storeOobRhsPart (.var r)) ;ₕ
    .mkTagged .here Expr.voidLit

-- Program 3: Tagged unions, `!T` errors, `match`, `?` propagation, & `!` assertion
abbrev DivResTy : HareTy := .tagged [.i32, errZero, errOvf]
abbrev WideResTy : HareTy := .tagged [.i32, errZero, errOvf, errNeg]

def checkedDivFn : Func [.i32, .i32] DivResTy :=
  fun _ _ _ (a, b, ()) =>
    ifₕ (.var b ==ₕ i32 0#32) thenₕ
      .mkTagged (.there .here) (.const (t := errZero) ())
    elseₕ
      ifₕ ((.var a ==ₕ i32 (BitVec.intMin 32)) &&ₕ (.var b ==ₕ i32 (BitVec.allOnes 32))) thenₕ
        .mkTagged (.there (.there .here)) (.const (t := errOvf) ())
      elseₕ
        .mkTagged .here (.var a /ₕ .var b)

def divToWidePart : ErrPartition [.i32, errZero, errOvf] [.i32] WideResTy :=
  .ok rfl (.err rfl (.union (.there .here)) (.err rfl (.union (.there (.there .here))) .nil))

def divAssertPart : AssertPartition [.i32, errZero, errOvf] [.i32] :=
  .ok rfl (.err rfl (.err rfl .nil))

def classifyDivResFn : Func [DivResTy] .i32 :=
  fun _ _ _ (r, ()) =>
    .match_ (.var r)
      (.cons (fun v => .var v)
        (.cons (fun _ => i32 (BitVec.ofInt 32 (-1)))
          (.cons (fun _ => i32 (BitVec.ofInt 32 (-2))) .nil)))

def propagateDivFn : Func [DivResTy] WideResTy :=
  fun _ _ _ (r, ()) =>
    letₕ q := Expr.tryProp divToWidePart (.var r);
    ifₕ (.var q <ₕ i32 0#32) thenₕ
      .mkTagged (.there (.there (.there .here))) (.const (t := errNeg) ())
    elseₕ
      .mkTagged .here (.var q +ₕ i32 1#32)

def assertDivFn : Func [DivResTy] .i32 :=
  fun _ _ _ (r, ()) => Expr.tryAssert divAssertPart (.var r)

-- Program 4: `switch` (no fallthrough) & `forIter` (`done` vs `break`)
def switchClassifyFn : Func [.u32] .u32 :=
  fun _ _ _ (x, ()) =>
    .switch_ (.var x)
      (.case 0#32 (u32 10#32)
        (.case 1#32 (u32 20#32)
          (.default (u32 99#32))))

def iterCountdownFn : Func [.u32, .u32] .u32 :=
  fun _ _ _ (n, stopAt, ()) =>
    Expr.forIter
      (.mkTuple (.cons (.var n) (.cons (u32 0#32) .nil)))
      (fun st =>
        letₕ cur := .projTuple .here (.var st);
        ifₕ (.var cur ==ₕ u32 0#32) thenₕ
          .mkTagged (.there .here) Expr.doneLit
        elseₕ
          .mkTagged .here (.var cur))
      (fun _ lBrk st x =>
        letₕ acc := .projTuple (.there .here) (.var st);
        ifₕ (.var x ==ₕ .var stopAt) thenₕ
          Expr.break_ lBrk (.var acc)
        elseₕ
          .mkTuple (.cons (.var x -ₕ u32 1#32) (.cons (.var acc +ₕ .var x) .nil)))
      (fun st =>
        letₕ acc := .projTuple (.there .here) (.var st);
        .var acc +ₕ u32 1000#32)

-- Program 5: Lexical block-scoped LIFO `defer` across all 5 exit paths
def logDigit {V L F} {retTy : HareTy} (p : V (.ptr .u64)) (tag : BitVec 64) :
    Expr V L F retTy .void :=
  .store (.var p) ((.deref (.var p) *ₕ u64 10#64) +ₕ u64 tag)

def deferLifoNormalFn : Func [.ptr .u64] .u64 :=
  fun _ _ _ (p, ()) =>
    deferₕ logDigit p 1#64;
    deferₕ logDigit p 2#64;
    u64 7#64

def deferReturnOrderFn : Func [.ptr .u64] .u64 :=
  fun _ _ _ (p, ()) =>
    deferₕ (.store (.var p) (u64 99#64));
    .ret (.deref (.var p))

def deferScopedYieldFn : Func [.ptr .u64] .u64 :=
  fun _ _ _ (p, ()) =>
    deferₕ logDigit p 9#64;
    letₕ x :=
      blockₕ blk =>
        deferₕ logDigit p 2#64;
        Expr.yield_ blk (u64 10#64);
    logDigit p 5#64 ;ₕ
    .ret (.var x)

def deferAbortFn : Func [.ptr .u64, .bool] .u64 :=
  fun _ _ _ (p, ok, ()) =>
    deferₕ (.store (.var p) (u64 999#64));
    Expr.assert_ (.var ok) ;ₕ
    u64 1#64

abbrev TryDeferTy : HareTy := .tagged [.u64, errZero]

def tryDeferPart : ErrPartition [.u64, errZero] [.u64] TryDeferTy :=
  .ok rfl (.err rfl (.union (.there .here)) .nil)

def deferTryPropFn : Func [.ptr .u64, TryDeferTy] TryDeferTy :=
  fun _ _ _ (p, r, ()) =>
    deferₕ (.store (.var p) (u64 77#64));
    letₕ v := Expr.tryProp tryDeferPart (.var r);
    .mkTagged .here (.var v +ₕ u64 1#64)

-- HF-01 (§6.7.49.9): calling a `never`-returning function unwinds active `defer`s after args
def deferNeverCallMod : ClosedModule [([.ptr .u64], .void)] :=
  fun _ _ _ =>
    .letFn (as := [.u64]) (r := .never) "die"
      (fun (_, ()) => .abort .abortCall)
      fun fDie =>
    .letFn (as := [.ptr .u64]) (r := .void) "caller"
      (fun (p, ()) =>
        deferₕ logDigit p 1#64;
        .absurd (call1 fDie (logDigit p 2#64 ;ₕ u64 0#64)))
      fun fCaller =>
    .export_ (fCaller, ())

-- Program 6: `nullable *T`, `matchNull`, `as *T` abort, & `HF-03` `uintptr -> *T` UB cast
def nullableDerefOrFn : Func [.nullablePtr .u64, .u64] .u64 :=
  fun _ _ _ (p, d, ()) =>
    .matchNull (.var p) (.var d) (fun q => .deref (.var q))

def castNonNullDerefFn : Func [.nullablePtr .u64] .u64 :=
  fun _ _ _ (p, ()) => .deref (.cast (.nullableToPtr .u64) (.var p))

def uintptrToPtrFn : Func [.uintptr] (.ptr .u64) :=
  fun _ _ _ (a, ()) => .cast (.uintptrToPtr .u64) (.var a)

-- Program 7: 3-function acyclic `ClosedModule` (`safe_read` → `read_and_log` → `entry`)
abbrev ReadResTy : HareTy := .tagged [.u64, errOob]

def readPart : ErrPartition [.u64, errOob] [.u64] ReadResTy :=
  .ok rfl (.err rfl (.union (.there .here)) .nil)

def harePipelineMod :
    ClosedModule [([.slice .u64, .size, .ptr .u64], .u64)] :=
  fun _ _ _ =>
    .letFn (as := [.slice .u64, .size]) (r := ReadResTy) "safe_read"
      (fun (s, i, ()) =>
        ifₕ (.var i <ₕ .sliceLen (.var s)) thenₕ
          .mkTagged .here (.sliceIndex (.var s) (.var i))
        elseₕ
          .mkTagged (.there .here) (.const (t := errOob) ()))
      fun fSafeRead =>
    .letFn (as := [.slice .u64, .size, .ptr .u64]) (r := ReadResTy) "read_and_log"
      (fun (s, i, log, ()) =>
        deferₕ (.store (.var log) (u64 1#64));
        letₕ v := Expr.tryProp readPart (call2 fSafeRead (.var s) (.var i));
        .mkTagged .here (.var v +ₕ u64 10#64))
      fun fReadAndLog =>
    .letFn (as := [.slice .u64, .size, .ptr .u64]) (r := .u64) "entry"
      (fun (s, i, log, ()) =>
        .match_ (call3 fReadAndLog (.var s) (.var i) (.var log))
          (.cons (fun v => .var v)
            (.cons (fun _ => u64 0#64) .nil)))
      fun fEntry =>
    .export_ (fEntry, ())

-- Native-ABI abort-free 64-bit Hare `forIter` program (`(u64 | done)` + `break` + `else`)
def hareCount64Fn : Func [.u64, .u64] .u64 :=
  fun _ _ _ (n, stopAt, ()) =>
    Expr.forIter
      (.mkTuple (.cons (.var n) (.cons (u64 0#64) .nil)))
      (fun st =>
        letₕ cur := .projTuple .here (.var st);
        ifₕ (.var cur ==ₕ u64 0#64) thenₕ
          .mkTagged (.there .here) Expr.doneLit
        elseₕ
          .mkTagged .here (.var cur))
      (fun _ lBrk st x =>
        letₕ acc := .projTuple (.there .here) (.var st);
        ifₕ (.var x ==ₕ .var stopAt) thenₕ
          Expr.break_ lBrk (.var acc)
        elseₕ
          .mkTuple (.cons (.var x -ₕ u64 1#64) (.cons (.var acc +ₕ .var x) .nil)))
      (fun st =>
        letₕ acc := .projTuple (.there .here) (.var st);
        .var acc +ₕ u64 1000#64)

/-! ## 2. Compiled `LeanQbe.T.Module`s -/

def runeRoundTripStoreMod : QMod := runeRoundTripStoreFn.toModule "rune_roundtrip_store"
def wrapAddOneMod : QMod := wrapAddOneFn.toModule "wrap_add_one"
def shlSignedMod : QMod := shlSignedFn.toModule "shl_i32"
def shlUnsignedMod : QMod := shlUnsignedBySignedFn.toModule "shl_u32_by_i32"
def sliceSumMod : QMod := sliceSumFn.toModule "slice_sum"
def sliceGetAtLenMod : QMod := sliceGetAtLenFn.toModule "slice_get_at_len"
def subsliceBadMod : QMod := subsliceBadFn.toModule "subslice_bad"
def subsliceCapMod : QMod := subsliceCapFn.toModule "subslice_cap"
def sliceStoreOobBeforeRhsMod : QMod :=
  sliceStoreOobBeforeRhsFn.toModule "slice_store_oob_before_rhs"
def sliceStoreAtMod : QMod := sliceStoreAtFn.toModule "slice_store_at"
def checkedDivMod : QMod := checkedDivFn.toModule "checked_div"
def classifyDivResMod : QMod := classifyDivResFn.toModule "classify_div_res"
def propagateDivMod : QMod := propagateDivFn.toModule "propagate_div"
def assertDivMod : QMod := assertDivFn.toModule "assert_div"
def switchClassifyMod : QMod := switchClassifyFn.toModule "switch_classify"
def iterCountdownMod : QMod := iterCountdownFn.toModule "iter_countdown"
def deferLifoNormalMod : QMod := deferLifoNormalFn.toModule "defer_lifo_normal"
def deferReturnOrderMod : QMod := deferReturnOrderFn.toModule "defer_return_order"
def deferScopedYieldMod : QMod := deferScopedYieldFn.toModule "defer_scoped_yield"
def deferAbortMod : QMod := deferAbortFn.toModule "defer_abort"
def deferTryPropMod : QMod := deferTryPropFn.toModule "defer_try_prop"
def deferNeverCallTMod : QMod := deferNeverCallMod.toT
def nullableDerefOrMod : QMod := nullableDerefOrFn.toModule "nullable_deref_or"
def castNonNullDerefMod : QMod := castNonNullDerefFn.toModule "cast_nonnull_deref"
def uintptrToPtrMod : QMod := uintptrToPtrFn.toModule "uintptr_to_ptr"
def harePipelineTMod : QMod := harePipelineMod.toT

def hareCount64T : Fn := hareCount64Fn.toFn "hare_count"
def hareCount64Mod : QMod := ⟨[hareCount64T], [], [], []⟩
def hareCount64Env : LeanQbe.T.Env := fnEnv "hare_count" hareCount64Fn.wp

def allCompiledHareMods : List QMod :=
  [ runeRoundTripStoreMod, wrapAddOneMod, shlSignedMod, shlUnsignedMod, sliceSumMod,
    sliceGetAtLenMod, subsliceBadMod, subsliceCapMod, sliceStoreOobBeforeRhsMod, sliceStoreAtMod,
    checkedDivMod, classifyDivResMod, propagateDivMod, assertDivMod, switchClassifyMod,
    iterCountdownMod, deferLifoNormalMod, deferReturnOrderMod, deferScopedYieldMod, deferAbortMod,
    deferTryPropMod, deferNeverCallTMod, nullableDerefOrMod, castNonNullDerefMod, uintptrToPtrMod,
    harePipelineTMod, hareCount64Mod ]

def neverCallerSpec : FnSpec [.ptr .u64] .void :=
  fun (p, ()) m _ A =>
    ∃ (R : Mem 64 → Prop),
      (cell64 p.addr 0#64 ⋆ R) m ∧
      (∀ m', (cell64 p.addr 21#64 ⋆ R) m' → A .abortCall m')

def entrySpec : FnSpec [.slice .u64, .size, .ptr .u64] .u64 :=
  fun (s, i, log, ()) m Q _ =>
    ∃ (p : NonNullPtr) (xs : List (BitVec 64)) (vLog : BitVec 64) (R : Mem 64 → Prop),
      s.data = some p ∧ s.len.toNat = xs.length ∧
      (array64 p.addr xs ⋆ cell64 log.addr vLog ⋆ R) m ∧
      (∀ m', (array64 p.addr xs ⋆ cell64 log.addr 1#64 ⋆ R) m' →
        if h : i.toNat < xs.length then Q (xs[i.toNat] + 10#64) m' else Q 0#64 m')

def hareCount64Abi (n stopAt : UInt64) : NativeAbi :=
  NativeAbi.ofArgs #[.imm n, .imm stopAt]

def hareCount64Dom (n stopAt : UInt64) : NativeDom :=
  nativeArenaDom (hareCount64Abi n stopAt)

end

/-! ## 3. Verified `ModuleOk` & Arch-Free `NativeProc` Proofs (`<= std3`) -/

private def safeReadSpec : FnSpec [.slice .u64, .size] ReadResTy :=
  fun (s, i, ()) m Q _ =>
    ∃ (p : NonNullPtr) (xs : List (BitVec 64)) (R : Mem 64 → Prop),
      s.data = some p ∧ s.len.toNat = xs.length ∧
      (array64 p.addr xs ⋆ R) m ∧
      if h : i.toNat < xs.length then
        Q (ValTagged.inj (ts := [.u64, errOob]) .here xs[i.toNat]) m
      else
        Q (ValTagged.inj (ts := [.u64, errOob]) (.there .here) ()) m

private def readAndLogSpec : FnSpec [.slice .u64, .size, .ptr .u64] ReadResTy :=
  fun (s, i, log, ()) m Q _ =>
    ∃ (p : NonNullPtr) (xs : List (BitVec 64)) (vLog : BitVec 64) (R : Mem 64 → Prop),
      s.data = some p ∧ s.len.toNat = xs.length ∧
      (array64 p.addr xs ⋆ cell64 log.addr vLog ⋆ R) m ∧
      (∀ m', (array64 p.addr xs ⋆ cell64 log.addr 1#64 ⋆ R) m' →
        if h : i.toNat < xs.length then
          Q (ValTagged.inj (ts := [.u64, errOob]) .here (xs[i.toNat] + 10#64)) m'
        else
          Q (ValTagged.inj (ts := [.u64, errOob]) (.there .here) ()) m')

private def dieSpec : FnSpec [.u64] .never :=
  fun (_, ()) m _ A => A .abortCall m

public section

theorem deferNeverCallMod_wf : deferNeverCallMod.Wf := by
  hare_wf <;> (dsimp only; first | exact .nil | simp)

theorem deferNeverCallMod_wp : deferNeverCallMod.Wp (neverCallerSpec, ()) := by
  unfold ClosedModule.Wp deferNeverCallMod Module.Wp
  refine ⟨dieSpec, ?_, neverCallerSpec, ?_, ?_⟩
  · rintro ⟨_, ⟨⟩⟩ m _ A hA
    exact hA
  · rintro ⟨p, ⟨⟩⟩ m Q A ⟨R, hm, hA⟩
    unfold Func.wpBody logDigit
    dsimp only [Expr.Wp, ExprList.Wp, Expr.seq, BinOp.wp, unwindIfNever, unwind]
    refine ⟨0#64, loadHare_cell64 hm, ?_⟩
    obtain ⟨hok1, hm1⟩ := store_cell64 (0#64 * 10#64 + 2#64) hm
    refine ⟨hok1, ?_⟩
    refine ⟨2#64, loadHare_cell64 (by simpa using hm1), ?_⟩
    obtain ⟨hok2, hm2⟩ := store_cell64 (2#64 * 10#64 + 1#64) hm1
    refine ⟨hok2, ?_⟩
    dsimp only [unwind, dieSpec]
    exact ⟨neverPost, fun a m'' => a = .abortCall ∧ (cell64 p.addr 21#64 ⋆ R) m'',
      ⟨rfl, by simpa using hm2⟩, fun v _ _ => Empty.elim v,
      fun _ m'' ⟨ha, hm''⟩ => ha ▸ hA m'' hm''⟩
  · exact TRel.cons
      (f := fun sig : FnSig => FnSpec sig.1 sig.2)
      (g := fun sig : FnSig => FnSpec sig.1 sig.2)
      (a := ([.ptr .u64], .void)) (as := [])
      (fun _ _ _ _ h => h) .nil

/-- `ClosedModule.toT_ok` instantiation on `deferNeverCallMod` (`HF-01` + `HF-07`). -/
theorem deferNeverCallMod_toT_ok :
    ∃ Γ : LeanQbe.T.Env,
      ModuleOk Γ deferNeverCallTMod ∧
      TRel (fun sig spec sym => FnOk Γ sig.1 sig.2 spec sym)
        (neverCallerSpec, ()) deferNeverCallMod.exportSyms :=
  deferNeverCallMod.toT_ok deferNeverCallMod_wf deferNeverCallMod_wp

theorem harePipelineMod_wf : harePipelineMod.Wf := by
  hare_wf <;> (dsimp only; first | exact .nil | simp)

theorem harePipelineMod_wp : harePipelineMod.Wp (entrySpec, ()) := by
  unfold ClosedModule.Wp harePipelineMod Module.Wp
  refine ⟨safeReadSpec, ?_, readAndLogSpec, ?_, entrySpec, ?_, ?_⟩
  · rintro ⟨s, i, ⟨⟩⟩ m Q A ⟨p, xs, R, hdata, hlen, hm, hpost⟩
    unfold Func.wpBody
    dsimp only [Expr.Wp, Expr.mkTagged, BinOp.wp, CastOp.wp, HareCmp.evalBits]
    constructor
    · intro hcmp
      have hi : i.toNat < s.len.toNat := by simpa [BitVec.ult] using hcmp
      have hix : i.toNat < xs.length := by omega
      simp only [hi, ↓reduceIte]
      refine ⟨p, xs[i.toNat], hdata, loadHare_array64 hix hm, ?_⟩
      simpa [hix] using hpost
    · intro hcmp
      have hnot : ¬ i.toNat < xs.length := by
        have : ¬ i.toNat < s.len.toNat := by simpa [BitVec.ult] using hcmp
        omega
      simpa [hnot] using hpost
  · rintro ⟨s, i, log, ⟨⟩⟩ m Q A ⟨p, xs, vLog, R, hdata, hlen, hm, hpost⟩
    unfold Func.wpBody
    dsimp only [Expr.Wp, ExprList.Wp, Expr.mkTagged]
    rw [wp_tryProp]
    dsimp only [Expr.Wp, ExprList.Wp]
    refine ⟨fun r m' => m' = m ∧
        (if h : i.toNat < xs.length then
          r = ValTagged.inj (ts := [.u64, errOob]) .here xs[i.toNat]
        else
          r = ValTagged.inj (ts := [.u64, errOob]) (.there .here) ()),
      fun _ _ => False, ?_, ?_, fun _ _ h => h.elim⟩
    · refine ⟨p, xs, cell64 log.addr vLog ⋆ R, hdata, hlen,
        LeanQbe.T.sep_cast hm (by ac_rfl), ?_⟩
      by_cases hix : i.toNat < xs.length <;> simp [hix]
    · intro r m' ⟨hmEq, hr⟩
      subst hmEq
      have hmLog : (cell64 log.addr vLog ⋆ (array64 p.addr xs ⋆ R)) m' :=
        LeanQbe.T.sep_cast hm (by ac_rfl)
      obtain ⟨hok, hm1⟩ := store_cell64 1#64 hmLog
      have hm1' : (array64 p.addr xs ⋆ cell64 log.addr 1#64 ⋆ R)
          (storeMemHare m' .u64 log.addr 1#64) :=
        LeanQbe.T.sep_cast hm1 (by ac_rfl)
      by_cases hix : i.toNat < xs.length
      · simp only [hix, ↓reduceDIte] at hr
        subst hr
        dsimp only [ErrPartition.split, ValTagged.unwrap, Expr.Wp, BinOp.wp, CastOp.wp]
        exact ⟨hok, by simpa [hix] using hpost _ hm1'⟩
      · simp only [hix, ↓reduceDIte] at hr
        subst hr
        refine ⟨hok, ?_⟩
        change Q (ValTagged.inj (ts := [.u64, errOob]) (.there .here) ()) _
        simpa [hix] using hpost _ hm1'
  · rintro ⟨s, i, log, ⟨⟩⟩ m Q A ⟨p, xs, vLog, R, hdata, hlen, hm, hpost⟩
    unfold Func.wpBody
    dsimp only [Expr.Wp, ExprList.Wp]
    refine ⟨fun r m' => (array64 p.addr xs ⋆ cell64 log.addr 1#64 ⋆ R) m' ∧
        (if h : i.toNat < xs.length then
          r = ValTagged.inj (ts := [.u64, errOob]) .here (xs[i.toNat] + 10#64)
        else
          r = ValTagged.inj (ts := [.u64, errOob]) (.there .here) ()),
      fun _ _ => False, ?_, ?_, fun _ _ h => h.elim⟩
    · refine ⟨p, xs, vLog, R, hdata, hlen, hm, fun m' hm' => ?_⟩
      by_cases hix : i.toNat < xs.length <;> simp [hix, hm']
    · intro r m' ⟨hm', hr⟩
      by_cases hix : i.toNat < xs.length
      · simp only [hix, ↓reduceDIte] at hr
        subst hr
        change Q (xs[i.toNat] + 10#64) m'
        simpa [hix] using hpost m' hm'
      · simp only [hix, ↓reduceDIte] at hr
        subst hr
        change Q 0#64 m'
        simpa [hix] using hpost m' hm'
  · exact TRel.cons
      (f := fun sig : FnSig => FnSpec sig.1 sig.2)
      (g := fun sig : FnSig => FnSpec sig.1 sig.2)
      (a := ([.slice .u64, .size, .ptr .u64], .u64)) (as := [])
      (fun _ _ _ _ h => h) .nil

/-- Headline `ClosedModule.toT_ok` instantiation on `harePipelineMod`. -/
theorem harePipelineMod_toT_ok :
    ∃ Γ : LeanQbe.T.Env,
      ModuleOk Γ harePipelineTMod ∧
      TRel (fun sig spec sym => FnOk Γ sig.1 sig.2 spec sym)
        (entrySpec, ()) harePipelineMod.exportSyms :=
  harePipelineMod.toT_ok harePipelineMod_wf harePipelineMod_wp

theorem hareCount64Fn_wf : hareCount64Fn.Wf := by hare_wf

private theorem hareCount64Mod_acyc : hareCount64Mod.checkAcyclic = true := by t_kernel_rfl

theorem hareCount64Mod_ok : ModuleOk hareCount64Env hareCount64Mod :=
  LeanQbe.T.Module.moduleOk_of_checkAcyclic hareCount64Mod_acyc
    (fun _ h => by
      simp [hareCount64Mod] at h; subst h
      exact hareCount64Fn.toFn_wf "hare_count" hareCount64Fn_wf)
    (fun _ h xs m Q X hΓ => by
      simp [hareCount64Mod] at h; subst h
      obtain ⟨_, hmem, _, has, hbs, args, P, E, hrel, hS, hQ, hX⟩ := hΓ
      simp only [List.mem_singleton] at hmem
      subst hmem; cases has; cases hbs
      exact hareCount64Fn.toT_wp hareCount64Fn_wf hrel hS hQ hX)

theorem hareCount64Fn_done_wp (m : Mem 64) :
    hareCount64Fn.wp (3#64, 99#64, ()) m
      (fun v m' => v = 1006#64 ∧ m' = m) (fun _ _ => False) := by
  unfold Func.wp Func.wpBody hareCount64Fn Expr.forIter
  dsimp only [Expr.Wp, ExprList.Wp, ValTuple.ofTup]
  intro Inv hclosed
  have s0 : Inv (0#64, 6#64, ()) m := by
    apply hclosed
    dsimp only [Expr.Wp, ValTuple.get, BinOp.wp, CastOp.wp, HareCmp.evalBits, MatchArms.Wp, unwind]
    exact ⟨fun _ => ⟨by decide, rfl⟩, fun h => absurd h (by decide)⟩
  have s1 : Inv (1#64, 5#64, ()) m := by
    apply hclosed
    dsimp only [Expr.Wp, ExprList.Wp, ValTuple.get, ValTuple.ofTup, BinOp.wp, CastOp.wp,
      HareCmp.evalBits, MatchArms.Wp]
    exact ⟨fun h => absurd h (by decide), fun _ =>
      ⟨fun h => absurd h (by decide), fun _ => s0⟩⟩
  have s2 : Inv (2#64, 3#64, ()) m := by
    apply hclosed
    dsimp only [Expr.Wp, ExprList.Wp, ValTuple.get, ValTuple.ofTup, BinOp.wp, CastOp.wp,
      HareCmp.evalBits, MatchArms.Wp]
    exact ⟨fun h => absurd h (by decide), fun _ =>
      ⟨fun h => absurd h (by decide), fun _ => s1⟩⟩
  apply hclosed
  dsimp only [Expr.Wp, ExprList.Wp, ValTuple.get, ValTuple.ofTup, BinOp.wp, CastOp.wp,
    HareCmp.evalBits, MatchArms.Wp]
  exact ⟨fun h => absurd h (by decide), fun _ =>
    ⟨fun h => absurd h (by decide), fun _ => s2⟩⟩

theorem hareCount64Fn_break_wp (m : Mem 64) :
    hareCount64Fn.wp (3#64, 2#64, ()) m
      (fun v m' => v = 3#64 ∧ m' = m) (fun _ _ => False) := by
  unfold Func.wp Func.wpBody hareCount64Fn Expr.forIter
  dsimp only [Expr.Wp, ExprList.Wp, ValTuple.ofTup]
  intro Inv hclosed
  have s2 : Inv (2#64, 3#64, ()) m := by
    apply hclosed
    dsimp only [Expr.Wp, ValTuple.get, BinOp.wp, CastOp.wp, HareCmp.evalBits, MatchArms.Wp, unwind]
    exact ⟨fun h => absurd h (by decide), fun _ =>
      ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by decide)⟩⟩
  apply hclosed
  dsimp only [Expr.Wp, ExprList.Wp, ValTuple.get, ValTuple.ofTup, BinOp.wp, CastOp.wp,
    HareCmp.evalBits, MatchArms.Wp]
  exact ⟨fun h => absurd h (by decide), fun _ =>
    ⟨fun h => absurd h (by decide), fun _ => s2⟩⟩

end

@[expose] public section

def hareCount64Unit : QbeUnit :=
  ⟨hareCount64Mod, hareCount64Env, hareCount64Mod_ok⟩

end

public section

theorem hareCount64_callSpec {n stopAt exp : UInt64}
    (hwp : ∀ m : Mem 64, hareCount64Fn.wp (n.toBitVec, stopAt.toBitVec, ()) m
      (fun v m' => v = exp.toBitVec ∧ m' = m) (fun _ _ => False)) :
    QbeCallSpec hareCount64Unit "hare_count" (hareCount64Abi n stopAt)
      (hareCount64Dom n stopAt) (fun _ obs => obs.rc = exp.toBitVec) := by
  refine ⟨hareCount64T.body, List.mem_cons_self, rfl, fun _ h => h, ?_⟩
  intro _ _ _ _ _ _ _ _ m _
  have hrel : ValRelList [.u64, .u64] (n.toBitVec, stopAt.toBitVec, ())
      (n.toBitVec, stopAt.toBitVec, ()) := ⟨rfl, rfl, trivial⟩
  exact hareCount64Fn.toT_wp hareCount64Fn_wf hrel (hwp m)
    (fun v rv _ hrv ⟨hv, _⟩ => by
      rcases rv with ⟨rc, ⟨⟩⟩
      have hrc : rc = v := hrv
      exact ⟨#[], ArenaReadsOuts.empty, hrc.trans hv⟩)
    (fun _ _ h => h.elim)

end

@[expose] public section

def hareCount64DoneProc : NativeProc :=
  ⟨hareCount64Unit, "hare_count", hareCount64Abi 3 99, hareCount64Dom 3 99,
    fun _ obs => obs.rc = 1006#64, hareCount64_callSpec hareCount64Fn_done_wp⟩

def hareCount64BreakProc : NativeProc :=
  ⟨hareCount64Unit, "hare_count", hareCount64Abi 3 2, hareCount64Dom 3 2,
    fun _ obs => obs.rc = 3#64, hareCount64_callSpec hareCount64Fn_break_wp⟩

end

#assert_std3 deferNeverCallMod_wf
#assert_std3 deferNeverCallMod_wp
#assert_std3 deferNeverCallMod_toT_ok
#assert_std3 harePipelineMod_wf
#assert_std3 harePipelineMod_wp
#assert_std3 harePipelineMod_toT_ok
#assert_std3 hareCount64Fn_wf
#assert_std3 hareCount64Mod_acyc
#assert_std3 hareCount64Mod_ok
#assert_std3 hareCount64Fn_done_wp
#assert_std3 hareCount64Fn_break_wp
#assert_std3 hareCount64_callSpec

end LeanQbeTest.T.HareCompileFixture
