/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.Hare.Surface.Elab
import LeanQbe.T.Frontend.Hare.CompileSound
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.CompileSoundCall
import LeanQbe.T.PrintC
import LeanQbe.T.Legal
import LeanQbe.T.MainCertCore
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Frontend.Hare.Surface.Elab
meta import LeanQbe.T.Frontend.Hare.Compile
meta import LeanQbe.T.Frontend.Hare.CompileTy
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Legal
meta import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End Hare `.ha` Surface Parser, Elaborator & Full-Stack Verification Suite

Arch-free M6 private-import leaf test (`0` X64/Arm64 imports, `<= std3`, `0` sorry, `0` unsafe)
verifying real `.ha` programs parsed and elaborated via `hare_module!` straight through
`Hare.ClosedModule.toT` & `ClosedModule.toT_ok` across:
1. **Wrapping arithmetic, negative-shift direction flip (§6.7.39), `enum`, `struct`, `def`,
   casts `: T`, and `rune` round-trip** (`surfaceArithMod`).
2. **Slices `[]u8` / `[]u64`, `for (let i = 0z; i < len(s); i += 1)` with `continue`,
   `for (let x .. s)`, subslicing `s[lo..hi]`, and `(u64 | nomem)`** (`surfaceSliceMod`).
3. **Tagged unions, nominal `!void` errors, `?` propagation, `!` assertion, `match` (tagged union
   and `nullable *T`), `as *T` assertion, and multi-function acyclic calls** (`surfaceTaggedMod`).
4. **Lexical block-scoped LIFO `defer` across normal exit, labeled `:blk { yield :blk, ...; }`,
   `?` error propagation, and `assert` abort skipping `defer`s** (`surfaceDeferMod`).
5. **`switch` (multi-case + default) & `for (let x => ...)` iterator loop** (`surfaceCtrlMod`),
   plus `ClosedModule.toT_ok` + `interpModule_sound` on `surfaceByteSemMod`, verified across
   `FlatInterp`, `FastInterp`, live `PrintC` C99 (`gcc -std=c99 -O2 -fsanitize=address,undefined
   -fno-sanitize-recover=all`), multi-target `x64`/`aarch64`/`scalar64` IL legality, and
   `#assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.HareSurfaceElabTest

open LeanQbe.T (Ty Member Tup TRel Sym Fn ModuleOk interpFn interpModule interpModule_sound
  lookupFn_of_mem LegalTarget checkLegalSigAll)
open LeanQbe.T.FastInterp
open LeanQbe.T.PrintC
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Surface
open Std.ExtHashMap

-- Arch-isolation guard: arch-free frontend leaf test imports 0 X64/Arm64 modules
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "HareSurfaceElabTest leaked arch imports: {arch.toList}"

/-! ## 1. Five Real `.ha` Surface Modules Elaborated via `hare_module!` -/

-- Suite 1: Wrapping math, negative shift flip, `enum`, `struct`, `def`, casts `: T`, `rune`
hare_module! surfaceArithMod "
  // Official Hare surface syntax: enum, struct, def, wrapping ops, casts, rune
  type Color = enum u8 { RED = 1, GREEN = 2, BLUE = 4 };
  type Point = struct { x: i32, y: i32 };
  def SHIFT_NEG = -2;

  export fn wrap_and_shift(x: i32, n: i32) i32 = {
    let p = Point { y = x + 1, x = x << n };
    p.x += p.y;
    return p.x;
  };

  export fn shift_neg_const(x: i32) i32 = {
    return x << SHIFT_NEG;
  };

  export fn color_code(c: u8) u32 = {
    if (c == Color::RED: u8) {
      return 10u32;
    } else if (c == Color::GREEN: u8) {
      return 20u32;
    } else {
      return 30u32;
    };
  };

  export fn rune_roundtrip(p: *rune, x: u32) u32 = {
    *p = x: rune;
    return (*p): u32;
  };
"

-- Suite 2: Slices `[]u8` / `[]u64`, `for` loops (`let i = 0z; ...`, `let x .. s`), subslices
hare_module! surfaceSliceMod "
  export fn sum_bytes(x: u32, s: []u8) (u64 | nomem) = {
    if (len(s) == 0z) {
      return nomem;
    };
    let acc: u64 = x: u64;
    for (let i = 0z; i < len(s); i += 1) {
      if (s[i] == 0u8) {
        continue;
      };
      acc += s[i]: u64;
    };
    return acc;
  };

  export fn sum_u64_foreach(s: []u64) u64 = {
    let total: u64 = 0;
    for (let elem .. s) {
      total += elem;
    };
    return total;
  };

  export fn subslice_first(s: []u64, lo: size, hi: size) u64 = {
    let sub = s[lo..hi];
    return sub[0z];
  };
"

-- Suite 3: Tagged unions, nominal `!void` errors, `?`, `!`, `match`, `nullable *T`, `as *T`
hare_module! surfaceTaggedMod "
  type err_zero = !void;
  type err_ovf = !void;
  type err_neg = !void;

  fn checked_div(a: i32, b: i32) (i32 | err_zero | err_ovf) = {
    if (b == 0) {
      return err_zero;
    };
    if (a == -2147483648 && b == -1) {
      return err_ovf;
    };
    return a / b;
  };

  export fn div_plus_one(a: i32, b: i32) (i32 | err_zero | err_ovf | err_neg) = {
    let q = checked_div(a, b)?;
    if (q < 0) {
      return err_neg;
    };
    return q + 1;
  };

  export fn classify_div(a: i32, b: i32) i32 = {
    return match (div_plus_one(a, b)) {
    case let v: i32 =>
      yield v;
    case err_zero =>
      yield -1;
    case err_ovf =>
      yield -2;
    case err_neg =>
      yield -3;
    };
  };

  export fn div_assert(a: i32, b: i32) i32 = {
    return checked_div(a, b)!;
  };

  export fn nullable_or(p: nullable *u64, d: u64) u64 = {
    return match (p) {
    case null =>
      yield d;
    case let q: *u64 =>
      yield *q;
    };
  };

  export fn assert_nonnull_read(p: nullable *u64) u64 = {
    let q = p as *u64;
    return *q;
  };
"

-- Suite 4: Lexical block-scoped LIFO `defer` across yield, `?`, and `assert` abort
hare_module! surfaceDeferMod "
  fn log_digit(p: *u64, d: u64) void = {
    *p = *p * 10 + d;
  };

  export fn defer_lifo_yield(p: *u64) u64 = {
    defer log_digit(p, 9);
    let x: u64 = :blk {
      defer log_digit(p, 2);
      yield :blk, 42u64;
    };
    log_digit(p, 5);
    return x;
  };

  export fn defer_abort_skip(p: *u64, ok: bool) u64 = {
    defer { *p = 999u64; };
    assert(ok, \"must be ok\");
    return 7u64;
  };

  export fn defer_try_prop(p: *u64, fail: bool) (u64 | nomem) = {
    defer { *p = 77u64; };
    let r: (u64 | nomem) = if (fail) nomem else 10u64;
    let v = r?;
    return v + 1;
  };
"

-- Suite 5: `switch` (multi-case + default) & `for (let x => ...)` iterator loop
hare_module! surfaceCtrlMod "
  export fn switch_classify(x: u32) u32 = {
    return switch (x) {
    case 0u32 =>
      yield 10u32;
    case 1u32, 2u32 =>
      yield 20u32;
    case =>
      yield 99u32;
    };
  };

  export fn count_iter(n: u64, stop: u64) u64 = {
    let cur: u64 = n;
    let acc: u64 = 0;
    return for (let x => {
      if (cur == 0) yield done;
      let v = cur;
      cur -= 1;
      yield v;
    }) {
      if (x == stop) {
        break acc;
      };
      acc += x;
    } else acc + 1000;
  };
"

-- Dedicated single-function `.ha` module for `ClosedModule.toT_ok` + `interpModule_sound`
hare_module! surfaceByteSemMod "
  export fn hare_surf_sum(n: u64, stop: u64) u64 = {
    let acc: u64 = 0;
    return for (let i: u64 = 1; i <= n; i += 1) {
      if (i == stop) break acc;
      acc += i;
    } else acc + 1000;
  };
"

/-! ## 2. Compiled `LeanQbe.T.Module`s & `ClosedModule.toT_ok` Verification -/

private def surfaceArithT : LeanQbe.T.Module := surfaceArithMod.toT
private def surfaceSliceT : LeanQbe.T.Module := surfaceSliceMod.toT
private def surfaceTaggedT : LeanQbe.T.Module := surfaceTaggedMod.toT
private def surfaceDeferT : LeanQbe.T.Module := surfaceDeferMod.toT
private def surfaceCtrlT : LeanQbe.T.Module := surfaceCtrlMod.toT
private def surfaceByteSemT : LeanQbe.T.Module := surfaceByteSemMod.toT

private def allSurfaceMods : List LeanQbe.T.Module :=
  [surfaceArithT, surfaceSliceT, surfaceTaggedT, surfaceDeferT, surfaceCtrlT, surfaceByteSemT]

private def surfByteSemSpec : FnSpec [.u64, .u64] .u64 :=
  fun (n, stop, ()) m Q _ =>
    (n = 3#64 ∧ stop = 99#64 ∧ Q 1006#64 m) ∨
    (n = 3#64 ∧ stop = 3#64 ∧ Q 3#64 m)

private theorem surfaceByteSemMod_wp : surfaceByteSemMod.Wp (surfByteSemSpec, ()) := by
  unfold ClosedModule.Wp surfaceByteSemMod Module.Wp
  refine ⟨surfByteSemSpec, ?_, ?_⟩
  · intro ⟨n, stop, ⟨⟩⟩ m Q A hspec
    unfold Func.wpBody
    rcases hspec with ⟨rfl, rfl, hq⟩ | ⟨rfl, rfl, hq⟩
    · dsimp only [Expr.Wp, ExprList.Wp, ValTuple.ofTup, ValTuple.get,
        BinOp.wp, HareCmp.evalBits, unwind]
      intro Inv hclosed
      have s4 : Inv (4#64, 6#64, ()) m :=
        hclosed _ _ ⟨fun h => absurd h (by decide), fun _ => hq⟩
      have s3 : Inv (3#64, 3#64, ()) m :=
        hclosed _ _ ⟨fun _ => ⟨fun h => absurd h (by decide), fun _ => s4⟩,
          fun h => absurd h (by decide)⟩
      have s2 : Inv (2#64, 1#64, ()) m :=
        hclosed _ _ ⟨fun _ => ⟨fun h => absurd h (by decide), fun _ => s3⟩,
          fun h => absurd h (by decide)⟩
      exact hclosed _ _ ⟨fun _ => ⟨fun h => absurd h (by decide), fun _ => s2⟩,
        fun h => absurd h (by decide)⟩
    · dsimp only [Expr.Wp, ExprList.Wp, ValTuple.ofTup, ValTuple.get,
        BinOp.wp, HareCmp.evalBits, unwind]
      intro Inv hclosed
      have s3 : Inv (3#64, 3#64, ()) m :=
        hclosed _ _ ⟨fun _ => ⟨fun _ => hq, fun h => absurd h (by decide)⟩,
          fun h => absurd h (by decide)⟩
      have s2 : Inv (2#64, 1#64, ()) m :=
        hclosed _ _ ⟨fun _ => ⟨fun h => absurd h (by decide), fun _ => s3⟩,
          fun h => absurd h (by decide)⟩
      exact hclosed _ _ ⟨fun _ => ⟨fun h => absurd h (by decide), fun _ => s2⟩,
        fun h => absurd h (by decide)⟩
  · exact TRel.cons
      (f := fun sig : FnSig => FnSpec sig.1 sig.2)
      (g := fun sig : FnSig => FnSpec sig.1 sig.2)
      (a := ([.u64, .u64], .u64)) (as := [])
      (fun _ _ _ _ h => h) .nil

private theorem surfaceByteSemMod_toT_ok :
    ∃ Γ : LeanQbe.T.Env,
      ModuleOk Γ surfaceByteSemT ∧
      TRel (fun sig spec sym => FnOk Γ sig.1 sig.2 spec sym)
        (surfByteSemSpec, ()) surfaceByteSemMod.exportSyms :=
  surfaceByteSemMod.toT_ok surfaceByteSemMod_wf surfaceByteSemMod_wp

/-! ## 3. `FlatInterp` Concrete Execution Across All 5 `.ha` Suites -/

private def tupBeq : (ts : List Ty) → Tup QVal ts → Tup QVal ts → Bool
  | [], (), () => true
  | t :: ts, (a, as), (b, bs) =>
    letI := LeanQbe.T.Val.decEq t
    decide (a = b) && tupBeq ts as bs

private theorem tupBeq_eq : {ts : List Ty} → {a b : Tup QVal ts} → tupBeq ts a b = true → a = b
  | [], (), (), _ => rfl
  | t :: ts, (_, _), (_, _), h => by
    letI := LeanQbe.T.Val.decEq t
    simp only [tupBeq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, tupBeq_eq h.2]

private def lookupFn! (M : LeanQbe.T.Module) (nm : Sym) : Fn :=
  M.fns.find? (·.name == nm) |>.getD ⟨nm, [], [], fun _ _ _ => .hlt⟩

private def checkOk (M : LeanQbe.T.Module) (fuel : Nat) (fn : Fn) (args : Tup QVal fn.as)
    (m : Mem 64) (exp : Tup QVal fn.rs) (probe : Mem 64 → Bool := fun _ => true) : Bool :=
  match interpFn M fuel fn args m with
  | .ok r m' => tupBeq fn.rs r exp && probe m'
  | _ => false

private def checkAbort (M : LeanQbe.T.Module) (fuel : Nat) (fn : Fn) (args : Tup QVal fn.as)
    (m : Mem 64) (reason : AbortReason) (probe : Mem 64 → Bool := fun _ => true) : Bool :=
  match interpFn M fuel fn args m with
  | .exit sym (as := cs) ys m' =>
    match cs, ys with
    | [.bits 32], (c, ()) => sym == hareAbortSym && c == reason.code && probe m'
    | _, _ => false
  | _ => false

private theorem interpFn_of_checkOk {M : LeanQbe.T.Module} {fuel : Nat} {fn : Fn}
    {args : Tup QVal fn.as} {m : Mem 64} {exp : Tup QVal fn.rs} {probe : Mem 64 → Bool}
    (h : checkOk M fuel fn args m exp probe = true) :
    ∃ m', interpFn M fuel fn args m = .ok exp m' ∧ probe m' = true := by
  dsimp only [checkOk] at h
  cases hres : interpFn M fuel fn args m with
  | outOfFuel | ub | exit _ _ _ => rw [hres] at h; cases h
  | ok r m' =>
    rw [hres] at h
    simp only [Bool.and_eq_true] at h
    have hEq := tupBeq_eq h.1
    subst hEq
    exact ⟨m', rfl, h.2⟩

private def mkCell64 (addr v : BitVec 64) : Mem 64 :=
  LeanQbe.T.storeMem (∅ : Mem 64) qi64 addr v

private def mkCell32 (addr : BitVec 64) (v : BitVec 32) : Mem 64 :=
  LeanQbe.T.storeMem (∅ : Mem 64) qi32 addr v

private def mkBytesMem (base : BitVec 64) (bs : List (BitVec 8)) : Mem 64 :=
  (bs.zipIdx 0).foldl (fun acc (b, i) =>
    LeanQbe.T.storeMem acc (.bits 8) (base + BitVec.ofNat 64 i) b) (∅ : Mem 64)

private def mkU64ArrMem (base : BitVec 64) (xs : List (BitVec 64)) : Mem 64 :=
  (xs.zipIdx 0).foldl (fun acc (v, i) =>
    LeanQbe.T.storeMem acc qi64 (base + BitVec.ofNat 64 (i * 8)) v) (∅ : Mem 64)

-- Suite 1: wrapping overflow (`INT_MAX + 1`), negative shift flip (`-16 << -2 = -4`), enum, rune
private theorem flat_wrap_and_shift :
    checkOk surfaceArithT 50 (lookupFn! surfaceArithT "wrap_and_shift")
      (0x7fffffff#32, 0#32, ()) ∅ (0xffffffff#32, ()) = true ∧
    checkOk surfaceArithT 50 (lookupFn! surfaceArithT "shift_neg_const")
      (BitVec.ofInt 32 (-16), ()) ∅ (BitVec.ofInt 32 (-4), ()) = true ∧
    checkOk surfaceArithT 50 (lookupFn! surfaceArithT "color_code")
      (2#8, ()) ∅ (20#32, ()) = true :=
  ⟨by decide, by decide, by decide⟩

#guard checkOk surfaceArithT 50 (lookupFn! surfaceArithT "rune_roundtrip")
  (0x2000#64, 0xD800#32, ()) (mkCell32 0x2000#64 0#32) (0xD800#32, ())
  (fun m' => LeanQbe.T.loadVal m' qi32 0x2000#64 == some 0xD800#32)

-- Suite 2: `sum_bytes` (ok + `continue` on 0 + `nomem` on empty), `for (let elem .. s)`, subslice
private def sampleBytesMem : Mem 64 := mkBytesMem 0x1000#64 [5#8, 0#8, 12#8, 3#8]
private def sampleU64Mem : Mem 64 := mkU64ArrMem 0x3000#64 [10#64, 20#64, 30#64, 40#64]

#guard checkOk surfaceSliceT 200 (lookupFn! surfaceSliceT "sum_bytes")
  (100#32, 0x1000#64, 4#64, 4#64, ()) sampleBytesMem (true, 120#64, ())

private theorem flat_sum_bytes_nomem :
    checkOk surfaceSliceT 50 (lookupFn! surfaceSliceT "sum_bytes")
      (100#32, 0#64, 0#64, 0#64, ()) ∅ (false, 0#64, ()) = true := by decide

#guard checkOk surfaceSliceT 200 (lookupFn! surfaceSliceT "sum_u64_foreach")
  (0x3000#64, 4#64, 4#64, ()) sampleU64Mem (100#64, ())

#guard checkOk surfaceSliceT 100 (lookupFn! surfaceSliceT "subslice_first")
  (0x3000#64, 4#64, 4#64, 2#64, 4#64, ()) sampleU64Mem (30#64, ())

private theorem flat_subslice_oob_abort :
    checkAbort surfaceSliceT 50 (lookupFn! surfaceSliceT "subslice_first")
      (0x3000#64, 4#64, 4#64, 3#64, 2#64, ()) ∅ .sliceOob = true := by decide

-- Suite 3: tagged union `?`, `!`, `match`, `nullable *T`, `as *T`
private theorem flat_tagged_div_all_paths :
    checkOk surfaceTaggedT 100 (lookupFn! surfaceTaggedT "classify_div")
      (20#32, 4#32, ()) ∅ (6#32, ()) = true ∧
    checkOk surfaceTaggedT 100 (lookupFn! surfaceTaggedT "classify_div")
      (20#32, 0#32, ()) ∅ (BitVec.ofInt 32 (-1), ()) = true ∧
    checkOk surfaceTaggedT 100 (lookupFn! surfaceTaggedT "classify_div")
      (BitVec.intMin 32, BitVec.allOnes 32, ()) ∅ (BitVec.ofInt 32 (-2), ()) = true ∧
    checkOk surfaceTaggedT 100 (lookupFn! surfaceTaggedT "classify_div")
      (BitVec.ofInt 32 (-20), 4#32, ()) ∅ (BitVec.ofInt 32 (-3), ()) = true ∧
    checkAbort surfaceTaggedT 100 (lookupFn! surfaceTaggedT "div_assert")
      (20#32, 0#32, ()) ∅ .errorAssertFail = true ∧
    checkAbort surfaceTaggedT 100 (lookupFn! surfaceTaggedT "assert_nonnull_read")
      (0#64, ()) ∅ .nullCastFail = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

#guard checkOk surfaceTaggedT 50 (lookupFn! surfaceTaggedT "nullable_or")
  (0#64, 55#64, ()) ∅ (55#64, ())
#guard checkOk surfaceTaggedT 50 (lookupFn! surfaceTaggedT "nullable_or")
  (0x4000#64, 55#64, ()) (mkCell64 0x4000#64 88#64) (88#64, ())

-- Suite 4: LIFO `defer` (`0 -> 2 -> 25 -> 259`), `defer` on `?` (`*p = 77`), `assert` skips `defer`
#guard checkOk surfaceDeferT 100 (lookupFn! surfaceDeferT "defer_lifo_yield")
  (0x5000#64, ()) (mkCell64 0x5000#64 0#64) (42#64, ())
  (fun m' => LeanQbe.T.loadVal m' qi64 0x5000#64 == some 259#64)

#guard checkOk surfaceDeferT 100 (lookupFn! surfaceDeferT "defer_try_prop")
  (0x5000#64, true, ()) (mkCell64 0x5000#64 0#64) (false, 0#64, ())
  (fun m' => LeanQbe.T.loadVal m' qi64 0x5000#64 == some 77#64)

#guard checkAbort surfaceDeferT 100 (lookupFn! surfaceDeferT "defer_abort_skip")
  (0x5000#64, false, ()) (mkCell64 0x5000#64 123#64) .assertFail
  (fun m' => LeanQbe.T.loadVal m' qi64 0x5000#64 == some 123#64)

-- Suite 5: `switch` (multi-case + default) & `for (let x => ...)` (`done -> else` vs `break`)
private theorem flat_switch_and_iter :
    checkOk surfaceCtrlT 100 (lookupFn! surfaceCtrlT "switch_classify")
      (0#32, ()) ∅ (10#32, ()) = true ∧
    checkOk surfaceCtrlT 100 (lookupFn! surfaceCtrlT "switch_classify")
      (2#32, ()) ∅ (20#32, ()) = true ∧
    checkOk surfaceCtrlT 100 (lookupFn! surfaceCtrlT "switch_classify")
      (7#32, ()) ∅ (99#32, ()) = true ∧
    checkOk surfaceCtrlT 200 (lookupFn! surfaceCtrlT "count_iter")
      (3#64, 99#64, ()) ∅ (1006#64, ()) = true ∧
    checkOk surfaceCtrlT 200 (lookupFn! surfaceCtrlT "count_iter")
      (3#64, 2#64, ()) ∅ (3#64, ()) = true :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-! ## 4. `FastInterp` Verified VM Soundness (`compile_wf`, `compile_sound`, `AVM.run`) -/

#guard allSurfaceMods.all fun M => (compile M).isOk

private theorem flat_surfaceByteSem_done :
    checkOk surfaceByteSemT 200 (lookupFn! surfaceByteSemT "hare_surf_sum")
      (3#64, 99#64, ()) ∅ (1006#64, ()) = true := by decide

private theorem flat_surfaceByteSem_break :
    checkOk surfaceByteSemT 200 (lookupFn! surfaceByteSemT "hare_surf_sum")
      (3#64, 3#64, ()) ∅ (3#64, ()) = true := by decide

private theorem fast_surfaceByteSem_done :
    ∃ P n m', compile surfaceByteSemT = .ok P ∧ Prog.wf P = true ∧
      AVM.run P n (AVM.init P "hare_surf_sum"
        (encTup (ts := [qi64, qi64]) (3#64, 99#64, ())) ∅) =
        .done (encTup (ts := [qi64]) (1006#64, ())) m' := by
  have hok : (compile surfaceByteSemT).isOk = true := by decide
  cases hc : compile surfaceByteSemT with
  | error _ => rw [hc] at hok; cases hok
  | ok P =>
    rcases interpFn_of_checkOk flat_surfaceByteSem_done with ⟨m', hinterp, _⟩
    have hmem : lookupFn! surfaceByteSemT "hare_surf_sum" ∈ surfaceByteSemT.fns :=
      List.mem_cons_self
    rcases compile_sound hc hmem hinterp with ⟨n, hrun⟩
    exact ⟨P, n, m', rfl, compile_wf hc, hrun⟩

private theorem fast_surfaceByteSem_break :
    ∃ P n m', compile surfaceByteSemT = .ok P ∧ Prog.wf P = true ∧
      AVM.run P n (AVM.init P "hare_surf_sum"
        (encTup (ts := [qi64, qi64]) (3#64, 3#64, ())) ∅) =
        .done (encTup (ts := [qi64]) (3#64, ())) m' := by
  have hok : (compile surfaceByteSemT).isOk = true := by decide
  cases hc : compile surfaceByteSemT with
  | error _ => rw [hc] at hok; cases hok
  | ok P =>
    rcases interpFn_of_checkOk flat_surfaceByteSem_break with ⟨m', hinterp, _⟩
    have hmem : lookupFn! surfaceByteSemT "hare_surf_sum" ∈ surfaceByteSemT.fns :=
      List.mem_cons_self
    rcases compile_sound hc hmem hinterp with ⟨n, hrun⟩
    exact ⟨P, n, m', rfl, compile_wf hc, hrun⟩

/-! ## 5. Multi-Target IL Legality (`x64`, `aarch64`, `scalar64`) & Live `PrintC` ASan+UBSan -/

private theorem legalSig_all_surface_mods :
    allSurfaceMods.all (fun M =>
      checkLegalSigAll LegalTarget.x64 M.fns &&
      checkLegalSigAll LegalTarget.aarch64 M.fns &&
      checkLegalSigAll LegalTarget.scalar64 M.fns) = true := by
  decide

#guard allSurfaceMods.all (fun M => (ppTModule M).isOk && (ppTHeader M).isOk)

meta def runCmdChecked (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{cmd} failed ({out.exitCode}):\n{out.stdout}\n{out.stderr}"
  pure out.stdout

-- Live `PrintC` C99 + `gcc -std=c99 -O2 -fsanitize=address,undefined -fno-sanitize-recover=all`
#eval show Lean.Meta.MetaM Unit from do
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/hare_surface_asan_{stamp}"
  IO.FS.createDirAll dir
  try
    let mods : List (String × LeanQbe.T.Module) :=
      [("arith", surfaceArithT), ("slice", surfaceSliceT), ("tagged", surfaceTaggedT),
       ("defer", surfaceDeferT), ("ctrl", surfaceCtrlT)]
    let mut cFiles : Array String := #[]
    for (tag, M) in mods do
      let cSrc ← match ppTModule M with
        | .ok s => pure s | .error e => throwError "ppTModule {tag}: {e}"
      let hSrc ← match ppTHeader M with
        | .ok s => pure s | .error e => throwError "ppTHeader {tag}: {e}"
      let cf := dir / s!"hare_{tag}.c"
      let hf := dir / s!"hare_{tag}.h"
      IO.FS.writeFile cf cSrc
      IO.FS.writeFile hf hSrc
      cFiles := cFiles.push cf.toString
    let drv :=
      "#include <stdint.h>\n#include <stdbool.h>\n#include <stdlib.h>\n#include <stdio.h>\n" ++
      "#include \"hare_arith.h\"\n#include \"hare_slice.h\"\n" ++
      "#include \"hare_tagged.h\"\n#include \"hare_defer.h\"\n#include \"hare_ctrl.h\"\n" ++
      "int main(void) {\n" ++
      "  if (wrap_and_shift(0x7fffffffU, 0U) != 0xffffffffU) return 1;\n" ++
      "  if ((int32_t)shift_neg_const((uint32_t)-16) != -4) return 2;\n" ++
      "  if (color_code(2U) != 20U) return 3;\n" ++
      "  uint32_t rcell = 0U;\n" ++
      "  if (rune_roundtrip((uint64_t)(uintptr_t)&rcell, 0xD800U) != 0xD800U) return 4;\n" ++
      "  uint8_t bs[4] = {5U, 0U, 12U, 3U};\n" ++
      "  tqbe_ret_b_u64_t sb1 = sum_bytes(100U, (uint64_t)(uintptr_t)bs, 4ULL, 4ULL);\n" ++
      "  if (!sb1._0 || sb1._1 != 120ULL) return 5;\n" ++
      "  tqbe_ret_b_u64_t sb0 = sum_bytes(100U, 0ULL, 0ULL, 0ULL);\n" ++
      "  if (sb0._0) return 6;\n" ++
      "  uint64_t arr[4] = {10ULL, 20ULL, 30ULL, 40ULL};\n" ++
      "  if (sum_u64_foreach((uint64_t)(uintptr_t)arr, 4ULL, 4ULL) != 100ULL) return 7;\n" ++
      "  if (subslice_first((uint64_t)(uintptr_t)arr, 4ULL, 4ULL, 2ULL, 4ULL) != 30ULL)\n" ++
      "    return 8;\n" ++
      "  if ((int32_t)classify_div(20U, 4U) != 6) return 9;\n" ++
      "  if ((int32_t)classify_div(20U, 0U) != -1) return 10;\n" ++
      "  if ((int32_t)classify_div(0x80000000U, 0xffffffffU) != -2) return 11;\n" ++
      "  if ((int32_t)classify_div((uint32_t)-20, 4U) != -3) return 12;\n" ++
      "  uint64_t cell = 88ULL;\n" ++
      "  if (nullable_or(0ULL, 55ULL) != 55ULL) return 13;\n" ++
      "  if (nullable_or((uint64_t)(uintptr_t)&cell, 55ULL) != 88ULL) return 14;\n" ++
      "  uint64_t log = 0ULL;\n" ++
      "  if (defer_lifo_yield((uint64_t)(uintptr_t)&log) != 42ULL || log != 259ULL) return 15;\n" ++
      "  log = 0ULL;\n" ++
      "  tqbe_ret_b_u64_t dt = defer_try_prop((uint64_t)(uintptr_t)&log, true);\n" ++
      "  if (dt._0 || log != 77ULL) return 16;\n" ++
      "  if (switch_classify(0U) != 10U || switch_classify(2U) != 20U) return 17;\n" ++
      "  if (switch_classify(7U) != 99U) return 18;\n" ++
      "  if (count_iter(3ULL, 99ULL) != 1006ULL || count_iter(3ULL, 2ULL) != 3ULL) return 19;\n" ++
      "  printf(\"HARE_SURFACE_ASAN_UBSAN_OK\\n\");\n" ++
      "  return 0;\n}\n"
    let drvF := dir / "driver.c"
    let binF := dir / "hare_surf_test"
    IO.FS.writeFile drvF drv
    let ccArgs := #["-std=c99", "-O2", "-fsanitize=address,undefined",
      "-fno-sanitize-recover=all", "-I", dir.toString, "-I", "LeanQbe/T/Runtime"]
      ++ cFiles ++ #[drvF.toString, "-o", binF.toString]
    let _ ← runCmdChecked "/usr/bin/gcc" ccArgs
    let out ← runCmdChecked binF.toString #[]
    if out.trimAscii.toString != "HARE_SURFACE_ASAN_UBSAN_OK" then
      throwError "unexpected ASan/UBSan output: {out}"
  finally
    IO.FS.removeDirAll dir

/-! ## 6. Symbolic `interpModule_sound` End-to-End Correctness via `ClosedModule.toT_ok` -/

private theorem surfaceByteSem_interpModule_sound (fuel : Nat) (m : Mem 64) :
    LeanQbe.T.InterpOk (fun (rv : Tup QVal [qi64]) m' => rv.1 = 1006#64 ∧ m' = m)
      (fun _ _ _ _ => False)
      (interpModule surfaceByteSemT fuel "hare_surf_sum" [qi64, qi64] [qi64]
        (3#64, 99#64, ()) m) := by
  obtain ⟨Γ, hModOk, hExps⟩ := surfaceByteSemMod_toT_ok
  have hEnv := hModOk.env_sound rfl
  rcases hExps with _ | ⟨hFnOk, _⟩
  let sumFn : Fn := surfaceByteSemT.fns[0]'(by decide)
  have hmemFn : sumFn ∈ surfaceByteSemT.fns := List.getElem_mem _
  have hlook : LeanQbe.T.lookupFn surfaceByteSemT "hare_surf_sum" [qi64, qi64] [qi64] =
      some sumFn.body :=
    lookupFn_of_mem hModOk.nodup hmemFn
  rcases List.mem_iff_append.mp hmemFn with ⟨pre, post, hsplit⟩
  have ⟨hwfFn, _, hwpFn⟩ := hModOk.ofModule.fnsOk pre sumFn post hsplit
  have hrel : ValRelList [.u64, .u64] (3#64, 99#64, ()) (3#64, 99#64, ()) := ⟨rfl, rfl, trivial⟩
  have hΓ := hFnOk _ _ m (fun v m' => v = 1006#64 ∧ m' = m) (fun _ _ => False) hrel
    (Or.inl ⟨rfl, rfl, ⟨rfl, rfl⟩⟩)
  have hSigMem : ("hare_surf_sum", [qi64, qi64], [qi64]) ∈ surfaceByteSemT.sigs := by
    have hmSig : sumFn.sig ∈ surfaceByteSemT.sigs := by simp [LeanQbe.T.Module.sigs, hsplit]
    exact hmSig
  have hwpRun := hwpFn (3#64, 99#64, ()) m _ _ ⟨hSigMem, hΓ⟩
  have hres := interpModule_sound surfaceByteSemT (LeanQbe.T.Env.ofModule surfaceByteSemT Γ)
    hEnv "hare_surf_sum" [qi64, qi64] [qi64] (3#64, 99#64, ()) m _ _ sumFn.body
    hlook hwfFn hwpRun fuel
  refine LeanQbe.T.InterpOk.mono ?_ ?_ hres
  · intro ⟨rv, ⟨⟩⟩ m' ⟨v, hrv, hv, hm⟩
    have hEq : rv = v := hrv
    exact ⟨hEq.trans hv, hm⟩
  · intro _ _ _ _ ⟨_, _, _, hF⟩
    exact hF.elim

/-! ## 7. Kernel `#assert_std3` Axiom Audit (`<= std3`, `0` sorry, `0` unsafe) -/

#assert_std3 LeanQbeTest.T.HareSurfaceElabTest.surfaceArithMod_wf
#assert_std3 LeanQbeTest.T.HareSurfaceElabTest.surfaceSliceMod_wf
#assert_std3 LeanQbeTest.T.HareSurfaceElabTest.surfaceTaggedMod_wf
#assert_std3 LeanQbeTest.T.HareSurfaceElabTest.surfaceDeferMod_wf
#assert_std3 LeanQbeTest.T.HareSurfaceElabTest.surfaceCtrlMod_wf
#assert_std3 LeanQbeTest.T.HareSurfaceElabTest.surfaceByteSemMod_wf
#assert_std3 LeanQbeTest.T.HareSurfaceElabTest.surfaceByteSemMod_toT_ok
#assert_std3 LeanQbeTest.T.HareSurfaceElabTest.surfaceByteSem_interpModule_sound
#assert_std3 LeanQbeTest.T.HareSurfaceElabTest.flat_wrap_and_shift
#assert_std3 LeanQbeTest.T.HareSurfaceElabTest.flat_sum_bytes_nomem
#assert_std3 LeanQbeTest.T.HareSurfaceElabTest.flat_subslice_oob_abort
#assert_std3 LeanQbeTest.T.HareSurfaceElabTest.flat_tagged_div_all_paths
#assert_std3 LeanQbeTest.T.HareSurfaceElabTest.flat_switch_and_iter
#assert_std3 LeanQbeTest.T.HareSurfaceElabTest.flat_surfaceByteSem_done
#assert_std3 LeanQbeTest.T.HareSurfaceElabTest.flat_surfaceByteSem_break
#assert_std3 LeanQbeTest.T.HareSurfaceElabTest.fast_surfaceByteSem_done
#assert_std3 LeanQbeTest.T.HareSurfaceElabTest.fast_surfaceByteSem_break
#assert_std3 LeanQbeTest.T.HareSurfaceElabTest.legalSig_all_surface_mods

end LeanQbeTest.T.HareSurfaceElabTest
