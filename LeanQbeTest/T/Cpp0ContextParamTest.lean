/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.PrintC
import LeanQbe.T.PrintCpp
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatInterpRo
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean.Elab.Command
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.PrintCpp
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FlatInterpRo
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem

/-!
# Scoped `contextParam` Implicit Allocator Threading Verification (`Cpp0ContextParamTest`)

Verifies `contextParam := ("__lk_rt", "LkRuntime *")` across all 6 mandatory LeanKernel edge cases:
1. **`extern "C"` & `realFnPtr` (`callInd`) boundary:** no injection on `extern "C"` functions,
   external C declarations, or C-ABI `fnPtr` callbacks; explicit `__lk_rt` binding via parameter
   or local (`LkRuntime *__lk_rt = st->rt;`) in `extern "C"` entrypoints.
2. **`<= 6` parameter C0 ABI cap:** slot-0 injection consumes 1 of 6 C0 parameter slots
   (`this` + 4 explicit + `__lk_rt` = 6 passes; `> 6` fails closed at compile time).
3. **No `(void)fn(...)` cast drop & `StdTypesRaii` `TRY` cleanup:** bare `lk_dec(__lk_rt, m_obj);`
   emission (and `(void)lk_dec(...)` preservation), plus `__lk_rt` threading into
   `expected<expr, KernelErr>`, `optional<expr>`, and `InplaceVector<expr, N>` destructors on
   every `TRY(...)` early return and normal scope exit.
4. **`[&]` capturing lambdas (`for_each_tpl`, `replace_tpl`, `LambdaDesugar`) & `.sroa` RAII guards
   (`ScopedLctx`):** implicit `__lk_rt` threaded into lambda `operator()` without closure capture,
   and into `.sroa` guard destructors across `TRY(...)` early returns and normal exits.
5. **Deterministic Slot-0 convention & `MultiTuMerge` alpha-eq dedup:** `__lk_rt` always occupies
   parameter slot 0 across free functions, methods, ctors, dtors, lambdas, and synthesized helpers.
6. **`CopySem` `const expr &` elision + `.steal()` / `.raw()` interop:** zero RC churn on
   `const expr &`, `lk_inc` on value copies, bare `lk_dec` on `~expr()`, leak-free `.steal()`.

Includes `FlatInterpRo`, `FastInterp.RB64`, `PrintCpp`, `PrintC` (`gcc` ASan/UBSan),
compile-time fail-closed negative guards, and a `FrameCalc` WP proof (`<= std3`, `0 sorry`,
`#assert_std3`) establishing exact refcount balance (`live_objs == live0`) on both success and
`TRY` error paths.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Cpp0ContextParamTest

open _root_.Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open scoped LeanQbe.T.FC

private def strHas (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def errHas {α : Type} (res : Except String α) (needle : String) : Bool :=
  match res with
  | .error msg => strHas msg needle
  | .ok _ => false

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Cpp0ContextParamTest leaked arch imports: {arch.toList}"

private def topoSortFns : Nat → List Fn → List Fn → List Fn
  | 0, done, rem => done ++ rem
  | _, done, [] => done
  | k + 1, done, rem =>
    let sigs := done.map Fn.sig
    let (ready, wait) := rem.partition fun f => f.checkCallsOk sigs ["c0_abort"]
    if ready.isEmpty then done ++ rem
    else topoSortFns k (done ++ ready) wait

private def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At base

private def runFlatOn (m : LeanQbe.T.Module) (fn : Sym) (argTys retTys : List Ty)
    (args : Tup Val argTys) (m0 : Mem 64) (fuel : Nat := 1200000) :
    IO (Tup Val retTys × Mem 64) :=
  match interpModuleRoFullAuto m fuel fn argTys retTys args m0 (base := 0x1000_0000#64) with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"FlatInterpRo {fn}: ub")
  | .outOfFuel => throw (IO.userError s!"FlatInterpRo {fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterpRo {fn}: exit {f}")

private def readU64Mem (m : Mem 64) (addr : BitVec 64) : UInt64 :=
  (List.range 8).foldl (fun acc i =>
    let b : UInt64 := (m[addr + BitVec.ofNat 64 i]?.getD 0).toUInt64
    acc ||| (b <<< (i * 8).toUInt64)) 0

private def writeU64Mem (m : Mem 64) (addr : BitVec 64) (v : UInt64) : Mem 64 :=
  (List.range 8).foldl (fun acc i =>
    acc.insert (addr + BitVec.ofNat 64 i) ((v >>> (i * 8).toUInt64) &&& 255).toUInt8) m

private def assertEqIO {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

/-! ## 1. Full-Feature `contextParam` Positive Module (`Edges 1–6`) -/

cpp0_decl! (wf := true, prune_inline := true, compact := true,
    contextParam := ("__lk_rt", "LkRuntime *")) ctx_full_mod "
extern \"C\" {
  struct LkRuntime {
    u64 live_objs;
    u64 incs;
    u64 decs;
    u64 next_id;
  };

  struct TcState {
    LkRuntime * rt;
    u64 depth;
  };

  typedef u64 (*AccelReduceCb)(u64 x, u64 y);

  struct LkAddDeclTcOps {
    AccelReduceCb reduce;
  };

  u64 lk_alloc_bvar(LkRuntime * rt, u64 idx) {
    rt->live_objs += 1ULL;
    rt->next_id += 1ULL;
    return (rt->next_id << 8ULL) | (idx & 255ULL);
  }

  void lk_inc(LkRuntime * rt, u64 obj) {
    if (obj != 0ULL) {
      rt->live_objs += 1ULL;
      rt->incs += 1ULL;
    }
  }

  u32 lk_dec(LkRuntime * rt, u64 obj) {
    if (obj != 0ULL) {
      rt->live_objs -= 1ULL;
      rt->decs += 1ULL;
      return 1u;
    }
    return 0u;
  }

  u64 accel_add_scaled(u64 a, u64 b) {
    return a * 10ULL + b;
  }
}

namespace lean {

using KernelErr = u32;
static constexpr KernelErr KERR_NONE = 0u;
static constexpr KernelErr KERR_FAIL = 1u;

class expr {
  u64 m_obj;
public:
  inline expr() : m_obj(0ULL) {}
  inline expr(u64 o) : m_obj(o) {}
  inline expr(const expr & o) : m_obj(o.m_obj) {
    lk_inc(__lk_rt, m_obj);
  }
  inline expr & operator=(const expr & o) {
    lk_inc(__lk_rt, o.m_obj);
    lk_dec(__lk_rt, m_obj);
    m_obj = o.m_obj;
    return *this;
  }
  inline expr(expr && o) : m_obj(o.m_obj) {
    o.m_obj = 0ULL;
  }
  inline expr & operator=(expr && o) {
    if (this != &o) {
      lk_dec(__lk_rt, m_obj);
      m_obj = o.m_obj;
      o.m_obj = 0ULL;
    }
    return *this;
  }
  inline ~expr() {
    lk_dec(__lk_rt, m_obj);
  }
  inline u64 raw(void) const { return m_obj; }
  inline u64 steal(void) {
    u64 r = m_obj;
    m_obj = 0ULL;
    return r;
  }
};

// Also verify `(void)lk_dec(...)` in a destructor is NEVER silently dropped
class expr_void_cast {
  u64 m_obj;
public:
  inline expr_void_cast(u64 o) : m_obj(o) {}
  inline expr_void_cast(const expr_void_cast & o) : m_obj(o.m_obj) {
    lk_inc(__lk_rt, m_obj);
  }
  inline expr_void_cast(expr_void_cast && o) : m_obj(o.m_obj) {
    o.m_obj = 0ULL;
  }
  inline ~expr_void_cast() {
    (void)lk_dec(__lk_rt, m_obj);
  }
  inline u64 raw(void) const { return m_obj; }
};

static_assert(sizeof(expr) == 8ULL, \"expr must stay 8B .regHandle\");
static_assert(sizeof(expr_void_cast) == 8ULL, \"expr_void_cast must stay 8B .regHandle\");

// .sroa RAII guard (2 fields = 16B) owning a saved token released via __lk_rt in ~ScopedLctx()
struct ScopedLctx {
  u64 m_saved;
  u64 * m_slot;
  inline ScopedLctx(u64 * slot, u64 new_depth) : m_saved(*slot), m_slot(slot) {
    *m_slot = new_depth;
    lk_inc(__lk_rt, m_saved);
  }
  inline ~ScopedLctx() {
    lk_dec(__lk_rt, m_saved);
    *m_slot = m_saved;
  }
};

expr mk_bvar(u64 idx) {
  return expr(lk_alloc_bvar(__lk_rt, idx));
}

u64 inspect_const_ref(const expr & e) {
  return e.raw() & 255ULL;
}

expected<expr, KernelErr> maybe_make(u64 idx, bool fail) {
  if (fail) {
    return expected<expr, KernelErr>::err(KERR_FAIL);
  }
  return expected<expr, KernelErr>::ok(mk_bvar(idx));
}

optional<expr> maybe_opt(u64 idx, bool present) {
  if (!present) {
    return std::nullopt;
  }
  return optional<expr>(mk_bvar(idx));
}

expected<expr, KernelErr> pipeline_try_guard_vec(
    u64 * slot, const expr & base, u64 idx, bool fail) {
  ScopedLctx guard(slot, idx + 100ULL);
  InplaceVector<expr, 4> vec;
  (void)vec.TryPushBack(mk_bvar(idx + 1ULL));
  (void)vec.TryPushBack(mk_bvar(idx + 2ULL));
  optional<expr> opt = maybe_opt(idx + 3ULL, !fail);
  TRY(expr step1, maybe_make(idx + 4ULL, fail));
  expr copied = step1;
  u64 tag_sum = inspect_const_ref(base) + inspect_const_ref(copied);
  if (opt.has_value()) {
    tag_sum += inspect_const_ref(opt.value());
  }
  return expected<expr, KernelErr>::ok(mk_bvar(tag_sum));
}

template <typename Fn>
u64 for_each_tpl(const expr & e, Fn && f) {
  return f(e);
}

template <typename Fn>
expr replace_tpl(const expr & e, Fn && f) {
  return f(e);
}

u64 run_capturing_lambdas(const expr & e, u64 & acc_ref) {
  // 1. `[&]` capturing lambda passed directly to template `for_each_tpl` (`MonoState`)
  u64 v1 = for_each_tpl(e, [&](const expr & x) -> u64 {
    expr tmp = mk_bvar((x.raw() & 255ULL) + 5ULL);
    u64 r = inspect_const_ref(tmp);
    acc_ref += r;
    return r;
  });
  // 2. `[&]` capturing lambda returning owned `expr` via `replace_tpl`
  expr rep = replace_tpl(e, [&](const expr & x) -> expr {
    expr copy = x;
    acc_ref += 1ULL;
    return mk_bvar((copy.raw() & 255ULL) + 9ULL);
  });
  // 3. Local `[&]` capturing lambda desugared by `LambdaDesugar`
  u64 loc_sum = 0ULL;
  auto local_cb = [&](const expr & x) -> u64 {
    expr tmp = mk_bvar((x.raw() & 255ULL) + 2ULL);
    loc_sum += inspect_const_ref(tmp);
    return loc_sum;
  };
  u64 v3 = local_cb(rep);
  return v1 + v3 + inspect_const_ref(rep);
}

// Exact 6-slot ABI boundary tests:
// - method: __lk_rt (slot 0) + this (slot 1) + 4 explicit params = 6 slots (OK)
// - free fn: __lk_rt (slot 0) + 5 explicit params = 6 slots (OK)
struct SixSlotProbe {
  u64 k;
  inline u64 sum4(u64 a, u64 b, u64 c, u64 d) const {
    expr t = mk_bvar(k + a + b + c + d);
    return inspect_const_ref(t);
  }
};

u64 free5(u64 a, u64 b, u64 c, u64 d, u64 e) {
  expr t = mk_bvar(a + b + c + d + e);
  return inspect_const_ref(t);
}

} // namespace lean

extern \"C\" {

u64 entry_from_param(LkRuntime * __lk_rt, u64 * slot, u64 idx, u32 fail) {
  lean::expr base = lean::mk_bvar(idx);
  expected<lean::expr, lean::KernelErr> res =
      lean::pipeline_try_guard_vec(slot, base, idx, fail != 0u);
  if (!res.has_value()) {
    return 9000ULL + static_cast<u64>(res.error());
  }
  lean::expr out = std::move(res.value());
  u64 stolen = out.steal();
  u64 tag = stolen & 255ULL;
  lk_dec(__lk_rt, stolen);
  return tag;
}

u64 entry_from_state(TcState * st, u64 idx, u32 fail) {
  LkRuntime * __lk_rt = st->rt;
  lean::expr base = lean::mk_bvar(idx);
  expected<lean::expr, lean::KernelErr> res =
      lean::pipeline_try_guard_vec(&st->depth, base, idx, fail != 0u);
  if (!res.has_value()) {
    return 9000ULL + static_cast<u64>(res.error());
  }
  lean::expr out = std::move(res.value());
  u64 stolen = out.steal();
  u64 tag = stolen & 255ULL;
  lk_dec(__lk_rt, stolen);
  return tag;
}

u64 entry_const_ref_elision(LkRuntime * __lk_rt, u64 idx) {
  lean::expr e = lean::mk_bvar(idx);
  u64 inc0 = __lk_rt->incs;
  u64 dec0 = __lk_rt->decs;
  u64 r1 = lean::inspect_const_ref(e);
  u64 r2 = lean::inspect_const_ref(e);
  u64 zero_churn = (__lk_rt->incs == inc0 && __lk_rt->decs == dec0) ? 1ULL : 0ULL;
  // Explicit value copy must bump inc +1 and dec +1 on inner scope exit
  {
    lean::expr c = e;
    r1 += lean::inspect_const_ref(c);
  }
  u64 copy_ok = (__lk_rt->incs == inc0 + 1ULL && __lk_rt->decs == dec0 + 1ULL) ? 1ULL : 0ULL;
  // .steal() transfers ownership to C0 without double-dec on `~expr()`
  u64 owned = e.steal();
  lk_dec(__lk_rt, owned);
  return (zero_churn << 16ULL) | (copy_ok << 8ULL) | ((r1 + r2) & 255ULL);
}

u64 entry_lambdas(LkRuntime * __lk_rt, u64 idx, u64 * acc_ptr) {
  lean::expr e = lean::mk_bvar(idx);
  return lean::run_capturing_lambdas(e, *acc_ptr);
}

u64 entry_fnptr_boundary(LkRuntime * __lk_rt, u64 a, u64 b) {
  LkAddDeclTcOps ops;
  ops.reduce = accel_add_scaled;
  u64 r1 = ops.reduce(a, b);
  AccelReduceCb pure_lam = [](u64 x, u64 y) -> u64 { return x + y; };
  u64 r2 = pure_lam(a, b);
  lean::expr tmp = lean::mk_bvar((r1 + r2) & 255ULL);
  return lean::inspect_const_ref(tmp);
}

u64 entry_void_cast_dtor(LkRuntime * __lk_rt, u64 idx) {
  lean::expr_void_cast e(lk_alloc_bvar(__lk_rt, idx));
  return e.raw() & 255ULL;
}

u64 entry_six_slot_ok(LkRuntime * __lk_rt) {
  lean::SixSlotProbe p;
  p.k = 1ULL;
  u64 r1 = p.sum4(2ULL, 3ULL, 4ULL, 5ULL);
  u64 r2 = lean::free5(1ULL, 2ULL, 3ULL, 4ULL, 10ULL);
  return r1 + r2;
}

} // extern \"C\"
"

private def ctxFullMod : LeanQbe.T.Module :=
  { fns := topoSortFns ctx_full_mod_fns.length [] ctx_full_mod_fns,
    externs := [], exits := ["c0_abort"] }

#guard (PrintCpp.ppTModule ctxFullMod).isOk

/-! ## 2. Desugared C0 Audit, Slot-0 Determinism & `MultiTuMerge` Verification -/

section DesugarAndMultiTu

private def lkCtxCfg : ContextParamCfg :=
  { name := "__lk_rt", tyStr := "LkRuntime *" }

private def sharedHeaderSrc : String := "
#ifndef SHARED_LK_CTX_HPP
#define SHARED_LK_CTX_HPP
extern \"C\" {
  struct LkRuntime { u64 live_objs; };
  static inline u64 lk_alloc(LkRuntime * rt, u64 v) {
    rt->live_objs += 1ULL;
    return v | 2ULL;
  }
  static inline void lk_inc(LkRuntime * rt, u64 o) {
    if (o != 0ULL) { rt->live_objs += 1ULL; }
  }
  static inline u32 lk_dec(LkRuntime * rt, u64 o) {
    if (o != 0ULL) { rt->live_objs -= 1ULL; return 1u; }
    return 0u;
  }
}
namespace lean {
enum class KErr : u32 { Ok = 0u, Fail = 1u };
class expr {
  u64 m_obj;
public:
  inline expr() : m_obj(0ULL) {}
  inline expr(u64 o) : m_obj(o) {}
  inline expr(const expr & o) : m_obj(o.m_obj) { lk_inc(__lk_rt, m_obj); }
  inline expr(expr && o) : m_obj(o.m_obj) { o.m_obj = 0ULL; }
  inline ~expr() { lk_dec(__lk_rt, m_obj); }
  inline u64 raw(void) const { return m_obj; }
  inline u64 steal(void) { u64 r = m_obj; m_obj = 0ULL; return r; }
};
struct ScopedLctx {
  u64 saved;
  u64 * slot;
  inline ScopedLctx(u64 * p, u64 v) : saved(*p), slot(p) { *p = v; }
  inline ~ScopedLctx() { lk_dec(__lk_rt, saved); *slot = saved; }
};
expected<expr, KErr> cross_tu_step(const expr & e, u64 fail);
}
#endif
"

private def tuASrc : String := "
#include \"shared_lk_ctx.hpp\"
namespace lean {
expected<expr, KErr> cross_tu_step(const expr & e, u64 fail) {
  if (fail != 0ULL) { return expected<expr, KErr>::err(KErr::Fail); }
  return expected<expr, KErr>::ok(expr(lk_alloc(__lk_rt, e.raw() + 1ULL)));
}
}
"

private def tuBSrc : String := "
#include \"shared_lk_ctx.hpp\"
namespace lean {
expected<expr, KErr> run_both(u64 * slot, u64 v, u64 fail) {
  ScopedLctx g(slot, v);
  expr e(lk_alloc(__lk_rt, v));
  TRY(expr r, cross_tu_step(e, fail));
  return expected<expr, KErr>::ok(r);
}
}
extern \"C\" u64 multi_entry(LkRuntime * __lk_rt, u64 * slot, u64 v, u64 fail) {
  expected<lean::expr, lean::KErr> r = lean::run_both(slot, v, fail);
  if (!r.has_value()) { return 0ULL; }
  lean::expr out = std::move(r.value());
  return out.steal();
}
"

-- 2.1 Bare `lk_dec(__lk_rt, ...)` without `(void)` cast AND Slot-0 `__lk_rt` in desugared C0
#eval show IO Unit from do
  let hdrs : Std.HashMap String String :=
    ({} : Std.HashMap String String).insert "shared_lk_ctx.hpp" sharedHeaderSrc
  let c0 ← match compileCpp0ToC0Str tuBSrc hdrs (contextParam? := some lkCtxCfg) with
    | .ok s => pure s
    | .error err => throw (IO.userError s!"tuBSrc compile failed: {err}")
  if !strHas c0 "lk_dec(__lk_rt," then
    throw (IO.userError s!"missing bare lk_dec(__lk_rt, ...) in:\n{c0}")
  if strHas c0 "(void)lk_dec" then
    throw (IO.userError s!"unexpected (void)lk_dec in:\n{c0}")
  if !strHas c0 "lean__expr__dtor__val(struct LkRuntime *__lk_rt," then
    throw (IO.userError s!"missing Slot-0 __lk_rt on expr__dtor__val in:\n{c0}")
  if !strHas c0 "lean__ScopedLctx__dtor__sroa(struct LkRuntime *__lk_rt," then
    throw (IO.userError s!"missing Slot-0 __lk_rt on ScopedLctx__dtor__sroa in:\n{c0}")
  if !strHas c0 "lean__cross_tu_step(struct LkRuntime *__lk_rt," then
    throw (IO.userError s!"missing Slot-0 __lk_rt on cross_tu_step in:\n{c0}")
  if !strHas c0 "multi_entry(struct LkRuntime *__lk_rt, u64 *slot, u64 v, u64 fail)" then
    throw (IO.userError s!"unexpected multi_entry signature in:\n{c0}")

-- 2.2 Multi-TU `MultiTuMerge` deterministic Slot-0 linking & inline dedup across 2 TUs
#eval show IO Unit from do
  let hdrs : Std.HashMap String String :=
    ({} : Std.HashMap String String).insert "shared_lk_ctx.hpp" sharedHeaderSrc
  let tu ← match compileCpp0MultiToC0 [(tuASrc, hdrs), (tuBSrc, hdrs)]
      (contextParam? := some lkCtxCfg) with
    | .ok t => pure t
    | .error err => throw (IO.userError s!"multi-TU compile failed: {err}")
  let fnDefs := tu.decls.filterMap fun | .fnDef f => some f | _ => none
  let stepOk := (fnDefs.find? (·.name == "lean__cross_tu_step")).any fun f =>
    f.params.head?.map (·.2) == some "__lk_rt"
  let dtorOk := (fnDefs.find? (·.name == "lean__expr__dtor__val")).any fun f =>
    f.params.head?.map (·.2) == some "__lk_rt"
  let entryOk := (fnDefs.find? (·.name == "multi_entry")).any fun f =>
    f.params.length == 4 && f.params.head?.map (·.2) == some "__lk_rt"
  let noDupDtor := (fnDefs.filter (·.name == "lean__expr__dtor__val")).length == 1
  if !(stepOk && dtorOk && entryOk && noDupDtor) then
    throw (IO.userError
      s!"multi-TU check failed: step={stepOk} dtor={dtorOk} entry={entryOk} noDup={noDupDtor}")

-- 2.3 Opt-in backward compatibility: omitting `contextParam` injects 0 parameters
#guard
  match compileCpp0ToC0 "u64 plain_add(u64 a, u64 b) { return a + b; }" with
  | .ok tu =>
    let fnDefs := tu.decls.filterMap fun | .fnDef f => some f | _ => none
    (fnDefs.find? (·.name == "plain_add")).any fun f => f.params.length == 2
  | .error _ => false

-- 2.4 On-disk multi-file `elabCpp0Files` (`cpp0_file!` driver) with `#include` + `contextParam`
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/cpp0_ctx_file_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "shared_lk_ctx.hpp") sharedHeaderSrc
    IO.FS.writeFile (dir / "tu_a.cpp") tuASrc
    IO.FS.writeFile (dir / "tu_b.cpp") tuBSrc
    elabCpp0Files (some `ctx_disk_multi)
      [(dir / "tu_a.cpp").toString, (dir / "tu_b.cpp").toString]
      (emitWf := true) (pruneInline := true) (forceCompact := true)
      (contextParam? := some lkCtxCfg)
  finally
    for f in ["shared_lk_ctx.hpp", "tu_a.cpp", "tu_b.cpp"] do
      try IO.FS.removeFile (dir / f) catch _ => pure ()
    try IO.FS.removeDir dir catch _ => pure ()

end DesugarAndMultiTu

/-! ## 3. Differential Execution (`FlatInterpRo`, `FastInterp.RB64`, & `PrintC` ASan/UBSan) -/

private def runCmdChecked (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw (IO.userError
      s!"{cmd} failed (exit {out.exitCode}):\nstdout:\n{out.stdout}\nstderr:\n{out.stderr}")
  pure out.stdout

private def filterNoStackAllocMod (m : LeanQbe.T.Module) : LeanQbe.T.Module :=
  let kept := m.fns.foldl (fun (acc : List Fn) (f : Fn) =>
    let sigs := acc.map Fn.sig
    if f.noStackAlloc && f.name != "entry_fnptr_boundary" && f.checkCallsOk sigs m.exits then
      acc ++ [f]
    else acc) []
  { m with fns := kept }

private def runRb64Suite (fused : Bool) (rtAddr : BitVec 64)
    (mkMem : UInt64 → UInt64 → Mem 64) (expElision : UInt64) : IO Unit := do
  let fastSub := filterNoStackAllocMod ctxFullMod
  let prog ← match FastInterp.RB64.compileModuleOpt fastSub fused fused true with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"RB64 compile failed (fused={fused}): {repr e}")
  let run1 (fn : Sym) (args : List UInt64) (m : Mem 64) : IO (UInt64 × Mem 64) :=
    match FastInterp.AVM.run prog 1200000 (FastInterp.AVM.init prog fn args m) with
    | .done [r] m' => pure (r, m')
    | .done _ _ => throw (IO.userError s!"RB64 {fn}: bad arity")
    | .outOfFuel => throw (IO.userError s!"RB64 {fn}: outOfFuel")
    | .trap => throw (IO.userError s!"RB64 {fn}: trap")
  let rtU64 := rtAddr.toNat.toUInt64
  let (rbD, rbMemD) ← run1 "entry_const_ref_elision" [rtU64, 7] (mkMem 10 0)
  assertEqIO rbD expElision s!"RB64(fused={fused}) const_ref parity"
  assertEqIO (readU64Mem rbMemD rtAddr) 10 s!"RB64(fused={fused}) const_ref live_objs"
  let (rbG, rbMemG) ← run1 "entry_void_cast_dtor" [rtU64, 33] (mkMem 12 0)
  assertEqIO rbG 33 s!"RB64(fused={fused}) void_cast_dtor parity"
  assertEqIO (readU64Mem rbMemG rtAddr) 12 s!"RB64(fused={fused}) void_cast_dtor live_objs"
  let (rbH, rbMemH) ← run1 "entry_six_slot_ok" [rtU64] (mkMem 3 0)
  assertEqIO rbH 35 s!"RB64(fused={fused}) six_slot_ok parity"
  assertEqIO (readU64Mem rbMemH rtAddr) 3 s!"RB64(fused={fused}) six_slot_ok live_objs"

-- 3.1 FlatInterpRo + FastInterp.RB64 differential verification of all 6 edge cases & RC balance
#eval show IO Unit from do
  let base : BitVec 64 := 0x2000_0000#64
  let rtAddr : BitVec 64 := base            -- 32B: live_objs, incs, decs, next_id
  let stAddr : BitVec 64 := base + 64#64    -- 16B: rt, depth
  let slotAddr : BitVec 64 := base + 96#64  -- 8B: slot
  let accAddr : BitVec 64 := base + 128#64  -- 8B: acc
  let mkMem (live0 slot0 : UInt64) : Mem 64 :=
    let m0 := zeroMemRegion base 256
    let m1 := writeU64Mem m0 rtAddr live0
    let m2 := writeU64Mem m1 stAddr rtAddr.toNat.toUInt64
    let m3 := writeU64Mem m2 (stAddr + 8#64) slot0
    writeU64Mem m3 slotAddr slot0

  -- Case A: `entry_from_param` success path (`fail = 0`) -> `live_objs == live0`, `slot == slot0`
  -- Expected tag: base(10) + step1(14) + opt(13) = 37
  let ((rA, ()), mA) ← runFlatOn ctxFullMod "entry_from_param"
    [.bits 64, .bits 64, .bits 64, .bits 32] [.bits 64]
    (rtAddr, slotAddr, 10#64, 0#32, ()) (mkMem 42 777)
  assertEqIO rA 37#64 "entry_from_param ok ret"
  assertEqIO (readU64Mem mA rtAddr) 42 "entry_from_param ok live_objs balanced"
  assertEqIO (readU64Mem mA slotAddr) 777 "entry_from_param ok ScopedLctx restored"

  -- Case B: `entry_from_param` TRY early-return (`fail = 1`) -> `live_objs == live0`
  let ((rB, ()), mB) ← runFlatOn ctxFullMod "entry_from_param"
    [.bits 64, .bits 64, .bits 64, .bits 32] [.bits 64]
    (rtAddr, slotAddr, 10#64, 1#32, ()) (mkMem 42 777)
  assertEqIO rB 9001#64 "entry_from_param TRY err ret"
  assertEqIO (readU64Mem mB rtAddr) 42 "entry_from_param TRY err live_objs balanced"
  assertEqIO (readU64Mem mB slotAddr) 777 "entry_from_param TRY err ScopedLctx restored"

  -- Case C: `entry_from_state` local `LkRuntime *__lk_rt = st->rt;` (both ok & TRY err!)
  let ((rC1, ()), mC1) ← runFlatOn ctxFullMod "entry_from_state"
    [.bits 64, .bits 64, .bits 32] [.bits 64]
    (stAddr, 20#64, 0#32, ()) (mkMem 100 555)
  assertEqIO rC1 67#64 "entry_from_state ok ret"
  assertEqIO (readU64Mem mC1 rtAddr) 100 "entry_from_state ok live_objs balanced"
  assertEqIO (readU64Mem mC1 (stAddr + 8#64)) 555 "entry_from_state ok depth restored"

  let ((rC2, ()), mC2) ← runFlatOn ctxFullMod "entry_from_state"
    [.bits 64, .bits 64, .bits 32] [.bits 64]
    (stAddr, 20#64, 1#32, ()) (mkMem 100 555)
  assertEqIO rC2 9001#64 "entry_from_state TRY err ret"
  assertEqIO (readU64Mem mC2 rtAddr) 100 "entry_from_state TRY err live_objs balanced"
  assertEqIO (readU64Mem mC2 (stAddr + 8#64)) 555 "entry_from_state TRY err depth restored"

  -- Case D: `entry_const_ref_elision`: zero RC churn on `const expr &`, +1/-1 on copy, `.steal()`
  let ((rD, ()), mD) ← runFlatOn ctxFullMod "entry_const_ref_elision"
    [.bits 64, .bits 64] [.bits 64] (rtAddr, 7#64, ()) (mkMem 10 0)
  assertEqIO rD ((1#64 <<< 16) ||| (1#64 <<< 8) ||| 21#64) "const_ref elision + copy + steal"
  assertEqIO (readU64Mem mD rtAddr) 10 "const_ref live_objs balanced"
  assertEqIO (readU64Mem mD (rtAddr + 8#64)) 1 "const_ref exact 1 inc (copy only)"
  assertEqIO (readU64Mem mD (rtAddr + 16#64)) 2
    "const_ref exact 2 decs (copy dtor + stolen manual dec)"

  -- Case E: `entry_lambdas` (`for_each_tpl`, `replace_tpl`, `LambdaDesugar` `[&]` lambdas)
  -- idx=10 -> v1=15, *acc=15+1=16, rep=19, v3=21, total=15+21+19=55
  let ((rE, ()), mE) ← runFlatOn ctxFullMod "entry_lambdas"
    [.bits 64, .bits 64, .bits 64] [.bits 64] (rtAddr, 10#64, accAddr, ()) (mkMem 5 0)
  assertEqIO rE 55#64 "entry_lambdas ret"
  assertEqIO (readU64Mem mE accAddr) 16 "entry_lambdas captured acc_ptr"
  assertEqIO (readU64Mem mE rtAddr) 5 "entry_lambdas live_objs balanced"

  -- Case F: `entry_fnptr_boundary` (`realFnPtr` `callInd` without `__lk_rt` injection)
  -- accel_add_scaled(4, 7) = 47, pure_lam(4, 7) = 11 -> 58
  let ((rF, ()), mF) ← runFlatOn ctxFullMod "entry_fnptr_boundary"
    [.bits 64, .bits 64, .bits 64] [.bits 64] (rtAddr, 4#64, 7#64, ()) (mkMem 9 0)
  assertEqIO rF 58#64 "entry_fnptr_boundary ret"
  assertEqIO (readU64Mem mF rtAddr) 9 "entry_fnptr_boundary live_objs balanced"

  -- Case G: `entry_void_cast_dtor`: `(void)lk_dec(__lk_rt, m_obj);` MUST NOT be dropped!
  let ((rG, ()), mG) ← runFlatOn ctxFullMod "entry_void_cast_dtor"
    [.bits 64, .bits 64] [.bits 64] (rtAddr, 33#64, ()) (mkMem 12 0)
  assertEqIO rG 33#64 "entry_void_cast_dtor ret"
  assertEqIO (readU64Mem mG rtAddr) 12 "entry_void_cast_dtor live_objs balanced (not dropped!)"
  assertEqIO (readU64Mem mG (rtAddr + 16#64)) 1 "entry_void_cast_dtor exact 1 dec"

  -- Case H: `entry_six_slot_ok` (`this` + 4 explicit + `__lk_rt` = 6; free 5 + `__lk_rt` = 6)
  let ((rH, ()), mH) ← runFlatOn ctxFullMod "entry_six_slot_ok"
    [.bits 64] [.bits 64] (rtAddr, ()) (mkMem 3 0)
  assertEqIO rH 35#64 "entry_six_slot_ok ret"
  assertEqIO (readU64Mem mH rtAddr) 3 "entry_six_slot_ok live_objs balanced"

  -- Case I: Unfused & fused `FastInterp.RB64` parity
  runRb64Suite false rtAddr mkMem rD.toNat.toUInt64
  runRb64Suite true rtAddr mkMem rD.toNat.toUInt64

-- 3.2 `PrintC` C99 `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined` parity
private def ctxAsanDriver : String := "
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include \"ctx_full.h\"

typedef struct { uint64_t live_objs, incs, decs, next_id; } LkRt;
typedef struct { LkRt * rt; uint64_t depth; } TcSt;

static void chk(uint64_t got, uint64_t exp, const char * msg) {
  if (got != exp) {
    fprintf(stderr, \"FAIL %s: got %llu exp %llu\\n\", msg,
      (unsigned long long)got, (unsigned long long)exp);
    exit(1);
  }
}

int main(void) {
  LkRt rt = { 42, 0, 0, 0 };
  uint64_t slot = 777;
  uint64_t rtp = (uint64_t)(uintptr_t)&rt;
  uint64_t slotp = (uint64_t)(uintptr_t)&slot;
  chk(entry_from_param(rtp, slotp, 10, 0), 37, \"param_ok\");
  chk(rt.live_objs, 42, \"param_ok_live\");
  chk(slot, 777, \"param_ok_slot\");
  chk(entry_from_param(rtp, slotp, 10, 1), 9001, \"param_err\");
  chk(rt.live_objs, 42, \"param_err_live\");
  chk(slot, 777, \"param_err_slot\");

  TcSt st = { &rt, 555 };
  chk(entry_from_state((uint64_t)(uintptr_t)&st, 20, 0), 67, \"state_ok\");
  chk(rt.live_objs, 42, \"state_ok_live\");
  chk(st.depth, 555, \"state_ok_depth\");
  chk(entry_from_state((uint64_t)(uintptr_t)&st, 20, 1), 9001, \"state_err\");
  chk(rt.live_objs, 42, \"state_err_live\");
  chk(st.depth, 555, \"state_err_depth\");

  LkRt rt2 = { 10, 0, 0, 0 };
  uint64_t exp_el = (1ULL << 16) | (1ULL << 8) | 21ULL;
  chk(entry_const_ref_elision((uint64_t)(uintptr_t)&rt2, 7), exp_el, \"elision\");
  chk(rt2.live_objs, 10, \"elision_live\");
  chk(rt2.incs, 1, \"elision_incs\");
  chk(rt2.decs, 2, \"elision_decs\");

  uint64_t acc = 0;
  chk(entry_lambdas((uint64_t)(uintptr_t)&rt2, 10, (uint64_t)(uintptr_t)&acc), 55, \"lambdas\");
  chk(acc, 16, \"lambdas_acc\");
  chk(rt2.live_objs, 10, \"lambdas_live\");

  chk(entry_fnptr_boundary((uint64_t)(uintptr_t)&rt2, 4, 7), 58, \"fnptr\");
  chk(rt2.live_objs, 10, \"fnptr_live\");

  chk(entry_void_cast_dtor((uint64_t)(uintptr_t)&rt2, 33), 33, \"void_cast_dtor\");
  chk(rt2.live_objs, 10, \"void_cast_dtor_live\");

  chk(entry_six_slot_ok((uint64_t)(uintptr_t)&rt2), 35, \"six_slot\");
  chk(rt2.live_objs, 10, \"six_slot_live\");

  puts(\"CPP0_CONTEXT_PARAM_ASAN_UBSAN_OK\");
  return 0;
}
"

#eval show IO Unit from do
  let cSrc ← match PrintC.ppTModule ctxFullMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let hSrc ← match PrintC.ppTHeader ctxFullMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/cpp0_ctx_param_asan_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "ctx_full.h") hSrc
    IO.FS.writeFile (dir / "ctx_full.c") cSrc
    IO.FS.writeFile (dir / "driver.c") ctxAsanDriver
    let bin := dir / "ctx_asan"
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "ctx_full.c").toString, (dir / "driver.c").toString
       , "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "CPP0_CONTEXT_PARAM_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected ASan/UBSan output: {out}")
  finally
    for f in ["ctx_full.h", "ctx_full.c", "driver.c", "ctx_asan"] do
      try IO.FS.removeFile (dir / f) catch _ => pure ()
    try IO.FS.removeDir dir catch _ => pure ()

/-! ## 4. Fail-Closed Negative Compile-Time Guards -/

section NegativeGuards

private def negPreamble : String := "
extern \"C\" {
  struct LkRuntime { u64 live_objs; };
  void lk_dec(LkRuntime * rt, u64 o);
}
namespace lean {
  u64 helper(u64 x) { lk_dec(__lk_rt, x); return x; }
}
"

-- 4.1 `> 6` lowered parameters: method with `this` + 5 explicit + `__lk_rt` = 7 REJECTED
#guard errHas (compileCpp0ToC0 (negPreamble ++ "
struct TooWide {
  u64 k;
  u64 bad5(u64 a, u64 b, u64 c, u64 d, u64 e) const {
    return k + a + b + c + d + e;
  }
};
") (contextParam? := some lkCtxCfg)) "exceeding the 6-parameter C0 ABI limit"

-- 4.2 `> 6` lowered parameters: free fn with 6 explicit + `__lk_rt` = 7 REJECTED
#guard errHas (compileCpp0ToC0 (negPreamble ++ "
u64 bad_free6(u64 a, u64 b, u64 c, u64 d, u64 e, u64 f) {
  return a + b + c + d + e + f;
}
") (contextParam? := some lkCtxCfg)) "exceeding the 6-parameter C0 ABI limit"

-- 4.3 `extern "C"` entrypoint calling C++ fn WITHOUT binding `__lk_rt` REJECTED
#guard errHas (compileCpp0ToC0 (negPreamble ++ "
extern \"C\" u64 bad_no_rt(u64 x) {
  return lean::helper(x);
}
") (contextParam? := some lkCtxCfg)) "without binding '__lk_rt' in scope"

-- 4.4 `extern "C"` entrypoint binding wrong type `u64 __lk_rt` REJECTED
#guard errHas (compileCpp0ToC0 (negPreamble ++ "
extern \"C\" u64 bad_wrong_ty(u64 __lk_rt, u64 x) {
  return lean::helper(x);
}
") (contextParam? := some lkCtxCfg)) "incompatible type"

-- 4.5 Non-`extern "C"` function explicitly declaring `__lk_rt` parameter REJECTED
#guard errHas (compileCpp0ToC0 (negPreamble ++ "
u64 bad_explicit_param(LkRuntime * __lk_rt, u64 x) {
  return lean::helper(x);
}
") (contextParam? := some lkCtxCfg)) "cannot explicitly declare parameter '__lk_rt'"

-- 4.6 Non-`extern "C"` function shadowing `__lk_rt` local REJECTED
#guard errHas (compileCpp0ToC0 (negPreamble ++ "
u64 bad_shadow(u64 x) {
  LkRuntime * __lk_rt = nullptr;
  return lean::helper(x);
}
") (contextParam? := some lkCtxCfg)) "cannot shadow implicit contextParam '__lk_rt'"

-- 4.7 Mutating implicit `__lk_rt` inside a C++ function REJECTED
#guard errHas (compileCpp0ToC0 (negPreamble ++ "
u64 bad_assign(u64 x) {
  __lk_rt = nullptr;
  return x;
}
") (contextParam? := some lkCtxCfg)) "const"

-- 4.8 C-ABI address-taken callback referencing implicit `__lk_rt` REJECTED
#guard errHas (compileCpp0ToC0 (negPreamble ++ "
typedef u64 (*Cb)(u64);
static u64 bad_cb(u64 x) { return lean::helper(x); }
extern \"C\" u64 run(LkRuntime * __lk_rt) {
  Cb f = bad_cb;
  return f(1ULL);
}
") (contextParam? := some lkCtxCfg)) "without binding '__lk_rt' in scope"

end NegativeGuards

/-! ## 5. Real `FrameCalc` WP Proof: Exact Refcount Balance Across Success & `TRY` Error Paths -/

cpp0_decl! (wf := true, prune_inline := true,
    contextParam := ("__lk_rt", "LkRuntime *")) ctx_wp_mod "
extern \"C\" {
  struct LkRuntime {
    u64 live_objs;
    u64 incs;
    u64 decs;
  };

  u64 wp_alloc(LkRuntime * rt, u64 tag) {
    rt->live_objs += 1ULL;
    return tag | 2ULL;
  }

  void wp_inc(LkRuntime * rt, u64 obj) {
    if (obj != 0ULL) {
      rt->live_objs += 1ULL;
      rt->incs += 1ULL;
    }
  }

  u32 wp_dec(LkRuntime * rt, u64 obj) {
    if (obj != 0ULL) {
      rt->live_objs -= 1ULL;
      rt->decs += 1ULL;
      return 1u;
    }
    return 0u;
  }
}

namespace wp_lk {

class expr {
  u64 m_obj;
public:
  inline expr() : m_obj(0ULL) {}
  inline expr(u64 o) : m_obj(o) {}
  inline expr(const expr & o) : m_obj(o.m_obj) { wp_inc(__lk_rt, m_obj); }
  inline expr(expr && o) : m_obj(o.m_obj) { o.m_obj = 0ULL; }
  inline ~expr() { wp_dec(__lk_rt, m_obj); }
  inline u64 raw(void) const { return m_obj; }
};

struct ScopedLctx {
  u64 m_saved;
  u64 * m_slot;
  inline ScopedLctx(u64 * slot, u64 next_v) : m_saved(*slot), m_slot(slot) {
    *m_slot = next_v;
    wp_inc(__lk_rt, m_saved);
  }
  inline ~ScopedLctx() {
    wp_dec(__lk_rt, m_saved);
    *m_slot = m_saved;
  }
};

expected<expr, u32> step_expr(u64 fail) {
  if (fail != 0ULL) {
    return expected<expr, u32>::err(1u);
  }
  return expected<expr, u32>::ok(expr(wp_alloc(__lk_rt, 100ULL)));
}

expected<expr, u32> guarded_work(u64 * slot, u64 fail) {
  ScopedLctx guard(slot, 999ULL);
  expr base(wp_alloc(__lk_rt, 8ULL));
  TRY(expr r, step_expr(fail));
  expr copy = r;
  return expected<expr, u32>::ok(std::move(copy));
}

} // namespace wp_lk

extern \"C\" u64 ctx_wp_entry(LkRuntime * __lk_rt, u64 * slot, u64 fail) {
  expected<wp_lk::expr, u32> res = wp_lk::guarded_work(slot, fail);
  if (!res.has_value()) {
    return static_cast<u64>(res.error());
  }
  wp_lk::expr out = std::move(res.value());
  return out.raw();
}
"

private def wpAllocSpec : Spec [i64, i64] [i64] := fun xs m Q _ =>
  let (rt, tag, ()) := xs
  ∃ live0 R,
    (cell64 rt live0 ⋆ R) m ∧
    ∀ m', (cell64 rt (live0 + 1#64) ⋆ R) m' → Q (tag ||| 2#64, ()) m'

private def wpIncSpec : Spec [i64, i64] [] := fun xs m Q _ =>
  let (rt, obj, ()) := xs
  ∃ live0 incs0 R,
    (cell64 rt live0 ⋆ cell64 (rt + 8#64) incs0 ⋆ R) m ∧
    ∀ m',
      (cell64 rt (if obj = 0#64 then live0 else live0 + 1#64) ⋆
       cell64 (rt + 8#64) (if obj = 0#64 then incs0 else incs0 + 1#64) ⋆ R) m' →
      Q () m'

private def wpDecSpec : Spec [i64, i64] [i32] := fun xs m Q _ =>
  let (rt, obj, ()) := xs
  ∃ live0 decs0 R,
    (cell64 rt live0 ⋆ cell64 (rt + 16#64) decs0 ⋆ R) m ∧
    ∀ m',
      (cell64 rt (if obj = 0#64 then live0 else live0 - 1#64) ⋆
       cell64 (rt + 16#64) (if obj = 0#64 then decs0 else decs0 + 1#64) ⋆ R) m' →
      Q (if obj = 0#64 then 0#32 else 1#32, ()) m'

private def stepExprSpec : Spec [i64, i64] [.bool, i64, i32] := fun xs m Q _ =>
  let (rt, fail, ()) := xs
  ∃ live0 R,
    (cell64 rt live0 ⋆ R) m ∧
    if fail = 0#64 then
      ∀ m', (cell64 rt (live0 + 1#64) ⋆ R) m' → Q (true, 102#64, 0#32, ()) m'
    else
      ∀ m', (cell64 rt live0 ⋆ R) m' → Q (false, 0#64, 1#32, ()) m'

private def guardedWorkSpec : Spec [i64, i64, i64] [.bool, i64, i32] := fun xs m Q _ =>
  let (rt, slot, fail, ()) := xs
  ∃ live0 incs0 decs0 s0 R,
    s0 ≠ 0#64 ∧
    (cell64 rt live0 ⋆ cell64 (rt + 8#64) incs0 ⋆ cell64 (rt + 16#64) decs0 ⋆
     cell64 slot s0 ⋆ R) m ∧
    if fail = 0#64 then
      ∀ m',
        (cell64 rt (live0 + 1#64) ⋆ cell64 (rt + 8#64) (incs0 + 2#64) ⋆
         cell64 (rt + 16#64) (decs0 + 3#64) ⋆ cell64 slot s0 ⋆ R) m' →
        Q (true, 102#64, 0#32, ()) m'
    else
      ∀ m',
        (cell64 rt live0 ⋆ cell64 (rt + 8#64) (incs0 + 1#64) ⋆
         cell64 (rt + 16#64) (decs0 + 2#64) ⋆ cell64 slot s0 ⋆ R) m' →
        Q (false, 0#64, 1#32, ()) m'

theorem wp_alloc_wp (Γ : Env) :
    ∀ xs m Q X, wpAllocSpec xs m Q X → Func.wp Γ wp_alloc.body xs m Q X := by
  dsimp [wp_alloc]; rintro ⟨rt, tag, ⟨⟩⟩ m Q X ⟨live0, R, hm, hQ⟩
  unfold Func.wp wp_alloc_body
  sym => fsteps; tactic => fperm

theorem wp_inc_wp (Γ : Env) :
    ∀ xs m Q X, wpIncSpec xs m Q X → Func.wp Γ wp_inc.body xs m Q X := by
  dsimp [wp_inc]; rintro ⟨rt, obj, ⟨⟩⟩ m Q X ⟨live0, incs0, R, hm, hQ⟩
  unfold Func.wp wp_inc_body
  by_cases h0 : obj = 0#64
  · subst h0; simp only [ite_true] at hQ; sym => fsteps; tactic => fperm
  · simp only [h0, ite_false] at hQ; sym => fsteps; tactic => fperm

theorem wp_dec_wp (Γ : Env) :
    ∀ xs m Q X, wpDecSpec xs m Q X → Func.wp Γ wp_dec.body xs m Q X := by
  dsimp [wp_dec]; rintro ⟨rt, obj, ⟨⟩⟩ m Q X ⟨live0, decs0, R, hm, hQ⟩
  unfold Func.wp wp_dec_body
  by_cases h0 : obj = 0#64
  · subst h0; simp only [ite_true] at hQ; sym => fsteps; tactic => fperm
  · simp only [h0, ite_false] at hQ; sym => fsteps; tactic => fperm

theorem wp_lk_step_expr_wp (Γ : Env)
    (hAlloc : Γ.Has "wp_alloc" wpAllocSpec) :
    ∀ xs m Q X, stepExprSpec xs m Q X → Func.wp Γ wp_lk__step_expr.body xs m Q X := by
  dsimp [wp_lk__step_expr]; rintro ⟨rt, fail, ⟨⟩⟩ m Q X ⟨live0, R, hm, hQ⟩
  unfold Func.wp wp_lk__step_expr_body
  have h102 : ((100 : BitVec 64) ||| 2#64) = 102#64 := by decide
  by_cases hfail : fail = 0#64
  · subst hfail; simp only [ite_true] at hQ
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
        refine ⟨live0, R, hm, fun m1 hm1 => ?_⟩
        rw [h102]
        sym => fsteps; tactic => fperm
  · simp only [hfail, ite_false] at hQ
    sym => fsteps; tactic => fperm

theorem wp_lk_guarded_work_wp (Γ : Env)
    (hAlloc : Γ.Has "wp_alloc" wpAllocSpec)
    (hInc : Γ.Has "wp_inc" wpIncSpec)
    (hDec : Γ.Has "wp_dec" wpDecSpec)
    (hStep : Γ.Has "wp_lk__step_expr" stepExprSpec) :
    ∀ xs m Q X, guardedWorkSpec xs m Q X → Func.wp Γ wp_lk__guarded_work.body xs m Q X := by
  dsimp [wp_lk__guarded_work]
  rintro ⟨rt, slot, fail, ⟨⟩⟩ m Q X ⟨live0, incs0, decs0, s0, R, hs0, hm, hQ⟩
  unfold Func.wp wp_lk__guarded_work_body
  have h10 : ((8 : BitVec 64) ||| 2#64) ≠ 0#64 := by decide
  have h102_ne : (102#64 : BitVec 64) ≠ 0#64 := by decide
  have hL2 : live0 + 1#64 + 1#64 = live0 + 2#64 := by bv_omega
  have hL3 : live0 + 2#64 + 1#64 = live0 + 3#64 := by bv_omega
  have hL4 : live0 + 3#64 + 1#64 = live0 + 4#64 := by bv_omega
  have hL4m : live0 + 4#64 - 1#64 = live0 + 3#64 := by bv_omega
  have hL3m : live0 + 3#64 - 1#64 = live0 + 2#64 := by bv_omega
  have hL2m : live0 + 2#64 - 1#64 = live0 + 1#64 := by bv_omega
  have hL1m : live0 + 1#64 - 1#64 = live0 := by bv_omega
  have hI2 : incs0 + 1#64 + 1#64 = incs0 + 2#64 := by bv_omega
  have hD2 : decs0 + 1#64 + 1#64 = decs0 + 2#64 := by bv_omega
  have hD3 : decs0 + 2#64 + 1#64 = decs0 + 3#64 := by bv_omega
  by_cases hfail : fail = 0#64
  · subst hfail; simp only [ite_true] at hQ
    sym =>
      fsteps_nogrp
      ftactic =>
        -- 1. ScopedLctx ctor: wp_inc(__lk_rt, s0)
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine ⟨live0, incs0, cell64 (rt + 16#64) decs0 ⋆ cell64 slot 999#64 ⋆ R,
          by fperm, fun m1 hm1 => ?_⟩
        simp only [hs0, ite_false] at hm1
        -- 2. base = wp_alloc(__lk_rt, 8)
        apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
        refine ⟨live0 + 1#64, cell64 (rt + 8#64) (incs0 + 1#64) ⋆
          cell64 (rt + 16#64) decs0 ⋆ cell64 slot 999#64 ⋆ R,
          by fperm hm1, fun m2 hm2 => ?_⟩
        rw [hL2] at hm2
        -- 3. step_expr(__lk_rt, 0) (Slot-0 contextParam!)
        apply wp_call_of_spec; apply hStep; dsimp only [vals, Arg.val]
        refine ⟨live0 + 2#64, cell64 (rt + 8#64) (incs0 + 1#64) ⋆
          cell64 (rt + 16#64) decs0 ⋆ cell64 slot 999#64 ⋆ R,
          by fperm hm2, ?_⟩
        rw [ite_eq_left rfl]; intro m3 hm3
        rw [hL3] at hm3
        clear hm1 hm2
        sym =>
          fsteps
          ftactic =>
            -- 4. expr copy = r: wp_inc(__lk_rt, 102)
            apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
            refine ⟨live0 + 3#64, incs0 + 1#64,
              cell64 (rt + 16#64) decs0 ⋆ cell64 slot 999#64 ⋆ R,
              by fperm hm3, fun m4 hm4 => ?_⟩
            simp only [h102_ne, ite_false] at hm4
            rw [hL4, hI2] at hm4
            clear hm3
            sym =>
              fsteps
              ftactic =>
                -- 5. ~r: wp_dec(__lk_rt, 102)
                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                refine ⟨live0 + 4#64, decs0,
                  cell64 (rt + 8#64) (incs0 + 2#64) ⋆ cell64 slot 999#64 ⋆ R,
                  by fperm hm4, fun m5 hm5 => ?_⟩
                simp only [h102_ne, ite_false] at hm5
                rw [hL4m] at hm5
                -- 6. ~base: wp_dec(__lk_rt, 10)
                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                refine ⟨live0 + 3#64, decs0 + 1#64,
                  cell64 (rt + 8#64) (incs0 + 2#64) ⋆ cell64 slot 999#64 ⋆ R,
                  by fperm hm5, fun m6 hm6 => ?_⟩
                simp only [h10, ite_false] at hm6
                rw [hL3m, hD2] at hm6
                -- 7. ~ScopedLctx: wp_dec(__lk_rt, s0)
                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                refine ⟨live0 + 2#64, decs0 + 2#64,
                  cell64 (rt + 8#64) (incs0 + 2#64) ⋆ cell64 slot 999#64 ⋆ R,
                  by fperm hm6, fun m7 hm7 => ?_⟩
                simp only [hs0, ite_false] at hm7
                rw [hL2m, hD3] at hm7
                clear hm4 hm5 hm6
                sym => fsteps; tactic => fperm
  · simp only [hfail, ite_false] at hQ
    sym =>
      fsteps_nogrp
      ftactic =>
        -- 1. ScopedLctx ctor: wp_inc(__lk_rt, s0)
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine ⟨live0, incs0, cell64 (rt + 16#64) decs0 ⋆ cell64 slot 999#64 ⋆ R,
          by fperm, fun m1 hm1 => ?_⟩
        simp only [hs0, ite_false] at hm1
        -- 2. base = wp_alloc(__lk_rt, 8)
        apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
        refine ⟨live0 + 1#64, cell64 (rt + 8#64) (incs0 + 1#64) ⋆
          cell64 (rt + 16#64) decs0 ⋆ cell64 slot 999#64 ⋆ R,
          by fperm hm1, fun m2 hm2 => ?_⟩
        rw [hL2] at hm2
        -- 3. step_expr(__lk_rt, fail) -> err(1)
        apply wp_call_of_spec; apply hStep; dsimp only [vals, Arg.val]
        refine ⟨live0 + 2#64, cell64 (rt + 8#64) (incs0 + 1#64) ⋆
          cell64 (rt + 16#64) decs0 ⋆ cell64 slot 999#64 ⋆ R,
          by fperm hm2, ?_⟩
        rw [ite_eq_right hfail]; intro m3 hm3
        clear hm1 hm2
        sym =>
          fsteps
          ftactic =>
            -- 4. TRY early-return cleanup: ~base = wp_dec(__lk_rt, 10)
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine ⟨live0 + 2#64, decs0,
              cell64 (rt + 8#64) (incs0 + 1#64) ⋆ cell64 slot 999#64 ⋆ R,
              by fperm hm3, fun m4 hm4 => ?_⟩
            simp only [h10, ite_false] at hm4
            rw [hL2m] at hm4
            -- 5. TRY early-return cleanup: ~ScopedLctx = wp_dec(__lk_rt, s0)
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine ⟨live0 + 1#64, decs0 + 1#64,
              cell64 (rt + 8#64) (incs0 + 1#64) ⋆ cell64 slot 999#64 ⋆ R,
              by fperm hm4, fun m5 hm5 => ?_⟩
            simp only [hs0, ite_false] at hm5
            rw [hL1m, hD2] at hm5
            clear hm3 hm4
            sym => fsteps; tactic => fperm

/-- `FrameCalc` WP proof (`<= std3`, `0 sorry`) establishing that `extern "C"` entrypoint
`ctx_wp_entry` restores `rt->live_objs = live0` and `*slot = s0` (with non-zero `s0`) on BOTH
the success path (`fail = 0`) AND the `TRY(...)` early-return error path (`fail ≠ 0`)! -/
theorem ctx_wp_entry_wp (Γ : Env)
    (hInc : Γ.Has "wp_inc" wpIncSpec)
    (hDec : Γ.Has "wp_dec" wpDecSpec)
    (hWork : Γ.Has "wp_lk__guarded_work" guardedWorkSpec)
    (rt slot fail live0 incs0 decs0 s0 : BitVec 64)
    (hs0 : s0 ≠ 0#64) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Val (.bits 64) → Mem 64 → Prop) (X : XPost)
    (hm : (cell64 rt live0 ⋆ cell64 (rt + 8#64) incs0 ⋆ cell64 (rt + 16#64) decs0 ⋆
           cell64 slot s0 ⋆ R) m)
    (hQ : ∀ m',
      (cell64 rt live0 ⋆
       cell64 (rt + 8#64) (if fail = 0#64 then incs0 + 3#64 else incs0 + 1#64) ⋆
       cell64 (rt + 16#64) (if fail = 0#64 then decs0 + 5#64 else decs0 + 2#64) ⋆
       cell64 slot s0 ⋆ R) m' →
      Q (if fail = 0#64 then 102#64 else 1#64) m') :
    Func.wp Γ ctx_wp_entry.body (rt, slot, fail, ()) m (fun v m' => Q v.1 m') X := by
  dsimp [ctx_wp_entry]
  unfold Func.wp ctx_wp_entry_body
  have h102_ne : (102#64 : BitVec 64) ≠ 0#64 := by decide
  by_cases hfail : fail = 0#64
  · subst hfail; simp only [ite_true] at hQ
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec; apply hWork; dsimp only [vals, Arg.val]
        refine ⟨live0, incs0, decs0, s0, R, hs0, hm, ?_⟩
        rw [ite_eq_left rfl]; intro m1 hm1
        sym =>
          fsteps
          ftactic =>
            -- copy out = res.value() (or move)
            apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
            refine ⟨live0 + 1#64, incs0 + 2#64,
              cell64 (rt + 16#64) (decs0 + 3#64) ⋆ cell64 slot s0 ⋆ R,
              by fperm hm1, fun m2 hm2 => ?_⟩
            simp only [h102_ne, ite_false] at hm2
            sym =>
              fsteps
              ftactic =>
                -- ~out: wp_dec(__lk_rt, 102)
                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                refine ⟨live0 + 1#64 + 1#64, decs0 + 3#64,
                  cell64 (rt + 8#64) (incs0 + 2#64 + 1#64) ⋆ cell64 slot s0 ⋆ R,
                  by fperm hm2, fun m3 hm3 => ?_⟩
                simp only [h102_ne, ite_false] at hm3
                sym =>
                  fsteps
                  ftactic =>
                    -- ~res value arm: wp_dec(__lk_rt, 102)
                    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                    refine ⟨live0 + 1#64 + 1#64 - 1#64, decs0 + 3#64 + 1#64,
                      cell64 (rt + 8#64) (incs0 + 2#64 + 1#64) ⋆ cell64 slot s0 ⋆ R,
                      by fperm hm3, fun m4 hm4 => ?_⟩
                    simp only [h102_ne, ite_false] at hm4
                    sym =>
                      fsteps
                      tactic =>
                        have hlive : live0 + 1#64 + 1#64 - 1#64 - 1#64 = live0 := by bv_omega
                        have hincs : incs0 + 2#64 + 1#64 = incs0 + 3#64 := by bv_omega
                        have hdecs : decs0 + 3#64 + 1#64 + 1#64 = decs0 + 5#64 := by bv_omega
                        exact hQ _ (by rw [← hlive, ← hincs, ← hdecs]; fperm)
  · simp only [hfail, ite_false] at hQ
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec; apply hWork; dsimp only [vals, Arg.val]
        refine ⟨live0, incs0, decs0, s0, R, hs0, hm, ?_⟩
        rw [ite_eq_right hfail]; intro m1 hm1
        sym => fsteps; tactic => exact hQ _ (by fperm)

/-! ## 6. `<= std3` Axiom Audit Gate -/

theorem cpp0_context_param_std3 :
    (∀ f ∈ ctx_full_mod_fns, f.Wf) ∧ (∀ f ∈ ctx_wp_mod_fns, f.Wf) :=
  ⟨ctx_full_mod_fns_wf, ctx_wp_mod_fns_wf⟩

#assert_std3 cpp0_context_param_std3
#assert_std3 wp_alloc_wp
#assert_std3 wp_inc_wp
#assert_std3 wp_dec_wp
#assert_std3 wp_lk_step_expr_wp
#assert_std3 wp_lk_guarded_work_wp
#assert_std3 ctx_wp_entry_wp

end LeanQbeTest.T.Cpp0ContextParamTest
