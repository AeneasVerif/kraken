/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
import LeanQbe.T.PrintC
import LeanQbe.T.PrintCpp
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatInterpRo
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.EntryRo
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.Native.Std3Guard
meta import Lean.Elab.Command
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.PrintCpp
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FlatInterpRo
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.EntryRo
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem

/-!
# Audit R99 C++0 Soundness Regression & Adversarial Suite (`SoundnessR99Cpp0Test`)

4-way differential parity (`FlatInterp`, unfused & fused `FastInterp.RB64`, `PrintC` C99
`gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`, `PrintCpp.ppTModule`),
multi-TU `.classDecl`/`.objMethod`/const-table isolation parity, fail-closed semantic `errHas`
negative guards, unit checks, and `#assert_std3` axiom audit closing 100% of Audit R99 C++0
findings (`P0-1`, `P0-2`, `P0-3`, `P1-1`, `P1-2`, `P1-3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessR99Cpp0Test

open _root_.Std
open LeanQbe.T
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp

private def strHas (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def errHas {α : Type} (res : Except String α) (needle : String) : Bool :=
  match res with
  | .error msg => strHas msg needle
  | .ok _ => false

-- Architecture-isolation guard: generic frontend soundness test imports 0 X64/Arm64 modules!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SoundnessR99Cpp0Test leaked arch imports: {arch.toList}"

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

private def assertEqIO {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

private def fnLastParamIs (fns : List Fn) (nm : String) (ty : Ty) : Bool :=
  match fns.find? (·.name == nm) with
  | some f => f.as.getLast? == some ty
  | none => false

private def fnLastParamIsI64 (fns : List Fn) (nm : String) : Bool :=
  fnLastParamIs fns nm i64

private def fnLastParamIsI32 (fns : List Fn) (nm : String) : Bool :=
  fnLastParamIs fns nm i32

/-! ## 1. `[P1-1]` Multi-TU `.classDecl` / `.objMethod` & Transitive Const-Table Isolation -/

private def r99MultiHdr : String := "
typedef u32 (*UnaryFn)(u32);
typedef UnaryFn (*GetterFn)(void);
typedef u32 (*CallerFn)(u32, u32);

static u32 priv_add(u32 x);

u32 tu0_run_fnptr(GetterFn g, u32 x);
u32 tu0_run_caller(CallerFn f, u32 x, u32 y);
u32 tu0_invoke_ref(cpp0::function_ref<u32(u32)> cb, u32 x);

GetterFn tu1_tab_getter(void);
GetterFn tu1_priv_getter(void);
CallerFn tu1_obj_lval_caller(void);
CallerFn tu1_obj_temp_caller(void);
CallerFn tu1_cls_ref_caller(void);
"

private def r99MultiSharedBody : String := "
struct TabCls {
  static inline u32 get(u32 x) {
    return kTab[x];
  }
};

struct PrivCls {
  static inline u32 run(u32 x) {
    return priv_add(x);
  }
};

struct ObjFn {
  u32 bias;
  inline ObjFn(u32 b) : bias(b) {}
  inline u32 operator()(u32 x) const {
    return kTab[x] + bias;
  }
};

static inline UnaryFn get_tab_cls(void) {
  return &TabCls::get;
}

static inline UnaryFn get_priv_cls(void) {
  return &PrivCls::run;
}

static inline u32 call_obj_lval(u32 x, u32 bias) {
  ObjFn f(bias);
  cpp0::function_ref<u32(u32)> cb = f;
  return tu0_invoke_ref(cb, x);
}

static inline u32 call_obj_temp(u32 x, u32 bias) {
  return tu0_invoke_ref(ObjFn(bias), x);
}

static inline u32 call_cls_ref(u32 x, u32 extra) {
  cpp0::function_ref<u32(u32)> cb = &TabCls::get;
  return tu0_invoke_ref(cb, x) + extra;
}
"

private def r99MultiTu0 : String :=
  "#include \"r99_multi.hpp\"\n" ++
  "static const u32 kTab[2] = { 10u, 20u };\n" ++
  "static u32 priv_add(u32 x) { return x + 5u; }\n" ++
  r99MultiSharedBody ++
  "u32 tu0_run_fnptr(GetterFn g, u32 x) { return g()(x); }\n" ++
  "u32 tu0_run_caller(CallerFn f, u32 x, u32 y) { return f(x, y); }\n" ++
  "u32 tu0_invoke_ref(cpp0::function_ref<u32(u32)> cb, u32 x) { return cb(x); }\n" ++
  "extern \"C\" u32 test_r99_p1_1_multi_tu_cls(void) {\n" ++
  "  u32 t0 = tu0_run_fnptr(&get_tab_cls, 1u);\n" ++
  "  u32 t1 = tu0_run_fnptr(tu1_tab_getter(), 1u);\n" ++
  "  u32 p0 = tu0_run_fnptr(&get_priv_cls, 1u);\n" ++
  "  u32 p1 = tu0_run_fnptr(tu1_priv_getter(), 1u);\n" ++
  "  return t0 * 1000000u + t1 * 10000u + p0 * 100u + p1;\n" ++
  "}\n" ++
  "extern \"C\" u32 test_r99_p1_1_multi_tu_obj(void) {\n" ++
  "  u32 l0 = tu0_run_caller(&call_obj_lval, 1u, 1u);\n" ++
  "  u32 l1 = tu0_run_caller(tu1_obj_lval_caller(), 1u, 1u);\n" ++
  "  u32 r0 = tu0_run_caller(&call_obj_temp, 0u, 2u);\n" ++
  "  u32 r1 = tu0_run_caller(tu1_obj_temp_caller(), 0u, 2u);\n" ++
  "  u32 s0 = tu0_run_caller(&call_cls_ref, 0u, 0u);\n" ++
  "  u32 s1 = tu0_run_caller(tu1_cls_ref_caller(), 0u, 0u);\n" ++
  "  return l0 * 1000000u + l1 * 10000u + r0 * 100u + r1 + (s0 + s1) * 100000000u;\n" ++
  "}\n"

private def r99MultiTu1 : String :=
  "#include \"r99_multi.hpp\"\n" ++
  "static const u32 kTab[2] = { 30u, 40u };\n" ++
  "static u32 priv_add(u32 x) { return x + 9u; }\n" ++
  r99MultiSharedBody ++
  "GetterFn tu1_tab_getter(void) { return &get_tab_cls; }\n" ++
  "GetterFn tu1_priv_getter(void) { return &get_priv_cls; }\n" ++
  "CallerFn tu1_obj_lval_caller(void) { return &call_obj_lval; }\n" ++
  "CallerFn tu1_obj_temp_caller(void) { return &call_obj_temp; }\n" ++
  "CallerFn tu1_cls_ref_caller(void) { return &call_cls_ref; }\n"

run_cmd do
  let stamp ← IO.monoNanosNow
  let tmpDir : System.FilePath := s!"/tmp/r99_multitu_elab_{stamp}"
  IO.FS.createDirAll tmpDir
  let hdrPath := tmpDir / "r99_multi.hpp"
  let tu0Path := tmpDir / "tu0.cpp"
  let tu1Path := tmpDir / "tu1.cpp"
  IO.FS.writeFile hdrPath r99MultiHdr
  IO.FS.writeFile tu0Path r99MultiTu0
  IO.FS.writeFile tu1Path r99MultiTu1
  try
    elabCpp0Files (some `r99_multi_mod) [tu0Path.toString, tu1Path.toString]
      (emitWf := true) (pruneInline := true)
  finally
    try IO.FS.removeFile hdrPath catch _ => pure ()
    try IO.FS.removeFile tu0Path catch _ => pure ()
    try IO.FS.removeFile tu1Path catch _ => pure ()
    try IO.FS.removeDir tmpDir catch _ => pure ()

private def r99MultiMod : LeanQbe.T.Module :=
  { fns := topoSortFns r99_multi_mod_fns.length [] r99_multi_mod_fns
    externs := []
    exits := ["c0_abort"]
    rodata := r99_multi_mod_module.rodata }

#guard r99MultiMod.checkAcyclic == true
#guard (PrintC.ppTModule r99MultiMod).isOk
#guard (PrintC.ppTHeader r99MultiMod).isOk
#guard (PrintCpp.ppTModule r99MultiMod).isOk

/-! ## 2. `[P0-1]`, `[P0-2]`, `[P1-2]`, `[P1-3]` Runtime Parity Module -/

cpp0_decl! (wf := true, prune_inline := true) r99_cpp_mod "
// =========================================================================
// [P0-1] `isMutablePtrCastTarget` catches `const S *` with writable ptr/ref/span
//        fields & multi-level pointers (`u32 * const *`, `const Cache * const *`)
// =========================================================================
struct BaseP01 {
  u64 id;
};

struct DerivedWithPtr : public BaseP01 {
  u32 * p;
};

struct DerivedWithSpan : public BaseP01 {
  std::span<u32> sp;
};

struct PureImm : public BaseP01 {
  u32 tag;
};

struct PtrBox {
  u32 * p;
};

struct NestedPtrBox {
  const PtrBox * b;
};

struct MutCache {
  mutable u32 hits;
  u32 val;
};

u32 p01_derived_ptr(const BaseP01 * bp, const u32 & h) {
  const DerivedWithPtr * dp = static_cast<const DerivedWithPtr *>(bp);
  u32 before = h;
  *dp->p = 99u;
  return before * 100u + h; // 799 (NOT stale 707)
}

u32 p01_derived_span(const BaseP01 * bp, const u32 & h) {
  const DerivedWithSpan * dp = static_cast<const DerivedWithSpan *>(bp);
  u32 before = h;
  dp->sp[0] = 88u;
  return before * 100u + h; // 688
}

u32 p01_ptr_const_ptr(u64 raw, const u32 & h) {
  u32 * const * pp = reinterpret_cast<u32 * const *>(raw);
  u32 before = h;
  **pp = 77u;
  return before * 100u + h; // 577
}

u32 p01_cache_const_ptr(u64 raw, const u32 & h) {
  const MutCache * const * cpp = reinterpret_cast<const MutCache * const *>(raw);
  u32 before = h;
  (*cpp)->hits = 66u;
  return before * 100u + h; // 466
}

u32 p01_box_ptr(u64 raw, const u32 & h) {
  const PtrBox * b = reinterpret_cast<const PtrBox *>(raw);
  u32 before = h;
  *b->p = 55u;
  return before * 100u + h; // 355
}

u32 p01_nested_box(u64 raw, const u32 & h) {
  const NestedPtrBox * nb = reinterpret_cast<const NestedPtrBox *>(raw);
  u32 before = h;
  *nb->b->p = 44u;
  return before * 100u + h; // 244
}

// Precision check: pure immutable downcast still keeps `const u32 & h` in `.valueReg`!
u32 p01_pure_imm_downcast(const BaseP01 * bp, const u32 & h) {
  const PureImm * ip = static_cast<const PureImm *>(bp);
  return ip->tag + h;
}

extern \"C\" u32 test_r99_p0_1_nested_writable_casts(void) {
  u32 x1 = 7u;
  DerivedWithPtr d1;
  d1.id = 1ULL;
  d1.p = &x1;
  u32 r1 = p01_derived_ptr(&d1, x1);

  u32 x2 = 6u;
  DerivedWithSpan d2;
  d2.id = 2ULL;
  d2.sp = std::span<u32>(&x2, 1ULL);
  u32 r2 = p01_derived_span(&d2, x2);

  u32 x3 = 5u;
  u32 * p3 = &x3;
  u32 r3 = p01_ptr_const_ptr(reinterpret_cast<u64>(&p3), x3);

  MutCache c4;
  c4.hits = 4u;
  c4.val = 1u;
  MutCache * cp4 = &c4;
  u32 r4 = p01_cache_const_ptr(reinterpret_cast<u64>(&cp4), c4.hits);

  u32 x5 = 3u;
  PtrBox b5;
  b5.p = &x5;
  u32 r5 = p01_box_ptr(reinterpret_cast<u64>(&b5), x5);

  u32 x6 = 2u;
  PtrBox b6;
  b6.p = &x6;
  PtrBox * nb6 = &b6;
  u32 r6 = p01_nested_box(reinterpret_cast<u64>(&nb6), x6);

  PureImm pi;
  pi.id = 9ULL;
  pi.tag = 10u;
  u32 x7 = 5u;
  u32 r7 = p01_pure_imm_downcast(&pi, x7);

  // 799 + 688 + 577 + 466 + 355 + 244 + 15 = 3144
  return r1 + r2 + r3 + r4 + r5 + r6 + r7;
}

// =========================================================================
// [P0-2] Namespace shadowing, multi-segment relative paths & deep typedefs
// =========================================================================
struct ShadowCache {
  u32 val; // Global immutable struct shadowing `ns_p02::ShadowCache`!
};

typedef const u32 * ShadowPtr; // Global immutable ptr typedef shadowing `ns_p02::ShadowPtr`!

namespace ns_p02 {
  struct ShadowCache {
    mutable u32 hits;
    u32 val;
  };

  typedef u32 * ShadowPtr;

  u32 p02_shadow_struct(u64 raw, const u32 & h) {
    const ShadowCache * c = reinterpret_cast<const ShadowCache *>(raw);
    u32 before = h;
    c->hits = 42u;
    return before * 100u + h; // 742
  }

  u32 p02_shadow_typedef(u64 raw, const u32 & h) {
    ShadowPtr p = reinterpret_cast<ShadowPtr>(raw);
    u32 before = h;
    *p = 66u;
    return before * 100u + h; // 566
  }
}

namespace outer_p02 {
  namespace sub {
    struct RelCache {
      mutable u32 hits;
      u32 val;
    };
  }

  u32 p02_multi_seg_rel(u64 raw, const u32 & h) {
    const sub::RelCache * c = reinterpret_cast<const sub::RelCache *>(raw);
    u32 before = h;
    c->hits = 55u;
    return before * 100u + h; // 655
  }
}

typedef u32 * DeepP0;
typedef DeepP0 DeepP1;
typedef DeepP1 DeepP2;
typedef DeepP2 DeepP3;
typedef DeepP3 DeepP4;
typedef DeepP4 DeepP5;
typedef DeepP5 DeepP6;
typedef DeepP6 DeepP7;
typedef DeepP7 DeepP8;
typedef DeepP8 DeepP9;
typedef DeepP9 DeepP10;
typedef DeepP10 DeepP11;
typedef DeepP11 DeepP12;
typedef DeepP12 DeepP13;
typedef DeepP13 DeepP14;
typedef DeepP14 DeepP15;
typedef DeepP15 DeepP16;
typedef DeepP16 DeepP17;

u32 p02_deep_typedef_10(u64 raw, const u32 & h) {
  DeepP10 p = reinterpret_cast<DeepP10>(raw);
  u32 before = h;
  *p = 33u;
  return before * 100u + h; // 433
}

u32 p02_deep_typedef_17(u64 raw, const u32 & h) {
  DeepP17 p = reinterpret_cast<DeepP17>(raw);
  u32 before = h;
  *p = 22u;
  return before * 100u + h; // 322
}

u32 p02_local_using_shadow(u64 raw, const u32 & h) {
  using ShadowPtr = u32 *;
  ShadowPtr p = reinterpret_cast<ShadowPtr>(raw);
  u32 before = h;
  *p = 19u;
  return before * 100u + h; // 219
}

struct ClsAliasHolder {
  using ShadowCache = ns_p02::ShadowCache;
  static inline u32 run(u64 raw, const u32 & h) {
    const ShadowCache * c = reinterpret_cast<const ShadowCache *>(raw);
    u32 before = h;
    c->hits = 11u;
    return before * 100u + h; // 111
  }
};

extern \"C\" u32 test_r99_p0_2_shadow_and_fuel(void) {
  ns_p02::ShadowCache sc;
  sc.hits = 7u;
  sc.val = 1u;
  u32 r1 = ns_p02::p02_shadow_struct(reinterpret_cast<u64>(&sc), sc.hits);

  u32 x2 = 5u;
  u32 r2 = ns_p02::p02_shadow_typedef(reinterpret_cast<u64>(&x2), x2);

  outer_p02::sub::RelCache rc;
  rc.hits = 6u;
  rc.val = 2u;
  u32 r3 = outer_p02::p02_multi_seg_rel(reinterpret_cast<u64>(&rc), rc.hits);

  u32 x4 = 4u;
  u32 r4 = p02_deep_typedef_10(reinterpret_cast<u64>(&x4), x4);

  u32 x5 = 3u;
  u32 r5 = p02_deep_typedef_17(reinterpret_cast<u64>(&x5), x5);

  u32 x6 = 2u;
  u32 r6 = p02_local_using_shadow(reinterpret_cast<u64>(&x6), x6);

  ns_p02::ShadowCache sc7;
  sc7.hits = 1u;
  sc7.val = 0u;
  u32 r7 = ClsAliasHolder::run(reinterpret_cast<u64>(&sc7), sc7.hits);

  // 742 + 566 + 655 + 433 + 322 + 219 + 111 = 3048
  return r1 + r2 + r3 + r4 + r5 + r6 + r7;
}

// =========================================================================
// [P1-2] Positive valid derived-to-base `const` upcast + rodata scalar read
// =========================================================================
struct BaseMut {
  mutable u32 hits;
};

struct DerivedMutUp : public BaseMut {
  u32 extra;
};

static const u8 kLutP03[4] = { 3u, 5u, 7u, 11u };

u32 p12_valid_mut_upcast(const DerivedMutUp * d) {
  const BaseMut * b = static_cast<const BaseMut *>(d);
  b->hits += 10u;
  return b->hits + static_cast<u32>(static_cast<u64>(kLutP03[2]));
}

// =========================================================================
// [P1-3] Positive ISO C++ conversion rank & hierarchy specificity overloads
// =========================================================================
struct OvBase99 { u32 v; };
struct OvMid99 : public OvBase99 {};
struct OvGrand99 : public OvMid99 {};

u32 ov_prom(i32 x) { return static_cast<u32>(x) + 100u; }
u32 ov_prom(u64 x) { return static_cast<u32>(x) + 200u; }

u32 ov_hier(OvMid99 * p) { return p->v + 10u; }
u32 ov_hier(OvBase99 * p) { return p->v + 20u; }

u32 ov_ptr_rank(const u32 * p) { return *p + 30u; }
u32 ov_ptr_rank(const void * p) { return (p != nullptr) ? 40u : 0u; }

u32 ov_dptr_rank(const OvBase99 * p) { return p->v + 50u; }
u32 ov_dptr_rank(const void * p) { return (p != nullptr) ? 60u : 0u; }

u32 ov_cvbase(OvBase99 & b) { return b.v + 70u; }
u32 ov_cvbase(const OvBase99 & b) { return b.v + 80u; }

extern \"C\" u32 test_r99_p1_2_and_p1_3_positive(void) {
  DerivedMutUp dm;
  dm.hits = 4u;
  dm.extra = 1u;
  u32 u0 = p12_valid_mut_upcast(&dm); // 14 + 7 = 21

  u16 small = 5u;
  u32 o1 = ov_prom(small); // 105 (integral promotion i32 beats u64)

  OvGrand99 g;
  g.v = 3u;
  u32 o2 = ov_hier(&g); // 13 (OvMid99* beats OvBase99*)

  u32 xv = 4u;
  u32 o3 = ov_ptr_rank(&xv); // 34 (const u32* qualification beats const void*)

  u32 o4 = ov_dptr_rank(&g); // 53 (derived-to-base beats const void*)

  u32 o5 = ov_cvbase(g); // 73 (non-const OvBase99& beats const OvBase99&)

  // 21 + 105 + 13 + 34 + 53 + 73 = 299
  return u0 + o1 + o2 + o3 + o4 + o5;
}

// Stackalloc-free caller-buffer entry exercising P0-1, P0-2, P1-2, P1-3 on RB64 & FlatInterp!
extern \"C\" u32 test_r99_fast_parity(u64 buf) {
  u32 * cell = reinterpret_cast<u32 *>(buf);
  *cell = 7u;
  DerivedWithPtr * dp = reinterpret_cast<DerivedWithPtr *>(buf + 16ULL);
  dp->id = 1ULL;
  dp->p = cell;
  u32 r1 = p01_derived_ptr(dp, *cell); // 799

  ns_p02::ShadowCache * sc = reinterpret_cast<ns_p02::ShadowCache *>(buf + 48ULL);
  sc->hits = 7u;
  sc->val = 1u;
  u32 r2 = ns_p02::p02_shadow_struct(buf + 48ULL, sc->hits); // 742

  *cell = 3u;
  u32 r3 = p02_deep_typedef_17(buf, *cell); // 322

  DerivedMutUp * dm = reinterpret_cast<DerivedMutUp *>(buf + 80ULL);
  dm->hits = 4u;
  dm->extra = 1u;
  u32 r4 = p12_valid_mut_upcast(dm); // 21

  u16 sm = 5u;
  u32 r5 = ov_prom(sm); // 105

  OvGrand99 * gp = reinterpret_cast<OvGrand99 *>(buf + 112ULL);
  gp->v = 3u;
  u32 r6 = ov_hier(gp) + ov_dptr_rank(gp) + ov_cvbase(*gp); // 13 + 53 + 73 = 139

  // 799 + 742 + 322 + 21 + 105 + 139 = 2128
  return r1 + r2 + r3 + r4 + r5 + r6;
}
"

-- IR parameter ABI checks: all P0-1 / P0-2 mutable-cast targets force `.memPtr` (`i64`),
-- while pure immutable `p01_pure_imm_downcast` keeps `.valueReg` (`i32`)!
#guard fnLastParamIsI64 r99_cpp_mod_fns "p01_derived_ptr" == true
#guard fnLastParamIsI64 r99_cpp_mod_fns "p01_derived_span" == true
#guard fnLastParamIsI64 r99_cpp_mod_fns "p01_ptr_const_ptr" == true
#guard fnLastParamIsI64 r99_cpp_mod_fns "p01_cache_const_ptr" == true
#guard fnLastParamIsI64 r99_cpp_mod_fns "p01_box_ptr" == true
#guard fnLastParamIsI64 r99_cpp_mod_fns "p01_nested_box" == true
#guard fnLastParamIsI32 r99_cpp_mod_fns "p01_pure_imm_downcast" == true
#guard fnLastParamIsI64 r99_cpp_mod_fns "ns_p02__p02_shadow_struct" == true
#guard fnLastParamIsI64 r99_cpp_mod_fns "ns_p02__p02_shadow_typedef" == true
#guard fnLastParamIsI64 r99_cpp_mod_fns "outer_p02__p02_multi_seg_rel" == true
#guard fnLastParamIsI64 r99_cpp_mod_fns "p02_deep_typedef_10" == true
#guard fnLastParamIsI64 r99_cpp_mod_fns "p02_deep_typedef_17" == true
#guard fnLastParamIsI64 r99_cpp_mod_fns "p02_local_using_shadow" == true

private def r99CppMod : LeanQbe.T.Module :=
  { fns := topoSortFns r99_cpp_mod_fns.length [] r99_cpp_mod_fns
    externs := []
    exits := ["c0_abort"]
    rodata := r99_cpp_mod_module.rodata }

#guard r99CppMod.checkAcyclic == true
#guard (PrintC.ppTModule r99CppMod).isOk
#guard (PrintC.ppTHeader r99CppMod).isOk
#guard (PrintCpp.ppTModule r99CppMod).isOk

/-! ## 3. 4-Way Differential Execution (`FlatInterp`, `FastInterp.RB64`, `PrintC` ASan+UBSan) -/

-- 3.1 `FlatInterp` parity on multi-TU & single-TU modules
#eval show IO Unit from do
  let m0 := zeroMemRegion 0#64 2048

  let ((mCls, ()), _) ← runFlatOn r99MultiMod "test_r99_p1_1_multi_tu_cls" [] [i32] () m0
  assertEqIO mCls 20400610#32 "FlatInterp P1-1 multi_tu_cls"

  let ((mObj, ()), _) ← runFlatOn r99MultiMod "test_r99_p1_1_multi_tu_obj" [] [i32] () m0
  assertEqIO mObj 4021411232#32 "FlatInterp P1-1 multi_tu_obj"

  let ((r01, ()), _) ← runFlatOn r99CppMod "test_r99_p0_1_nested_writable_casts" [] [i32] () m0
  assertEqIO r01 3144#32 "FlatInterp P0-1 nested_writable_casts"

  let ((r02, ()), _) ← runFlatOn r99CppMod "test_r99_p0_2_shadow_and_fuel" [] [i32] () m0
  assertEqIO r02 3048#32 "FlatInterp P0-2 shadow_and_fuel"

  let ((r123, ()), _) ← runFlatOn r99CppMod "test_r99_p1_2_and_p1_3_positive" [] [i32] () m0
  assertEqIO r123 299#32 "FlatInterp P1-2/P1-3 positive"

  let ((rFast, ()), _) ← runFlatOn r99CppMod "test_r99_fast_parity" [i64] [i32] (64#64, ()) m0
  assertEqIO rFast 2128#32 "FlatInterp fast_parity"

-- 3.2 Unfused & Fused `FastInterp.RB64` / `EntryRo` (`Pack64VM`) parity
private def runFastMod (m : LeanQbe.T.Module) (fused : Bool)
    (calls : List (Sym × List UInt64 × UInt32)) : IO Unit := do
  if fused then
    let mut mem := ByteArray.mk (Array.replicate 2048 0)
    for (fn, args, exp) in calls do
      match FastInterp.execPack64Ro m fn args mem 8192 1200000 with
      | .ok ([r], m') =>
        assertEqIO r.toUInt32 exp s!"EntryRo(fused={fused}) {fn}"
        mem := m'.extract 0 2048
      | .ok (rs, _) => throw (IO.userError s!"EntryRo {fn}: bad arity {rs}")
      | .error e => throw (IO.userError s!"EntryRo(fused={fused}) {fn} failed: {e}")
  else
    let prog ← match FastInterp.RB64.compileModuleRoOpt m
        0x1000_0000 0x2000_0000 false false true with
      | .ok p => pure p
      | .error e => throw (IO.userError s!"RB64 compile failed (fused={fused}): {repr e}")
    let (roBA, _, _) ← match FastInterp.materializeRodataBytes m 0x1000_0000 with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"materializeRodataBytes: {e}")
    let roMem := roBA.data.toList.At 0x1000_0000#64
    let mut mem := roMem.union (zeroMemRegion 0#64 2048)
    for (fn, args, exp) in calls do
      match FastInterp.AVM.run prog 1200000 (FastInterp.AVM.init prog fn args mem) with
      | .done [r] m' =>
        assertEqIO r.toUInt32 exp s!"RB64(fused={fused}) {fn}"
        mem := roMem.union m'
      | .done _ _ => throw (IO.userError s!"RB64 {fn}: bad arity")
      | .outOfFuel => throw (IO.userError s!"RB64 {fn}: outOfFuel")
      | .trap => throw (IO.userError s!"RB64 {fn}: trap")

#eval show IO Unit from do
  for fused in [false, true] do
    runFastMod r99MultiMod fused [("test_r99_p1_1_multi_tu_cls", [], 20400610)]
    runFastMod r99CppMod fused [("test_r99_fast_parity", [64], 2128)]

-- 3.3 `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def r99AsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include \"r99_multi.h\"\n" ++
  "#include \"r99_cpp.h\"\n\n" ++
  "#define ASSERT(c) do { \\\n" ++
  "  if (!(c)) { fprintf(stderr, \"FAIL line %d: %s\\n\", __LINE__, #c); return 1; } \\\n" ++
  "} while (0)\n\n" ++
  "int main(void) {\n" ++
  "  uint64_t buf[32] = {0};\n" ++
  "  uint64_t bp = (uint64_t)(uintptr_t)buf;\n" ++
  "  for (unsigned it = 0u; it < 50u; it++) {\n" ++
  "    ASSERT(test_r99_p1_1_multi_tu_cls() == 20400610u);\n" ++
  "    ASSERT(test_r99_p1_1_multi_tu_obj() == 4021411232u);\n" ++
  "    ASSERT(test_r99_p0_1_nested_writable_casts() == 3144u);\n" ++
  "    ASSERT(test_r99_p0_2_shadow_and_fuel() == 3048u);\n" ++
  "    ASSERT(test_r99_p1_2_and_p1_3_positive() == 299u);\n" ++
  "    ASSERT(test_r99_fast_parity(bp) == 2128u);\n" ++
  "  }\n" ++
  "  printf(\"R99_CPP0_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let emitPair (m : LeanQbe.T.Module) : IO (String × String) := do
    let c ← match PrintC.ppTModule m with | .ok s => pure s | .error e => throw (IO.userError e)
    let h ← match PrintC.ppTHeader m with | .ok s => pure s | .error e => throw (IO.userError e)
    pure (c, h)
  let (multiC, multiH) ← emitPair r99MultiMod
  let (cppC, cppH) ← emitPair r99CppMod
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/cpp0_r99_soundness_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "r99_multi.h") multiH
    IO.FS.writeFile (dir / "r99_multi.c") multiC
    IO.FS.writeFile (dir / "r99_cpp.h") cppH
    IO.FS.writeFile (dir / "r99_cpp.c") cppC
    IO.FS.writeFile (dir / "driver.c") r99AsanDriver
    let bin := dir / "r99_asan"
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "r99_multi.c").toString, (dir / "r99_cpp.c").toString
       , (dir / "driver.c").toString, "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "R99_CPP0_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected ASan/UBSan output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 4. Fail-Closed Semantic `errHas` Negative Guards & Unit Checks -/

section NegativeAndUnitGuards

-- =========================================================================
-- [P0-3] Rodata immutability bypass vectors (ALL 4+ classes REJECTED!)
-- =========================================================================

-- [P0-3 (1a)] Single-fn `u64` bitwise XOR laundering (`^ 0ULL`) -> `const Cache *` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Cache { mutable u32 hits; u32 val; };
static const u8 kRaw[8] = { 0u, 0u, 0u, 0u, 1u, 0u, 0u, 0u };
void poison_xor(void) {
  u64 a = reinterpret_cast<u64>(&kRaw[0]) ^ 0ULL;
  const Cache * c = reinterpret_cast<const Cache *>(a);
  c->hits = 42u;
}
") "read-only constant table"

-- [P0-3 (1b)] Single-fn `u64` OR / unary `+` laundering -> `u8 *` REJECTED
#guard errHas (compileCpp0ToC0 "
static const u8 kRaw[8] = { 0u, 0u, 0u, 0u, 1u, 0u, 0u, 0u };
void poison_or(void) {
  u64 a = +(reinterpret_cast<u64>(&kRaw[0]) | 0ULL);
  u8 * p = reinterpret_cast<u8 *>(a);
  *p = 99u;
}
") "read-only constant table"

-- [P0-3 (1c)] Direct C-style `(u64)kRaw` array-to-int cast REJECTED
#guard errHas (compileCpp0ToC0 "
static const u8 kRaw[8] = { 0u, 0u, 0u, 0u, 1u, 0u, 0u, 0u };
void poison_cstyle_arr(void) {
  u64 a = (u64)kRaw;
  u8 * p = (u8 *)a;
  *p = 99u;
}
") "read-only constant table"

-- [P0-3 (2a)] Interprocedural `u64` laundering `write_ro(reinterpret_cast<u64>(&kRaw[0]))`
#guard errHas (compileCpp0ToC0 "
struct Cache { mutable u32 hits; u32 val; };
static const u8 kRaw[8] = { 0u, 0u, 0u, 0u, 1u, 0u, 0u, 0u };
void write_ro(u64 addr) {
  const Cache * c = reinterpret_cast<const Cache *>(addr);
  c->hits = 42u;
}
void trigger(void) {
  write_ro(reinterpret_cast<u64>(&kRaw[0]));
}
") "read-only constant table"

-- [P0-3 (2b)] 2-hop interprocedural `const u8 *` -> `u64` laundering REJECTED
#guard errHas (compileCpp0ToC0 "
struct Cache { mutable u32 hits; u32 val; };
static const u8 kRaw[8] = { 0u, 0u, 0u, 0u, 1u, 0u, 0u, 0u };
void write_ro(u64 addr) {
  const Cache * c = reinterpret_cast<const Cache *>(addr);
  c->hits = 42u;
}
void launder(const u8 * p) {
  write_ro(reinterpret_cast<u64>(p));
}
void trigger(void) {
  launder(kRaw);
}
") "immutable"

-- [P0-3 (2c)] Local `const u8 *` -> `u64` XOR -> `u8 *` laundering REJECTED
#guard errHas (compileCpp0ToC0 "
void launder_local(const u8 * p) {
  u64 a = reinterpret_cast<u64>(p) ^ 0ULL;
  u8 * w = reinterpret_cast<u8 *>(a);
  *w = 99u;
}
") "immutable"

-- [P0-3 (2d)] Struct-field `u64` laundering (`h.addr = reinterpret_cast<u64>(p)`) REJECTED
#guard errHas (compileCpp0ToC0 "
struct Holder { u64 addr; };
void launder_field(const u8 * p) {
  Holder h;
  h.addr = reinterpret_cast<u64>(p);
  u8 * w = reinterpret_cast<u8 *>(h.addr);
  *w = 99u;
}
") "immutable"

-- [P0-3 (2e)] Loop back-edge `u64` laundering from `const u8 *` REJECTED
#guard errHas (compileCpp0ToC0 "
void launder_loop(const u8 * p) {
  u64 a = 0ULL;
  for (u32 i = 0u; i < 2u; i++) {
    if (i == 1u) {
      u8 * w = reinterpret_cast<u8 *>(a);
      *w = 99u;
    }
    a = reinterpret_cast<u64>(p);
  }
}
") "immutable"

-- [P0-3 (2f)] Returning `reinterpret_cast<u64>(const_ptr)` REJECTED
#guard errHas (compileCpp0ToC0 "
u64 leak_const_addr(const u8 * p) {
  return reinterpret_cast<u64>(p);
}
") "immutable"

-- [P0-3 (2g)] Address-of `fromConstPtrInt` local `u64 * ap = &a;` REJECTED
#guard errHas (compileCpp0ToC0 "
void sneak_addr_of_int(const u8 * p) {
  u64 a = reinterpret_cast<u64>(p);
  u64 * ap = &a;
  u8 * w = reinterpret_cast<u8 *>(*ap);
  *w = 99u;
}
") "immutable"

-- [P0-3 (3a)] `const void *` -> `const Cache * const *` (`reinterpret_cast`) REJECTED
#guard errHas (compileCpp0ToC0 "
struct Cache { mutable u32 hits; u32 val; };
void poison_void_pp(const void * vp) {
  const Cache * const * cpp = reinterpret_cast<const Cache * const *>(vp);
  (*cpp)->hits = 42u;
}
") "mutable"

-- [P0-3 (3b)] `const void *` -> `const Cache * const *` (`static_cast`) REJECTED
#guard errHas (compileCpp0ToC0 "
struct Cache { mutable u32 hits; u32 val; };
void poison_void_pp_sc(const void * vp) {
  const Cache * const * cpp = static_cast<const Cache * const *>(vp);
  (*cpp)->hits = 42u;
}
") "mutable"

-- [P0-3 (3c)] `const void *` -> `u8 * const *` REJECTED
#guard errHas (compileCpp0ToC0 "
void poison_void_mut_pp(const void * vp) {
  u8 * const * pp = reinterpret_cast<u8 * const *>(vp);
  **pp = 99u;
}
") "non-const"

-- [P0-3 (3d)] `const void *` -> `const Box *` where `Box { const Cache * c; }` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Cache { mutable u32 hits; u32 val; };
struct Box { const Cache * c; };
void poison_void_box(const void * vp) {
  const Box * b = reinterpret_cast<const Box *>(vp);
  b->c->hits = 42u;
}
") "mutable"

-- [P0-3 (4a)] `.rvalRef` `static_cast<const Cache &&>` on rodata / const obj REJECTED
#guard errHas (compileCpp0ToC0 "
struct Cache { mutable u32 hits; u32 val; };
static const u8 kRaw[8] = { 0u, 0u, 0u, 0u, 1u, 0u, 0u, 0u };
void poison_rval_sc(void) {
  const Cache && c = static_cast<const Cache &&>(kRaw[0]);
  c.hits = 42u;
}
") "mutable"

-- [P0-3 (4b)] `.rvalRef` C-style `(u8 &&)(kRaw[0])` const-stripping REJECTED
#guard errHas (compileCpp0ToC0 "
static const u8 kRaw[8] = { 0u, 0u, 0u, 0u, 1u, 0u, 0u, 0u };
void poison_rval_cstyle(void) {
  u8 && r = (u8 &&)(kRaw[0]);
  r = 99u;
}
") "non-const"

-- [P0-3 (4c)] `.rvalRef` C-style `(const Cache &&)` on `const` immutable struct REJECTED
#guard errHas (compileCpp0ToC0 "
struct Imm { u32 a; u32 b; };
struct Cache { mutable u32 hits; u32 val; };
void poison_rval_mut(const Imm & x) {
  const Cache && c = (const Cache &&)(x);
  c.hits = 42u;
}
") "mutable"

-- [P0-3 (4d)] Reference type-punning `reinterpret_cast<u8 * const &>(const_p)` REJECTED
#guard errHas (compileCpp0ToC0 "
void poison_ref_pun(const u8 * p) {
  u8 * const & wr = reinterpret_cast<u8 * const &>(p);
  *wr = 99u;
}
") "const"

-- =========================================================================
-- [P1-1] Transitive `static const` table isolation unit & multi-TU guards
-- =========================================================================

-- [P1-1 (a)] 3-hop transitive `static const` tables (`kBase -> kMid -> kTop`) isolated & merged
private def r99TransConstTableOk : Bool :=
  let mkTu (v0 : Int) : TranslationUnit := {
    decls := [
      .constTable { name := "kBase", elemTy := C0Type.u32, lenExpr := some (.intLit 1 .u true),
                    init := .exprs [.intLit v0 .u true] },
      .constTable { name := "kMid", elemTy := C0Type.u32, lenExpr := some (.intLit 1 .u true),
                    init := .exprs [.index (.var "kBase") (.intLit 0 .u true)] },
      .constTable { name := "kTop", elemTy := C0Type.u32, lenExpr := some (.intLit 1 .u true),
                    init := .exprs [.index (.var "kMid") (.intLit 0 .u true)] }
    ]
  }
  let stat : Std.HashSet String := ({} : Std.HashSet String)
    |>.insert "kBase" |>.insert "kMid" |>.insert "kTop"
  let isolated := isolateConflictingStaticConstTables [mkTu 10, mkTu 20] [stat, stat]
  match mergeC0TranslationUnits isolated with
  | .error _ => false
  | .ok merged =>
    let names := merged.decls.filterMap fun
      | .constTable td => some td.name
      | _ => none
    ["__tu0__kBase", "__tu0__kMid", "__tu0__kTop",
     "__tu1__kBase", "__tu1__kMid", "__tu1__kTop"].all names.contains

#guard r99TransConstTableOk == true

-- [P1-1 (b)] End-to-end `compileCpp0MultiToC0` transitive 2-hop `static const` tables link cleanly
#guard (compileCpp0MultiToC0 [
  ("static const u32 kBase[2] = { 1u, 2u };\n" ++
   "static const u32 * const kPtr[1] = { kBase };\n" ++
   "u32 read0(void) { return kPtr[0][0]; }\n", {}),
  ("static const u32 kBase[2] = { 3u, 4u };\n" ++
   "static const u32 * const kPtr[1] = { kBase };\n" ++
   "u32 read1(void) { return kPtr[0][0]; }\n", {})
]).isOk

-- =========================================================================
-- [P1-2] `Abi16B` fuel polarity inversion & fail-closed `qualTypeHasF64`
-- =========================================================================

-- [P1-2 (1a)] 8-deep immutable struct `const I8 *` -> `const Cache *` REJECTED (no polarity flip!)
#guard errHas (compileCpp0ToC0 "
struct I0 { u32 v; };
struct I1 { I0 f; };
struct I2 { I1 f; };
struct I3 { I2 f; };
struct I4 { I3 f; };
struct I5 { I4 f; };
struct I6 { I5 f; };
struct I7 { I6 f; };
struct I8 { I7 f; };
struct Cache { mutable u32 hits; u32 val; };
void poison_deep_imm(const I8 * p) {
  const Cache * c = reinterpret_cast<const Cache *>(p);
  c->hits = 42u;
}
") "mutable"

-- [P1-2 (1b)] 8-deep immutable struct `const I8 &` -> `(const Cache &)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct I0 { u32 v; };
struct I1 { I0 f; };
struct I2 { I1 f; };
struct I3 { I2 f; };
struct I4 { I3 f; };
struct I5 { I4 f; };
struct I6 { I5 f; };
struct I7 { I6 f; };
struct I8 { I7 f; };
struct Cache { mutable u32 hits; u32 val; };
void poison_deep_imm_ref(const I8 & r) {
  const Cache & c = (const Cache &)(r);
  c.hits = 42u;
}
") "mutable"

-- [P1-2 (1c)] Unrelated mutable structs `const MutA *` -> `reinterpret_cast<const MutB *>` REJECTED
#guard errHas (compileCpp0ToC0 "
struct MutA { mutable u32 m; u32 x; };
struct MutB { u32 y; mutable u32 m; };
void poison_cross_mut(const MutA * a) {
  const MutB * b = reinterpret_cast<const MutB *>(a);
  b->m = 99u;
}
") "mutable"

-- [P1-2 (2)] Direct `qualTypeHasF64` & `qualTypeHasMutableField` fail-closed unit guards
private def r99F64Sym : SymbolTable := Id.run do
  let mut classes : Std.HashMap String ClassInfo := {}
  classes := classes.insert "ns__HasF64" {
    canonName := "ns__HasF64", rawName := "HasF64"
    fields := [{ name := "d", ty := QualType.plain .f64 }]
  }
  classes := classes.insert "MutLeaf" {
    canonName := "MutLeaf", rawName := "MutLeaf"
    fields := [{ name := "hits", ty := QualType.plain CppType.u32, isMutable := true }]
  }
  classes := classes.insert "D0" {
    canonName := "D0", rawName := "D0"
    fields := [{ name := "x", ty := QualType.plain CppType.u32 }]
  }
  for k in [1:18] do
    let nm := s!"D{k}"
    let prev := s!"D{k - 1}"
    classes := classes.insert nm {
      canonName := nm, rawName := nm
      fields := [{ name := "f", ty := QualType.plain (.structTag [prev] false) }]
    }
  let typedefs : Std.HashMap String QualType :=
    ({} : Std.HashMap String QualType).insert "F64Alias" (QualType.plain .f64)
  { classes, typedefs }

#guard qualTypeHasF64 r99F64Sym (QualType.plain CppType.u32) 0 == true
#guard qualTypeHasF64 r99F64Sym (QualType.plain (.structTag ["D17"] false)) == true
#guard qualTypeHasF64 r99F64Sym (QualType.plain (.named ["F64Alias"] false)) == true
#guard qualTypeHasF64 r99F64Sym (QualType.plain (.structTag ["ns", "HasF64"] false)) == true
#guard qualTypeHasF64 r99F64Sym (QualType.plain (.optional (QualType.plain .f64))) == true
#guard qualTypeHasF64 r99F64Sym (QualType.plain (.structTag ["D3"] false)) == false

#guard qualTypeHasMutableField r99F64Sym
  (QualType.plain (.optional (QualType.plain (.structTag ["MutLeaf"] false)))) == true
#guard qualTypeHasMutableField r99F64Sym
  (QualType.plain (.expected (QualType.plain CppType.u32)
    (QualType.plain (.structTag ["MutLeaf"] false)))) == true
#guard qualTypeHasMutableField r99F64Sym
  (QualType.plain (.tuple [QualType.plain CppType.u32,
    QualType.plain (.structTag ["MutLeaf"] false)])) == true

-- =========================================================================
-- [P1-3] Ambiguous `f(nullptr)` & multi-arg conversion trade-offs REJECTED
-- =========================================================================

-- [P1-3 (1a)] `f(Derived *)` vs `f(Base *)` on `f(nullptr)` MUST be ambiguous!
#guard errHas (compileCpp0ToC0 "
struct Base { u32 v; };
struct Derived : public Base {};
u32 f(Derived * p) { return p == nullptr ? 1u : p->v; }
u32 f(Base * p) { return p == nullptr ? 2u : p->v; }
u32 bad(void) { return f(nullptr); }
") "ambiguous overload"

-- [P1-3 (1b)] `f(const Derived *)` vs `f(const Base *)` on `f(nullptr)` MUST be ambiguous!
#guard errHas (compileCpp0ToC0 "
struct Base { u32 v; };
struct Derived : public Base {};
u32 f(const Derived * p) { return p == nullptr ? 1u : p->v; }
u32 f(const Base * p) { return p == nullptr ? 2u : p->v; }
u32 bad(void) { return f(nullptr); }
") "ambiguous overload"

-- [P1-3 (2a)] `q(const Derived &, const void *)` vs `q(const Base &, const u32 *)` on `q(d, &x)`
#guard errHas (compileCpp0ToC0 "
struct Base { u32 v; };
struct Derived : public Base {};
u32 q(const Derived & d, const void * p) { return d.v + (p != nullptr ? 1u : 0u); }
u32 q(const Base & b, const u32 * p) { return b.v + *p; }
u32 bad(void) {
  Derived d;
  d.v = 1u;
  u32 x = 2u;
  return q(d, &x);
}
") "ambiguous overload"

-- [P1-3 (2b)] `g(S &&, f64)` vs `g(const S &, i32)` on `g(mk(), (u16)1)` MUST be ambiguous!
#guard errHas (compileCpp0ToC0 "
struct S { u32 v; };
S mk(void) { S s; s.v = 1u; return s; }
u32 g(S && s, f64 x) { return s.v + (x > 0.0 ? 1u : 0u); }
u32 g(const S & s, i32 x) { return s.v + static_cast<u32>(x); }
u32 bad(void) {
  u16 a = 1u;
  return g(mk(), a);
}
") "ambiguous overload"

-- [P1-3 (2c)] `r(const Derived &, const void *)` vs `r(const Base &, const B2 *)` on `r(d, &d2)`
#guard errHas (compileCpp0ToC0 "
struct Base { u32 v; };
struct Derived : public Base {};
struct B2 { u32 w; };
struct D2 : public B2 {};
u32 r(const Derived & d, const void * p) { return d.v + (p != nullptr ? 1u : 0u); }
u32 r(const Base & b, const B2 * p) { return b.v + p->w; }
u32 bad(void) {
  Derived d;
  d.v = 1u;
  D2 d2;
  d2.w = 2u;
  return r(d, &d2);
}
") "ambiguous overload"

end NegativeAndUnitGuards

/-! ## 5. `<= std3` Axiom Audit Gate -/

theorem r99_soundness_wf_std3 :
    (∀ f ∈ r99_multi_mod_fns, f.Wf) ∧
    (∀ f ∈ r99_cpp_mod_fns, f.Wf) :=
  ⟨r99_multi_mod_fns_wf, r99_cpp_mod_fns_wf⟩

#assert_std3 r99_soundness_wf_std3

end LeanQbeTest.T.SoundnessR99Cpp0Test
