/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.IL
import LeanQbe.T.Flat
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Rodata
import LeanQbe.T.RodataLemmas
import LeanQbe.T.WP
import LeanQbe.T.WPLemmas
import LeanQbe.T.WPGen
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.Module
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatInterpRo
import LeanQbe.T.FastInterp.EntryRo
import LeanQbe.T.CT.Profile
import LeanQbe.T.CT.Semantics
import LeanQbe.T.CT.PublicFlow
import LeanQbe.T.PrintC
import LeanQbe.T.PrintCpp
import LeanQbe.T.Frontend.C0.Syntax
import LeanQbe.T.Frontend.C0.Parser
import LeanQbe.T.Frontend.C0.Layout
import LeanQbe.T.Frontend.C0.Lower
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Frontend.C0.RodataModule
import LeanQbe.T.Frontend.C0.RodataStructElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Module
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FlatInterpRo
meta import LeanQbe.T.FastInterp.EntryRo
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.PrintCpp
meta import LeanQbe.T.Frontend.C0.Parser
meta import LeanQbe.T.Frontend.C0.Layout
meta import LeanQbe.T.Frontend.C0.Lower
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.RecordBytesElab
meta import LeanQbe.T.Frontend.C0.RodataStructElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Phase `FN-3` C0 / C++0 Real 8-Byte Function Pointers & `.data.rel.ro` Parity Suite

Strict `[M6]` arch-isolated leaf test (`0` X64/Arm64 imports, private imports only, `<= std3`)
verifying:
1. BoringSSL-style LP64 `sizeof`/`offsetof` ABI parity (`method_st`, `evp_md_st`, `evp_aead_st`,
   `bio_method_st`, `ssl_x509_method_st`, `ssl_private_key_method_st`) in Lean (`c0_record_bytes!`
   + `fieldByteOffset` + C++0 `static_assert`) and live `gcc -std=c11` / `g++ -std=c++17`
   `_Static_assert` ABI oracle via dynamic `CC`/`CXX` lookup.
2. Pure C0 (`c0_decl! (wf := true, rodata := true, prune_inline := true)`): real 8-byte
   `Ret (*)(Args...)` types, `&fn` / function-to-pointer decay, ternary, `(*fp)(...)`, `NULL`
   comparisons, `static const` `.data.rel.ro` method structs & arrays (`fnPtr`, `roPtr`, interned
   string literals), `prune_inline` target retention, open-world C callbacks, and `0` `call_table`s.
3. C++0 (`cpp0_rodata! (wf := true, real_fnptr := true)` & `cpp0_decl!`):
   real 8-byte function pointers, `.data.rel.ro` vtables with `.fnPtr` + `.roPtr` + strings,
   stateless lambda decay, capturing `cpp0::function_ref` (`0` `call_table`s), `extern "C"`
   open-world callbacks, and `c0_rodata_table!` with `fn_ptr(...)`/`ro_ptr(...)`.
4. Negative compile-time rejections (fn-ptr arithmetic/ordering, `&c0_abort`, read-only writes,
   signature mismatches, non-PIC rejection when `real_fnptr := false`).
5. 4-Way Differential Parity (`FlatInterpRo`, `FastInterp.RB64`, `PrintC` C99 ASan+UBSan,
   `PrintCpp` C++20 ASan+UBSan in both sparse `Mem` and `-DTQBE_NATIVE_MEM=1` modes) including
   open-world external callbacks.
6. IR Constant-Time `LeakEvent.callInd` (`Func.wpCtRo` + `CT.PublicFlow.checkPubTFlat`) and
   `#assert_std3` on all headline theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Fn3RealFnPtrC0ppTest

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.CT
open LeanQbe.T.FastInterp
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp

/-! ## 1. Compile-Time Arch-Isolation Guard (`0` X64/Arm64 Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoArm "Fn3RealFnPtrC0ppTest"
  checkEnvNoX64 "Fn3RealFnPtrC0ppTest"
end

/-! ## 2. BoringSSL-Style Method Struct LP64 ABI & Dynamic `CC`/`CXX` Oracle -/

private def bsslMethodStructsSrc : String := "
#include <stdint.h>
#include <stddef.h>

struct method_st {
  uint32_t id;
  uint64_t (*fn)(uint64_t, uint64_t);
  const char *name;
};

struct evp_md_st {
  int32_t type;
  uint32_t md_size;
  uint32_t flags;
  uint32_t block_size;
  uint32_t ctx_size;
  void (*init)(void *);
  void (*update)(void *, const void *, size_t);
  void (*final_md)(void *, uint8_t *);
};

struct evp_aead_st {
  uint8_t key_len;
  uint8_t nonce_len;
  uint8_t overhead;
  uint8_t max_overhead;
  int32_t (*init)(void *, const uint8_t *, size_t, size_t);
  int32_t (*seal)(const void *, uint8_t *, size_t *, size_t);
  int32_t (*open)(const void *, uint8_t *, size_t *, size_t);
};

struct bio_method_st {
  int32_t type;
  const char *name;
  int32_t (*bwrite)(void *, const char *, int32_t);
  int32_t (*bread)(void *, char *, int32_t);
  int32_t (*bputs)(void *, const char *);
  int64_t (*ctrl)(void *, int32_t, int64_t, void *);
  int32_t (*create)(void *);
  int32_t (*destroy)(void *);
};

struct ssl_x509_method_st {
  int32_t (*check_client_CA_list)(void *);
  void (*cert_clear)(void *);
  void (*cert_free)(void *);
  void (*session_clear)(void *);
};

struct ssl_private_key_method_st {
  int32_t (*sign)(void *, uint8_t *, size_t *, size_t);
  int32_t (*decrypt)(void *, uint8_t *, size_t *, size_t);
  int32_t (*complete)(void *, uint8_t *, size_t *, size_t);
  uint32_t flags;
};
"

cpp0_record_bytes! (real_fnptr := true)
  [method_st, evp_md_st, evp_aead_st, bio_method_st, ssl_x509_method_st,
   ssl_private_key_method_st] "
#include <stdint.h>
#include <stddef.h>

struct method_st {
  uint32_t id;
  uint64_t (*fn)(uint64_t, uint64_t);
  const char *name;
};

struct evp_md_st {
  int32_t type;
  uint32_t md_size;
  uint32_t flags;
  uint32_t block_size;
  uint32_t ctx_size;
  void (*init)(void *);
  void (*update)(void *, const void *, size_t);
  void (*final_md)(void *, uint8_t *);
};

struct evp_aead_st {
  uint8_t key_len;
  uint8_t nonce_len;
  uint8_t overhead;
  uint8_t max_overhead;
  int32_t (*init)(void *, const uint8_t *, size_t, size_t);
  int32_t (*seal)(const void *, uint8_t *, size_t *, size_t);
  int32_t (*open)(const void *, uint8_t *, size_t *, size_t);
};

struct bio_method_st {
  int32_t type;
  const char *name;
  int32_t (*bwrite)(void *, const char *, int32_t);
  int32_t (*bread)(void *, char *, int32_t);
  int32_t (*bputs)(void *, const char *);
  int64_t (*ctrl)(void *, int32_t, int64_t, void *);
  int32_t (*create)(void *);
  int32_t (*destroy)(void *);
};

struct ssl_x509_method_st {
  int32_t (*check_client_CA_list)(void *);
  void (*cert_clear)(void *);
  void (*cert_free)(void *);
  void (*session_clear)(void *);
};

struct ssl_private_key_method_st {
  int32_t (*sign)(void *, uint8_t *, size_t *, size_t);
  int32_t (*decrypt)(void *, uint8_t *, size_t *, size_t);
  int32_t (*complete)(void *, uint8_t *, size_t *, size_t);
  uint32_t flags;
};
"

theorem bssl_method_structs_sizeof :
    method_st.sizeof = 24 ∧
    evp_md_st.sizeof = 48 ∧
    evp_aead_st.sizeof = 32 ∧
    bio_method_st.sizeof = 64 ∧
    ssl_x509_method_st.sizeof = 32 ∧
    ssl_private_key_method_st.sizeof = 32 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private def checkBsslMethodOffsets : Bool :=
  match parseC0 bsslMethodStructsSrc {} with
  | .error _ => false
  | .ok tu =>
    match buildLayoutEnv tu with
    | .error _ => false
    | .ok lenv =>
      let off (s f : String) : Option Nat :=
        (fieldByteOffset lenv (.structRef s) f).toOption
      off "method_st" "id" == some 0 &&
      off "method_st" "fn" == some 8 &&
      off "method_st" "name" == some 16 &&
      off "evp_md_st" "type" == some 0 &&
      off "evp_md_st" "ctx_size" == some 16 &&
      off "evp_md_st" "init" == some 24 &&
      off "evp_md_st" "update" == some 32 &&
      off "evp_md_st" "final_md" == some 40 &&
      off "evp_aead_st" "init" == some 8 &&
      off "evp_aead_st" "seal" == some 16 &&
      off "evp_aead_st" "open" == some 24 &&
      off "bio_method_st" "name" == some 8 &&
      off "bio_method_st" "bwrite" == some 16 &&
      off "bio_method_st" "destroy" == some 56 &&
      off "ssl_x509_method_st" "session_clear" == some 24 &&
      off "ssl_private_key_method_st" "complete" == some 16 &&
      off "ssl_private_key_method_st" "flags" == some 24

-- Also verify `c0_rodata_table!` with `fn_ptr("...")` and `ro_ptr("...")` on `method_st`.
c0_rodata_table! MethodRelRoTbl : method_st (sym := "k_tbl_methods") := #[
  { id := 10, fn := fn_ptr("c0_add_op"), name := ro_ptr("k_str_add") },
  { id := 20, fn := fn_ptr("c0_mul_op"), name := ro_ptr("k_str_mul", 1) }
]

private theorem hexDecodeExact_size (n : Nat) (s : String) :
    (hexDecodeExact n s).size = n := by
  rw [ByteArray.size, ← Array.length_toList, hexDecodeExact_toList_length]

theorem methodRelRoTbl_props :
    MethodRelRoTbl.rodataDef.hasRelocs = true ∧
    MethodRelRoTbl.rodataDef.alignOk = true ∧
    MethodRelRoTbl.rodataDef.byteSize = 48 := by
  refine ⟨by decide, by decide, ?_⟩
  simp [MethodRelRoTbl.rodataDef, RodataDef.byteSize, RodataItem.listByteSize,
    RodataItem.byteSize, hexDecodeExact_size]

mutual
  private def tflatHasCallTable {rs : List Ty} : TFlat rs → Bool
    | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k
    | .call _ _ _ k _ | .callInd _ _ _ k => tflatHasCallTable k
    | .callTable _ _ _ _ _ => true
    | .stackalloc _ _ _ b k => tflatHasCallTable b || tflatHasCallTable k
    | .jnz _ t e => tflatHasCallTable t || tflatHasCallTable e
    | .group bs k => tblocksHasCallTable bs || tflatHasCallTable k
    | .jump _ _ | .ret _ | .exit _ _ | .hlt => false

  private def tblocksHasCallTable {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Bool
    | _, .nil => false
    | _, .cons b bs => tflatHasCallTable b || tblocksHasCallTable bs
end

mutual
  private def tflatHasCallInd {rs : List Ty} : TFlat rs → Bool
    | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k
    | .call _ _ _ k _ | .callTable _ _ _ _ k => tflatHasCallInd k
    | .callInd _ _ _ _ => true
    | .stackalloc _ _ _ b k => tflatHasCallInd b || tflatHasCallInd k
    | .jnz _ t e => tflatHasCallInd t || tflatHasCallInd e
    | .group bs k => tblocksHasCallInd bs || tflatHasCallInd k
    | .jump _ _ | .ret _ | .exit _ _ | .hlt => false

  private def tblocksHasCallInd {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Bool
    | _, .nil => false
    | _, .cons b bs => tflatHasCallInd b || tblocksHasCallInd bs
end

private def modNoCallTables (M : Module) : Bool :=
  M.fns.all fun fn => !(tflatHasCallTable (reifyFunc fn.body))

private def modUsesCallInd (M : Module) : Bool :=
  M.fns.any fun fn => tflatHasCallInd (reifyFunc fn.body)

/-! ## 3. Pure C0 Real 8-Byte Function Pointers + `.data.rel.ro` (`c0_decl!`) -/

c0_decl! (wf := true, rodata := true, prune_inline := true) c0fp "
#include <stdint.h>
#include <stddef.h>

typedef uint64_t (*binop_fn)(uint64_t, uint64_t);

struct c0_method_st {
  uint32_t id;
  binop_fn fn;
  const char *name;
};

struct c0_outer_st {
  uint64_t bias;
  const struct c0_method_st *method;
};

static inline uint64_t c0_add_op(uint64_t a, uint64_t b) {
  return a + b;
}

static uint64_t c0_mul_op(uint64_t a, uint64_t b) {
  return a * b;
}

static uint64_t c0_sub_op(uint64_t a, uint64_t b) {
  return a - b;
}

static const struct c0_method_st k_c0_methods[2] = {
  { .id = 11, .fn = &c0_add_op, .name = \"add\" },
  { .id = 22, .fn = c0_mul_op, .name = \"mul\" }
};

static const struct c0_outer_st k_c0_outer = {
  .bias = 100,
  .method = &k_c0_methods[1]
};

uint64_t c0_call_direct_fp(uint64_t sel, uint64_t a, uint64_t b) {
  binop_fn fp = (sel == 0) ? &c0_add_op : ((sel == 1) ? c0_mul_op : c0_sub_op);
  if (fp == NULL) return 0;
  return (*fp)(a, b);
}

uint64_t c0_call_vtable(uint64_t idx, uint64_t a, uint64_t b) {
  const struct c0_method_st *m = &k_c0_methods[idx & 1ULL];
  uint64_t r = m->fn(a, b);
  return r + (uint64_t)m->id + (uint64_t)(uint8_t)m->name[0];
}

uint64_t c0_call_outer(uint64_t a, uint64_t b) {
  const struct c0_method_st *m = k_c0_outer.method;
  return k_c0_outer.bias + m->fn(a, b);
}

uint64_t c0_null_eq_test(uint64_t pick_null) {
  binop_fn fp = pick_null ? NULL : &c0_add_op;
  if (fp != NULL) return fp(20, 22);
  return 999;
}

uint64_t c0_apply_cb(binop_fn cb, uint64_t a, uint64_t b) {
  if (cb == NULL) return 0;
  return cb(a, b);
}
"

theorem c0fp_module_props :
    modNoCallTables c0fp_module = true ∧
    modUsesCallInd c0fp_module = true ∧
    c0fp_module.rodata.any RodataDef.hasRelocs = true ∧
    c0fp_module.rodataWf := by
  refine ⟨by decide, by decide, by decide, Module.rodataWf_of_checkRodataWf (by decide)⟩

/-! ## 4. C++0 Real 8-Byte Function Pointers + `.data.rel.ro` + Lambdas + `function_ref` -/

cpp0_rodata! (wf := true, real_fnptr := true, prune_inline := true) cppfp "
#include <stdint.h>
#include <stddef.h>

using BinOp = uint64_t (*)(uint64_t, uint64_t);

struct cpp_method_st {
  uint32_t id;
  BinOp fn;
  const char *name;
};

struct cpp_outer_st {
  uint64_t bias;
  const cpp_method_st *method;
};

static_assert(sizeof(BinOp) == 8, \"LP64 fnptr size\");
static_assert(sizeof(cpp_method_st) == 24, \"LP64 cpp_method_st size\");
static_assert(offsetof(cpp_method_st, fn) == 8, \"LP64 cpp_method_st.fn\");
static_assert(offsetof(cpp_method_st, name) == 16, \"LP64 cpp_method_st.name\");

static inline uint64_t cpp_add_fn(uint64_t a, uint64_t b) {
  return a + b;
}

static uint64_t cpp_mul_fn(uint64_t a, uint64_t b) {
  return a * b;
}

static const cpp_method_st k_cpp_methods[2] = {
  { .id = 3, .fn = &cpp_add_fn, .name = \"ADD\" },
  { .id = 5, .fn = cpp_mul_fn, .name = \"MUL\" }
};

static const cpp_outer_st k_cpp_outer = {
  .bias = 50,
  .method = &k_cpp_methods[0]
};

extern \"C\" uint64_t cpp_dispatch_vtable(uint64_t idx, uint64_t a, uint64_t b) {
  const cpp_method_st *m = &k_cpp_methods[idx & 1ULL];
  return m->fn(a, b) + static_cast<uint64_t>(m->id) +
    static_cast<uint64_t>(static_cast<uint8_t>(m->name[0]));
}

extern \"C\" uint64_t cpp_dispatch_outer(uint64_t a, uint64_t b) {
  return k_cpp_outer.bias + k_cpp_outer.method->fn(a, b);
}

extern \"C\" uint64_t cpp_lambda_and_fnref(uint64_t a, uint64_t b, uint64_t k) {
  BinOp xor_fp = [](uint64_t x, uint64_t y) -> uint64_t { return x ^ y; };
  uint64_t base = xor_fp(a, b);
  auto scale = [k](uint64_t v) -> uint64_t { return v * k + 1ULL; };
  cpp0::function_ref<uint64_t(uint64_t)> fref(scale);
  if (!fref) return 0;
  return fref(base);
}

extern \"C\" uint64_t cpp_invoke_cb(BinOp cb, uint64_t a, uint64_t b) {
  if (cb == nullptr) return 0;
  return cb(a, b);
}
"

theorem cppfp_module_props :
    modNoCallTables cppfp_module = true ∧
    modUsesCallInd cppfp_module = true ∧
    cppfp_module.rodata.any RodataDef.hasRelocs = true ∧
    cppfp_module.rodataWf :=
  ⟨by decide, by decide, cppfp_rodata_hasRelocs, cppfp_rodata_wf⟩

/-! ## 5. Negative Compile-Time Rejections (checked in Section 8 `#eval`) -/

private def c0LowerRejects (src : String) : Bool :=
  match parseC0 src {} with
  | .error _ => false
  | .ok tu =>
    match lowerTranslationUnit tu (rodataTables := true) with
    | .error _ => true
    | .ok _ => false

private def cpp0Rejects (src : String) (realFnPtr : Bool := true) : Bool :=
  match compileCpp0ToC0 src {} {} (realFnPtr := realFnPtr) with
  | .error _ => true
  | .ok tu =>
    match lowerTranslationUnit tu (rodataTables := true) with
    | .error _ => true
    | .ok _ => false

private def checkNegativeFnPtrRejections : IO Unit := do
  let cases : List (String × Bool) := [
    ("C0 fn-ptr arithmetic", c0LowerRejects "
      #include <stdint.h>
      uint64_t f(uint64_t x) { return x; }
      uint64_t bad(void) { uint64_t (*p)(uint64_t) = &f; return (uint64_t)(p + 1); }
    "),
    ("C0 fn-ptr ordering", c0LowerRejects "
      #include <stdint.h>
      uint64_t f(uint64_t x) { return x; }
      uint64_t bad(void) { uint64_t (*p)(uint64_t) = &f; return p < p ? 1 : 0; }
    "),
    ("C0 write to static const struct", c0LowerRejects "
      #include <stdint.h>
      struct s { uint64_t x; };
      static const struct s k = { 1 };
      void bad(void) { k.x = 2; }
    "),
    ("C0 fn-ptr signature mismatch in static const struct", c0LowerRejects "
      #include <stdint.h>
      struct s { uint64_t (*fn)(uint64_t); };
      uint32_t wrong(uint32_t x) { return x; }
      static const struct s k = { &wrong };
      uint64_t bad(uint64_t x) { return k.fn(x); }
    "),
    ("C++0 fn-ptr ordering", cpp0Rejects "
      #include <stdint.h>
      uint64_t f(uint64_t x) { return x; }
      uint64_t bad() { uint64_t (*p)(uint64_t) = &f; return (p < p) ? 1ULL : 0ULL; }
    " true),
    ("C++0 fn-ptr arithmetic", cpp0Rejects "
      #include <stdint.h>
      uint64_t f(uint64_t x) { return x; }
      uint64_t bad() { uint64_t (*p)(uint64_t) = &f; return (uint64_t)(p + 1); }
    " true)
  ]
  for (lbl, ok) in cases do
    if !ok then
      throw <| IO.userError s!"expected negative rejection failed: {lbl}"

/-! ## 6. IR Constant-Time `LeakEvent.callInd` + `PublicFlow` Check (`<= std3`) -/

-- Simple C0 indirect-call wrapper for kernel CT `LeakEvent.callInd` verification.
c0_decl! (wf := true) ct_ind "
#include <stdint.h>
typedef uint64_t (*unary_fn)(uint64_t);
uint64_t ct_apply_pub(unary_fn cb, uint64_t secret_x) {
  return cb(secret_x);
}
"

private def ctUnarySpec (f : BitVec 64 → BitVec 64) : SpecG LeakTrace [i64] [i64] :=
  fun (x, ()) m tr Q _ => Q (f x, ()) m (tr ++ [.retFn])

/-- Calling `ct_apply_pub(fp, secret_x)` under `Func.wpCtRo` emits the exact public leakage trace
`[.callInd fp, .retFn, .retFn]`, independent of `secret_x`! -/
theorem ct_apply_pub_wpCtRo_leak_indep
    (ro : RoState) (fp secret_x : BitVec 64) (f : BitVec 64 → BitVec 64) (m : Mem 64) :
    let Ψ : CodeSpecEnvG LeakTrace := fun p as bs args m' tr' Q' X' =>
      p = fp ∧
      match as, bs with
      | [.bits 64], [.bits 64] => ctUnarySpec f args m' tr' Q' X'
      | _, _ => False
    Func.wpCtRo .portable ro WpEnvG.empty Ψ ct_apply_pub_body (fp, secret_x, ()) m []
      (fun (r, ()) m' tr => r = f secret_x ∧ m' = m ∧ tr = [.callInd fp, .retFn, .retFn])
      (fun _ _ _ _ _ => False) := by
  dsimp only [Func.wpCtRo, Func.wpGenRo, ct_apply_pub_body, wpGenRo, ObsSem.ctDefault, vals,
    Arg.val]
  refine ⟨fun (r, ()) m' tr => r = f secret_x ∧ m' = m ∧ tr = [.callInd fp, .retFn],
    fun _ _ _ _ _ => False,
    ⟨rfl, rfl, rfl, rfl⟩,
    ?_, fun _ _ _ _ _ h => h⟩
  rintro ⟨r, ⟨⟩⟩ m' tr ⟨rfl, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

/-- `CT.PublicFlow.checkPubTFlat` accepts the inferred public-flow plan on `ct_apply_pub_body`. -/
theorem ct_apply_pub_publicFlow_ok :
    let tf := reifyFunc ct_apply_pub_body
    let plan := inferPublicPlanAux [true, false] [] tf
    checkPubTFlat [true, false] [] tf plan = true := by
  decide

/-! ## 7. 4-Way Differential Parity (`FlatInterpRo` ⇔ `RB64` ⇔ `PrintC` ⇔ `PrintCpp`) -/

private def extCbPc : BitVec 64 := 0xF000_0000_0000_1000#64

private def extBinOpNative : OpenNativeFn :=
  fun as bs args m =>
    match listTyDecEq as [i64, i64], listTyDecEq bs [i64] with
    | isTrue h1, isTrue h2 =>
      let (a, b, ()) : Tup Val [i64, i64] := h1 ▸ args
      some (.ok (h2 ▸ (a * 10#64 + b, ())) m)
    | _, _ => none

private def runFlat3 (M : Module) (fn : Sym) (a b c : BitVec 64) : Option (BitVec 64) :=
  match interpModuleRoFullAuto M 100 fn [i64, i64, i64] [i64] (a, b, c, ()) ∅
      0x1000#64 defaultGuestSp
      (fun p => if p == extCbPc then some extBinOpNative else none) with
  | .ok (r, ()) _ => some r
  | _ => none

private def runFlat2 (M : Module) (fn : Sym) (a b : BitVec 64) : Option (BitVec 64) :=
  match interpModuleRoFullAuto M 100 fn [i64, i64] [i64] (a, b, ()) ∅ with
  | .ok (r, ()) _ => some r
  | _ => none

private def runFlat1 (M : Module) (fn : Sym) (a : BitVec 64) : Option (BitVec 64) :=
  match interpModuleRoFullAuto M 100 fn [i64] [i64] (a, ()) ∅ with
  | .ok (r, ()) _ => some r
  | _ => none

/-- Kernel-checked `FlatInterpRo` direct/null/open-world callback parity (`<= std3`). -/
theorem flat_direct_and_cb_parity :
    runFlat3 c0fp_module "c0_call_direct_fp" 0#64 10#64 32#64 = some 42#64 ∧
    runFlat3 c0fp_module "c0_call_direct_fp" 1#64 6#64 7#64 = some 42#64 ∧
    runFlat3 c0fp_module "c0_call_direct_fp" 2#64 50#64 8#64 = some 42#64 ∧
    runFlat1 c0fp_module "c0_null_eq_test" 0#64 = some 42#64 ∧
    runFlat1 c0fp_module "c0_null_eq_test" 1#64 = some 999#64 ∧
    runFlat3 c0fp_module "c0_apply_cb" extCbPc 4#64 2#64 = some 42#64 ∧
    runFlat3 c0fp_module "c0_apply_cb" 0#64 4#64 2#64 = some 0#64 ∧
    runFlat3 cppfp_module "cpp_invoke_cb" extCbPc 4#64 2#64 = some 42#64 ∧
    runFlat3 cppfp_module "cpp_invoke_cb" 0#64 4#64 2#64 = some 0#64 := by
  decide

private def checkFlatRoParity : IO Unit := do
  let chk (lbl : String) (got : Option (BitVec 64)) (exp : BitVec 64) : IO Unit := do
    if got != some exp then
      throw <| IO.userError s!"FlatInterpRo mismatch on {lbl}: got {repr got}, expected {exp}"
  chk "c0_call_vtable(0)" (runFlat3 c0fp_module "c0_call_vtable" 0#64 10#64 20#64) 138#64
  chk "c0_call_vtable(1)" (runFlat3 c0fp_module "c0_call_vtable" 1#64 3#64 4#64) 143#64
  chk "c0_call_outer" (runFlat2 c0fp_module "c0_call_outer" 6#64 7#64) 142#64
  chk "cpp_dispatch_vtable(0)" (runFlat3 cppfp_module "cpp_dispatch_vtable" 0#64 10#64 20#64) 98#64
  chk "cpp_dispatch_vtable(1)" (runFlat3 cppfp_module "cpp_dispatch_vtable" 1#64 3#64 4#64) 94#64
  chk "cpp_dispatch_outer" (runFlat2 cppfp_module "cpp_dispatch_outer" 10#64 20#64) 80#64
  chk "cpp_lambda_and_fnref" (runFlat3 cppfp_module "cpp_lambda_and_fnref" 12#64 5#64 3#64) 28#64

/-! ## 8. Live Dynamic `CC`/`CXX` ABI Oracle + `PrintC`/`PrintCpp` ASan+UBSan 4-Way Harness -/

private def findTool (envVar : String) (cands : List String) : IO (Option String) := do
  if let some fromEnv ← IO.getEnv envVar then
    let t := fromEnv.trimAscii.toString
    if !t.isEmpty then return some t
  for c in cands do
    let out ← IO.Process.output { cmd := "which", args := #[c] }
    if out.exitCode == 0 then
      return some out.stdout.trimAscii.toString
  return none

private def runCmdChecked (label : String) (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{label} failed (rc={out.exitCode}):\n{out.stderr}\n{out.stdout}"
  return out.stdout

private def abiOracleC : String :=
  bsslMethodStructsSrc ++ "
#ifdef __cplusplus
#define SA(cond, msg) static_assert(cond, msg)
#else
#define SA(cond, msg) _Static_assert(cond, msg)
#endif
SA(sizeof(struct method_st) == 24, \"method_st\");
SA(offsetof(struct method_st, id) == 0, \"method_st.id\");
SA(offsetof(struct method_st, fn) == 8, \"method_st.fn\");
SA(offsetof(struct method_st, name) == 16, \"method_st.name\");
SA(sizeof(struct evp_md_st) == 48, \"evp_md_st\");
SA(offsetof(struct evp_md_st, ctx_size) == 16, \"evp_md_st.ctx_size\");
SA(offsetof(struct evp_md_st, init) == 24, \"evp_md_st.init\");
SA(offsetof(struct evp_md_st, update) == 32, \"evp_md_st.update\");
SA(offsetof(struct evp_md_st, final_md) == 40, \"evp_md_st.final_md\");
SA(sizeof(struct evp_aead_st) == 32, \"evp_aead_st\");
SA(offsetof(struct evp_aead_st, init) == 8, \"evp_aead_st.init\");
SA(offsetof(struct evp_aead_st, seal) == 16, \"evp_aead_st.seal\");
SA(offsetof(struct evp_aead_st, open) == 24, \"evp_aead_st.open\");
SA(sizeof(struct bio_method_st) == 64, \"bio_method_st\");
SA(offsetof(struct bio_method_st, name) == 8, \"bio_method_st.name\");
SA(offsetof(struct bio_method_st, bwrite) == 16, \"bio_method_st.bwrite\");
SA(offsetof(struct bio_method_st, destroy) == 56, \"bio_method_st.destroy\");
SA(sizeof(struct ssl_x509_method_st) == 32, \"ssl_x509_method_st\");
SA(offsetof(struct ssl_x509_method_st, session_clear) == 24, \"ssl_x509_method_st.sc\");
SA(sizeof(struct ssl_private_key_method_st) == 32, \"ssl_private_key_method_st\");
SA(offsetof(struct ssl_private_key_method_st, complete) == 16, \"ssl_pk.complete\");
SA(offsetof(struct ssl_private_key_method_st, flags) == 24, \"ssl_pk.flags\");
int main(void) { return 0; }
"

private def c0DriverMainC : String := "
static uint64_t ext_c_cb(uint64_t a, uint64_t b) {
  return a * 10ULL + b;
}
int main(void) {
  TQBE_C_DIAG_PUSH
  TQBE_C_IGNORE_FNCAST
  uint64_t cb_u64 = tqbe_fnptr_to_u64((void (*)(void))(&ext_c_cb));
  TQBE_C_DIAG_POP
  if (c0_call_direct_fp(0, 10, 32) != 42ULL) return 1;
  if (c0_call_direct_fp(1, 6, 7) != 42ULL) return 2;
  if (c0_call_direct_fp(2, 50, 8) != 42ULL) return 3;
  if (c0_call_vtable(0, 10, 20) != 138ULL) return 4;
  if (c0_call_vtable(1, 3, 4) != 143ULL) return 5;
  if (c0_call_outer(6, 7) != 142ULL) return 6;
  if (c0_null_eq_test(0) != 42ULL) return 7;
  if (c0_null_eq_test(1) != 999ULL) return 8;
  if (c0_apply_cb(cb_u64, 4, 2) != 42ULL) return 9;
  if (c0_apply_cb(0ULL, 4, 2) != 0ULL) return 10;
  return 0;
}
"

private def cppDriverMainC : String := "
static uint64_t ext_c_cb(uint64_t a, uint64_t b) {
  return a * 10ULL + b;
}
int main(void) {
  TQBE_C_DIAG_PUSH
  TQBE_C_IGNORE_FNCAST
  uint64_t cb_u64 = tqbe_fnptr_to_u64((void (*)(void))(&ext_c_cb));
  TQBE_C_DIAG_POP
  if (cpp_dispatch_vtable(0, 10, 20) != 98ULL) return 1;
  if (cpp_dispatch_vtable(1, 3, 4) != 94ULL) return 2;
  if (cpp_dispatch_outer(10, 20) != 80ULL) return 3;
  if (cpp_lambda_and_fnref(12, 5, 3) != 28ULL) return 4;
  if (cpp_invoke_cb(cb_u64, 4, 2) != 42ULL) return 5;
  if (cpp_invoke_cb(0ULL, 4, 2) != 0ULL) return 6;
  return 0;
}
"

private def c0DriverMainCpp : String := "
static ::tqbe::bits<64> ext_cpp_cb(::tqbe::Mem& mem, ::tqbe::bits<64> a, ::tqbe::bits<64> b) {
  (void)mem;
  return ::tqbe::bits<64>(a.data * 10ULL + b.data);
}
int main() {
  ::tqbe::Mem mem;
  TQBE_CPP_DIAG_PUSH
  TQBE_CPP_IGNORE_FNCAST
  ::tqbe::bits<64> cb_u64(::tqbe::fnptr_to_u64(reinterpret_cast<void (*)(void)>(&ext_cpp_cb)));
  TQBE_CPP_DIAG_POP
  if (c0_call_direct_fp(mem, ::tqbe::bits<64>(0), ::tqbe::bits<64>(10),
        ::tqbe::bits<64>(32)).data != 42ULL) return 1;
  if (c0_call_direct_fp(mem, ::tqbe::bits<64>(1), ::tqbe::bits<64>(6),
        ::tqbe::bits<64>(7)).data != 42ULL) return 2;
  if (c0_call_direct_fp(mem, ::tqbe::bits<64>(2), ::tqbe::bits<64>(50),
        ::tqbe::bits<64>(8)).data != 42ULL) return 3;
  if (c0_call_vtable(mem, ::tqbe::bits<64>(0), ::tqbe::bits<64>(10),
        ::tqbe::bits<64>(20)).data != 138ULL) return 4;
  if (c0_call_vtable(mem, ::tqbe::bits<64>(1), ::tqbe::bits<64>(3),
        ::tqbe::bits<64>(4)).data != 143ULL) return 5;
  if (c0_call_outer(mem, ::tqbe::bits<64>(6), ::tqbe::bits<64>(7)).data != 142ULL) return 6;
  if (c0_null_eq_test(mem, ::tqbe::bits<64>(0)).data != 42ULL) return 7;
  if (c0_null_eq_test(mem, ::tqbe::bits<64>(1)).data != 999ULL) return 8;
  if (c0_apply_cb(mem, cb_u64, ::tqbe::bits<64>(4), ::tqbe::bits<64>(2)).data != 42ULL) return 9;
  if (c0_apply_cb(mem, ::tqbe::bits<64>(0), ::tqbe::bits<64>(4),
        ::tqbe::bits<64>(2)).data != 0ULL) return 10;
  return 0;
}
"

private def cppDriverMainCpp : String := "
static ::tqbe::bits<64> ext_cpp_cb(::tqbe::Mem& mem, ::tqbe::bits<64> a, ::tqbe::bits<64> b) {
  (void)mem;
  return ::tqbe::bits<64>(a.data * 10ULL + b.data);
}
int main() {
  ::tqbe::Mem mem;
  TQBE_CPP_DIAG_PUSH
  TQBE_CPP_IGNORE_FNCAST
  ::tqbe::bits<64> cb_u64(::tqbe::fnptr_to_u64(reinterpret_cast<void (*)(void)>(&ext_cpp_cb)));
  TQBE_CPP_DIAG_POP
  if (cpp_dispatch_vtable(mem, ::tqbe::bits<64>(0), ::tqbe::bits<64>(10),
        ::tqbe::bits<64>(20)).data != 98ULL) return 1;
  if (cpp_dispatch_vtable(mem, ::tqbe::bits<64>(1), ::tqbe::bits<64>(3),
        ::tqbe::bits<64>(4)).data != 94ULL) return 2;
  if (cpp_dispatch_outer(mem, ::tqbe::bits<64>(10), ::tqbe::bits<64>(20)).data != 80ULL) return 3;
  if (cpp_lambda_and_fnref(mem, ::tqbe::bits<64>(12), ::tqbe::bits<64>(5),
        ::tqbe::bits<64>(3)).data != 28ULL) return 4;
  if (cpp_invoke_cb(mem, cb_u64, ::tqbe::bits<64>(4), ::tqbe::bits<64>(2)).data != 42ULL) return 5;
  if (cpp_invoke_cb(mem, ::tqbe::bits<64>(0), ::tqbe::bits<64>(4),
        ::tqbe::bits<64>(2)).data != 0ULL) return 6;
  return 0;
}
"

private def checkRB64Parity : IO Unit := do
  let checkOne (M : Module) (fn : Sym) (args : List UInt64) (exp : UInt64) : IO Unit := do
    match execPack64Ro M fn args ByteArray.empty 512 400 with
    | .ok ([r], _) =>
      if r != exp then
        throw <| IO.userError s!"RB64 mismatch on {fn}({args}): got {r}, expected {exp}"
    | .ok (rs, _) =>
      throw <| IO.userError s!"RB64 unexpected return arity on {fn}: {rs}"
    | .error err =>
      throw <| IO.userError s!"RB64 failed on {fn}: {err}"
  checkOne c0fp_module "c0_call_direct_fp" [0, 10, 32] 42
  checkOne c0fp_module "c0_call_direct_fp" [1, 6, 7] 42
  checkOne c0fp_module "c0_call_direct_fp" [2, 50, 8] 42
  checkOne c0fp_module "c0_call_vtable" [0, 10, 20] 138
  checkOne c0fp_module "c0_call_vtable" [1, 3, 4] 143
  checkOne c0fp_module "c0_call_outer" [6, 7] 142
  checkOne c0fp_module "c0_null_eq_test" [0] 42
  checkOne c0fp_module "c0_null_eq_test" [1] 999
  checkOne cppfp_module "cpp_dispatch_vtable" [0, 10, 20] 98
  checkOne cppfp_module "cpp_dispatch_vtable" [1, 3, 4] 94
  checkOne cppfp_module "cpp_dispatch_outer" [10, 20] 80
  checkOne cppfp_module "cpp_lambda_and_fnref" [12, 5, 3] 28

private def runCpp0Flat1 (src fn : String) (x : BitVec 64) : Except String (BitVec 64) := do
  let tu ← Cpp.compileCpp0ToC0 src
  let lmod ← lowerTranslationUnit tu (rodataTables := true)
  let tfs ← lmod.fns.mapM (lFnToTFlatFn ["c0_abort"])
  let m : LeanQbe.T.Module :=
    { fns := tflatFnsToFns tfs, externs := lmod.externs, exits := ["c0_abort"],
      rodata := lmod.rodata }
  match interpModuleRoFullAuto m 200 fn [i64] [i64] (x, ()) ∅ with
  | .ok (r, ()) _ => pure r
  | .ub => throw s!"FlatInterpRo {fn}: ub"
  | .outOfFuel => throw s!"FlatInterpRo {fn}: outOfFuel"
  | .exit f _ _ => throw s!"FlatInterpRo {fn}: exit {f}"

cpp0_rodata! (wf := true) r108P15Mod "
#include <stdint.h>
struct Bytes8 {
  uint32_t a;
  uint32_t b;
};
struct PtrBox {
  const uint64_t * p64;
  const uint32_t * phi;
};
static const uint64_t k_u64_tbl[2] = { 11ULL, 29ULL };
static const Bytes8 k_s = { 0x11223344u, 0x55667788u };
static const PtrBox k_box = {
  &k_u64_tbl[1],
  reinterpret_cast<const uint32_t *>(reinterpret_cast<const uint8_t *>(&k_s) + 4)
};
extern \"C\" uint64_t test_p15(uint64_t x) {
  return *(k_box.p64) + static_cast<uint64_t>(*(k_box.phi)) + x;
}
"

-- W4-P0-4 + R112 P2-1 positive: C++0 cast precedence, parens, typedef pointer casts in RodataElab
cpp0_rodata! (wf := true) w4P04CppMod "
#include <stdint.h>
struct B8W4 { uint32_t a; uint32_t b; };
using U8PtrW4 = const uint8_t *;
struct PtrsW4 {
  const uint8_t *p1;
  const uint32_t *p2;
  const uint32_t *p3;
  U8PtrW4 p4;
};
static const B8W4 k_s4 = { 0x11223344u, 0x55667788u };
static const PtrsW4 k_ptrs4 = {
  (const uint8_t *)&k_s4 + 4,
  ((const uint32_t *)(const uint8_t *)&k_s4) + 1,
  (const uint32_t *)(&k_s4) + 1,
  reinterpret_cast<U8PtrW4>(&k_s4) + 4
};
extern \"C\" uint64_t test_p04_cpp(uint64_t x) {
  return static_cast<uint64_t>(*(k_ptrs4.p1)) +
    static_cast<uint64_t>(*(k_ptrs4.p2)) +
    static_cast<uint64_t>(*(k_ptrs4.p3)) +
    static_cast<uint64_t>(*(k_ptrs4.p4)) + x;
}
"

private def checkR108P1ClosureChecks : IO Unit := do
  let negCases : List (String × Bool) := [
    ("R108 P1-1 C++0 reinterpret_cast<FnPtr2>", cpp0Rejects "
      #include <stdint.h>
      uint32_t callee(uint64_t a, uint64_t b, uint64_t c) { return (uint32_t)(a + b + c); }
      uint32_t bad(void) {
        uint32_t (*fp)(uint64_t) = reinterpret_cast<uint32_t (*)(uint64_t)>(callee);
        return fp(1ULL);
      }"),
    ("R108 P1-2 C0 convertVal mismatched fn-ptr arity", c0LowerRejects "
      #include <stdint.h>
      uint64_t wrong(uint64_t a, uint64_t b) { return a + b; }
      uint64_t bad(void) {
        uint64_t (*fp)(uint64_t) = wrong;
        return fp(1ULL);
      }"),
    ("R108 P1-2 C0 convertVal int-to-fnptr", c0LowerRejects "
      #include <stdint.h>
      uint64_t bad(void) {
        uint64_t (*fp)(uint64_t) = (uint64_t)42ULL;
        return fp(1ULL);
      }"),
    ("R108 P1-3 C0 write through &constStruct alias", c0LowerRejects "
      #include <stdint.h>
      struct S { uint32_t x; };
      static const struct S kRo = { .x = 1u };
      void bad(void) {
        struct S * p = &kRo;
        p->x = 2u;
      }"),
    ("R108 P1-3 C0 write through constTable array decay", c0LowerRejects "
      #include <stdint.h>
      static const uint32_t kArr[2] = { 1u, 2u };
      void bad(void) {
        uint32_t * p = kArr;
        p[0] = 9u;
      }"),
    ("FN-4 realFnPtr := false rejected", cpp0Rejects "
      #include <stdint.h>
      uint64_t f(uint64_t x) { return x; }" false),
    ("R108 P1-6 function_ref id helper return escape", cpp0Rejects "
      #include <stdint.h>
      #include \"cpp0.h\"
      static cpp0::function_ref<uint64_t(uint64_t)> id_ref(
          cpp0::function_ref<uint64_t(uint64_t)> r) {
        return r;
      }
      uint64_t bad(uint64_t k) {
        cpp0::function_ref<uint64_t(uint64_t)> out = id_ref([k](uint64_t x) { return x; });
        {
          uint64_t local_bias = k + 1ULL;
          auto lam = [local_bias](uint64_t x) { return x + local_bias; };
          out = id_ref(lam);
        }
        return out(5ULL);
      }"),
    ("R108 P1-6 function_ref out-param helper escape", cpp0Rejects "
      #include <stdint.h>
      #include \"cpp0.h\"
      struct RefBox { cpp0::function_ref<uint64_t(uint64_t)> cb; };
      static void set_ref(RefBox * out, cpp0::function_ref<uint64_t(uint64_t)> r) {
        out->cb = r;
      }
      uint64_t bad(uint64_t k) {
        RefBox bx = { [](uint64_t x) { return x; } };
        {
          uint64_t local_bias = k + 1ULL;
          auto lam = [local_bias](uint64_t x) { return x + local_bias; };
          set_ref(&bx, lam);
        }
        return bx.cb(5ULL);
      }")
  ]
  for (lbl, ok) in negCases do
    if !ok then
      throw <| IO.userError s!"Expected compile rejection failed: {lbl}"

  -- R108 P1-4: Multi-TU `inline` + `function_ref` + colliding `static const` tables & structs
  let hdr := "
    #include <stdint.h>
    #include \"cpp0.h\"
    using UFn = uint64_t (*)(uint64_t);
    struct Pair { uint64_t a; UFn fn; };
    inline uint64_t apply_ref(cpp0::function_ref<uint64_t(uint64_t)> f, uint64_t x) {
      return f(x);
    }"
  let tu0 := "
    #include \"h.hpp\"
    static uint64_t priv_fn(uint64_t x) { return x + 10ULL; }
    static const UFn k_ops[2] = { priv_fn, priv_fn };
    static const uint64_t k_vals[2] = { 3ULL, 11ULL };
    extern \"C\" uint64_t run_tu0(uint64_t x) {
      auto lam = [x](uint64_t y) { return y + k_vals[0] + k_ops[1](x); };
      return apply_ref(lam, 4ULL);
    }"
  let tu1 := "
    #include \"h.hpp\"
    static uint64_t priv_fn(uint64_t x) { return x * 2ULL; }
    static const UFn k_ops[2] = { priv_fn, priv_fn };
    static const uint64_t k_vals[2] = { 5ULL, 13ULL };
    extern \"C\" uint64_t run_tu1(uint64_t x) {
      auto lam = [x](uint64_t y) { return y + k_vals[0] + k_ops[0](x); };
      return apply_ref(lam, 4ULL);
    }"
  let hdrMap : Std.HashMap String String := ({} : Std.HashMap String String).insert "h.hpp" hdr
  let tuMerged ← match Cpp.compileCpp0MultiToC0 [(tu0, hdrMap), (tu1, hdrMap)] with
    | .ok t => pure t
    | .error e => throw <| IO.userError s!"R108 P1-4 multi-TU compile failed: {e}"
  let lMulti ← match lowerTranslationUnit tuMerged (rodataTables := true) with
    | .ok m => pure m
    | .error e => throw <| IO.userError s!"R108 P1-4 multi-TU C0 lower failed: {e}"
  let tfsMulti ← match lMulti.fns.mapM (lFnToTFlatFn ["c0_abort"]) with
    | .ok tfs => pure tfs
    | .error e => throw <| IO.userError s!"R108 P1-4 multi-TU flat lower failed: {e}"
  let mMulti : LeanQbe.T.Module :=
    { fns := tflatFnsToFns tfsMulti, externs := lMulti.externs, exits := ["c0_abort"],
      rodata := lMulti.rodata }
  match interpModuleRoFullAuto mMulti 200 "run_tu0" [i64] [i64] (7#64, ()) ∅,
        interpModuleRoFullAuto mMulti 200 "run_tu1" [i64] [i64] (7#64, ()) ∅ with
  | .ok (r0, ()) _, .ok (r1, ()) _ =>
    if r0 != 24#64 || r1 != 23#64 then
      throw <| IO.userError s!"R108 P1-4 multi-TU mismatch: got ({r0}, {r1}), expected (24, 23)"
  | _, _ => throw <| IO.userError "R108 P1-4 multi-TU FlatInterpRo failed"

  -- R108 P1-5: C++0 `.constTable` stride & cast pointer arithmetic scaling in `RodataElab`
  match interpModuleRoFullAuto r108P15Mod_module 200 "test_p15" [i64] [i64] (1#64, ()) ∅ with
  | .ok (r, ()) _ =>
    if r != (29#64 + 0x55667788#64 + 1#64) then
      throw <| IO.userError s!"R108 P1-5 stride mismatch: got {r}"
  | _ => throw <| IO.userError "R108 P1-5 FlatInterpRo failed"

  -- R108 P1-7: `flattenFnPtrQualToC0` vs `sroaComponents` on `std::optional<Outer8>`
  let p17Src := "
    #include <stdint.h>
    #include \"cpp0.h\"
    struct Inner4 { uint32_t v; };
    struct Outer8 { Inner4 a; uint16_t b; };
    static uint64_t take_opt(std::optional<Outer8> opt) {
      if (!opt.has_value()) return 100ULL;
      Outer8 val = *opt;
      Outer8 *vp = &val;
      return static_cast<uint64_t>(vp->a.v) + static_cast<uint64_t>(vp->b);
    }
    extern \"C\" uint64_t test_p17(uint64_t x) {
      uint64_t (*fp)(std::optional<Outer8>) = &take_opt;
      Outer8 o = { 0 };
      Outer8 *op = &o;
      op->a.v = static_cast<uint32_t>(x);
      op->b = 12u;
      return fp(std::optional<Outer8>(*op));
    }"
  match runCpp0Flat1 p17Src "test_p17" 30#64 with
  | .ok r =>
    if r != 42#64 then
      throw <| IO.userError s!"R108 P1-7 optional<Outer8> mismatch: got {r}, expected 42"
  | .error e => throw <| IO.userError s!"R108 P1-7 failed: {e}"

private def runC0Flat1 (src fn : String) (x : BitVec 64) : Except String (BitVec 64) := do
  let tu ← parseC0 src {}
  let lmod ← lowerTranslationUnit tu (rodataTables := true)
  let tfs ← lmod.fns.mapM (lFnToTFlatFn ["c0_abort"])
  let m : LeanQbe.T.Module :=
    { fns := tflatFnsToFns tfs, externs := lmod.externs, exits := ["c0_abort"],
      rodata := lmod.rodata }
  match interpModuleRoFullAuto m 200 fn [i64] [i64] (x, ()) ∅ with
  | .ok (r, ()) _ => pure r
  | .ub => throw s!"FlatInterpRo {fn}: ub"
  | .outOfFuel => throw s!"FlatInterpRo {fn}: outOfFuel"
  | .exit f _ _ => throw s!"FlatInterpRo {fn}: exit {f}"

private def checkWave4RegressionChecks : IO Unit := do
  let negCases : List (String × Bool) := [
    -- W4-P0-3: StackAllocPrep self-deep-store (si == di) & indirect deref deep-store UAF
    ("W4-P0-3 paramDeepStore si == di UAF", cpp0Rejects "
      #include <stdint.h>
      struct Node { uint64_t *p; uint64_t *q; };
      static void self_copy_field(Node *n) { n->p = n->q; }
      uint64_t bad(uint64_t x) {
        Node outer = { nullptr, nullptr };
        {
          uint64_t local_y = x + 7ULL;
          outer.q = &local_y;
          self_copy_field(&outer);
        }
        return *(outer.p);
      }"),
    ("W4-P0-3 paramDerefDeepStore si == di UAF", cpp0Rejects "
      #include <stdint.h>
      struct Node { uint64_t *p; uint64_t *q; };
      static void self_deref_copy(Node **pp) { (*pp)->p = (*pp)->q; }
      uint64_t bad(uint64_t x) {
        Node outer = { nullptr, nullptr };
        Node *op = &outer;
        {
          uint64_t local_y = x + 9ULL;
          outer.q = &local_y;
          self_deref_copy(&op);
        }
        return *(outer.p);
      }"),
    ("W4-P0-3 copy_via_pp cross-param deref UAF", cpp0Rejects "
      #include <stdint.h>
      struct Box { uint64_t *p; };
      static void copy_via_pp(Box **dst_pp, Box **src_pp) { (*dst_pp)->p = (*src_pp)->p; }
      uint64_t bad(uint64_t x) {
        Box dst = { nullptr };
        Box *dst_p = &dst;
        {
          uint64_t local_y = x + 1ULL;
          Box src = { &local_y };
          Box *src_p = &src;
          copy_via_pp(&dst_p, &src_p);
        }
        return *(dst.p);
      }"),
    -- W4-P0-4 + R112 P2-1: OOB constant pointer initializers in C0
    ("W4-P0-4 C0 OOB &arr[99] addrOf", c0LowerRejects "
      #include <stdint.h>
      static const uint32_t kArr[2] = { 1u, 2u };
      struct P { const uint32_t *p; };
      static const struct P kP = { .p = &kArr[99] };
      uint64_t bad(void) { return *(kP.p); }"),
    ("W4-P0-4 C0 OOB byte-cast ptr offset", c0LowerRejects "
      #include <stdint.h>
      struct B8 { uint32_t a; uint32_t b; };
      struct P { const uint8_t *p; };
      static const struct B8 k_s = { .a = 1u, .b = 2u };
      static const struct P k_p = { .p = (const uint8_t *)&k_s + 16 };
      uint64_t bad(void) { return *(k_p.p); }"),
    -- W4-P0-5 + R112 P1-1: order-independent C0 .rodata write-protection bypasses
    ("W4-P0-5 C0 if/else join order RO write", c0LowerRejects "
      #include <stdint.h>
      static const uint32_t kArr[2] = { 1u, 2u };
      void bad(uint64_t c, uint32_t *mut_buf) {
        uint32_t *p = mut_buf;
        if (c) { p = mut_buf; } else { p = (uint32_t *)kArr; }
        *p = 7u;
      }"),
    ("W4-P0-5 C0 loop back-edge RO write", c0LowerRejects "
      #include <stdint.h>
      static const uint32_t kArr[2] = { 1u, 2u };
      void bad(uint32_t *mut_buf) {
        uint32_t *p = mut_buf;
        for (uint32_t i = 0u; i < 2u; i++) {
          if (i == 1u) { *p = 7u; }
          p = (uint32_t *)kArr;
        }
      }"),
    ("W4-P0-5 C0 integer round-trip RO write", c0LowerRejects "
      #include <stdint.h>
      static const uint32_t kArr[2] = { 1u, 2u };
      void bad(void) {
        uint32_t *p = (uint32_t *)((uint64_t)kArr + 0ULL);
        *p = 7u;
      }"),
    ("W4-P0-5 C0 stack slot &slot RO write", c0LowerRejects "
      #include <stdint.h>
      static const uint32_t kArr[2] = { 1u, 2u };
      void bad(void) {
        uint32_t *slot = (uint32_t *)kArr;
        uint32_t **pp = &slot;
        **pp = 7u;
      }"),
    ("W4-P0-5 C0 union punning RO write", c0LowerRejects "
      #include <stdint.h>
      static const uint32_t kArr[2] = { 1u, 2u };
      union U { const uint32_t *ro; uint32_t *rw; };
      void bad(void) {
        union U u = { 0 };
        u.ro = kArr;
        *(u.rw) = 7u;
      }"),
    ("W4-P0-5 C0 forward-declared mutator RO write", c0LowerRejects "
      #include <stdint.h>
      static const uint32_t kArr[2] = { 1u, 2u };
      void mut_late(uint32_t *p);
      void bad(void) { mut_late((uint32_t *)kArr); }
      void mut_late(uint32_t *p) { *p = 7u; }"),
    ("W4-P0-5 C0 indirect-call mutator RO write", c0LowerRejects "
      #include <stdint.h>
      static const uint32_t kArr[2] = { 1u, 2u };
      void mut_fn(uint32_t *p) { *p = 7u; }
      void bad(void) {
        void (*fp)(uint32_t *) = mut_fn;
        fp((uint32_t *)kArr);
      }"),
    -- R115 P1-1: `p[i].fld = ...` pointer-indexed struct-field `.rodata` write bypasses
    ("R115 P1-1 C0 forward-decl p[0].x RO write", c0LowerRejects "
      #include <stdint.h>
      struct S { uint32_t x; uint32_t y; };
      static const uint32_t kRaw[2] = { 1u, 2u };
      void mutate(struct S * p);
      uint32_t bad(void) { mutate((struct S *)kRaw); return kRaw[0]; }
      void mutate(struct S * p) { p[0].x = 99u; }"),
    ("R115 P1-1 C0 fn-ptr p[0].x RO write", c0LowerRejects "
      #include <stdint.h>
      struct S { uint32_t x; uint32_t y; };
      static const uint32_t kRaw[2] = { 1u, 2u };
      void mutate(struct S * p) { p[0].x = 99u; }
      uint32_t bad(void) {
        void (*fp)(struct S *) = mutate;
        fp((struct S *)kRaw);
        return kRaw[0];
      }"),
    ("R115 P1-1 C0 if-join p[0].x RO write", c0LowerRejects "
      #include <stdint.h>
      struct S { uint32_t x; uint32_t y; };
      static const uint32_t kRaw[2] = { 1u, 2u };
      uint32_t bad(uint32_t flag) {
        struct S loc = { 0 };
        struct S * p = &loc;
        if (flag) { p = (struct S *)kRaw; }
        p[0].x = 99u;
        return kRaw[0];
      }"),
    -- R115 P1-2: integer-arithmetic `.rodata` cast round-trip bypasses
    ("R115 P1-2 C0 mul * 1ULL round-trip RO write", c0LowerRejects "
      #include <stdint.h>
      static const uint32_t kArr[2] = { 10u, 20u };
      uint32_t bad(void) {
        uint64_t addr = (uint64_t)kArr * 1ULL;
        uint32_t * p = (uint32_t *)addr;
        p[0] = 99u;
        return kArr[0];
      }"),
    ("R115 P1-2 C0 shl << 0ULL round-trip RO write", c0LowerRejects "
      #include <stdint.h>
      static const uint32_t kArr[2] = { 10u, 20u };
      uint32_t bad(void) {
        uint64_t addr = (uint64_t)kArr << 0ULL;
        uint32_t * p = (uint32_t *)addr;
        p[0] = 99u;
        return kArr[0];
      }"),
    ("R115 P1-2 C0 shr >> 0ULL / div / bitnot round-trip RO write", c0LowerRejects "
      #include <stdint.h>
      static const uint32_t kArr[2] = { 10u, 20u };
      uint32_t bad(void) {
        uint64_t addr = ~(~(((uint64_t)kArr / 1ULL) >> 0ULL));
        uint32_t * p = (uint32_t *)addr;
        *p = 99u;
        return kArr[0];
      }"),
    -- R115 P1-3: field address-of `&b.p` and `&arr[0].p` indirect `.rodata` store bypasses
    ("R115 P1-3 C0 &b.p indirect RO store", c0LowerRejects "
      #include <stdint.h>
      struct Box { uint32_t * p; };
      static const uint32_t kArr[2] = { 10u, 20u };
      uint32_t bad(uint32_t flag) {
        struct Box b = { 0 };
        uint32_t loc = 1u;
        b.p = &loc;
        uint32_t ** pp = &b.p;
        if (flag) { *pp = (uint32_t *)kArr; }
        b.p[0] = 99u;
        return kArr[0];
      }"),
    ("R115 P1-3 C0 &arr[0].p indirect RO store", c0LowerRejects "
      #include <stdint.h>
      struct Box { uint32_t * p; };
      static const uint32_t kArr[2] = { 10u, 20u };
      uint32_t bad(uint32_t flag) {
        struct Box arr[2] = { 0 };
        uint32_t loc = 1u;
        arr[0].p = &loc;
        uint32_t ** pp = &arr[0].p;
        if (flag) { *pp = (uint32_t *)kArr; }
        arr[0].p[0] = 99u;
        return kArr[0];
      }")
  ]
  for (lbl, ok) in negCases do
    if !ok then
      throw <| IO.userError s!"Wave 4 expected rejection failed: {lbl}"

  -- W4-P0-2: Multi-TU open-world function_ref stack-escape MUST be rejected
  let escHdr := "
    #include <stdint.h>
    #include \"cpp0.h\"
    struct Holder { uint64_t *p; };
    void run_cb(cpp0::function_ref<void(Holder *, uint64_t *)> cb, Holder *h);"
  let escTu0 := "
    #include \"esc.hpp\"
    static void stash(Holder *h, uint64_t *x) { h->p = x; }
    extern \"C\" uint64_t bad_escape(uint64_t v) {
      Holder h = { nullptr };
      cpp0::function_ref<void(Holder *, uint64_t *)> cb(stash);
      run_cb(cb, &h);
      return *(h.p) + v;
    }"
  let escTu1 := "
    #include \"esc.hpp\"
    void run_cb(cpp0::function_ref<void(Holder *, uint64_t *)> cb, Holder *h) {
      uint64_t local_y = 99ULL;
      cb(h, &local_y);
    }"
  let escHdrMap := ({} : Std.HashMap String String).insert "esc.hpp" escHdr
  if (Cpp.compileCpp0MultiToC0 [(escTu0, escHdrMap), (escTu1, escHdrMap)]).isOk then
    throw <| IO.userError "W4-P0-2 multi-TU function_ref stack escape unexpectedly accepted"

  -- W4-P0-2 + Carbon P1-2: Multi-TU shared non-private function_ref target (0 ODR thunk collision)
  let odrHdr := "
    #include <stdint.h>
    #include \"cpp0.h\"
    inline uint64_t shared_fn(uint64_t x) { return x + 5ULL; }
    inline uint64_t apply_u(cpp0::function_ref<uint64_t(uint64_t)> f, uint64_t x) {
      return f(x);
    }"
  let odrTu0 := "
    #include \"odr.hpp\"
    static const uint64_t k_vals[2] = { 10ULL, 20ULL };
    extern \"C\" uint64_t run_odr0(uint64_t x) {
      cpp0::function_ref<uint64_t(uint64_t)> r(shared_fn);
      return apply_u(r, x) + k_vals[0];
    }"
  let odrTu1 := "
    #include \"odr.hpp\"
    static const uint64_t k_vals[2] = { 30ULL, 40ULL };
    extern \"C\" uint64_t run_odr1(uint64_t x) {
      cpp0::function_ref<uint64_t(uint64_t)> r(shared_fn);
      return apply_u(r, x) + k_vals[1];
    }"
  let odrHdrMap := ({} : Std.HashMap String String).insert "odr.hpp" odrHdr
  let odrMerged ← match Cpp.compileCpp0MultiToC0 [(odrTu0, odrHdrMap), (odrTu1, odrHdrMap)] with
    | .ok t => pure t
    | .error e => throw <| IO.userError s!"W4-P0-2 multi-TU compile failed: {e}"
  let lOdr ← match lowerTranslationUnit odrMerged (rodataTables := true) with
    | .ok m => pure m
    | .error e => throw <| IO.userError s!"W4-P0-2 multi-TU lower failed: {e}"
  let tfsOdr ← match lOdr.fns.mapM (lFnToTFlatFn ["c0_abort"]) with
    | .ok tfs => pure tfs
    | .error e => throw <| IO.userError s!"W4-P0-2 multi-TU flat failed: {e}"
  let mOdr : LeanQbe.T.Module :=
    { fns := tflatFnsToFns tfsOdr, externs := lOdr.externs, exits := ["c0_abort"],
      rodata := lOdr.rodata }
  match interpModuleRoFullAuto mOdr 200 "run_odr0" [i64] [i64] (2#64, ()) ∅,
        interpModuleRoFullAuto mOdr 200 "run_odr1" [i64] [i64] (3#64, ()) ∅ with
  | .ok (r0, ()) _, .ok (r1, ()) _ =>
    if r0 != 17#64 || r1 != 48#64 then
      throw <| IO.userError s!"W4-P0-2 mismatch: got ({r0}, {r1}), expected (17, 48)"
  | _, _ => throw <| IO.userError "W4-P0-2 FlatInterpRo failed"

  -- W4-P1-3: Cross-kind `static const` table vs `static const struct` collision across C0 TUs
  let c0Tu0 ← match parseC0 "
    #include <stdint.h>
    static const uint64_t k_shared[2] = { 10ULL, 20ULL };
    uint64_t get_tbl(uint64_t i) { return k_shared[i & 1ULL]; }" {} with
    | .ok t => pure t
    | .error e => throw <| IO.userError s!"W4-P1-3 tu0 parse failed: {e}"
  let c0Tu1 ← match parseC0 "
    #include <stdint.h>
    struct Pair { uint64_t a; uint64_t b; };
    static const struct Pair k_shared = { .a = 30ULL, .b = 40ULL };
    uint64_t get_st(uint64_t x) { return k_shared.b + x; }" {} with
    | .ok t => pure t
    | .error e => throw <| IO.userError s!"W4-P1-3 tu1 parse failed: {e}"
  let statK : Std.HashSet String := ({} : Std.HashSet String).insert "k_shared"
  let isoCross := Cpp.isolateMultiTuStatics [(c0Tu0, {}), (c0Tu1, {})]
    [statK, statK] [{}, {}] [{}, {}]
  let c0Merged ← match Cpp.mergeC0TranslationUnits (isoCross.map (·.1)) [{}, {}] with
    | .ok t => pure t
    | .error e => throw <| IO.userError s!"W4-P1-3 mergeC0TranslationUnits failed: {e}"
  let lCross ← match lowerTranslationUnit c0Merged (rodataTables := true) with
    | .ok m => pure m
    | .error e => throw <| IO.userError s!"W4-P1-3 lower failed: {e}"
  let tfsCross ← match lCross.fns.mapM (lFnToTFlatFn ["c0_abort"]) with
    | .ok tfs => pure tfs
    | .error e => throw <| IO.userError s!"W4-P1-3 flat failed: {e}"
  let mCross : LeanQbe.T.Module :=
    { fns := tflatFnsToFns tfsCross, externs := lCross.externs, exits := ["c0_abort"],
      rodata := lCross.rodata }
  match interpModuleRoFullAuto mCross 200 "get_tbl" [i64] [i64] (0#64, ()) ∅,
        interpModuleRoFullAuto mCross 200 "get_st" [i64] [i64] (5#64, ()) ∅ with
  | .ok (r0, ()) _, .ok (r1, ()) _ =>
    if r0 != 10#64 || r1 != 45#64 then
      throw <| IO.userError s!"W4-P1-3 cross-kind mismatch: got ({r0}, {r1}), expected (10, 45)"
  | _, _ => throw <| IO.userError "W4-P1-3 FlatInterpRo failed"

  -- W4-P0-4 + R112 P2-1 positive: C++0 cast precedence, parens, typedef pointer casts
  let expP04Cpp : BitVec 64 := 0x88#64 + 0x55667788#64 + 0x55667788#64 + 0x88#64 + 1#64
  match interpModuleRoFullAuto w4P04CppMod_module 200 "test_p04_cpp" [i64] [i64] (1#64, ()) ∅ with
  | .ok (r, ()) _ =>
    if r != expP04Cpp then
      throw <| IO.userError s!"W4-P0-4 C++0 cast stride mismatch: got {r}, expected {expP04Cpp}"
  | _ => throw <| IO.userError "W4-P0-4 C++0 FlatInterpRo failed"

  -- W4-P0-4 + R112 P2-1 positive: C0 field/index stride, chained +/-, commutative delta+ptr
  let p04C0Src := "
    #include <stdint.h>
    struct B8 { uint32_t a; uint32_t b; };
    struct Big { uint32_t hdr; uint8_t bytes[4]; };
    struct Ptrs {
      const uint32_t *p_fld;
      const uint8_t *p_idx;
      const uint32_t *p_chain;
      const uint32_t *p_comm;
    };
    static const struct B8 k_s = { .a = 11u, .b = 29u };
    static const struct Big k_big = { .hdr = 1u, .bytes = { 3u, 5u, 7u, 9u } };
    static const struct Ptrs k_ptrs = {
      .p_fld = &k_s.a + 1,
      .p_idx = &k_big.bytes[0] + 1,
      .p_chain = (const uint32_t *)(((const uint8_t *)&k_s + 8) - 4),
      .p_comm = (const uint32_t *)(4 + (const uint8_t *)&k_s)
    };
    uint64_t test_p04_c0(uint64_t x) {
      return (uint64_t)(*(k_ptrs.p_fld)) + (uint64_t)(*(k_ptrs.p_idx)) +
        (uint64_t)(*(k_ptrs.p_chain)) + (uint64_t)(*(k_ptrs.p_comm)) + x;
    }"
  match runC0Flat1 p04C0Src "test_p04_c0" 2#64 with
  | .ok r =>
    if r != (29#64 + 5#64 + 29#64 + 29#64 + 2#64) then
      throw <| IO.userError s!"W4-P0-4 C0 stride mismatch: got {r}"
  | .error e => throw <| IO.userError s!"W4-P0-4 C0 failed: {e}"

  -- W4-P0-5 positive (no false positive on mixed struct holding RO ptr + writable out ptr)
  -- + W4-P1-1 positive (f64 register-struct subfield bitcast preserves exact IEEE-754 bits)
  let p05PosSrc := "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct OptOut { const uint32_t *ro; uint32_t *out; };
    struct DBox { double d; };
    static struct DBox make_dbox(double v) {
      struct DBox b = { 0 };
      b.d = v;
      return b;
    }
    uint64_t test_p05_p11(uint64_t x) {
      uint32_t mut_val = 0u;
      struct OptOut s = { 0 };
      s.ro = kArr;
      s.out = &mut_val;
      *(s.out) = s.ro[1] + (uint32_t)x;
      struct DBox db = make_dbox(1.5);
      uint64_t ok_d = (db.d == 1.5) ? 100ULL : 0ULL;
      return (uint64_t)mut_val + ok_d;
    }"
  match runC0Flat1 p05PosSrc "test_p05_p11" 5#64 with
  | .ok r =>
    if r != 125#64 then
      throw <| IO.userError s!"W4-P0-5/P1-1 positive mismatch: got {r}, expected 125"
  | .error e => throw <| IO.userError s!"W4-P0-5/P1-1 positive failed: {e}"

  -- R115 P1-1/P1-2/P1-3 positive (no false positives on writable p[0].x, read-only arith, &b.ro)
  let r115PosSrc := "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct S { uint32_t x; uint32_t y; };
    struct Box { const uint32_t *ro; uint32_t *out; };
    void bump_s(struct S * p);
    uint64_t test_r115_pos(uint64_t flag) {
      struct S s_arr[2] = { 0 };
      bump_s(&s_arr[0]);
      uint32_t loc_ro = 1u;
      uint32_t loc_out = 2u;
      struct Box b = { 0 };
      b.ro = &loc_ro;
      b.out = &loc_out;
      const uint32_t ** pp = &b.ro;
      if (flag) { *pp = kArr; }
      uint64_t k_tag = ((uint64_t)kArr * 1ULL) << 0ULL;
      const uint32_t * k_rd = (const uint32_t *)k_tag;
      *(b.out) = b.ro[0] + k_rd[1] + s_arr[0].x;
      return (uint64_t)loc_out;
    }
    void bump_s(struct S * p) { p[0].x = 12u; }"
  match runC0Flat1 r115PosSrc "test_r115_pos" 1#64 with
  | .ok r =>
    if r != 42#64 then
      throw <| IO.userError s!"R115 P1 positive mismatch: got {r}, expected 42"
  | .error e => throw <| IO.userError s!"R115 P1 positive failed: {e}"

private def checkR116RegressionChecks : IO Unit := do
  let negCases : List (String × Bool) := [
    -- R116 P1-1: `*(bp->pp)` and `*((*bp).pp)` indirect pointer-field `.rodata` store bypasses
    ("R116 P1-1 C0 *(bp->pp) RO store", c0LowerRejects "
      #include <stdint.h>
      struct Box { uint32_t ** pp; };
      static const uint32_t kArr[2] = { 10u, 20u };
      uint32_t bad(void) {
        uint32_t loc = 1u;
        uint32_t * p = &loc;
        struct Box b = { 0 };
        b.pp = &p;
        struct Box * bp = &b;
        *(bp->pp) = (uint32_t *)kArr;
        *p = 99u;
        return kArr[0];
      }"),
    ("R116 P1-1 C0 *((*bp).pp) RO store", c0LowerRejects "
      #include <stdint.h>
      struct Box { uint32_t ** pp; };
      static const uint32_t kArr[2] = { 10u, 20u };
      uint32_t bad(void) {
        uint32_t loc = 1u;
        uint32_t * p = &loc;
        struct Box b = { 0 };
        b.pp = &p;
        struct Box * bp = &b;
        *((*bp).pp) = (uint32_t *)kArr;
        *p = 99u;
        return kArr[0];
      }"),
    ("R116 P1-1 C0 param *(bp->pp) RO store", c0LowerRejects "
      #include <stdint.h>
      struct Box { uint32_t ** pp; };
      static const uint32_t kArr[2] = { 10u, 20u };
      void bad(struct Box * bp) {
        *(bp->pp) = (uint32_t *)kArr;
        *(*(bp->pp)) = 99u;
      }"),
    ("R116 P1-1 C0 *(bp->in.pp) nested field RO store", c0LowerRejects "
      #include <stdint.h>
      struct Inner { uint32_t ** pp; };
      struct Outer { struct Inner in; };
      static const uint32_t kArr[2] = { 10u, 20u };
      uint32_t bad(void) {
        uint32_t loc = 1u;
        uint32_t * p = &loc;
        struct Outer o = { 0 };
        o.in.pp = &p;
        struct Outer * bp = &o;
        *(bp->in.pp) = (uint32_t *)kArr;
        *p = 99u;
        return kArr[0];
      }"),
    -- R116 P1-2: `hs[0].pp = &p` and `ps[0] = &p` array/index `.rodata` store bypasses
    ("R116 P1-2 C0 hs[0].pp = &p RO store", c0LowerRejects "
      #include <stdint.h>
      struct Box { uint32_t ** pp; };
      static const uint32_t kArr[2] = { 10u, 20u };
      uint32_t bad(void) {
        uint32_t loc = 1u;
        uint32_t * p = &loc;
        struct Box hs[2] = { 0 };
        hs[0].pp = &p;
        *(hs[0].pp) = (uint32_t *)kArr;
        *p = 99u;
        return kArr[0];
      }"),
    ("R116 P1-2 C0 ps[0] = &p array RO store", c0LowerRejects "
      #include <stdint.h>
      static const uint32_t kArr[2] = { 10u, 20u };
      uint32_t bad(void) {
        uint32_t loc = 1u;
        uint32_t * p = &loc;
        uint32_t ** ps[2] = { 0 };
        ps[0] = &p;
        *(ps[0]) = (uint32_t *)kArr;
        *p = 99u;
        return kArr[0];
      }"),
    ("R116 P1-2 C0 ps[0] = &p ptr-to-ptr RO store", c0LowerRejects "
      #include <stdint.h>
      static const uint32_t kArr[2] = { 10u, 20u };
      uint32_t bad(void) {
        uint32_t loc = 1u;
        uint32_t * p = &loc;
        uint32_t ** slot = 0;
        uint32_t *** ps = &slot;
        ps[0] = &p;
        *(ps[0]) = (uint32_t *)kArr;
        *p = 99u;
        return kArr[0];
      }"),
    -- R116 P1-3: C0 intrinsic `.rodata` taint round-trip bypasses
    ("R116 P1-3 C0 c0_rotl64 RO write", c0LowerRejects "
      #include <stdint.h>
      #include \"c0.h\"
      static const uint32_t kArr[2] = { 10u, 20u };
      uint32_t bad(void) {
        uint64_t addr = c0_rotl64((uint64_t)kArr, 0ULL);
        uint32_t * p = (uint32_t *)addr;
        *p = 99u;
        return kArr[0];
      }"),
    ("R116 P1-3 C0 c0_f64_to_bits(c0_bits_to_f64) RO write", c0LowerRejects "
      #include <stdint.h>
      #include \"c0.h\"
      static const uint32_t kArr[2] = { 10u, 20u };
      uint32_t bad(void) {
        uint64_t addr = c0_f64_to_bits(c0_bits_to_f64((uint64_t)kArr));
        uint32_t * p = (uint32_t *)addr;
        *p = 99u;
        return kArr[0];
      }"),
    ("R116 P1-3 C0 c0_addc64 RO write", c0LowerRejects "
      #include <stdint.h>
      #include \"c0.h\"
      static const uint32_t kArr[2] = { 10u, 20u };
      uint32_t bad(void) {
        uint64_t lo = 0ULL;
        bool co = false;
        C0_TIE2(lo, co, c0_addc64((uint64_t)kArr, 0ULL, false));
        uint32_t * p = (uint32_t *)lo;
        *p = 99u;
        return kArr[0];
      }"),
    ("R116 P1-3 C0 c0_umul128 RO write", c0LowerRejects "
      #include <stdint.h>
      #include \"c0.h\"
      static const uint32_t kArr[2] = { 10u, 20u };
      uint32_t bad(void) {
        uint64_t lo = 0ULL;
        uint64_t hi = 0ULL;
        C0_TIE2(lo, hi, c0_umul128((uint64_t)kArr, 1ULL));
        uint32_t * p = (uint32_t *)lo;
        *p = 99u;
        return kArr[0];
      }"),
    ("R116 P1-3 C0 param c0_rotl64 RO write", c0LowerRejects "
      #include <stdint.h>
      #include \"c0.h\"
      static const uint32_t kArr[2] = { 10u, 20u };
      void mut_rot(uint32_t * p);
      uint32_t bad(void) { mut_rot((uint32_t *)kArr); return kArr[0]; }
      void mut_rot(uint32_t * p) {
        uint32_t * q = (uint32_t *)c0_rotl64((uint64_t)p, 0ULL);
        *q = 99u;
      }"),
    ("R116/P2-3 C0 c0_v4f64_storeu direct RO dest", c0LowerRejects "
      #include <stdint.h>
      #include \"c0.h\"
      static const double kDoubles[4] = { 1.0, 2.0, 3.0, 4.0 };
      void bad(void) {
        c0_v4f64_storeu((double *)kDoubles, c0_v4f64_zero());
      }"),
    ("R116/P2-3 C0 c0_v8f64_storeu direct RO dest", c0LowerRejects "
      #include <stdint.h>
      #include \"c0.h\"
      static const double kDoubles[8] = { 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0 };
      void bad(void) {
        c0_v8f64_storeu((double *)kDoubles, c0_v8f64_zero());
      }")
  ]
  for (lbl, ok) in negCases do
    if !ok then
      throw <| IO.userError s!"R116 expected rejection failed: {lbl}"

  -- R116 P1-1/P1-2/P1-3 positive (no false positives on writable pp, hs[0].pp, ps[0], intrinsics)
  let r116PosSrc := "
    #include <stdint.h>
    #include \"c0.h\"
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { const uint32_t * ro; uint32_t ** pp; };
    static uint64_t write_via_bp(struct Box * bp, uint32_t * mut_b) {
      bp->ro = kArr;
      *(bp->pp) = mut_b;
      **(bp->pp) = 12u;
      return (uint64_t)(bp->ro[0]) + (uint64_t)(**(bp->pp));
    }
    uint64_t test_r116_pos(uint64_t x) {
      uint32_t mut_a = 1u;
      uint32_t mut_b = 2u;
      uint32_t * p = &mut_a;
      struct Box b = { 0 };
      b.pp = &p;
      uint64_t v1 = write_via_bp(&b, &mut_b);
      struct Box hs[2] = { 0 };
      hs[0].pp = &p;
      *(hs[0].pp) = &mut_a;
      *p = 14u;
      uint32_t * ps[2] = { 0 };
      ps[0] = &mut_a;
      uint32_t * q = (uint32_t *)c0_rotl64((uint64_t)ps[0], 0ULL);
      *q = *q + 3u;
      uint64_t bits = c0_f64_to_bits(c0_bits_to_f64(x + 3ULL));
      uint64_t lo = 0ULL;
      uint64_t hi = 0ULL;
      C0_TIE2(lo, hi, c0_umul128(bits, 2ULL));
      return v1 + (uint64_t)mut_a + lo + hi;
    }"
  match runC0Flat1 r116PosSrc "test_r116_pos" 4#64 with
  | .ok r =>
    if r != 53#64 then
      throw <| IO.userError s!"R116 P1 positive mismatch: got {r}, expected 53"
  | .error e => throw <| IO.userError s!"R116 P1 positive failed: {e}"

private def r118NegCases1 : List (String × Bool) := [
  -- R118 P1-1: reading a field of a `.rodata`-tainted struct local (`h.p`)
  ("R118 P1-1 C0 8B tainted struct local field h.p", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Holder { const uint32_t * p; };
    static const struct Holder kH = { kArr };
    uint32_t bad(void) {
      struct Holder h = kH;
      uint32_t * q = (uint32_t *)h.p;
      *q = 99u;
      return kArr[0];
    }"),
  ("R118 P1-1 C0 16B tainted struct local field h.p", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Holder16 { const uint32_t * p; uint64_t tag; };
    static const struct Holder16 kH16 = { kArr, 1ULL };
    uint32_t bad(void) {
      struct Holder16 h = kH16;
      uint32_t * q = (uint32_t *)h.p;
      *q = 99u;
      return kArr[0];
    }"),
  -- R118 P1-2: whole-struct copy / pass / return / ternary dropping per-field taint
  ("R118 P1-2 C0 struct copy b2 = b1", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint32_t * p; uint32_t * out; };
    uint32_t bad(void) {
      uint32_t loc = 1u;
      struct Box b1 = { 0 };
      b1.p = (uint32_t *)kArr;
      b1.out = &loc;
      struct Box b2 = b1;
      *(b2.p) = 99u;
      return kArr[0];
    }"),
  ("R118 P1-2 C0 struct *bp copy & ternary", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint32_t * p; uint32_t * out; };
    uint32_t bad(uint32_t flag) {
      uint32_t loc = 1u;
      struct Box b0 = { 0 };
      b0.p = &loc;
      b0.out = &loc;
      struct Box b1 = { 0 };
      b1.p = (uint32_t *)kArr;
      b1.out = &loc;
      struct Box * bp = &b1;
      struct Box b2 = flag ? *bp : b0;
      *(b2.p) = 99u;
      return kArr[0];
    }"),
  ("R118 P1-2 C0 struct pass-by-value & return passthrough", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint32_t * p; uint32_t * out; };
    static struct Box id_box(struct Box x) { return x; }
    static void mut_box(struct Box x) { *(x.p) = 99u; }
    uint32_t bad(void) {
      uint32_t loc = 1u;
      struct Box b1 = { 0 };
      b1.p = (uint32_t *)kArr;
      b1.out = &loc;
      mut_box(id_box(b1));
      return kArr[0];
    }"),
  -- R118 P1-3: nested unions in structs & union pointer params
  ("R118 P1-3 C0 nested union s.u.ro / s.u.rw", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    union U { const uint32_t * ro; uint32_t * rw; };
    struct S { uint64_t tag; union U u; };
    uint32_t bad(void) {
      struct S s = { 0 };
      s.u.ro = kArr;
      *(s.u.rw) = 99u;
      return kArr[0];
    }"),
  ("R118 P1-3 C0 union pointer param up->ro / up->rw", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    union U { const uint32_t * ro; uint32_t * rw; };
    void bad(union U * up) {
      up->ro = kArr;
      *(up->rw) = 99u;
    }"),
  ("R118 P1-3 C0 nested union ptr sp->u.ro / sp->u.rw", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    union U { const uint32_t * ro; uint32_t * rw; };
    struct S { uint64_t tag; union U u; };
    void bad(struct S * sp) {
      sp->u.ro = kArr;
      *(sp->u.rw) = 99u;
    }"),
  -- R118 P1-4: `call_table` invocations bypassing RoWritePass & Lower
  ("R118 P1-4 C0 call_table mutating arg RO write", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    static uint32_t mut_t(uint32_t * p) { *p = 99u; return 1u; }
    static uint32_t rd_t(uint32_t * p) { return p[0]; }
    call_table tbl : (uint32_t *) -> uint32_t = { mut_t, rd_t };
    uint32_t bad(uint32_t idx) {
      return tbl[idx & 1u]((uint32_t *)kArr);
    }"),
  ("R118 P1-4 C0 call_table returning RO ptr", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    static const uint32_t * ret_ro_t(uint32_t x) { return kArr + (x & 1u); }
    call_table rtbl : (uint32_t) -> const uint32_t * = { ret_ro_t };
    uint32_t bad(uint32_t idx) {
      uint32_t * p = (uint32_t *)rtbl[0u](idx);
      *p = 99u;
      return kArr[0];
    }"),
  -- R118 P1-5: calling `static const` fn ptr by bare name `k_fp(...)`
  ("R118 P1-5 C0 static const fn ptr mutating call", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    static void mut_fn(uint32_t * p) { *p = 99u; }
    typedef void (*MutFn)(uint32_t *);
    static const MutFn k_fp = mut_fn;
    uint32_t bad(void) {
      k_fp((uint32_t *)kArr);
      return kArr[0];
    }"),
  ("R118 P1-5 C0 static const fn ptr returning RO ptr", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    static const uint32_t * get_ro(void) { return kArr; }
    typedef const uint32_t * (*GetRoFn)(void);
    static const GetRoFn k_get_ro = get_ro;
    uint32_t bad(void) {
      uint32_t * p = (uint32_t *)k_get_ro();
      *p = 99u;
      return kArr[0];
    }")
]

private def r118NegCases2 : List (String × Bool) := [
  -- R118 P1-6: `c0_v4f64_storeu` / `c0_v8f64_storeu` stack buffer taint drop
  ("R118 P1-6 C0 c0_v4f64_storeu stack taint", c0LowerRejects "
    #include <stdint.h>
    #include \"c0.h\"
    static const uint32_t kArr[2] = { 10u, 20u };
    uint32_t bad(void) {
      double buf[4] = { 0 };
      v4f64 v = c0_v4f64_splat(c0_bits_to_f64((uint64_t)kArr));
      c0_v4f64_storeu(buf, v);
      uint32_t * p = (uint32_t *)c0_f64_to_bits(buf[0]);
      *p = 99u;
      return kArr[0];
    }"),
  ("R118 P1-6 C0 c0_v8f64_storeu + loadu stack taint", c0LowerRejects "
    #include <stdint.h>
    #include \"c0.h\"
    static const uint32_t kArr[2] = { 10u, 20u };
    uint32_t bad(void) {
      double buf[8] = { 0 };
      v8f64 v = c0_v8f64_splat(c0_bits_to_f64((uint64_t)kArr));
      c0_v8f64_storeu(buf, v);
      v8f64 w = c0_v8f64_loadu(buf);
      uint32_t * p = (uint32_t *)c0_f64_to_bits(c0_v8f64_hsum(w));
      *p = 99u;
      return kArr[0];
    }"),
  ("R118 P1-6 C0 c0_v4f64_storeu passed to helper", c0LowerRejects "
    #include <stdint.h>
    #include \"c0.h\"
    static const uint32_t kArr[2] = { 10u, 20u };
    static void write_buf0(double * p) {
      uint32_t * q = (uint32_t *)c0_f64_to_bits(p[0]);
      *q = 99u;
    }
    uint32_t bad(void) {
      double buf[4] = { 0 };
      c0_v4f64_storeu(buf, c0_v4f64_splat(c0_bits_to_f64((uint64_t)kArr)));
      write_buf0(buf);
      return kArr[0];
    }"),
  -- R118 P1-7: calls inside LVal
  ("R118 P1-7 C0 indirect call in LVal deref", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    static uint32_t * mut_and_ret(uint32_t * ro, uint32_t * out) { *ro = 1u; return out; }
    uint32_t bad(void) {
      uint32_t loc = 0u;
      uint32_t * (*fp)(uint32_t *, uint32_t *) = mut_and_ret;
      *(fp((uint32_t *)kArr, &loc)) = 2u;
      return kArr[0];
    }"),
  ("R118 P1-7 C0 direct call in LVal index incDec", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    static uint32_t * mut_and_ret(uint32_t * ro, uint32_t * out) { *ro = 1u; return out; }
    uint32_t bad(void) {
      uint32_t loc = 0u;
      (mut_and_ret((uint32_t *)kArr, &loc))[0]++;
      return kArr[0];
    }"),
  -- R118 P1-8: unary `+`/`-`/`~` on `&p`
  ("R118 P1-8 C0 unary pos on &p", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    uint32_t bad(void) {
      uint32_t loc = 1u;
      uint32_t * p = &loc;
      uint32_t ** pp = (uint32_t **)(+(uint64_t)&p);
      *pp = (uint32_t *)kArr;
      *p = 99u;
      return kArr[0];
    }"),
  ("R118 P1-8 C0 double unary bitnot on &p", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    uint32_t bad(void) {
      uint32_t loc = 1u;
      uint32_t * p = &loc;
      uint32_t ** pp = (uint32_t **)(~(~(uint64_t)&p));
      *pp = (uint32_t *)kArr;
      *p = 99u;
      return kArr[0];
    }"),
  -- R118 P1-9: interprocedural out-param `.rodata` stores & passthroughs
  ("R118 P1-9 C0 out-param set_ro(&p)", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    static void set_ro(uint32_t ** q) { *q = (uint32_t *)kArr; }
    uint32_t bad(void) {
      uint32_t loc = 1u;
      uint32_t * p = &loc;
      set_ro(&p);
      *p = 99u;
      return kArr[0];
    }"),
  ("R118 P1-9 C0 passthrough id_ptr(kArr)", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    static uint32_t * id_ptr(uint32_t * x) { return x; }
    uint32_t bad(void) {
      uint32_t * q = id_ptr((uint32_t *)kArr);
      *q = 99u;
      return kArr[0];
    }"),
  ("R118 P1-9 C0 passthrough id_pp(&p)", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    static uint32_t ** id_pp(uint32_t ** pp) { return pp; }
    uint32_t bad(void) {
      uint32_t loc = 1u;
      uint32_t * p = &loc;
      *(id_pp(&p)) = (uint32_t *)kArr;
      *p = 99u;
      return kArr[0];
    }"),
  ("R118 P1-9 C0 mutate via id_ptr(param)", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    static uint32_t * id_ptr(uint32_t * x) { return x; }
    static void mut_via_id(uint32_t * p) {
      uint32_t * q = id_ptr(p);
      *q = 99u;
    }
    uint32_t bad(void) {
      mut_via_id((uint32_t *)kArr);
      return kArr[0];
    }"),
  -- R118 P1-10: integer-typed pointer-to-pointer params/derefs
  ("R118 P1-10 C0 uint64_t addr_of_p out-param", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    static void set_u64(uint64_t addr_of_p) {
      *(uint32_t **)addr_of_p = (uint32_t *)kArr;
    }
    uint32_t bad(void) {
      uint32_t loc = 1u;
      uint32_t * p = &loc;
      set_u64((uint64_t)&p);
      *p = 99u;
      return kArr[0];
    }"),
  ("R118 P1-10 C0 uint64_t * up out-param", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    static void set_u64p(uint64_t * up) { *up = (uint64_t)kArr; }
    uint32_t bad(void) {
      uint64_t slot = 0ULL;
      set_u64p(&slot);
      uint32_t * q = (uint32_t *)slot;
      *q = 99u;
      return kArr[0];
    }"),
  ("R118 P1-10 C0 uint64_t * up double deref", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    void bad(uint64_t * up) {
      *(uint32_t **)(*up) = (uint32_t *)kArr;
      uint32_t * q = *(uint32_t **)(*up);
      *q = 99u;
    }")
]

private def checkR118RegressionChecks : IO Unit := do
  for (lbl, ok) in r118NegCases1 ++ r118NegCases2 do
    if !ok then
      throw <| IO.userError s!"R118 expected rejection failed: {lbl}"

  -- R118 positive lowering acceptance for call_table + v4f64 overwrite on writable stack buffer
  let r118AcceptSrc := "
    #include <stdint.h>
    #include \"c0.h\"
    static const uint32_t kArr[2] = { 10u, 20u };
    static uint64_t tbl_rd0(const uint32_t * p) { return (uint64_t)p[0]; }
    static uint64_t tbl_rd1(const uint32_t * p) { return (uint64_t)p[1]; }
    call_table ro_tbl : (const uint32_t *) -> uint64_t = { tbl_rd0, tbl_rd1 };
    uint64_t ok_vec_and_tbl(uint32_t idx) {
      double buf[4] = { 0 };
      c0_v4f64_storeu(buf, c0_v4f64_splat(c0_bits_to_f64((uint64_t)kArr)));
      c0_v4f64_storeu(buf, c0_v4f64_splat(1.0));
      buf[0] = 3.0;
      return ro_tbl[idx & 1u](kArr) + ((buf[0] == 3.0) ? 1ULL : 0ULL);
    }"
  match parseC0 r118AcceptSrc {} with
  | .error e => throw <| IO.userError s!"R118 positive parse failed: {e}"
  | .ok tu =>
    match lowerTranslationUnit tu (rodataTables := true) with
    | .error e => throw <| IO.userError s!"R118 positive lower failed: {e}"
    | .ok _ => pure ()

  -- R118 positive execution (zero false positives on mixed struct copies, ternary, passthroughs)
  let r118PosSrc := "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { const uint32_t * ro; uint32_t * out; };
    static struct Box id_box(struct Box x) { return x; }
    static void mut_box_out(struct Box x, uint32_t v) { *(x.out) = v; }
    static uint32_t * id_ptr(uint32_t * p) { return p; }
    static uint32_t ** id_pp(uint32_t ** pp) { return pp; }
    static uint32_t bump_ret(uint32_t * dst, uint32_t v) { *dst = v; return *dst; }
    static uint32_t (*const k_bump)(uint32_t *, uint32_t) = bump_ret;
    static void set_u64(uint64_t addr_of_p, uint32_t * val) {
      *(uint32_t **)addr_of_p = val;
    }
    uint64_t test_r118_pos(uint64_t flag) {
      uint32_t a = 1u;
      uint32_t b_val = 2u;
      struct Box b0 = { 0 };
      b0.ro = kArr;
      b0.out = &a;
      struct Box b1 = { 0 };
      b1.ro = kArr;
      b1.out = &b_val;
      struct Box b2 = id_box(flag ? b1 : b0);
      mut_box_out(b2, 7u);
      uint32_t * p = id_ptr(&a);
      *(id_pp(&p)) = &a;
      *p = 5u;
      uint32_t bv = k_bump(&a, *p + 3u);
      uint32_t * q = 0;
      set_u64((uint64_t)&q, &a);
      *q = *q + 2u;
      return (uint64_t)b_val + (uint64_t)a + (uint64_t)bv + (uint64_t)(b2.ro[1]);
    }"
  match runC0Flat1 r118PosSrc "test_r118_pos" 1#64 with
  | .ok r =>
    if r != 45#64 then
      throw <| IO.userError s!"R118 P1 positive mismatch: got {r}, expected 45"
  | .error e => throw <| IO.userError s!"R118 P1 positive failed: {e}"

private def r119NegCases : List (String × Bool) := [
  ("R119 P1 C0 ((uint64_t)&b + 0ULL) struct ptr punning", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint32_t * p; uint32_t * out; };
    uint32_t bad(void) {
      uint32_t loc = 1u;
      struct Box b = { 0 };
      b.p = (uint32_t *)kArr;
      b.out = &loc;
      uint32_t ** pp = (uint32_t **)((uint64_t)&b + 0ULL);
      uint32_t * q = *pp;
      *q = 99u;
      return kArr[0];
    }"),
  ("R119 P1 C0 ((uint64_t)&b - 0ULL) struct ptr punning", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint32_t * p; uint32_t * out; };
    uint32_t bad(void) {
      uint32_t loc = 1u;
      struct Box b = { 0 };
      b.p = (uint32_t *)kArr;
      b.out = &loc;
      uint32_t ** pp = (uint32_t **)((uint64_t)&b - 0ULL);
      uint32_t * q = *pp;
      *q = 99u;
      return kArr[0];
    }"),
  ("R119 P1 C0 ((uint64_t)&b | 0ULL) struct ptr punning", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint32_t * p; uint32_t * out; };
    uint32_t bad(void) {
      uint32_t loc = 1u;
      struct Box b = { 0 };
      b.p = (uint32_t *)kArr;
      b.out = &loc;
      uint32_t ** pp = (uint32_t **)((uint64_t)&b | 0ULL);
      uint32_t * q = *pp;
      *q = 99u;
      return kArr[0];
    }"),
  ("R119 P1 C0 ((uint64_t)&b << 0) struct ptr punning", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint32_t * p; uint32_t * out; };
    uint32_t bad(void) {
      uint32_t loc = 1u;
      struct Box b = { 0 };
      b.p = (uint32_t *)kArr;
      b.out = &loc;
      uint32_t ** pp = (uint32_t **)((uint64_t)&b << 0);
      uint32_t * q = *pp;
      *q = 99u;
      return kArr[0];
    }"),
  ("R119 P1 C0 ((uint64_t)&b >> 0) struct ptr punning", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint32_t * p; uint32_t * out; };
    uint32_t bad(void) {
      uint32_t loc = 1u;
      struct Box b = { 0 };
      b.p = (uint32_t *)kArr;
      b.out = &loc;
      uint32_t ** pp = (uint32_t **)((uint64_t)&b >> 0);
      uint32_t * q = *pp;
      *q = 99u;
      return kArr[0];
    }"),
  ("R119 P1 C0 ((uint64_t)&b + off) dynamic struct ptr punning", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint32_t * p; uint32_t * out; };
    uint32_t bad(uint64_t off) {
      uint32_t loc = 1u;
      struct Box b = { 0 };
      b.p = (uint32_t *)kArr;
      b.out = &loc;
      uint32_t ** pp = (uint32_t **)((uint64_t)&b + off);
      uint32_t * q = *pp;
      *q = 99u;
      return kArr[0];
    }"),
  ("R119 P1 C0 ((uint64_t)&b + 0ULL) pp[0] indexed deref", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint32_t * p; uint32_t * out; };
    uint32_t bad(void) {
      uint32_t loc = 1u;
      struct Box b = { 0 };
      b.p = (uint32_t *)kArr;
      b.out = &loc;
      uint32_t ** pp = (uint32_t **)((uint64_t)&b + 0ULL);
      uint32_t * q = pp[0];
      *q = 99u;
      return kArr[0];
    }"),
  ("R119 P1 C0 ((uint64_t)&box + 0ULL) nested ptr-to-ptr subfield", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct PtrBox { uint32_t ** pp; uint32_t * out; };
    uint32_t bad(void) {
      uint32_t loc = 1u;
      uint32_t * p = (uint32_t *)kArr;
      struct PtrBox box = { 0 };
      box.pp = &p;
      box.out = &loc;
      uint32_t *** ppp = (uint32_t ***)((uint64_t)&box + 0ULL);
      uint32_t ** q = *ppp;
      **q = 99u;
      return kArr[0];
    }"),
  ("R119 P1 C0 ((uint64_t)&b + 0ULL) helper derefMut", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint32_t * p; uint32_t * out; };
    static void mut_pp(uint32_t ** pp) {
      uint32_t * q = *pp;
      *q = 99u;
    }
    uint32_t bad(void) {
      uint32_t loc = 1u;
      struct Box b = { 0 };
      b.p = (uint32_t *)kArr;
      b.out = &loc;
      mut_pp((uint32_t **)((uint64_t)&b + 0ULL));
      return kArr[0];
    }")
]

private def checkR119RegressionChecks : IO Unit := do
  for (lbl, ok) in r119NegCases do
    if !ok then
      throw <| IO.userError s!"R119 expected rejection failed: {lbl}"
  -- R119 P1 positive: sibling non-.rodata field writes must still lower and execute cleanly
  let r119PosSrc := "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint32_t * p; uint32_t * out; };
    uint64_t test_r119_pos(uint64_t x) {
      uint32_t loc = 1u;
      struct Box b = { 0 };
      b.p = (uint32_t *)kArr;
      b.out = &loc;
      *b.out = 2u;
      struct Box * bp = &b;
      *((*bp).out) = *((*bp).out) + 3u;
      struct Box b2 = *bp;
      *(b2.out) = *(b2.out) + (uint32_t)x;
      return (uint64_t)loc + (uint64_t)(b.p[0]);
    }"
  match runC0Flat1 r119PosSrc "test_r119_pos" 4#64 with
  | .ok r =>
    if r != 19#64 then
      throw <| IO.userError s!"R119 P1 positive mismatch: got {r}, expected 19"
  | .error e => throw <| IO.userError s!"R119 P1 positive failed: {e}"

private def r120NegCases : List (String × Bool) := [
  ("R120 P1-1 Variant 1 C0 parametric 8B struct return RO write", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box8 { uint32_t * a; };
    static struct Box8 make_box8(uint32_t * x) {
      struct Box8 b = { 0 };
      b.a = x;
      return b;
    }
    uint32_t bad(void) {
      struct Box8 r1 = make_box8((uint32_t *)kArr);
      *(r1.a) = 99u;
      return kArr[0];
    }"),
  ("R120 P1-1 Variant 1 C0 parametric 16B struct return RO write", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box16 { uint32_t * a; uint32_t * out; };
    static struct Box16 make_box16(uint32_t * x, uint32_t * y) {
      struct Box16 b = { 0 };
      b.a = x;
      b.out = y;
      return b;
    }
    uint32_t bad(void) {
      uint32_t loc = 1u;
      struct Box16 r1 = make_box16((uint32_t *)kArr, &loc);
      *(r1.a) = 99u;
      return kArr[0];
    }"),
  ("R120 P1-1 Variant 1b C0 direct call field deref RO write", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box16 { uint32_t * a; uint32_t * out; };
    static struct Box16 make_box16(uint32_t * x, uint32_t * y) {
      struct Box16 b = { 0 };
      b.a = x;
      b.out = y;
      return b;
    }
    uint32_t bad(void) {
      uint32_t loc = 1u;
      *(make_box16((uint32_t *)kArr, &loc).a) = 99u;
      return kArr[0];
    }"),
  ("R120 P1-1 Variant 2 C0 forward-declared 8B struct return RO write", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box8 { uint32_t * a; };
    struct Box8 get_ro_box8(void);
    uint32_t bad(void) {
      struct Box8 r1 = get_ro_box8();
      *(r1.a) = 99u;
      return kArr[0];
    }
    struct Box8 get_ro_box8(void) {
      struct Box8 b = { 0 };
      b.a = (uint32_t *)kArr;
      return b;
    }"),
  ("R120 P1-1 Variant 2 C0 forward-declared 16B struct return RO write", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box16 { uint32_t * a; uint32_t * out; };
    struct Box16 get_ro_box16(uint32_t * y);
    uint32_t bad(void) {
      uint32_t loc = 1u;
      struct Box16 r1 = get_ro_box16(&loc);
      *(r1.a) = 99u;
      return kArr[0];
    }
    struct Box16 get_ro_box16(uint32_t * y) {
      struct Box16 b = { 0 };
      b.a = (uint32_t *)kArr;
      b.out = y;
      return b;
    }"),
  ("R120 P1-1 Variant 3 C0 out-param 8B struct store RO write", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box8 { uint32_t * a; };
    static void write_ro_box8(struct Box8 * out) {
      struct Box8 b = { 0 };
      b.a = (uint32_t *)kArr;
      *out = b;
    }
    uint32_t bad(void) {
      struct Box8 r2 = { 0 };
      write_ro_box8(&r2);
      *(r2.a) = 88u;
      return kArr[0];
    }"),
  ("R120 P1-1 Variant 3 C0 out-param 16B struct store RO write", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box16 { uint32_t * a; uint32_t * out; };
    static void write_ro_box16(struct Box16 * out, uint32_t * y) {
      struct Box16 b = { 0 };
      b.a = (uint32_t *)kArr;
      b.out = y;
      *out = b;
    }
    uint32_t bad(void) {
      uint32_t loc = 1u;
      struct Box16 r2 = { 0 };
      write_ro_box16(&r2, &loc);
      *(r2.a) = 88u;
      return kArr[0];
    }")
]

private def checkR120RegressionChecks : IO Unit := do
  for (lbl, ok) in r120NegCases do
    if !ok then
      throw <| IO.userError s!"R120 expected rejection failed: {lbl}"
  -- R120 P1-1 positive: sibling writable field in 16B struct return & out-param store still works
  let r120PosSrc := "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box16 { uint32_t * a; uint32_t * out; };
    struct Box16 get_ro_box16(uint32_t * y);
    static struct Box16 make_box16(uint32_t * x, uint32_t * y) {
      struct Box16 b = { 0 };
      b.a = x;
      b.out = y;
      return b;
    }
    static void write_ro_box16(struct Box16 * out, uint32_t * y) {
      struct Box16 b = { 0 };
      b.a = (uint32_t *)kArr;
      b.out = y;
      *out = b;
    }
    struct Box16 get_ro_box16(uint32_t * y) {
      struct Box16 b = { 0 };
      b.a = (uint32_t *)kArr;
      b.out = y;
      return b;
    }
    uint64_t test_r120_pos(uint64_t x) {
      uint32_t loc1 = 1u;
      uint32_t loc2 = 2u;
      uint32_t loc3 = 3u;
      struct Box16 r1 = make_box16((uint32_t *)kArr, &loc1);
      *(r1.out) = 11u;
      struct Box16 r2 = get_ro_box16(&loc2);
      *(r2.out) = 22u;
      struct Box16 r3 = { 0 };
      write_ro_box16(&r3, &loc3);
      *(r3.out) = 33u + (uint32_t)x;
      return (uint64_t)(r1.a[0]) + (uint64_t)(r2.a[1]) + (uint64_t)(r3.a[0]) +
        (uint64_t)loc1 + (uint64_t)loc2 + (uint64_t)loc3;
    }"
  match runC0Flat1 r120PosSrc "test_r120_pos" 4#64 with
  | .ok r =>
    if r != 110#64 then
      throw <| IO.userError s!"R120 P1-1 positive mismatch: got {r}, expected 110"
  | .error e => throw <| IO.userError s!"R120 P1-1 positive failed: {e}"

private def r121NegCases : List (String × Bool) := [
  ("R121 P1-1 Variant A 8B struct PtrBox *(b.pp)", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct PtrBox { uint32_t ** pp; };
    static void write_box_pp(struct PtrBox b) { *(b.pp) = (uint32_t *)kArr; }
    uint32_t bad(void) { uint32_t * p = 0; struct PtrBox b = { 0 }; b.pp = &p;
      write_box_pp(b); *p = 99u; return kArr[0]; }"),
  ("R121 P1-1 Variant A2 16B struct PtrBox16 *(b.pp)", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct PtrBox16 { uint32_t * out; uint32_t ** pp; };
    static void write_box16_pp(struct PtrBox16 b) { *(b.pp) = (uint32_t *)kArr; }
    uint32_t bad(void) { uint32_t loc = 1u; uint32_t * p = 0; struct PtrBox16 b = { 0 };
      b.out = &loc; b.pp = &p; write_box16_pp(b); *p = 99u; return kArr[0]; }"),
  ("R121 P1-1 Variant B struct S * *(sp->pp)", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct S { uint32_t ** pp; };
    static void write_s(struct S * sp) { *(sp->pp) = (uint32_t *)kArr; }
    uint32_t bad(void) { uint32_t * p = 0; struct S s = { 0 }; s.pp = &p;
      write_s(&s); *p = 99u; return kArr[0]; }"),
  ("R121 P1-1 Variant C uint32_t *** write_ppp", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    static void write_ppp(uint32_t *** ppp) { uint32_t ** pp = *ppp; *pp = (uint32_t *)kArr; }
    uint32_t bad(void) { uint32_t * p = 0; uint32_t ** pp = &p;
      write_ppp(&pp); *p = 99u; return kArr[0]; }"),
  ("R121 P1-1 Variant C2 forward-decl **ppp", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    void write_ppp(uint32_t *** ppp);
    uint32_t bad(void) { uint32_t * p = 0; uint32_t ** pp = &p;
      write_ppp(&pp); *p = 99u; return kArr[0]; }
    void write_ppp(uint32_t *** ppp) { **ppp = (uint32_t *)kArr; }"),
  ("R121 P1-1 Variant D derefOutParamFields *(sp->pp) = src", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct S { uint32_t ** pp; };
    static void store_s(struct S * sp, uint32_t * src) { *(sp->pp) = src; }
    uint32_t bad(void) { uint32_t * p = 0; struct S s = { 0 }; s.pp = &p;
      store_s(&s, (uint32_t *)kArr); *p = 99u; return kArr[0]; }"),
  ("R121 P1-1 Variant E 4-level uint32_t **** pppp", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    static void write_pppp(uint32_t **** pppp) { ***pppp = (uint32_t *)kArr; }
    uint32_t bad(void) { uint32_t * p = 0; uint32_t ** pp = &p; uint32_t *** ppp = &pp;
      write_pppp(&ppp); *p = 99u; return kArr[0]; }"),
  ("R121 P1-1 Variant F wrapped &b chaining", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct PtrBox { uint32_t ** pp; };
    static void write_s(struct PtrBox * sp) { *(sp->pp) = (uint32_t *)kArr; }
    static void wrap_box(struct PtrBox b) { write_s(&b); }
    uint32_t bad(void) { uint32_t * p = 0; struct PtrBox b = { 0 }; b.pp = &p;
      wrap_box(b); *p = 99u; return kArr[0]; }")
]

private def checkR121RegressionChecks : IO Unit := do
  for (lbl, ok) in r121NegCases do
    if !ok then throw <| IO.userError s!"R121 expected rejection failed: {lbl}"
  -- R121 P1-1 positive: sibling writable pointer passes alongside *(b.pp), *(sp->pp), **ppp
  let r121PosSrc := "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct PtrBox16 { uint32_t * out; const uint32_t ** pp; };
    struct S2 { uint32_t * out; const uint32_t ** pp; };
    static void set_box16_pp(struct PtrBox16 b) { *(b.pp) = kArr; }
    static void set_s2_pp(struct S2 * sp) { *(sp->pp) = kArr; }
    static void set_ppp(const uint32_t *** ppp) { **ppp = &kArr[1]; }
    uint64_t test_r121_pos(uint64_t x) {
      uint32_t loc1 = 1u; uint32_t loc2 = 2u; uint32_t loc3 = 3u;
      const uint32_t * p1 = 0; const uint32_t * p2 = 0; const uint32_t * p3 = 0;
      struct PtrBox16 b = { 0 }; b.out = &loc1; b.pp = &p1;
      set_box16_pp(b); *(b.out) = 11u;
      struct S2 s = { 0 }; s.out = &loc2; s.pp = &p2;
      set_s2_pp(&s); *(s.out) = 22u;
      const uint32_t ** pp3 = &p3; set_ppp(&pp3);
      uint32_t * w3 = &loc3; *w3 = 33u + (uint32_t)x;
      return (uint64_t)(*p1) + (uint64_t)(p2[1]) + (uint64_t)(*p3) +
        (uint64_t)loc1 + (uint64_t)loc2 + (uint64_t)loc3;
    }"
  match runC0Flat1 r121PosSrc "test_r121_pos" 4#64 with
  | .ok r =>
    if r != 120#64 then throw <| IO.userError s!"R121 positive mismatch: {r} != 120"
  | .error e => throw <| IO.userError s!"R121 P1-1 positive failed: {e}"

-- W4-P0-4 + R112 P2-1 negative: RodataElab rejects out-of-bounds byte-cast pointer offset
#eval show Lean.Elab.Command.CommandElabM Unit from do
  match Cpp.preprocessCpp0Rodata "
    #include <stdint.h>
    struct B8 { uint32_t a; uint32_t b; };
    struct P { const uint8_t *p; };
    static const B8 k_s = { 1u, 2u };
    static const P k_p = { (const uint8_t *)&k_s + 16 };
    uint64_t bad() { return *(k_p.p); }" with
  | .error _ => pure ()
  | .ok _ => throwError "W4-P0-4 C++0 OOB byte-cast ptr offset unexpectedly accepted"

#eval show IO Unit from do
  -- 0. BoringSSL method struct field offsets + negative rejections
  if !checkBsslMethodOffsets then
    throw <| IO.userError "checkBsslMethodOffsets failed"
  checkNegativeFnPtrRejections
  checkR108P1ClosureChecks
  checkWave4RegressionChecks
  checkR116RegressionChecks
  checkR118RegressionChecks
  checkR119RegressionChecks
  checkR120RegressionChecks
  checkR121RegressionChecks
  -- 1. FlatInterpRo + FastInterp RB64 parity
  checkFlatRoParity
  checkRB64Parity
  -- 2. Dynamic CC/CXX ABI oracle + PrintC & PrintCpp ASan+UBSan execution
  let some cc ← findTool "CC" ["gcc", "clang", "cc"]
    | throw <| IO.userError "No C compiler found for FN-3 ABI/PrintC oracle"
  let some cxx ← findTool "CXX" ["g++", "clang++"]
    | throw <| IO.userError "No C++ compiler found for FN-3 ABI/PrintCpp oracle"
  let rtInc := "LeanQbe/T/Runtime"
  IO.FS.withTempDir fun dir => do
    -- C11 & C++17 _Static_assert ABI oracle
    let abiC := dir / "abi.c"
    let abiCpp := dir / "abi.cc"
    let abiBinC := dir / "abi_c"
    let abiBinCpp := dir / "abi_cpp"
    IO.FS.writeFile abiC abiOracleC
    IO.FS.writeFile abiCpp abiOracleC
    let _ ← runCmdChecked "C11 ABI oracle" cc
      #["-std=c11", "-Wall", "-Wextra", "-Werror", abiC.toString, "-o", abiBinC.toString]
    let _ ← runCmdChecked "C11 ABI run" abiBinC.toString #[]
    let _ ← runCmdChecked "C++17 ABI oracle" cxx
      #["-std=c++17", "-Wall", "-Wextra", "-Werror", abiCpp.toString, "-o", abiBinCpp.toString]
    let _ ← runCmdChecked "C++17 ABI run" abiBinCpp.toString #[]
    -- PrintC (C99 -O2 -Wall -Wextra -Werror -Wpedantic -fsanitize=address,undefined)
    for (tag, M, drv) in
        [("c0_c", c0fp_module, c0DriverMainC), ("cpp_c", cppfp_module, cppDriverMainC)] do
      let code ← match PrintC.ppTModule M with
        | .ok s => pure s
        | .error e => throw <| IO.userError s!"PrintC.ppTModule ({tag}) failed: {e}"
      let srcP := dir / s!"{tag}.c"
      let binP := dir / s!"{tag}_bin"
      IO.FS.writeFile srcP (code ++ "\n" ++ drv)
      let _ ← runCmdChecked s!"PrintC compile ({tag})" cc
        #["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
          "-fsanitize=address,undefined", s!"-I{rtInc}", srcP.toString, "-o", binP.toString]
      let _ ← runCmdChecked s!"PrintC run ({tag})" binP.toString #[]
    -- PrintCpp (C++20 -O2 -Wall -Wextra -Werror -Wpedantic -fsanitize=address,undefined)
    -- Both sparse Mem AND -DTQBE_NATIVE_MEM=1!
    for (tag, M, drv) in
        [("c0_cpp", c0fp_module, c0DriverMainCpp), ("cpp_cpp", cppfp_module, cppDriverMainCpp)] do
      let code ← match PrintCpp.ppTModule M with
        | .ok s => pure s
        | .error e => throw <| IO.userError s!"PrintCpp.ppTModule ({tag}) failed: {e}"
      let srcP := dir / s!"{tag}.cpp"
      IO.FS.writeFile srcP (code ++ "\n" ++ drv)
      for (modeTag, extraFlags) in [("sparse", #[]), ("native", #["-DTQBE_NATIVE_MEM=1"])] do
        let binP := dir / s!"{tag}_{modeTag}_bin"
        let _ ← runCmdChecked s!"PrintCpp compile ({tag}/{modeTag})" cxx
          (#["-std=c++20", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
             "-fsanitize=address,undefined", s!"-I{rtInc}"] ++ extraFlags ++
           #[srcP.toString, "-o", binP.toString])
        let _ ← runCmdChecked s!"PrintCpp run ({tag}/{modeTag})" binP.toString #[]

/-! ## 9. `#assert_std3` Audits -/

#assert_std3 bssl_method_structs_sizeof
#assert_std3 methodRelRoTbl_props
#assert_std3 c0fp_module_props
#assert_std3 cppfp_module_props
#assert_std3 cppfp_fns_wf
#assert_std3 cppfp_rodata_wf
#assert_std3 cppfp_rodata_hasRelocs
#assert_std3 ct_apply_pub_wpCtRo_leak_indep
#assert_std3 ct_apply_pub_publicFlow_ok
#assert_std3 flat_direct_and_cb_parity

end LeanQbeTest.T.Fn3RealFnPtrC0ppTest
