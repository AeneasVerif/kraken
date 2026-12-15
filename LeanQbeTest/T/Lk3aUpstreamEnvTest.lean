/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean
import LeanQbe.T.Flat
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Module
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.PrintC
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Std.Alloc.Growable.Src.Header
import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
import LeanQbe.T.LeanLCNF.LcnfC0BigNum
import LeanQbe.T.Std.BigNum.Src.BigInt
import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
import LeanQbe.T.Examples.LeanKernel.Core.Name
import LeanQbe.T.Examples.LeanKernel.Core.Level
import LeanQbe.T.Examples.LeanKernel.Core.Expr
import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
import LeanQbe.T.Examples.LeanKernel.Core.Replace
import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
import LeanQbe.T.Examples.LeanKernel.Core.Abstract
import LeanQbe.T.Examples.LeanKernel.Core.Spec
import LeanQbe.T.Examples.LeanKernel.Env.Decl
import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
import LeanQbe.T.Examples.LeanKernel.Env.Environment
import LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
import LeanQbe.T.Examples.LeanKernel.Env.Spec
import LeanQbe.T.Examples.LeanKernel.Env.Cert
meta import Lean
meta import Lean.Elab.Command
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Logic.CanonicalEnv
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.Std.Alloc.Growable.Src.Header
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
meta import LeanQbe.T.LeanLCNF.LcnfC0BigNum
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
meta import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
meta import LeanQbe.T.Examples.LeanKernel.Core.Name
meta import LeanQbe.T.Examples.LeanKernel.Core.Level
meta import LeanQbe.T.Examples.LeanKernel.Core.Expr
meta import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
meta import LeanQbe.T.Examples.LeanKernel.Core.Replace
meta import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
meta import LeanQbe.T.Examples.LeanKernel.Core.Abstract
meta import LeanQbe.T.Examples.LeanKernel.Core.Spec
meta import LeanQbe.T.Examples.LeanKernel.Env.Decl
meta import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
meta import LeanQbe.T.Examples.LeanKernel.Env.Environment
meta import LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
meta import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
meta import LeanQbe.T.Examples.LeanKernel.Env.Spec
meta import LeanQbe.T.Examples.LeanKernel.Env.Cert

/-!
# `LK-3a.1` Upstream `Kernel.Environment`, Ingress Copier, & Phase 0 Fidelity Suite

Arch-isolated (`0` X64/Arm64 imports, `0` `Accel/` imports in `Env/`):
1. **Structural guards**: `noStackAlloc`, acyclicity, `<= 5` args, `PrintC` emission.
2. **4-way C0 differential parity** (`FlatInterp`, unfused & fused `FastInterp.RB64`, `PrintC` C99
   with `-fsanitize=address,undefined`):
   - `lk3a_test_up_env_lookup`: `PHashMap` (`entries`/`ref`/`collision`), `ImportedTree`
     (`mod`/`merged`/`lazy` forced vs unforced fail-closed), `ConstTrie` (`leaf`/`inner`/`node`),
     `> 64`-component deep `Name`s (growable `C0MultiHeap` path buffer AND `rt = NULL` zero-alloc
     fallback), `map₂` local shadowing, `lk_env_{attach,detach}_upstream`, `is_quot_init`,
     `trust_level`, `lk_env_add_const` dup rejection against upstream, `lk_env_set_const` overlay.
   - `lk3a_test_up_import_obj` (`P0-1`): zero-copy sharing of persistent `m_rc == 0` objects, deep
     DAG copy of ST (`m_rc = 1`) and MT (`m_rc = -1`) `ctor`/`array`/`sarray`/`string`/`mpz`
     objects with memoized diamond sharing, exact `m_rc` & `m_cs_sz`, zero-leak `lk_dec`, and
     fail-closed zero-leak rollback on unsupported `LK_TAG_CLOSURE` / `LK_TAG_THUNK` children.
   - `lk3a_test_p0_whnf_fidelity`: `P0-6` (`thmInfo` unfolding + `lk_env_find_delta` + proof irrel
     before delta), `P0-7` (`lk_whnf_cheap` does not delta-unfold `Proj` targets or run `Nat.*`,
     `Nat.*` skips `has_fvar`), `P0-9` (`0 <<< 2^40 = 0`, `0^UINT_MAX = 0`, `1^UINT_MAX = 1`,
     `0^(UINT_MAX+1)` / `2^(2^24+1)` / `1 <<< (2^30-64)` -> `LK_WHNF_ERR_NAT_TOO_BIG` &
     `LK_DEFEQ_NAT_TOO_BIG`), `P1` UTF-8 validation (valid 1..4-byte + overlong/surrogate/out-of-
     range/bad-continuation fallback), `P1` `Nat.*` short-circuit & `orig_app`/`orig_proj`
     preservation & `App` head re-reduction, `P2` `str_lit` expansion gating, and all new
     `Env/Decl.lean` helpers (`lk_cinfo_is_{opaque,quot}`, `lk_decl_is_unsafe` 7-case dispatch,
     `lk_rec_val_get_*`, `lk_induct_val_{num_ctors,is_non_rec_structure}`, `lk_mk_rec_name`).
3. **Live `libleanshared.so` (`v4.37.0-nightly-2026-11-08`) differential oracle**:
   - Direct `lk_up_env_find`, `lk_up_env_is_quot_init`, `lk_up_env_trust_level`, and
     `lk_env_attach_upstream` + `lk_whnf` against live `l_Lean_mkEmptyEnvironment` +
     `lean_add_decl` (`defnDecl`, `thmDecl`, `quotDecl`) + `lean_kernel_whnf`.
   - Direct `lk_up_import_obj` on live mimalloc-allocated non-persistent Lean 4.37.0 objects
     (`Expr`, `String`, multi-limb `Nat` mpz) + zero-leak `lk_dec`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3aUpstreamEnvTest

open _root_.Std
open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Replace
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Cert

/-! ## 1. Architecture-Isolation & Structural Guards -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Lk3aUpstreamEnvTest leaked arch imports: {arch.toList}"

#guard lkUpstreamEnv_fns.all Fn.noStackAlloc
#guard lkUpstreamEnv_fns.all (fun f => f.as.length <= 5)
#guard lkUpstreamEnvMod.checkAcyclicTrie == true
#guard lkEnvMod.checkAcyclicTrie == true
#guard lkEnvFullMod.checkAcyclicTrie == true

private def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At base

private def runFlatOn (m : LeanQbe.T.Module) (fn : Sym) (argTys retTys : List Ty)
    (args : Tup Val argTys) (m0 : Mem 64) (fuel : Nat := 16000000) :
    IO (Tup Val retTys × Mem 64) :=
  match interpModuleStack m fuel fn argTys retTys args m0 with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"FlatInterp {fn}: ub")
  | .outOfFuel => throw (IO.userError s!"FlatInterp {fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterp {fn}: exit {f}")

private def assertEqIO {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def resolveLeanSysroot : IO System.FilePath := do
  if let some p ← IO.getEnv "LEAN_SYSROOT" then
    if !p.isEmpty then return ⟨p⟩
  try
    return ← Lean.findSysroot
  catch _ =>
    let out ← runCmdChecked "lean" #["--print-prefix"]
    return ⟨out.trimAscii.toString⟩

private def resolveCc : IO String := do
  match ← IO.getEnv "CC" with
  | some s => if !s.isEmpty then pure s else pure "gcc"
  | none => pure "gcc"

/-! ## 2. C0 Test Drivers (`UpstreamEnv`, Ingress Copier, & Phase 0 Fidelity) -/

c0_decl! (wf := true) lk3aDrvUp "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_decl.h\"
#include \"lk_upstream_env.h\"
#include \"lk_env.h\"

extern void lk_rt_init(LkRuntime *rt);
extern u64 lk_rt_add_region(LkRuntime *rt, u64 base, u64 len);
extern void lk_rt_destroy(LkRuntime *rt);
extern u64 lk_box(u64 n);
extern u64 lk_unbox(u64 o);
extern u32 lk_obj_tag(u64 o);
extern u32 lk_ctor_num_objs(u64 o);
extern u64 lk_alloc_ctor(LkRuntime *rt, u32 tag, u32 num_objs, u32 scalar_sz);
extern void lk_ctor_set(u64 o, u32 i, u64 v);
extern u64 lk_ctor_get(u64 o, u32 i);
extern void lk_ctor_set_uint8(u64 o, u32 off, u32 v);
extern u32 lk_ctor_get_uint8(u64 o, u32 off);
extern void lk_ctor_set_uint32(u64 o, u32 off, u32 v);
extern u32 lk_ctor_get_uint32(u64 o, u32 off);
extern void lk_set_non_heap_header(u64 o, u32 sz, u32 tag, u32 other);
extern u64 lk_alloc_array(LkRuntime *rt, u64 size, u64 cap);
extern void lk_array_set(u64 o, u64 i, u64 v);
extern u64 lk_array_get(u64 o, u64 i);
extern u64 lk_array_size(u64 o);
extern u64 lk_alloc_sarray(LkRuntime *rt, u32 elem_sz, u64 size, u64 cap);
extern u64 lk_alloc_string(LkRuntime *rt, u64 size, u64 cap, u64 len);
extern u64 lk_string_size(u64 s);
extern u32 lk_string_eq(u64 a, u64 b);
extern u64 lk_mpz_from_u64(LkRuntime *rt, u64 v);
extern u64 lk_nat_beq(void *pool, u64 a, u64 b);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_name_anon(void);
extern u64 lk_name_hash(u64 n);
extern u64 lk_name_mk_str(LkRuntime *rt, u64 pre, u64 s);
extern u64 lk_name_mk_num(LkRuntime *rt, u64 pre, u64 num);
extern u32 lk_name_eq(BiPool *pool, u64 a, u64 b);
extern u64 lk_list_nil(void);
extern u64 lk_level_zero(void);
extern u64 lk_expr_mk_sort(LkRuntime *rt, u64 u);
extern u64 lk_cval_mk(LkRuntime *rt, u64 name, u64 lparams, u64 ty);
extern u64 lk_ax_val_mk(LkRuntime *rt, u64 cval, u32 is_unsafe);
extern u64 lk_cinfo_mk_ax(LkRuntime *rt, u64 v);
extern u64 lk_thm_val_mk(LkRuntime *rt, u64 cval, u64 val, u64 all);
extern u64 lk_cinfo_mk_thm(LkRuntime *rt, u64 v);
extern u64 lk_up_env_find(LkRuntime *rt, u64 kenv, u64 name);
extern u64 lk_up_env_find_rt(LkRuntime *rt, BiPool *pool, u64 kenv, u64 name);
extern u32 lk_up_env_is_quot_init(u64 kenv);
extern u32 lk_up_env_trust_level(u64 kenv);
extern u64 lk_up_import_obj(LkRuntime *rt, u64 foreign_o);
extern void lk_env_init(LkEnv *env, u32 trust_level);
extern void lk_env_attach_upstream(LkEnv *env, u64 kenv, u64 gen);
extern void lk_env_detach_upstream(LkEnv *env);
extern u32 lk_env_is_quot_init(LkEnv *env);
extern u32 lk_env_trust_level(LkEnv *env);
extern u64 lk_env_find(BiPool *pool, LkEnv *env, u64 name);
extern u64 lk_env_find_rt(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 name);
extern u32 lk_env_contains(BiPool *pool, LkEnv *env, u64 name);
extern u32 lk_env_contains_rt(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 name);
extern u64 lk_env_find_delta(BiPool *pool, LkEnv *env, u64 name);
extern u32 lk_env_add_const(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo);
extern u32 lk_env_set_const(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo);
extern void lk_env_destroy(LkRuntime *rt, LkEnv *env);

u64 lk3a_bump_alloc(u64 *cur, u64 sz) {
  u64 p = *cur;
  u64 al = (sz + 15ULL) & 0xFFFFFFFFFFFFFFF0ULL;
  *cur = p + al;
  return p;
}

u64 lk3a_mk_pstr1(u64 *cur, u32 ch) {
  u64 p = lk3a_bump_alloc(cur, 40ULL);
  lk_set_non_heap_header(p, 0u, LK_TAG_STRING, 0u);
  *(u64 *)(p + 8ULL) = 2ULL;
  *(u64 *)(p + 16ULL) = 2ULL;
  *(u64 *)(p + 24ULL) = 1ULL;
  *(u8 *)(p + 32ULL) = (u8)ch;
  *(u8 *)(p + 33ULL) = (u8)0u;
  return p;
}

u64 lk3a_mk_pctor(u64 *cur, u32 tag, u32 nobjs, u32 ssz) {
  u64 p = lk3a_bump_alloc(cur, 8ULL + (((u64)nobjs) << 3ULL) + (u64)ssz);
  lk_set_non_heap_header(p, 0u, tag, nobjs);
  return p;
}

u64 lk3a_mk_parr(u64 *cur, u64 sz) {
  u64 p = lk3a_bump_alloc(cur, 24ULL + (sz << 3ULL));
  lk_set_non_heap_header(p, 0u, LK_TAG_ARRAY, 0u);
  *(u64 *)(p + 8ULL) = sz;
  *(u64 *)(p + 16ULL) = sz;
  return p;
}

u64 lk3a_mk_pname(LkRuntime *rt, u64 pre, u32 ch) {
  u64 s = lk_alloc_string(rt, 2ULL, 2ULL, 1ULL);
  *(u8 *)(s + 32ULL) = (u8)ch;
  *(u8 *)(s + 33ULL) = (u8)0u;
  return lk_name_mk_str(rt, pre, s);
}

u64 lk3a_mk_pers_name_str(LkRuntime *rt, u64 *cur, u64 pre, u32 ch) {
  u64 tmp = lk3a_mk_pname(rt, pre, ch);
  u64 h = lk_name_hash(tmp);
  (void)lk_dec(rt, tmp);
  u64 ps = lk3a_mk_pstr1(cur, ch);
  u64 pn = lk3a_mk_pctor(cur, 1u, 2u, 8u);
  lk_ctor_set(pn, 0u, pre);
  lk_ctor_set(pn, 1u, ps);
  *(u64 *)(pn + 24ULL) = h;
  return pn;
}

u64 lk3a_mk_opt_pair(u64 *cur, u64 val) {
  u64 pr = lk3a_mk_pctor(cur, 0u, 2u, 0u);
  lk_ctor_set(pr, 0u, val);
  lk_ctor_set(pr, 1u, lk_box(0ULL));
  u64 opt = lk3a_mk_pctor(cur, 1u, 1u, 0u);
  lk_ctor_set(opt, 0u, pr);
  return opt;
}

u64 lk3a_test_up_env_lookup(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  BiPool *pool = (BiPool *)0;
  LkEnv *env = (LkEnv *)(arena + 2048ULL);
  u64 *pcur = (u64 *)(arena + 2560ULL);
  *pcur = arena + 3072ULL;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 28672ULL, arena_len - 28672ULL) == 0ULL) {
    return 101ULL;
  }
  /* Build persistent names: nA, nB, nC, nShad, and a 72-component deep name nDeep (> 64!) */
  u64 nA = lk3a_mk_pers_name_str(rt, pcur, lk_name_anon(), 65u);
  u64 nB = lk3a_mk_pers_name_str(rt, pcur, lk_name_anon(), 66u);
  u64 nC = lk3a_mk_pers_name_str(rt, pcur, lk_name_anon(), 67u);
  u64 nShad = lk3a_mk_pers_name_str(rt, pcur, lk_name_anon(), 83u);
  u64 nLazy = lk3a_mk_pers_name_str(rt, pcur, lk_name_anon(), 76u);
  u64 nLazySub = lk3a_mk_pers_name_str(rt, pcur, nLazy, 90u);
  u64 nDeep = lk_name_anon();
  u64 d_i = 0ULL;
  while (d_i < 72ULL) {
    nDeep = lk3a_mk_pers_name_str(rt, pcur, nDeep, (u32)(97u + (d_i % 26ULL)));
    d_i = d_i + 1ULL;
  }
  /* Build persistent dummy ConstantInfo values (axInfo = tag 0, thmInfo = tag 2) */
  u64 ciA = lk3a_mk_pctor(pcur, LK_CINFO_THM, 1u, 0u);
  u64 ciB = lk3a_mk_pctor(pcur, LK_CINFO_AXIOM, 1u, 0u);
  u64 ciC = lk3a_mk_pctor(pcur, LK_CINFO_AXIOM, 1u, 0u);
  u64 ciShadLoc = lk3a_mk_pctor(pcur, LK_CINFO_DEFN, 1u, 0u);
  u64 ciShadImp = lk3a_mk_pctor(pcur, LK_CINFO_AXIOM, 1u, 0u);
  u64 ciDeep = lk3a_mk_pctor(pcur, LK_CINFO_THM, 1u, 0u);
  u64 ciLazyVal = lk3a_mk_pctor(pcur, LK_CINFO_AXIOM, 1u, 0u);

  /* Local PHashMap: entries(32) with val(nA -> ciA) and ref -> collision(nB, nShad) */
  u64 phmArr = lk3a_mk_parr(pcur, 32ULL);
  u64 k = 0ULL;
  while (k < 32ULL) {
    lk_array_set(phmArr, k, lk_box(0ULL));
    k = k + 1ULL;
  }
  u64 hA = lk_name_hash(nA);
  u64 hB = lk_name_hash(nB);
  u64 hS = lk_name_hash(nShad);
  u64 eA = lk3a_mk_pctor(pcur, LK_UP_PHM_ENTRY_VAL, 2u, 0u);
  lk_ctor_set(eA, 0u, nA);
  lk_ctor_set(eA, 1u, ciA);
  lk_array_set(phmArr, hA & 31ULL, eA);
  u64 colKs = lk3a_mk_parr(pcur, 3ULL);
  u64 colVs = lk3a_mk_parr(pcur, 3ULL);
  u64 nNonPers = lk3a_mk_pers_name_str(rt, pcur, lk_name_anon(), 78u);
  /* Foreign non-persistent (`m_rc = 1`) axInfo in `map₂` to test P1-11 guard & on-demand import */
  u64 npCval = lk3a_bump_alloc(pcur, 32ULL);
  *(u64 *)npCval = 1ULL | (32ULL << 32ULL) | (3ULL << 48ULL) | (0ULL << 56ULL);
  lk_ctor_set(npCval, 0u, nNonPers);
  lk_ctor_set(npCval, 1u, lk_list_nil());
  lk_ctor_set(npCval, 2u, lk_box(0ULL));
  u64 npAxV = lk3a_bump_alloc(pcur, 24ULL);
  *(u64 *)npAxV = 1ULL | (24ULL << 32ULL) | (1ULL << 48ULL) | (0ULL << 56ULL);
  lk_ctor_set(npAxV, 0u, npCval);
  lk_ctor_set_uint8(npAxV, 8u, 0u);
  u64 ciNonPers = lk3a_bump_alloc(pcur, 16ULL);
  *(u64 *)ciNonPers = 1ULL | (16ULL << 32ULL) | (1ULL << 48ULL) | ((u64)LK_CINFO_AXIOM << 56ULL);
  lk_ctor_set(ciNonPers, 0u, npAxV);
  lk_array_set(colKs, 0u, nB);
  lk_array_set(colVs, 0u, ciB);
  lk_array_set(colKs, 1u, nShad);
  lk_array_set(colVs, 1u, ciShadLoc);
  lk_array_set(colKs, 2u, nNonPers);
  lk_array_set(colVs, 2u, ciNonPers);
  u64 colNode = lk3a_mk_pctor(pcur, LK_UP_PHM_NODE_COLLISION, 2u, 0u);
  lk_ctor_set(colNode, 0u, colKs);
  lk_ctor_set(colNode, 1u, colVs);
  u64 refB = lk3a_mk_pctor(pcur, LK_UP_PHM_ENTRY_REF, 1u, 0u);
  lk_ctor_set(refB, 0u, colNode);
  u64 refS = lk3a_mk_pctor(pcur, LK_UP_PHM_ENTRY_REF, 1u, 0u);
  lk_ctor_set(refS, 0u, colNode);
  u64 hNP = lk_name_hash(nNonPers);
  if ((hB & 31ULL) != (hA & 31ULL)) {
    lk_array_set(phmArr, hB & 31ULL, refB);
  }
  if ((hS & 31ULL) != (hA & 31ULL)) {
    lk_array_set(phmArr, hS & 31ULL, refS);
  }
  if ((hNP & 31ULL) != (hA & 31ULL)) {
    lk_array_set(phmArr, hNP & 31ULL, refB);
  }
  u64 locRoot = lk3a_mk_pctor(pcur, LK_UP_PHM_NODE_ENTRIES, 1u, 0u);
  lk_ctor_set(locRoot, 0u, phmArr);

  /* ImportedTree:
   * - mod(ConstTrie.leaf nC ciC) for nC
   * - mod(ConstTrie.leaf nShad ciShadImp) for nShad (shadowed by local PHashMap!)
   * - lazy(nLazy, some ciLazyVal, unforced Thunk(m_value = 0))
   * - 72-level ConstTrie chain for nDeep wrapped in ImportedTree.mod */
  u64 deepCt = lk3a_mk_pctor(pcur, LK_UP_CTRIE_LEAF, 2u, 0u);
  lk_ctor_set(deepCt, 0u, nDeep);
  lk_ctor_set(deepCt, 1u, ciDeep);
  u64 curN = lk_ctor_get(nDeep, 0u);
  while (curN != lk_name_anon()) {
    u64 chArr = lk3a_mk_parr(pcur, 1ULL);
    lk_array_set(chArr, 0u, deepCt);
    u64 inn = lk3a_mk_pctor(pcur, LK_UP_CTRIE_INNER, 2u, 0u);
    lk_ctor_set(inn, 0u, curN);
    lk_ctor_set(inn, 1u, chArr);
    deepCt = inn;
    curN = lk_ctor_get(curN, 0u);
  }
  u64 deepMod = lk3a_mk_pctor(pcur, LK_UP_ITREE_MOD, 2u, 0u);
  lk_ctor_set(deepMod, 0u, lk_box(0ULL));
  lk_ctor_set(deepMod, 1u, deepCt);

  u64 ctC = lk3a_mk_pctor(pcur, LK_UP_CTRIE_LEAF, 2u, 0u);
  lk_ctor_set(ctC, 0u, nC);
  lk_ctor_set(ctC, 1u, ciC);
  u64 modC = lk3a_mk_pctor(pcur, LK_UP_ITREE_MOD, 2u, 0u);
  lk_ctor_set(modC, 0u, lk_box(0ULL));
  lk_ctor_set(modC, 1u, ctC);

  u64 ctS = lk3a_mk_pctor(pcur, LK_UP_CTRIE_LEAF, 2u, 0u);
  lk_ctor_set(ctS, 0u, nShad);
  lk_ctor_set(ctS, 1u, ciShadImp);
  u64 modS = lk3a_mk_pctor(pcur, LK_UP_ITREE_MOD, 2u, 0u);
  lk_ctor_set(modS, 0u, lk_box(0ULL));
  lk_ctor_set(modS, 1u, ctS);

  /* Unforced Thunk (`tag = 251`, `m_value = 0`) -> must fail closed on child lookup */
  u64 unfTh = lk3a_bump_alloc(pcur, 24ULL);
  lk_set_non_heap_header(unfTh, 0u, LK_TAG_THUNK, 0u);
  *(u64 *)(unfTh + 8ULL) = 0ULL;
  *(u64 *)(unfTh + 16ULL) = 0ULL;
  u64 lazyNode = lk3a_mk_pctor(pcur, LK_UP_ITREE_LAZY, 3u, 0u);
  lk_ctor_set(lazyNode, 0u, nLazy);
  lk_ctor_set(lazyNode, 1u, lk3a_mk_opt_pair(pcur, ciLazyVal));
  lk_ctor_set(lazyNode, 2u, unfTh);

  /* Sort root children `[deepMod, modC, modS, lazyNode]` by key hash */
  u64 rootCh = lk3a_mk_parr(pcur, 4ULL);
  u64 items0 = deepMod; u64 items1 = modC; u64 items2 = modS; u64 items3 = lazyNode;
  u64 ks0 = lk_ctor_get(deepCt, 0u); u64 ks1 = nC; u64 ks2 = nShad; u64 ks3 = nLazy;
  lk_array_set(rootCh, 0u, items0);
  lk_array_set(rootCh, 1u, items1);
  lk_array_set(rootCh, 2u, items2);
  lk_array_set(rootCh, 3u, items3);
  /* Simple insertion sort on `rootCh` by hash of `lk_up_trie_elem_key` */
  u64 keys_arr = lk3a_mk_parr(pcur, 4ULL);
  lk_array_set(keys_arr, 0u, ks0);
  lk_array_set(keys_arr, 1u, ks1);
  lk_array_set(keys_arr, 2u, ks2);
  lk_array_set(keys_arr, 3u, ks3);
  u64 si = 1ULL;
  while (si < 4ULL) {
    u64 sj = si;
    while (sj > 0ULL) {
      u64 kprev = lk_array_get(keys_arr, sj - 1ULL);
      u64 kcur = lk_array_get(keys_arr, sj);
      if (lk_name_hash(kprev) > lk_name_hash(kcur)) {
        u64 te = lk_array_get(rootCh, sj - 1ULL);
        lk_array_set(rootCh, sj - 1ULL, lk_array_get(rootCh, sj));
        lk_array_set(rootCh, sj, te);
        lk_array_set(keys_arr, sj - 1ULL, kcur);
        lk_array_set(keys_arr, sj, kprev);
        sj = sj - 1ULL;
      } else {
        break;
      }
    }
    si = si + 1ULL;
  }
  /* Forced Thunk wrapping `rootCh` inside a `lazy` root node */
  u64 forcedTh = lk3a_bump_alloc(pcur, 24ULL);
  lk_set_non_heap_header(forcedTh, 0u, LK_TAG_THUNK, 0u);
  *(u64 *)(forcedTh + 8ULL) = rootCh;
  *(u64 *)(forcedTh + 16ULL) = 0ULL;
  u64 rootTree = lk3a_mk_pctor(pcur, LK_UP_ITREE_LAZY, 3u, 0u);
  lk_ctor_set(rootTree, 0u, lk_name_anon());
  lk_ctor_set(rootTree, 1u, lk_box(0ULL));
  lk_ctor_set(rootTree, 2u, forcedTh);

  /* ImportedConstants, ConstMap, EnvironmentHeader, Kernel.Environment */
  u64 iconsts = lk3a_mk_pctor(pcur, 0u, 2u, 0u);
  lk_ctor_set(iconsts, 0u, lk_box(0ULL));
  lk_ctor_set(iconsts, 1u, rootTree);
  u64 cmap = lk3a_mk_pctor(pcur, 0u, 2u, 0u);
  lk_ctor_set(cmap, 0u, iconsts);
  lk_ctor_set(cmap, 1u, locRoot);
  u64 ehdr = lk3a_mk_pctor(pcur, 0u, 8u, 8u);
  lk_ctor_set_uint32(ehdr, LK_UP_HDR_TRUST_LEVEL_OFF, 7u);
  u64 kenv = lk3a_mk_pctor(pcur, 0u, 8u, 8u);
  lk_ctor_set(kenv, LK_UP_ENV_CONSTANTS_IDX, cmap);
  lk_ctor_set(kenv, LK_UP_ENV_HEADER_IDX, ehdr);
  lk_ctor_set_uint8(kenv, LK_UP_ENV_QUOT_INIT_OFF, 1u);

  /* 1. Direct `lk_up_env_*` checks */
  if (lk_up_env_is_quot_init(kenv) != 1u || lk_up_env_trust_level(kenv) != 7u ||
      lk_up_env_is_quot_init(0ULL) != 0u || lk_up_env_trust_level(0ULL) != 0u) {
    return 102ULL;
  }
  if (lk_up_env_find(rt, kenv, nA) != ciA || lk_up_env_find(rt, kenv, nC) != ciC ||
      lk_up_env_find(rt, kenv, nLazy) != ciLazyVal ||
      lk_up_env_find(rt, kenv, nLazySub) != LK_UP_FIND_UNFORCED) {
    return 103ULL;
  }
  /* Local map2 shadows imported map1.tree for nShad (when hash bucket distinct from nA) */
  if ((hS & 31ULL) != (hA & 31ULL) && lk_up_env_find(rt, kenv, nShad) != ciShadLoc) {
    return 104ULL;
  }
  if ((hB & 31ULL) != (hA & 31ULL) && lk_up_env_find(rt, kenv, nB) != ciB) {
    return 105ULL;
  }
  /* 72-component deep Name (> 64!) works BOTH with growable rt buffer AND rt = NULL fallback */
  if (lk_up_env_find(rt, kenv, nDeep) != ciDeep ||
      lk_up_env_find((LkRuntime *)0ULL, kenv, nDeep) != ciDeep ||
      lk_up_env_find_rt(rt, pool, kenv, nDeep) != ciDeep) {
    return 106ULL;
  }
  /* P1-11: non-persistent `map₂` entry fails closed on read-only `lk_up_env_find` and returns
   * `LK_UP_FIND_NONPERSISTENT` on `lk_up_env_find_rt`. */
  if ((hNP & 31ULL) != (hA & 31ULL)) {
    if (lk_up_env_find(rt, kenv, nNonPers) != LK_UP_FIND_UNFORCED ||
        lk_up_env_find_rt(rt, pool, kenv, nNonPers) != LK_UP_FIND_NONPERSISTENT) {
      return 113ULL;
    }
  }
  /* 2. `LkEnv` upstream attachment, shadowing, dup check, & detachment */
  lk_env_init(env, 2u);
  if (lk_env_is_quot_init(env) != 0u || lk_env_trust_level(env) != 2u) {
    return 107ULL;
  }
  u64 v0 = env->version;
  lk_env_attach_upstream(env, kenv, 42ULL);
  if (env->version != v0 + 1ULL || lk_env_is_quot_init(env) != 1u ||
      lk_env_trust_level(env) != 7u || lk_env_find(pool, env, nDeep) != ciDeep ||
      lk_env_find(pool, env, nLazySub) != 0ULL || lk_env_contains(pool, env, nLazySub) != 1u ||
      lk_env_find_delta(pool, env, nA) != 0ULL || lk_env_find_delta(pool, env, nC) != 0ULL ||
      ((hS & 31ULL) != (hA & 31ULL) && lk_env_find_delta(pool, env, nShad) != ciShadLoc)) {
    return 108ULL;
  }
  /* `add_const` rejects constant already present in attached upstream; `set_const` overlays it */
  u64 s0 = lk_expr_mk_sort(rt, lk_level_zero());
  u64 cvC = lk_cval_mk(rt, nC, lk_list_nil(), s0);
  u64 ciCOver = lk_cinfo_mk_ax(rt, lk_ax_val_mk(rt, cvC, 0u));
  if (lk_env_add_const(rt, pool, env, ciCOver) != LK_ENV_DUP) {
    return 109ULL;
  }
  if (lk_env_set_const(rt, pool, env, ciCOver) != LK_ENV_OK ||
      lk_env_find(pool, env, nC) != ciCOver) {
    return 110ULL;
  }
  (void)lk_dec(rt, ciCOver);
  /* P1-11: `lk_env_find` fails closed on non-persistent `map₂`; `lk_env_find_rt` imports & caches
   * on demand into `env` (freed cleanly by `lk_env_destroy` with `live_objs == 0`). */
  if ((hNP & 31ULL) != (hA & 31ULL)) {
    if (lk_env_find(pool, env, nNonPers) != 0ULL ||
        lk_env_contains(pool, env, nNonPers) != 1u ||
        lk_env_contains_rt(rt, pool, env, nNonPers) != 1u ||
        lk_env_contains_rt(rt, pool, env, nLazySub) != 1u ||
        lk_env_find_rt(rt, pool, env, nDeep) != ciDeep) {
      return 114ULL;
    }
    u64 impNP = lk_env_find_rt(rt, pool, env, nNonPers);
    if (impNP == 0ULL || impNP == ciNonPers || lk_obj_tag(impNP) != LK_CINFO_AXIOM ||
        lk_env_find(pool, env, nNonPers) != impNP) {
      return 115ULL;
    }
  }
  u64 v1 = env->version;
  lk_env_detach_upstream(env);
  if (env->version != v1 + 1ULL || lk_env_is_quot_init(env) != 0u ||
      lk_env_trust_level(env) != 2u || lk_env_find(pool, env, nDeep) != 0ULL) {
    return 111ULL;
  }
  lk_env_destroy(rt, env);
  if (rt->live_objs != 0ULL) {
    return 112ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}

u64 lk3a_test_up_import_obj(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  BiPool *pool = (BiPool *)0;
  u64 *fcur = (u64 *)(arena + 2560ULL);
  *fcur = arena + 3072ULL;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 20480ULL, arena_len - 20480ULL) == 0ULL) {
    return 201ULL;
  }
  /* 1. Tagged scalar -> zero-copy */
  if (lk_up_import_obj(rt, lk_box(99ULL)) != lk_box(99ULL) || rt->live_objs != 0ULL) {
    return 202ULL;
  }
  /* 2. Persistent object (`m_rc == 0`) -> returned zero-copy with `m_rc == 0` untouched */
  u64 pers = lk3a_bump_alloc(fcur, 24ULL);
  lk_set_non_heap_header(pers, 0u, 3u, 1u);
  lk_ctor_set(pers, 0u, lk_box(7ULL));
  if (lk_up_import_obj(rt, pers) != pers || (*(u64 *)pers & 0xFFFFFFFFULL) != 0ULL ||
      rt->live_objs != 0ULL) {
    return 203ULL;
  }
  /* 3. Foreign non-persistent DAG: ST ctor + MT string + sarray + mpz + shared diamond child */
  u64 fstr = lk3a_bump_alloc(fcur, 40ULL);
  *(u64 *)fstr = 0xFFFFFFFFULL | ((u64)LK_TAG_STRING << 56ULL);
  *(u64 *)(fstr + 8ULL) = 4ULL;
  *(u64 *)(fstr + 16ULL) = 4ULL;
  *(u64 *)(fstr + 24ULL) = 3ULL;
  *(u8 *)(fstr + 32ULL) = (u8)97u;
  *(u8 *)(fstr + 33ULL) = (u8)98u;
  *(u8 *)(fstr + 34ULL) = (u8)99u;
  *(u8 *)(fstr + 35ULL) = (u8)0u;

  u64 fsa = lk3a_bump_alloc(fcur, 32ULL);
  *(u64 *)fsa = 1ULL | (1ULL << 48ULL) | ((u64)LK_TAG_SCALAR_ARRAY << 56ULL);
  *(u64 *)(fsa + 8ULL) = 4ULL;
  *(u64 *)(fsa + 16ULL) = 4ULL;
  *(u8 *)(fsa + 24ULL) = (u8)11u;
  *(u8 *)(fsa + 25ULL) = (u8)22u;
  *(u8 *)(fsa + 26ULL) = (u8)33u;
  *(u8 *)(fsa + 27ULL) = (u8)44u;

  u64 flimbs = lk3a_bump_alloc(fcur, 16ULL);
  *(u64 *)flimbs = 5ULL;
  *(u64 *)(flimbs + 8ULL) = 1ULL;
  u64 fmpz = lk3a_bump_alloc(fcur, 24ULL);
  *(u64 *)fmpz = 1ULL | ((u64)LK_TAG_MPZ << 56ULL);
  *(u32 *)(fmpz + 8ULL) = 2u;
  *(u32 *)(fmpz + 12ULL) = 2u;
  *(u64 *)(fmpz + 16ULL) = flimbs;

  /* Shared child `fleaf` (ctor with 2 objs + 4 scalar bytes, MT rc = -2) */
  u64 fleaf = lk3a_bump_alloc(fcur, 32ULL);
  *(u64 *)fleaf = 0xFFFFFFFEULL | (32ULL << 32ULL) | (2ULL << 48ULL) | (5ULL << 56ULL);
  lk_ctor_set(fleaf, 0u, pers);
  lk_ctor_set(fleaf, 1u, fstr);
  lk_ctor_set_uint32(fleaf, 16u, 0xCAFEBABEu);

  /* Foreign array referencing `[fleaf, fleaf, fsa, fmpz]` (diamond sharing on `fleaf`!) */
  u64 farr = lk3a_bump_alloc(fcur, 64ULL);
  *(u64 *)farr = 1ULL | ((u64)LK_TAG_ARRAY << 56ULL);
  *(u64 *)(farr + 8ULL) = 4ULL;
  *(u64 *)(farr + 16ULL) = 4ULL;
  lk_array_set(farr, 0u, fleaf);
  lk_array_set(farr, 1u, fleaf);
  lk_array_set(farr, 2u, fsa);
  lk_array_set(farr, 3u, fmpz);

  u64 imp = lk_up_import_obj(rt, farr);
  if (imp == 0ULL || imp == farr || lk_obj_tag(imp) != LK_TAG_ARRAY || lk_array_size(imp) != 4ULL) {
    return 204ULL;
  }
  u64 l0 = lk_array_get(imp, 0u);
  u64 l1 = lk_array_get(imp, 1u);
  u64 lsa = lk_array_get(imp, 2u);
  u64 lmpz = lk_array_get(imp, 3u);
  /* Memoized diamond: l0 == l1, m_rc == 2, persistent child kept zero-copy, scalar intact */
  if (l0 == 0ULL || l0 == fleaf || l0 != l1 || ((*(u64 *)l0) & 0xFFFFFFFFULL) != 2ULL ||
      lk_ctor_get(l0, 0u) != pers || lk_ctor_get(l0, 1u) == fstr ||
      lk_string_eq(lk_ctor_get(l0, 1u), fstr) != 1u ||
      lk_ctor_get_uint32(l0, 16u) != 0xCAFEBABEu) {
    return 205ULL;
  }
  if (lsa == fsa || *(u8 *)(lsa + 24ULL) != (u8)11u || *(u8 *)(lsa + 27ULL) != (u8)44u ||
      lmpz == fmpz || lk_nat_beq(pool, lmpz, fmpz) != 1ULL) {
    return 206ULL;
  }
  (void)lk_dec(rt, imp);
  if (rt->live_objs != 0ULL) {
    return 207ULL;
  }
  /* 4. Fail-closed zero-leak rollback on unsupported `LK_TAG_CLOSURE` nested inside a ctor */
  u64 fclos = lk3a_bump_alloc(fcur, 24ULL);
  *(u64 *)fclos = 1ULL | ((u64)LK_TAG_CLOSURE << 56ULL);
  u64 fbad = lk3a_bump_alloc(fcur, 24ULL);
  *(u64 *)fbad = 1ULL | (24ULL << 32ULL) | (2ULL << 48ULL) | (0ULL << 56ULL);
  lk_ctor_set(fbad, 0u, fleaf);
  lk_ctor_set(fbad, 1u, fclos);
  if (lk_up_import_obj(rt, fbad) != 0ULL || rt->live_objs != 0ULL) {
    return 208ULL;
  }
  /* 5. P2-01 / P0-A2: aligned `raw_sc = 1024` (from `scalar_sz` in `1017..1023`) is accepted
   * cleanly with all 1024 scalar bytes preserved, while `raw_sc = 1032 > 1024` fails closed! */
  u64 f1024 = lk3a_bump_alloc(fcur, 1032ULL);
  *(u64 *)f1024 = 1ULL | (1032ULL << 32ULL) | (0ULL << 48ULL) | (0ULL << 56ULL);
  *(u8 *)(f1024 + 8ULL) = (u8)0xA5u;
  *(u8 *)(f1024 + 8ULL + 1023ULL) = (u8)0x5Au;
  u64 i1024 = lk_up_import_obj(rt, f1024);
  if (i1024 == 0ULL || i1024 == f1024 || *(u8 *)(i1024 + 8ULL) != (u8)0xA5u ||
      *(u8 *)(i1024 + 8ULL + 1023ULL) != (u8)0x5Au) {
    return 209ULL;
  }
  (void)lk_dec(rt, i1024);
  if (rt->live_objs != 0ULL) {
    return 219ULL;
  }
  u64 fovf = lk3a_bump_alloc(fcur, 1048ULL);
  *(u64 *)fovf = 1ULL | (1040ULL << 32ULL) | (0ULL << 48ULL) | (0ULL << 56ULL);
  if (lk_up_import_obj(rt, fovf) != 0ULL || rt->live_objs != 0ULL) {
    return 229ULL;
  }
  /* 6. P1-12: signed negative `LeanMPZ` (`mp_size < 0`) preserved cleanly on ingress (both
   * 1-limb small-magnitude `-(2^31+1)` and 2-limb multi-word negative MPZ) with `live_objs == 0`,
   * while `INT32_MIN` (`-2147483648`) fails closed without signed-overflow UB! */
  u64 fneg1_d = lk3a_bump_alloc(fcur, 8ULL);
  *(u64 *)fneg1_d = 2147483649ULL;
  u64 fneg1 = lk3a_bump_alloc(fcur, 24ULL);
  *(u64 *)fneg1 = 1ULL | ((u64)LK_TAG_MPZ << 56ULL);
  *(i32 *)(fneg1 + 8ULL) = 1;
  *(i32 *)(fneg1 + 12ULL) = -1;
  *(u64 *)(fneg1 + 16ULL) = fneg1_d;
  u64 ineg1 = lk_up_import_obj(rt, fneg1);
  if (ineg1 == 0ULL || ineg1 == fneg1 || (ineg1 & LK_SCALAR_MASK) != 0ULL ||
      lk_obj_tag(ineg1) != LK_TAG_MPZ) {
    return 210ULL;
  }
  LkMpz *zn1 = (LkMpz *)ineg1;
  if (zn1->mp_alloc != 1 || zn1->mp_size != -1 || (u64)zn1->mp_d == fneg1_d ||
      zn1->mp_d[0ULL] != 2147483649ULL) {
    return 211ULL;
  }
  (void)lk_dec(rt, ineg1);
  if (rt->live_objs != 0ULL || rt->live_mpz_limbs != 0ULL) {
    return 212ULL;
  }
  u64 fneg2_d = lk3a_bump_alloc(fcur, 16ULL);
  *(u64 *)fneg2_d = 0xCAFEBABEULL;
  *(u64 *)(fneg2_d + 8ULL) = 0x1234ULL;
  u64 fneg2 = lk3a_bump_alloc(fcur, 24ULL);
  *(u64 *)fneg2 = 1ULL | ((u64)LK_TAG_MPZ << 56ULL);
  *(i32 *)(fneg2 + 8ULL) = 2;
  *(i32 *)(fneg2 + 12ULL) = -2;
  *(u64 *)(fneg2 + 16ULL) = fneg2_d;
  u64 ineg2 = lk_up_import_obj(rt, fneg2);
  if (ineg2 == 0ULL || ineg2 == fneg2 || (ineg2 & LK_SCALAR_MASK) != 0ULL ||
      lk_obj_tag(ineg2) != LK_TAG_MPZ) {
    return 213ULL;
  }
  LkMpz *zn2 = (LkMpz *)ineg2;
  if (zn2->mp_alloc != 2 || zn2->mp_size != -2 || zn2->mp_d[0ULL] != 0xCAFEBABEULL ||
      zn2->mp_d[1ULL] != 0x1234ULL) {
    return 214ULL;
  }
  (void)lk_dec(rt, ineg2);
  if (rt->live_objs != 0ULL || rt->live_mpz_limbs != 0ULL) {
    return 215ULL;
  }
  /* Hostile `mp_size = INT32_MIN` (`-2147483648`) -> fails closed, zero leaks */
  u64 fneg_bad = lk3a_bump_alloc(fcur, 24ULL);
  *(u64 *)fneg_bad = 1ULL | ((u64)LK_TAG_MPZ << 56ULL);
  *(u32 *)(fneg_bad + 8ULL) = 1u;
  *(u32 *)(fneg_bad + 12ULL) = 0x80000000u;
  *(u64 *)(fneg_bad + 16ULL) = fneg1_d;
  if (lk_up_import_obj(rt, fneg_bad) != 0ULL || rt->live_objs != 0ULL) {
    return 216ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}
"

c0_decl! (wf := true) lk3aDrvP0 "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_decl.h\"
#include \"lk_env.h\"
#include \"lk_whnf.h\"

extern void lk_rt_init(LkRuntime *rt);
extern u64 lk_rt_add_region(LkRuntime *rt, u64 base, u64 len);
extern void lk_rt_destroy(LkRuntime *rt);
extern u64 lk_box(u64 n);
extern u64 lk_unbox(u64 o);
extern u32 lk_obj_tag(u64 o);
extern u64 lk_ctor_get(u64 o, u32 i);
extern u64 lk_alloc_string(LkRuntime *rt, u64 size, u64 cap, u64 len);
extern u64 lk_mpz_from_u64(LkRuntime *rt, u64 v);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_name_anon(void);
extern u64 lk_name_mk_str(LkRuntime *rt, u64 pre, u64 s);
extern u32 lk_name_eq(BiPool *pool, u64 a, u64 b);
extern u64 lk_list_nil(void);
extern u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
extern u64 lk_level_zero(void);
extern u64 lk_level_mk_succ(LkRuntime *rt, u64 u);
extern u64 lk_lit_mk_nat(LkRuntime *rt, u64 n);
extern u64 lk_lit_mk_str(LkRuntime *rt, u64 s);
extern u64 lk_expr_mk_bvar(LkRuntime *rt, u64 idx);
extern u64 lk_expr_mk_fvar(LkRuntime *rt, u64 fid);
extern u64 lk_expr_mk_sort(LkRuntime *rt, u64 u);
extern u64 lk_expr_mk_const(LkRuntime *rt, u64 n, u64 us);
extern u64 lk_expr_mk_app(LkRuntime *rt, u64 f, u64 a);
extern u64 lk_expr_mk_forall(LkRuntime *rt, u64 n, u64 t, u64 b, u32 bi);
extern u64 lk_expr_mk_let(LkRuntime *rt, u64 n, u64 t, u64 v, u64 b, u32 nd);
extern u64 lk_expr_mk_lit(LkRuntime *rt, u64 l);
extern u64 lk_expr_mk_proj(LkRuntime *rt, u64 sn, u64 idx, u64 st);
extern u32 lk_expr_eqv(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_rh_abbrev(void);
extern u64 lk_cval_mk(LkRuntime *rt, u64 name, u64 lparams, u64 ty);
extern u64 lk_ax_val_mk(LkRuntime *rt, u64 cval, u32 is_unsafe);
extern u64 lk_defn_val_mk(LkRuntime *rt, u64 cval, u64 val, u64 hints, u32 safety, u64 all);
extern u64 lk_thm_val_mk(LkRuntime *rt, u64 cval, u64 val, u64 all);
extern u64 lk_opaque_val_mk(LkRuntime *rt, u64 cval, u64 val, u64 all, u32 is_unsafe);
extern u64 lk_quot_val_mk(LkRuntime *rt, u64 cval, u32 kind);
extern u64 lk_induct_val_mk(LkRuntime *rt, u64 cval, u64 np, u64 ni, u64 all, u64 ctors);
extern u64 lk_induct_val_finish(LkRuntime *rt, u64 o, u64 nnested, u32 flags);
extern u64 lk_ctor_val_mk(LkRuntime *rt, u64 cval, u64 ind, u64 cidx, u64 np, u64 nf);
extern u64 lk_ctor_val_set_unsafe(u64 o, u32 is_unsafe);
extern u64 lk_rec_val_mk(LkRuntime *rt, u64 cval, u64 all, u64 np, u64 ni, u64 nm);
extern u64 lk_rec_val_finish(LkRuntime *rt, u64 o, u64 nmin, u64 rules, u32 flags);
extern u64 lk_cinfo_mk_ax(LkRuntime *rt, u64 v);
extern u64 lk_cinfo_mk_defn(LkRuntime *rt, u64 v);
extern u64 lk_cinfo_mk_thm(LkRuntime *rt, u64 v);
extern u64 lk_cinfo_mk_opaque(LkRuntime *rt, u64 v);
extern u64 lk_cinfo_mk_quot(LkRuntime *rt, u64 v);
extern u64 lk_cinfo_mk_induct(LkRuntime *rt, u64 v);
extern u64 lk_cinfo_mk_ctor(LkRuntime *rt, u64 v);
extern u64 lk_cinfo_mk_rec(LkRuntime *rt, u64 v);
extern u32 lk_cinfo_has_value(u64 ci, u32 allow_opaque);
extern u32 lk_cinfo_is_opaque(u64 ci);
extern u32 lk_cinfo_is_quot(u64 ci);
extern u32 lk_cinfo_can_unfold(u64 ci, u64 us);
extern u64 lk_decl_mk_ax(LkRuntime *rt, u64 v);
extern u64 lk_decl_mk_defn(LkRuntime *rt, u64 v);
extern u64 lk_decl_mk_thm(LkRuntime *rt, u64 v);
extern u64 lk_decl_mk_opaque(LkRuntime *rt, u64 v);
extern u64 lk_decl_quot(void);
extern u64 lk_decl_mk_mutual_defn(LkRuntime *rt, u64 defns);
extern u64 lk_decl_mk_induct(LkRuntime *rt, u64 lparams, u64 nparams, u64 types, u32 is_unsafe);
extern u32 lk_decl_is_unsafe(u64 d);
extern u64 lk_rec_val_get_first_minor_idx(u64 v);
extern u64 lk_rec_val_get_first_index_idx(u64 v);
extern u64 lk_rec_val_get_major_idx(u64 v);
extern u64 lk_rec_val_get_major_induct(u64 v);
extern u64 lk_induct_val_num_ctors(u64 v);
extern u32 lk_induct_val_is_non_rec_structure(u64 v);
extern u64 lk_mk_rec_name(LkRuntime *rt, u64 decl_name);
extern void lk_env_init(LkEnv *env, u32 trust_level);
extern u32 lk_env_add_const(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo);
extern void lk_env_destroy(LkRuntime *rt, LkEnv *env);
extern void lk_whnf_ctx_init(LkWhnfCtx *ctx, LkEnv *env, u64 fuel);
extern void lk_whnf_ctx_destroy(LkRuntime *rt, LkWhnfCtx *ctx);
extern u32 lk_whnf_ctx_last_err(LkWhnfCtx *ctx);
extern u64 lk_str_lit_to_ctor(LkRuntime *rt, u64 s);
extern u64 lk_whnf_core(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx, u64 e, u32 unfold_delta);
extern u64 lk_whnf(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx, u64 e);
extern u64 lk_whnf_cheap(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx, u64 e);
extern u32 lk_is_def_eq_core(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx, u64 a, u64 b);

u64 p0_str_n(LkRuntime *rt, u64 n, u64 w0) {
  u64 s = lk_alloc_string(rt, n + 1ULL, n + 1ULL, n);
  u64 i = 0ULL;
  while (i < n) {
    *(u8 *)(s + 32ULL + i) = (u8)((w0 >> (i << 3ULL)) & 255ULL);
    i = i + 1ULL;
  }
  *(u8 *)(s + 32ULL + n) = (u8)0u;
  return s;
}

u64 p0_name1(LkRuntime *rt, u64 n, u64 w0) {
  return lk_name_mk_str(rt, lk_name_anon(), p0_str_n(rt, n, w0));
}

u64 p0_name2(LkRuntime *rt, u64 n1, u64 w1, u64 n2, u64 w2) {
  return lk_name_mk_str(rt, p0_name1(rt, n1, w1), p0_str_n(rt, n2, w2));
}

u64 p0_lit(LkRuntime *rt, u64 n) {
  return lk_expr_mk_lit(rt, lk_lit_mk_nat(rt, lk_box(n)));
}

/* Count codepoints inside `Expr` `String.ofList (List.cons Char (Char.ofNat cp) ...)` */
u64 p0_oflist_len_and_first(u64 e, u64 *first_cp) {
  if (e == 0ULL || lk_obj_tag(e) != LK_EXPR_APP) {
    return 0xFFFFFFFFULL;
  }
  u64 xs = lk_ctor_get(e, 1u);
  u64 cnt = 0ULL;
  while (xs != 0ULL && lk_obj_tag(xs) == LK_EXPR_APP &&
         lk_obj_tag(lk_ctor_get(xs, 0u)) == LK_EXPR_APP) {
    u64 hd = lk_ctor_get(lk_ctor_get(xs, 0u), 1u);
    u64 lit_e = lk_ctor_get(hd, 1u);
    u64 lit = lk_ctor_get(lit_e, 0u);
    u64 cp = lk_unbox(lk_ctor_get(lit, 0u));
    if (cnt == 0ULL) {
      *first_cp = cp;
    }
    cnt = cnt + 1ULL;
    xs = lk_ctor_get(xs, 1u);
  }
  return cnt;
}

u64 lk3a_test_p0_whnf_fidelity(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  BiPool *pool = (BiPool *)0;
  LkEnv *env = (LkEnv *)(arena + 2048ULL);
  LkWhnfCtx *ctx = (LkWhnfCtx *)(arena + 2176ULL);
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 28672ULL, arena_len - 28672ULL) == 0ULL) {
    return 301ULL;
  }
  lk_env_init(env, 0u);

  u64 s0 = lk_expr_mk_sort(rt, lk_level_zero());
  u64 s1 = lk_expr_mk_sort(rt, lk_level_mk_succ(rt, lk_level_zero()));
  u64 nPr = p0_name1(rt, 2ULL, 0x7250ULL);
  u64 nPrMk = p0_name2(rt, 2ULL, 0x7250ULL, 2ULL, 0x6B6DULL);
  u64 nThm = p0_name1(rt, 2ULL, 0x3174ULL);
  u64 nThm2 = p0_name1(rt, 2ULL, 0x3274ULL);
  u64 nDef = p0_name1(rt, 2ULL, 0x3164ULL);
  u64 nRec = lk_mk_rec_name(rt, nPr);
  u64 nRecExp = p0_name2(rt, 2ULL, 0x7250ULL, 3ULL, 0x636572ULL);
  if (nRec == 0ULL || lk_name_eq(pool, nRec, nRecExp) != 1u) {
    return 302ULL;
  }
  (void)lk_dec(rt, nRecExp);

  /* Register structure `Pr`, ctor `Pr.mk`, recursor `Pr.rec`, defn `d1 := Pr.mk 7`, thms `t1/t2` */
  lk_inc(nPr); lk_inc(s1); lk_inc(nPrMk);
  u64 indV = lk_induct_val_mk(rt, lk_cval_mk(rt, nPr, lk_list_nil(), s1),
    lk_box(0ULL), lk_box(0ULL), lk_list_nil(), lk_list_cons(rt, nPrMk, lk_list_nil()));
  indV = lk_induct_val_finish(rt, indV, lk_box(0ULL), 0u);
  if (lk_induct_val_num_ctors(indV) != 1ULL || lk_induct_val_is_non_rec_structure(indV) != 1u) {
    return 303ULL;
  }
  u64 ciInd = lk_cinfo_mk_induct(rt, indV);

  lk_inc(nPrMk); lk_inc(s1); lk_inc(nPr);
  u64 ctrV = lk_ctor_val_mk(rt, lk_cval_mk(rt, nPrMk, lk_list_nil(), s1),
    nPr, lk_box(0ULL), lk_box(0ULL), lk_box(1ULL));
  ctrV = lk_ctor_val_set_unsafe(ctrV, 0u);
  u64 ciCtr = lk_cinfo_mk_ctor(rt, ctrV);

  /* Recursor helper checks: np=2, nm=1, nmin=3, ni=1 -> first_minor=3, first_index=6, major=7 */
  lk_inc(nPr); lk_inc(s0); lk_inc(s0);
  u64 recTy = lk_expr_mk_forall(rt, lk_name_anon(),
    lk_expr_mk_app(rt, lk_expr_mk_const(rt, nPr, lk_list_nil()), s0), s0, LK_BI_DEFAULT);
  u64 ri = 0ULL;
  while (ri < 7ULL) {
    lk_inc(s0);
    recTy = lk_expr_mk_forall(rt, lk_name_anon(), s0, recTy, LK_BI_DEFAULT);
    ri = ri + 1ULL;
  }
  lk_inc(nRec); lk_inc(nPr);
  u64 recV = lk_rec_val_mk(rt, lk_cval_mk(rt, nRec, lk_list_nil(), recTy),
    lk_list_cons(rt, nPr, lk_list_nil()), lk_box(2ULL), lk_box(1ULL), lk_box(1ULL));
  recV = lk_rec_val_finish(rt, recV, lk_box(3ULL), lk_list_nil(), 0u);
  if (lk_rec_val_get_first_minor_idx(recV) != 3ULL ||
      lk_rec_val_get_first_index_idx(recV) != 6ULL ||
      lk_rec_val_get_major_idx(recV) != 7ULL ||
      lk_rec_val_get_major_induct(recV) != nPr) {
    return 304ULL;
  }
  (void)lk_dec(rt, recV);
  (void)lk_dec(rt, nRec);

  /* New `lk_cinfo_is_opaque`, `lk_cinfo_is_quot`, and 7-case `lk_decl_is_unsafe` */
  lk_inc(nPr); lk_inc(s0); lk_inc(s0);
  u64 opV = lk_opaque_val_mk(rt, lk_cval_mk(rt, nPr, lk_list_nil(), s0), s0, lk_list_nil(), 1u);
  lk_inc(opV);
  u64 ciOp = lk_cinfo_mk_opaque(rt, opV);
  lk_inc(nPr); lk_inc(s0);
  u64 qtV = lk_quot_val_mk(rt, lk_cval_mk(rt, nPr, lk_list_nil(), s0), 0u);
  u64 ciQt = lk_cinfo_mk_quot(rt, qtV);
  u64 dOp = lk_decl_mk_opaque(rt, opV);
  u64 dQt = lk_decl_quot();
  u64 dMut = lk_decl_mk_mutual_defn(rt, lk_list_nil());
  if (lk_cinfo_is_opaque(ciOp) != 1u || lk_cinfo_is_quot(ciQt) != 1u ||
      lk_cinfo_is_opaque(ciQt) != 0u || lk_decl_is_unsafe(dOp) != 1u ||
      lk_decl_is_unsafe(dQt) != 0u || lk_decl_is_unsafe(dMut) != 1u) {
    return 305ULL;
  }
  (void)lk_dec(rt, dMut); (void)lk_dec(rt, dOp); (void)lk_dec(rt, ciQt); (void)lk_dec(rt, ciOp);

  /* `axiom P : Prop`, `d1 := Pr.mk 7`, `t1 : P := 42`, `t2 : P := 99` */
  u64 nP = p0_name1(rt, 1ULL, 0x50ULL);
  lk_inc(nP); lk_inc(s0);
  u64 ciP = lk_cinfo_mk_ax(rt, lk_ax_val_mk(rt, lk_cval_mk(rt, nP, lk_list_nil(), s0), 0u));
  u64 eP = lk_expr_mk_const(rt, nP, lk_list_nil());
  lk_inc(nDef); lk_inc(s1); lk_inc(nPrMk);
  u64 d1Body = lk_expr_mk_app(rt, lk_expr_mk_const(rt, nPrMk, lk_list_nil()), p0_lit(rt, 7ULL));
  u64 ciDef = lk_cinfo_mk_defn(rt, lk_defn_val_mk(rt, lk_cval_mk(rt, nDef, lk_list_nil(), s1),
    d1Body, lk_rh_abbrev(), LK_SAFETY_SAFE, lk_list_nil()));
  lk_inc(nThm); lk_inc(eP);
  u64 ciT1 = lk_cinfo_mk_thm(rt, lk_thm_val_mk(rt, lk_cval_mk(rt, nThm, lk_list_nil(), eP),
    p0_lit(rt, 42ULL), lk_list_nil()));
  lk_inc(nThm2);
  u64 ciT2 = lk_cinfo_mk_thm(rt, lk_thm_val_mk(rt, lk_cval_mk(rt, nThm2, lk_list_nil(), eP),
    p0_lit(rt, 99ULL), lk_list_nil()));
  /* Lean 4.38.0 declaration.h:474: theorems are opaque (has_value(0) == 0, can_unfold == 0). */
  if (lk_cinfo_has_value(ciT1, 0u) != 0u || lk_cinfo_has_value(ciT1, 1u) != 1u ||
      lk_cinfo_can_unfold(ciT1, lk_list_nil()) != 0u) {
    return 306ULL;
  }
  if (lk_env_add_const(rt, pool, env, ciP) != LK_ENV_OK ||
      lk_env_add_const(rt, pool, env, ciInd) != LK_ENV_OK ||
      lk_env_add_const(rt, pool, env, ciCtr) != LK_ENV_OK ||
      lk_env_add_const(rt, pool, env, ciDef) != LK_ENV_OK ||
      lk_env_add_const(rt, pool, env, ciT1) != LK_ENV_OK ||
      lk_env_add_const(rt, pool, env, ciT2) != LK_ENV_OK) {
    return 307ULL;
  }
  (void)lk_dec(rt, ciT2); (void)lk_dec(rt, ciT1); (void)lk_dec(rt, ciDef);
  (void)lk_dec(rt, ciCtr); (void)lk_dec(rt, ciInd); (void)lk_dec(rt, ciP);

  lk_whnf_ctx_init(ctx, env, LK_WHNF_DEFAULT_FUEL);

  /* Lean 4.38.0 theorem opacity: `lk_whnf` does NOT unfold `thmInfo` `t1`, while proof irrel
   * still equates `t1 =?= t2` (both have type `P : Prop`). */
  lk_inc(nThm); lk_inc(nThm2);
  u64 eT1 = lk_expr_mk_const(rt, nThm, lk_list_nil());
  u64 eT2 = lk_expr_mk_const(rt, nThm2, lk_list_nil());
  u64 l42 = p0_lit(rt, 42ULL);
  u64 wT1 = lk_whnf(rt, pool, ctx, eT1);
  if (wT1 == 0ULL || lk_expr_eqv(rt, pool, wT1, eT1) != 1u ||
      lk_is_def_eq_core(rt, pool, ctx, eT1, l42) != LK_DEFEQ_FALSE ||
      lk_is_def_eq_core(rt, pool, ctx, eT1, eT2) != LK_DEFEQ_TRUE) {
    return 308ULL;
  }
  (void)lk_dec(rt, wT1); (void)lk_dec(rt, l42); (void)lk_dec(rt, eT2); (void)lk_dec(rt, eT1);

  /* P0-7: `lk_whnf_cheap` does NOT delta-unfold `Proj` targets and does NOT run `Nat.add` */
  lk_inc(nPr); lk_inc(nDef);
  u64 projD1 = lk_expr_mk_proj(rt, nPr, lk_box(0ULL), lk_expr_mk_const(rt, nDef, lk_list_nil()));
  u64 wCheapProj = lk_whnf_cheap(rt, pool, ctx, projD1);
  u64 wFullProj = lk_whnf(rt, pool, ctx, projD1);
  u64 l7 = p0_lit(rt, 7ULL);
  if (wCheapProj != projD1 || lk_expr_eqv(rt, pool, wFullProj, l7) != 1u) {
    return 309ULL;
  }
  (void)lk_dec(rt, l7); (void)lk_dec(rt, wFullProj);
  (void)lk_dec(rt, wCheapProj); (void)lk_dec(rt, projD1);

  u64 nAdd = lk_expr_mk_const(rt,
    p0_name2(rt, 3ULL, 0x74614EULL, 3ULL, 0x646461ULL), lk_list_nil());
  lk_inc(nAdd);
  u64 add23 = lk_expr_mk_app(rt, lk_expr_mk_app(rt, nAdd, p0_lit(rt, 2ULL)), p0_lit(rt, 3ULL));
  u64 wCheapAdd = lk_whnf_cheap(rt, pool, ctx, add23);
  if (wCheapAdd != add23) {
    return 310ULL;
  }
  (void)lk_dec(rt, wCheapAdd); (void)lk_dec(rt, add23);

  /* P1: `App` head reducing to `App` re-reduces (`((let f := Nat.add 2 in f) 3) -> 5`) */
  lk_inc(nAdd); lk_inc(s0);
  u64 letAdd = lk_expr_mk_let(rt, lk_name_anon(), s0,
    lk_expr_mk_app(rt, nAdd, p0_lit(rt, 2ULL)),
    lk_expr_mk_bvar(rt, lk_box(0ULL)), 0u);
  u64 appLet = lk_expr_mk_app(rt, letAdd, p0_lit(rt, 3ULL));
  u64 wAppLet = lk_whnf(rt, pool, ctx, appLet);
  u64 l5 = p0_lit(rt, 5ULL);
  if (wAppLet == 0ULL || lk_expr_eqv(rt, pool, wAppLet, l5) != 1u) {
    return 311ULL;
  }
  (void)lk_dec(rt, l5); (void)lk_dec(rt, wAppLet); (void)lk_dec(rt, appLet);

  /* P0-7 + P1: `Nat.add (FVar x) (let y := 1 in y)` skips `has_fvar` & returns `orig_app` */
  lk_inc(nPr); lk_inc(s0);
  u64 openAdd = lk_expr_mk_app(rt,
    lk_expr_mk_app(rt, nAdd, lk_expr_mk_fvar(rt, nPr)),
    lk_expr_mk_let(rt, lk_name_anon(), s0, p0_lit(rt, 1ULL),
      lk_expr_mk_bvar(rt, lk_box(0ULL)), 0u));
  u64 wOpen = lk_whnf(rt, pool, ctx, openAdd);
  if (wOpen != openAdd) {
    return 312ULL;
  }
  (void)lk_dec(rt, wOpen); (void)lk_dec(rt, openAdd);

  /* P0-9: Exact 4.37.0 `Nat.shiftLeft` and `Nat.pow` bounds */
  u64 nShl = lk_expr_mk_const(rt, p0_name2(rt, 3ULL, 0x74614EULL, 9ULL, 0ULL), lk_list_nil());
  (void)lk_dec(rt, nShl);
  u64 sShl = lk_alloc_string(rt, 10ULL, 10ULL, 9ULL);
  *(u8 *)(sShl + 32ULL) = (u8)115u; *(u8 *)(sShl + 33ULL) = (u8)104u;
  *(u8 *)(sShl + 34ULL) = (u8)105u; *(u8 *)(sShl + 35ULL) = (u8)102u;
  *(u8 *)(sShl + 36ULL) = (u8)116u; *(u8 *)(sShl + 37ULL) = (u8)76u;
  *(u8 *)(sShl + 38ULL) = (u8)101u; *(u8 *)(sShl + 39ULL) = (u8)102u;
  *(u8 *)(sShl + 40ULL) = (u8)116u; *(u8 *)(sShl + 41ULL) = (u8)0u;
  nShl = lk_expr_mk_const(rt,
    lk_name_mk_str(rt, p0_name1(rt, 3ULL, 0x74614EULL), sShl), lk_list_nil());
  /* `0 <<< 2^40 = 0` */
  lk_inc(nShl);
  u64 shl0 = lk_expr_mk_app(rt, lk_expr_mk_app(rt, nShl, p0_lit(rt, 0ULL)),
    lk_expr_mk_lit(rt, lk_lit_mk_nat(rt, lk_box(1099511627776ULL))));
  u64 wShl0 = lk_whnf(rt, pool, ctx, shl0);
  u64 l0 = p0_lit(rt, 0ULL);
  if (wShl0 == 0ULL || lk_expr_eqv(rt, pool, wShl0, l0) != 1u) {
    return 313ULL;
  }
  (void)lk_dec(rt, wShl0); (void)lk_dec(rt, shl0);
  /* `1 <<< (2^30 - 64)` -> `LK_WHNF_ERR_NAT_TOO_BIG` & `LK_DEFEQ_NAT_TOO_BIG` */
  u64 shlBig = lk_expr_mk_app(rt, lk_expr_mk_app(rt, nShl, p0_lit(rt, 1ULL)),
    p0_lit(rt, 1073741760ULL));
  u64 wShlBig = lk_whnf(rt, pool, ctx, shlBig);
  if (wShlBig != 0ULL || lk_whnf_ctx_last_err(ctx) != LK_WHNF_ERR_NAT_TOO_BIG) {
    return 314ULL;
  }
  if (lk_is_def_eq_core(rt, pool, ctx, shlBig, l0) != LK_DEFEQ_NAT_TOO_BIG) {
    return 315ULL;
  }
  ctx->last_err = LK_WHNF_ERR_OK;
  (void)lk_dec(rt, shlBig);

  u64 nPow = lk_expr_mk_const(rt,
    p0_name2(rt, 3ULL, 0x74614EULL, 3ULL, 0x776F70ULL), lk_list_nil());
  /* `0 ^ UINT_MAX = 0`, `1 ^ UINT_MAX = 1`, `0 ^ (UINT_MAX + 1)` -> NAT_TOO_BIG */
  lk_inc(nPow);
  u64 pow0Max = lk_expr_mk_app(rt, lk_expr_mk_app(rt, nPow, p0_lit(rt, 0ULL)),
    p0_lit(rt, 0xFFFFFFFFULL));
  u64 wP0 = lk_whnf(rt, pool, ctx, pow0Max);
  if (wP0 == 0ULL || lk_expr_eqv(rt, pool, wP0, l0) != 1u) {
    return 316ULL;
  }
  (void)lk_dec(rt, wP0); (void)lk_dec(rt, pow0Max);
  lk_inc(nPow);
  u64 pow1Max = lk_expr_mk_app(rt, lk_expr_mk_app(rt, nPow, p0_lit(rt, 1ULL)),
    p0_lit(rt, 0xFFFFFFFFULL));
  u64 wP1 = lk_whnf(rt, pool, ctx, pow1Max);
  u64 l1 = p0_lit(rt, 1ULL);
  if (wP1 == 0ULL || lk_expr_eqv(rt, pool, wP1, l1) != 1u) {
    return 317ULL;
  }
  (void)lk_dec(rt, wP1); (void)lk_dec(rt, pow1Max);
  u64 pow0Over = lk_expr_mk_app(rt, lk_expr_mk_app(rt, nPow, p0_lit(rt, 0ULL)),
    p0_lit(rt, 0x100000000ULL));
  if (lk_whnf(rt, pool, ctx, pow0Over) != 0ULL ||
      lk_whnf_ctx_last_err(ctx) != LK_WHNF_ERR_NAT_TOO_BIG) {
    return 318ULL;
  }
  ctx->last_err = LK_WHNF_ERR_OK;
  (void)lk_dec(rt, pow0Over); (void)lk_dec(rt, l1); (void)lk_dec(rt, l0);

  /* P1 UTF-8: valid 2/3/4-byte vs overlong `C0 AF`, surrogate `ED A0 80`, >10FFFF `F4 90 80 80` */
  u64 u2 = lk_alloc_string(rt, 3ULL, 3ULL, 1ULL);
  *(u8 *)(u2 + 32ULL) = (u8)0xC3u; *(u8 *)(u2 + 33ULL) = (u8)0xA9u; *(u8 *)(u2 + 34ULL) = (u8)0u;
  u64 eU2 = lk_expr_mk_lit(rt, lk_lit_mk_str(rt, u2));
  u64 c2 = lk_str_lit_to_ctor(rt, eU2);
  u64 *cp0 = (u64 *)(arena + 2560ULL);
  *cp0 = 0ULL;
  if (p0_oflist_len_and_first(c2, cp0) != 1ULL || *cp0 != 0xE9ULL) {
    return 319ULL;
  }
  (void)lk_dec(rt, c2); (void)lk_dec(rt, eU2);

  u64 ov = lk_alloc_string(rt, 3ULL, 3ULL, 2ULL);
  *(u8 *)(ov + 32ULL) = (u8)0xC0u; *(u8 *)(ov + 33ULL) = (u8)0xAFu; *(u8 *)(ov + 34ULL) = (u8)0u;
  u64 eOv = lk_expr_mk_lit(rt, lk_lit_mk_str(rt, ov));
  u64 cOv = lk_str_lit_to_ctor(rt, eOv);
  if (p0_oflist_len_and_first(cOv, cp0) != 2ULL || *cp0 != 0xC0ULL) {
    return 320ULL;
  }
  (void)lk_dec(rt, cOv); (void)lk_dec(rt, eOv);

  u64 sur = lk_alloc_string(rt, 4ULL, 4ULL, 3ULL);
  *(u8 *)(sur + 32ULL) = (u8)0xEDu; *(u8 *)(sur + 33ULL) = (u8)0xA0u;
  *(u8 *)(sur + 34ULL) = (u8)0x80u; *(u8 *)(sur + 35ULL) = (u8)0u;
  u64 eSur = lk_expr_mk_lit(rt, lk_lit_mk_str(rt, sur));
  u64 cSur = lk_str_lit_to_ctor(rt, eSur);
  if (p0_oflist_len_and_first(cSur, cp0) != 3ULL || *cp0 != 0xEDULL) {
    return 321ULL;
  }
  (void)lk_dec(rt, cSur); (void)lk_dec(rt, eSur);

  u64 oor = lk_alloc_string(rt, 5ULL, 5ULL, 4ULL);
  *(u8 *)(oor + 32ULL) = (u8)0xF4u; *(u8 *)(oor + 33ULL) = (u8)0x90u;
  *(u8 *)(oor + 34ULL) = (u8)0x80u; *(u8 *)(oor + 35ULL) = (u8)0x80u;
  *(u8 *)(oor + 36ULL) = (u8)0u;
  u64 eOor = lk_expr_mk_lit(rt, lk_lit_mk_str(rt, oor));
  u64 cOor = lk_str_lit_to_ctor(rt, eOor);
  if (p0_oflist_len_and_first(cOor, cp0) != 4ULL || *cp0 != 0xF4ULL) {
    return 322ULL;
  }
  (void)lk_dec(rt, cOor); (void)lk_dec(rt, eOor);

  /* P2: `str_lit` vs `String.ofList` defeq (`\"hi\" =?= String.ofList ['h','i']`) */
  u64 sHi = p0_str_n(rt, 2ULL, 0x6968ULL);
  u64 eHi = lk_expr_mk_lit(rt, lk_lit_mk_str(rt, sHi));
  u64 cHi = lk_str_lit_to_ctor(rt, eHi);
  if (lk_is_def_eq_core(rt, pool, ctx, eHi, cHi) != LK_DEFEQ_TRUE ||
      lk_is_def_eq_core(rt, pool, ctx, cHi, eHi) != LK_DEFEQ_TRUE) {
    return 323ULL;
  }
  (void)lk_dec(rt, eHi); (void)lk_dec(rt, cHi);

  lk_whnf_ctx_destroy(rt, ctx);
  lk_env_destroy(rt, env);
  (void)lk_dec(rt, nDef); (void)lk_dec(rt, nThm2); (void)lk_dec(rt, nThm);
  (void)lk_dec(rt, nPrMk); (void)lk_dec(rt, nPr);
  (void)lk_dec(rt, s1); (void)lk_dec(rt, s0);
  if (rt->live_objs != 0ULL) {
    return 390ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}
"

private def lk3aTestMod : LeanQbe.T.Module :=
  { fns := lkEnvFullMod.fns ++ lk3aDrvUp_fns ++ lk3aDrvP0_fns
    externs := []
    exits := [] }

#guard lk3aTestMod.fns.all Fn.noStackAlloc
#guard lk3aTestMod.checkAcyclicTrie == true
#guard (PrintC.ppTModule lk3aTestMod).isOk
#guard (PrintC.ppTHeader lk3aTestMod).isOk

/-! ## 3. 4-Way C0 Parity + Live `libleanshared.so` Upstream Bridge & Ingress Oracle -/

private def lk3aTestEntryNames : List Sym :=
  [ "lk3a_test_up_env_lookup"
  , "lk3a_test_up_import_obj"
  , "lk3a_test_p0_whnf_fidelity" ]

private def lk3aAsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"lk3a_test.h\"\n\n" ++
  "#define CHECK(call) do { \\\n" ++
  "  uint64_t r = (call); \\\n" ++
  "  if (r != 0ULL) { \\\n" ++
  "    fprintf(stderr, \"FAIL %s -> %llu\\n\", #call, (unsigned long long)r); return 1; \\\n" ++
  "  } \\\n" ++
  "} while (0)\n\n" ++
  "static uint64_t arena_words[65536];\n\n" ++
  "int main(void) {\n" ++
  "  uint64_t base = (uint64_t)(uintptr_t)arena_words;\n" ++
  "  uint64_t len = (uint64_t)sizeof(arena_words);\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk3a_test_up_env_lookup(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk3a_test_up_import_obj(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk3a_test_p0_whnf_fidelity(base, len));\n" ++
  "  printf(\"LK3A_C0_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

private def lk3aLiveLeanOracleDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include <lean/lean.h>\n" ++
  "#include \"lk3a_test.h\"\n\n" ++
  "extern void lean_initialize(void);\n" ++
  "extern lean_object *l_Lean_LocalContext_mkEmpty___redArg(void);\n" ++
  "extern lean_object *l_Lean_mkEmptyEnvironment(uint32_t trust_level);\n" ++
  "extern lean_object *l_Lean_Environment_addDeclCore(lean_object *env, size_t max_hb,\n" ++
  "  size_t max_rd, lean_object *decl, lean_object *cancel_tk, uint8_t do_check);\n" ++
  "extern lean_object *lean_kernel_whnf(lean_object *env, lean_object *lctx, lean_object *e);\n" ++
  "extern lean_object *lean_name_mk_string(lean_object *pre, lean_object *s);\n" ++
  "extern lean_object *lean_expr_mk_sort(lean_object *u);\n" ++
  "extern lean_object *lean_expr_mk_const(lean_object *n, lean_object *us);\n" ++
  "extern lean_object *lean_expr_mk_app(lean_object *f, lean_object *a);\n" ++
  "extern lean_object *lean_expr_mk_lambda(lean_object *n, lean_object *t,\n" ++
  "                                        lean_object *b, uint8_t bi);\n" ++
  "extern lean_object *lean_expr_mk_forall(lean_object *n, lean_object *t,\n" ++
  "                                        lean_object *b, uint8_t bi);\n" ++
  "extern lean_object *lean_expr_mk_bvar(lean_object *idx);\n" ++
  "extern uint8_t lean_expr_eqv(b_lean_obj_arg a, b_lean_obj_arg b);\n\n" ++
  "static inline uint64_t p2u(void *p) { return (uint64_t)(uintptr_t)p; }\n" ++
  "static inline lean_object *u2p(uint64_t u) { return (lean_object *)(uintptr_t)u; }\n\n" ++
  "static uint64_t arena_words[65536];\n\n" ++
  "int main(void) {\n" ++
  "  lean_initialize();\n" ++
  "  lean_io_mark_end_initialization();\n" ++
  "  uint64_t arena = p2u(arena_words);\n" ++
  "  uint64_t rt = arena;\n" ++
  "  uint64_t pool = 0ULL;\n" ++
  "  uint64_t env = arena + 2048ULL;\n" ++
  "  uint64_t ctx = arena + 2176ULL;\n" ++
  "  lk_rt_init(rt);\n" ++
  "  if (lk_rt_add_region(rt, arena + 20480ULL,\n" ++
  "        (uint64_t)sizeof(arena_words) - 20480ULL) == 0ULL)\n" ++
  "    return 1;\n" ++
  "  /* 1. Live Kernel.Environment (`trustLevel = 3`, `quotInit = 0 -> 1`, `thmDecl`) */\n" ++
  "  lean_object *eio = l_Lean_mkEmptyEnvironment(3u);\n" ++
  "  if (lean_obj_tag(eio) != 0) return 2;\n" ++
  "  lean_object *lenv0 = lean_ctor_get(eio, 0);\n" ++
  "  lean_mark_persistent(lenv0);\n" ++
  "  lean_object *kenv0 = lean_task_get(lean_ctor_get(lenv0, 2));\n" ++
  "  lean_mark_persistent(kenv0);\n" ++
  "  if (lk_up_env_trust_level(p2u(kenv0)) != 3u) return 3;\n" ++
  "  if (lk_up_env_is_quot_init(p2u(kenv0)) != 0u) return 4;\n" ++
  "  /* Add live `thmDecl`: `myThm : ∀ (P : Prop), P -> P := fun P h => h` */\n" ++
  "  lean_object *s0 = lean_expr_mk_sort(lean_box(0));\n" ++
  "  lean_object *b0 = lean_expr_mk_bvar(lean_box(0));\n" ++
  "  lean_object *b1 = lean_expr_mk_bvar(lean_box(1));\n" ++
  "  lean_object *nm = lean_name_mk_string(lean_box(0), lean_mk_string(\"myThm\"));\n" ++
  "  lean_mark_persistent(s0); lean_mark_persistent(b0);\n" ++
  "  lean_mark_persistent(b1); lean_mark_persistent(nm);\n" ++
  "  lean_object *tyInner = lean_expr_mk_forall(nm, b0, b1, 0);\n" ++
  "  lean_object *ty = lean_expr_mk_forall(nm, s0, tyInner, 0);\n" ++
  "  lean_object *bdInner = lean_expr_mk_lambda(nm, b0, b0, 0);\n" ++
  "  lean_object *bd = lean_expr_mk_lambda(nm, s0, bdInner, 0);\n" ++
  "  lean_mark_persistent(ty); lean_mark_persistent(bd);\n" ++
  "  lean_object *cval = lean_alloc_ctor(0, 3, 0);\n" ++
  "  lean_ctor_set(cval, 0, nm);\n" ++
  "  lean_ctor_set(cval, 1, lean_box(0));\n" ++
  "  lean_ctor_set(cval, 2, ty);\n" ++
  "  lean_object *all = lean_alloc_ctor(1, 2, 0);\n" ++
  "  lean_ctor_set(all, 0, nm);\n" ++
  "  lean_ctor_set(all, 1, lean_box(0));\n" ++
  "  lean_object *tv = lean_alloc_ctor(0, 3, 0);\n" ++
  "  lean_ctor_set(tv, 0, cval);\n" ++
  "  lean_ctor_set(tv, 1, bd);\n" ++
  "  lean_ctor_set(tv, 2, all);\n" ++
  "  lean_object *tdecl = lean_alloc_ctor(2, 1, 0);\n" ++
  "  lean_ctor_set(tdecl, 0, tv);\n" ++
  "  lean_mark_persistent(tdecl);\n" ++
  "  lean_object *res = l_Lean_Environment_addDeclCore(lenv0, 0, 0, tdecl, lean_box(0), 1);\n" ++
  "  if (lean_obj_tag(res) != 1) return 5;\n" ++
  "  lean_object *lenv1 = lean_ctor_get(res, 0);\n" ++
  "  lean_mark_persistent(lenv1);\n" ++
  "  lean_object *kenv1 = lean_task_get(lean_ctor_get(lenv1, 2));\n" ++
  "  lean_mark_persistent(kenv1);\n" ++
  "  uint64_t found = lk_up_env_find(rt, p2u(kenv1), p2u(nm));\n" ++
  "  if (found == 0ULL || lk_cinfo_kind(found) != 2u) return 6;\n" ++
  "  /* Attach live `kenv1` to `LkEnv`, verify `lk_whnf` matches `lean_kernel_whnf` */\n" ++
  "  lk_env_init(env, 0u);\n" ++
  "  lk_env_attach_upstream(env, p2u(kenv1), 1ULL);\n" ++
  "  if (lk_env_trust_level(env) != 3u || lk_env_is_quot_init(env) != 0u ||\n" ++
  "      lk_env_find(pool, env, p2u(nm)) != found) return 7;\n" ++
  "  lk_whnf_ctx_init(ctx, env, 10000ULL);\n" ++
  "  lean_object *cThm = lean_expr_mk_const(nm, lean_box(0));\n" ++
  "  lean_mark_persistent(cThm);\n" ++
  "  lean_object *lctx = l_Lean_LocalContext_mkEmpty___redArg();\n" ++
  "  lean_mark_persistent(lctx);\n" ++
  "  lean_object *lw_res = lean_kernel_whnf(lenv1, lctx, cThm);\n" ++
  "  if (lean_obj_tag(lw_res) != 1) return 18;\n" ++
  "  lean_object *lw = lean_ctor_get(lw_res, 0);\n" ++
  "  lean_mark_persistent(lw);\n" ++
  "  uint64_t kw = lk_whnf(rt, pool, ctx, p2u(cThm));\n" ++
  "  if (kw == 0ULL || lean_expr_eqv(u2p(kw), lw) != 1) return 8;\n" ++
  "  (void)lk_dec(rt, kw);\n" ++
  "  /* 2. Live mimalloc non-persistent `lk_up_import_obj` (`Expr` + `String` + mpz) */\n" ++
  "  lean_object *fstr = lean_mk_string(\"hello_lean437\");\n" ++
  "  lean_object *fbig = lean_cstr_to_nat(\"340282366920938463463374607431768211457\");\n" ++
  "  lean_object *flit = lean_alloc_ctor(0, 1, 0);\n" ++
  "  lean_ctor_set(flit, 0, fbig);\n" ++
  "  lean_object *fpair = lean_alloc_ctor(0, 2, 0);\n" ++
  "  lean_ctor_set(fpair, 0, fstr);\n" ++
  "  lean_ctor_set(fpair, 1, flit);\n" ++
  "  uint64_t imp = lk_up_import_obj(rt, p2u(fpair));\n" ++
  "  if (imp == 0ULL || imp == p2u(fpair)) return 9;\n" ++
  "  if (lk_string_eq(lk_ctor_get(imp, 0u), p2u(fstr)) != 1u) return 10;\n" ++
  "  uint64_t impBig = lk_ctor_get(lk_ctor_get(imp, 1u), 0u);\n" ++
  "  if (lk_nat_beq(pool, impBig, p2u(fbig)) != 1ULL) return 11;\n" ++
  "  (void)lk_dec(rt, imp);\n" ++
  "  lean_dec(fpair);\n" ++
  "  lk_whnf_ctx_destroy(rt, ctx);\n" ++
  "  lk_env_destroy(rt, env);\n" ++
  "  lk_rt_destroy(rt);\n" ++
  "  printf(\"LK3A_LIVE_LIBLEANSHARED_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let sysroot ← resolveLeanSysroot
  let leanIncDir := (sysroot / "include").toString
  let leanLibDir := (sysroot / "lib" / "lean").toString
  let cc ← resolveCc
  let cSrc ← match PrintC.ppTModule lk3aTestMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let hSrc ← match PrintC.ppTHeader lk3aTestMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/lk3a_c0_asan_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "lk3a_test.h") hSrc
    IO.FS.writeFile (dir / "lk3a_test.c") cSrc
    IO.FS.writeFile (dir / "driver.c") lk3aAsanDriver
    IO.FS.writeFile (dir / "live_oracle.c") lk3aLiveLeanOracleDriver
    let bin := dir / "lk3a_c0_asan"
    let _ ← runCmdChecked cc
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "lk3a_test.c").toString, (dir / "driver.c").toString
       , "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "LK3A_C0_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected C0 ASan/UBSan output: {out}")
    let liveBin := dir / "lk3a_live_oracle"
    let _ ← runCmdChecked cc
      #[ "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime", "-I", leanIncDir
       , (dir / "lk3a_test.c").toString, (dir / "live_oracle.c").toString
       , "-L", leanLibDir, s!"-Wl,-rpath,{leanLibDir}", "-lleanshared"
       , "-o", liveBin.toString ]
    let liveOut ← runCmdChecked liveBin.toString #[]
    if !liveOut.trimAscii.toString.endsWith "LK3A_LIVE_LIBLEANSHARED_OK" then
      throw (IO.userError s!"unexpected live libleanshared output: {liveOut}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

private def runLk3aFastSuite (fused : Bool) : IO Unit := do
  let prog ← match FastInterp.RB64.compileModuleOpt lk3aTestMod fused fused true with
    | .ok p => pure p
    | .error _ => throw (IO.userError s!"FastInterp RB64 compile failed (fused={fused})")
  let m0 := zeroMemRegion 4096#64 262144
  for fn in lk3aTestEntryNames do
    match FastInterp.AVM.run prog 16000000 (FastInterp.AVM.init prog fn [4096, 262144] m0) with
    | .done [r] _ => assertEqIO r 0 s!"FastInterp(fused={fused}) {fn}"
    | .done _ _ => throw (IO.userError s!"FastInterp(fused={fused}) {fn}: bad arity")
    | .outOfFuel => throw (IO.userError s!"FastInterp(fused={fused}) {fn}: outOfFuel")
    | .trap => throw (IO.userError s!"FastInterp(fused={fused}) {fn}: trap")

#eval runLk3aFastSuite false
#eval runLk3aFastSuite true

#eval show IO Unit from do
  let m0 := zeroMemRegion 4096#64 262144
  for fn in lk3aTestEntryNames do
    let ((rc, ()), _) ← runFlatOn lk3aTestMod fn [i64, i64] [i64] (4096#64, 262144#64, ()) m0
    assertEqIO rc 0#64 s!"FlatInterp {fn}"

/-! ## 4. `<= std3` Axiom Hygiene Audit -/

#assert_std3 lkUpstreamEnvMod_checkAcyclic
#assert_std3 lkEnvMod_checkAcyclic
#assert_std3 lkEnvFullMod_checkAcyclic
#assert_std3 lkEnvCertMod_checkAcyclicTrie
#assert_std3 lkEnvCertMod_moduleOk

end LeanQbeTest.T.Lk3aUpstreamEnvTest
