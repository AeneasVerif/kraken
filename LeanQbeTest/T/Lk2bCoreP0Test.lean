/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean
import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.PrintC
import LeanQbe.T.PrintCpp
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
import LeanQbe.T.Examples.LeanKernel.Core.ForEach
import LeanQbe.T.Examples.LeanKernel.Core.ExprMap
import LeanQbe.T.Examples.LeanKernel.Core.Spec
import LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
import LeanQbe.T.Examples.LeanKernel.Core.Cert
meta import Lean
meta import Lean.Elab.Command
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.PrintCpp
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
meta import LeanQbe.T.Examples.LeanKernel.Core.ForEach
meta import LeanQbe.T.Examples.LeanKernel.Core.ExprMap
meta import LeanQbe.T.Examples.LeanKernel.Core.Spec
meta import LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
meta import LeanQbe.T.Examples.LeanKernel.Core.Cert

/-!
# `LK-2b` Phase-0 Core Fidelity, Upstream Helpers, `ForEach`, `ExprMap`, & Cert Test Suite

Arch-isolated (`0` X64 / Arm64 imports, `<= std3`) end-to-end verification of Phase-0 `Core/`
remediation and expansion:
1. **Live Lean 4.37.0 Pure Oracle** differential tests for all `P0-4` `LkLevel.normalize` fixes
   (`.num < .str`, pure lexicographic param/mvar order against hash-inverted names, `max < imax`,
   recursive `succ`-stripping, 3/4-way left-assoc `max`, `succ (imax u (succ v))` outer `succ`,
   empty-`vs` `substParams`, `isGeq`, `isEquivalent`, `getUndefParam`, `LkName.{getRoot,
   isPrefixOf,appendCore,appendAfter}`, `LkExpr.instantiateFromPure`).
2. **Runtime C0 / C++0 suite** (`FlatInterp` + unfused/fused `FastInterp.RB64` + `PrintC`
   ASan/UBSan + `rt->live_objs == 0` leak checks):
   - P1 DAG memoization of `lk_expr_has_loose_bvar` on a depth-40 shared DAG ($2^{40}$ paths).
   - `lk_is_likely_unshared` on ST `rc == 1`, MT-unique `rc == 0xFFFFFFFF`, shared `rc == 2`,
     persistent `rc == 0`, and scalar.
   - All new `Name`/`Level`/`Expr`/`Replace`/`Instantiate`/`Abstract` upstream helpers.
   - `Core/ForEach` (`for_each_tpl<true/false>`, `for_each_offset_tpl`, `find_tpl`) on depth-35
     shared DAG + `replace_tpl<Fn, Skip>` C++0 test.
   - `Core/ExprMap` (`LkExprMap` RC-owned structural lookup across distinct pointers & key
     survival after caller `lk_dec`; `LkExprPairSet` symmetric `(t, s)`/`(s, t)` canonicalization
     including hash-tie symmetry; zero leaks).
3. **`#assert_std3` axiom audit** on `lkForEachMod_checkAcyclic`, `lkExprMapMod_checkAcyclic`,
   `LkHeapMonoOn`, and all newly certified `Core/Cert` theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk2bCoreP0Test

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
open LeanQbe.T.Examples.LeanKernel.Core.ForEach
open LeanQbe.T.Examples.LeanKernel.Core.ExprMap
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.Cert

/-! ## 1. Architecture-Isolation Guard (`0` X64 / Arm64 Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Lk2bCoreP0Test leaked arch imports: {arch.toList}"

/-! ## 2. Live Lean 4.37.0 Pure Oracle for `P0-4` `LkLevel.normalize` & `Core/Spec.lean` -/

private def toLkName : Lean.Name → LkName
  | .anonymous => .anonymous
  | .str p s => .str (toLkName p) s.toUTF8.toList
  | .num p n => .num (toLkName p) n

private def fromLkName : LkName → Lean.Name
  | .anonymous => .anonymous
  | .str p s => .str (fromLkName p) (String.fromUTF8! ⟨s.toArray⟩)
  | .num p n => .num (fromLkName p) n

private def toLkLevel : Lean.Level → LkLevel
  | .zero => .zero
  | .succ u => .succ (toLkLevel u)
  | .max u v => .max (toLkLevel u) (toLkLevel v)
  | .imax u v => .imax (toLkLevel u) (toLkLevel v)
  | .param n => .param (toLkName n)
  | .mvar id => .mvar (toLkName id.name)

private def fromLkLevel : LkLevel → Lean.Level
  | .zero => .zero
  | .succ u => .succ (fromLkLevel u)
  | .max u v => .max (fromLkLevel u) (fromLkLevel v)
  | .imax u v => .imax (fromLkLevel u) (fromLkLevel v)
  | .param n => .param (fromLkName n)
  | .mvar n => .mvar ⟨fromLkName n⟩

private def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At base

private def runFlatOn (m : LeanQbe.T.Module) (fn : Sym) (argTys retTys : List Ty)
    (args : Tup Val argTys) (m0 : Mem 64) (fuel : Nat := 8000000) :
    IO (Tup Val retTys × Mem 64) :=
  match interpModuleStack m fuel fn argTys retTys args m0 with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"FlatInterp {fn}: ub")
  | .outOfFuel => throw (IO.userError s!"FlatInterp {fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterp {fn}: exit {f}")

private def assertEqIO {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

#eval show IO Unit from do
  -- 2.1 `.num < .str` lexicographic ordering (P0-4 bug #1)
  let nNum : Lean.Name := Lean.Name.mkNum .anonymous 999
  let nStr : Lean.Name := Lean.Name.mkStr .anonymous "a"
  assertEqIO (lkNameLexLt (toLkName nNum) (toLkName nStr)) (Lean.Name.lt nNum nStr)
    "lkNameLexLt .num < .str"
  assertEqIO (lkNameLexLt (toLkName nStr) (toLkName nNum)) (Lean.Name.lt nStr nNum)
    "lkNameLexLt .str !< .num"
  assertEqIO (lkNameLexLt (toLkName nNum) (toLkName nStr)) true ".num < .str must be true"
  -- 2.2 Find a hash-inverted pair of param names where `hash a > hash b` yet `a < b` lex!
  let mut foundInv : Bool := false
  let cands := ["a", "b", "c", "d", "u", "v", "w", "x", "y", "z", "u1", "u2", "alpha", "beta"]
  for sa in cands do
    for sb in cands do
      let na := Lean.Name.mkStr .anonymous sa
      let nb := Lean.Name.mkStr .anonymous sb
      if Lean.Name.lt na nb && (toLkName na).hash.toNat > (toLkName nb).hash.toNat then
        foundInv := true
        let l := Lean.Level.max (.param nb) (.param na)
        let got := fromLkLevel (toLkLevel l).normalize
        let exp := l.normalize
        assertEqIO got exp s!"normalize hash-inverted params ({sa}, {sb})"
  assertEqIO foundInv true "must exercise at least one hash-inverted param pair"
  -- 2.3 Exhaustive `LkLevel.normalize`, `isGeq`, `isEquivalent` oracle vs `Lean.Level`
  let lu := Lean.Level.param `u
  let lv := Lean.Level.param `v
  let lw := Lean.Level.param `w
  let lz := Lean.Level.param `z
  let lm := Lean.Level.mvar ⟨`m⟩
  let lnum := Lean.Level.param (Lean.Name.mkNum .anonymous 7)
  let levels : List Lean.Level :=
    [ .zero
    , .succ .zero
    , .succ (.succ .zero)
    , lu, lv, lw, lm, lnum
    , .max lv lu
    , .max lu lnum
    , .max lu (.max lv (.max lw lz))                   -- 4-way left-assoc `lkMkNaryMax`
    , .max (.max lw lv) (.max lu lz)
    , .max (.imax lu lv) (.max lu lw)                  -- `max < imax` ordering
    , .max (.imax (.succ lu) lw) (.imax lu lw)         -- recursive `succ`-stripping
    , .succ (.imax lu (.succ lv))                      -- outer `addOffset k` on `isNeverZero` imax
    , .succ (.succ (.imax lu (.max lv (.succ lw))))
    , .succ (.imax lu lv)
    , .max (.succ (.succ .zero)) (.succ (.succ lu))    -- drop subsumed explicit
    , .max (.succ (.succ (.succ .zero))) (.succ lu)
    , .imax (.succ .zero) lv
    , .imax lu (.imax lv .zero)
    , .max (.succ lm) (.max lm (.succ lu))
    , .max (.imax (.succ (.succ lu)) lw) (.imax (.succ lu) lw) ]
  for l in levels do
    let got := fromLkLevel (toLkLevel l).normalize
    let exp := l.normalize
    assertEqIO got exp s!"LkLevel.normalize mismatch on {l}"
  -- Exact fast-path `Lean.Level.geq.go` oracle (`Lean/Level.lean:801-816`), plus soundness against
  -- Lean 4.38.0's `Canonical.normalize` fallback in `Lean.Level.geq` & `Lean.Level.isEquiv`.
  let rec leanGeqGo (u v : Lean.Level) : Bool :=
    u == v ||
    let k := fun () =>
      match v with
      | .imax v1 v2 => leanGeqGo u v1 && leanGeqGo u v2
      | _ =>
        let v' := v.getLevelOffset
        (u.getLevelOffset == v' || v'.isZero) && u.getOffset ≥ v.getOffset
    match u, v with
    | _, .zero => true
    | u, .max v1 v2 => leanGeqGo u v1 && leanGeqGo u v2
    | .max u1 u2, v => leanGeqGo u1 v || leanGeqGo u2 v || k ()
    | .imax _ u2, v => leanGeqGo u2 v
    | .succ u', .succ v' => leanGeqGo u' v'
    | _, _ => k ()
  for a in levels do
    for b in levels do
      let gLk := (toLkLevel a).isGeq (toLkLevel b)
      assertEqIO gLk (leanGeqGo a.normalize b.normalize)
        s!"LkLevel.isGeq fast-path mismatch on ({a}, {b})"
      if gLk then
        assertEqIO (Lean.Level.geq a b) true s!"LkLevel.isGeq soundness on ({a}, {b})"
      let eLk := (toLkLevel a).isEquivalent (toLkLevel b)
      assertEqIO eLk (a == b || a.normalize == b.normalize)
        s!"LkLevel.isEquivalent fast-path mismatch on ({a}, {b})"
      if eLk then
        assertEqIO (Lean.Level.isEquiv a b) true s!"LkLevel.isEquivalent soundness on ({a}, {b})"
  -- 2.4 `LkLevel.substParams` empty `vs` short-circuit (P0-4 bug)
  let luLk := toLkLevel lu
  assertEqIO (luLk.substParams [toLkName `u] []) luLk "substParams empty vs short-circuit"
  -- 2.5 `LkLevel.getUndefParam`
  let lCombo := toLkLevel (.max (.succ lu) (.imax lv lw))
  assertEqIO (lCombo.getUndefParam [toLkName `u, toLkName `v, toLkName `w]) none
    "getUndefParam all defined"
  assertEqIO (lCombo.getUndefParam [toLkName `u]) (some (toLkName `v))
    "getUndefParam preorder first missing"
  -- 2.6 `LkName.{getRoot,isPrefixOf,appendCore,appendAfter}`
  let nDeep : Lean.Name :=
    Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr .anonymous "Foo") "bar") 3
  let nPre : Lean.Name := Lean.Name.mkStr .anonymous "Foo"
  assertEqIO (fromLkName (toLkName nDeep).getRoot) nPre "LkName.getRoot"
  assertEqIO ((toLkName nPre).isPrefixOf (toLkName nDeep)) (nPre.isPrefixOf nDeep)
    "LkName.isPrefixOf true"
  assertEqIO ((toLkName nDeep).isPrefixOf (toLkName nPre)) (nDeep.isPrefixOf nPre)
    "LkName.isPrefixOf false"
  assertEqIO (fromLkName ((toLkName nPre).appendAfter "_1".toUTF8.toList))
    (Lean.Name.mkStr .anonymous "Foo_1") "LkName.appendAfter"
  -- 2.7 `LkExpr.instantiateFromPure` with non-zero `start`
  let eB0 := LkExpr.bvar 0
  let eB1 := LkExpr.bvar 1
  let eB2 := LkExpr.bvar 2
  let eS0 := LkExpr.sort .zero
  let eApp := LkExpr.app eB0 (LkExpr.app eB1 eB2)
  assertEqIO (eApp.instantiateFromPure 1 0 [eS0] false)
    (LkExpr.app eB0 (LkExpr.app eS0 eB1))
    "instantiateFromPure start=1 shifts >1 down and leaves 0 intact"

/-! ## 3. Runtime C0 + C++0 Drivers (`ForEach`, `ExprMap`, `P1` DAG, Upstream Helpers) -/

c0_decl! (wf := true) lk2bP0Drv "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_replace.h\"
#include \"lk_expr_map.h\"

extern void lk_rt_init(LkRuntime *rt);
extern u64 lk_rt_add_region(LkRuntime *rt, u64 base, u64 len);
extern void lk_rt_destroy(LkRuntime *rt);
extern u64 lk_box(u64 n);
extern u32 lk_obj_tag(u64 o);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_alloc_ctor(LkRuntime *rt, u32 tag, u32 num_objs, u32 scalar_sz);
extern u64 lk_ctor_get(u64 o, u32 i);
extern void lk_ctor_set(u64 o, u32 i, u64 v);
extern u64 lk_alloc_string(LkRuntime *rt, u64 sz, u64 cap, u64 utf8_len);
extern u64 lk_string_size(u64 o);
extern u32 lk_string_eq(u64 a, u64 b);
extern u64 lk_string_append(LkRuntime *rt, u64 a, u64 b);
extern u64 lk_name_anon(void);
extern u64 lk_name_mk_str(LkRuntime *rt, u64 pre, u64 s);
extern u64 lk_name_mk_num(LkRuntime *rt, u64 pre, u64 num);
extern u32 lk_name_eq(BiPool *pool, u64 a, u64 b);
extern u64 lk_name_get_root(u64 n);
extern u32 lk_name_is_prefix_of(BiPool *pool, u64 p, u64 n);
extern u64 lk_name_append_after(LkRuntime *rt, u64 n, u64 suf);
extern u64 lk_name_append_index_after(LkRuntime *rt, u64 n, u64 idx);
extern u64 lk_list_nil(void);
extern u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
extern u64 lk_list_len(u64 l);
extern u64 lk_level_zero(void);
extern u64 lk_level_mk_succ(LkRuntime *rt, u64 u);
extern u64 lk_level_mk_one(LkRuntime *rt);
extern u32 lk_level_is_one(u64 u);
extern u64 lk_level_mk_max_raw(LkRuntime *rt, u64 u, u64 v);
extern u64 lk_level_mk_imax_raw(LkRuntime *rt, u64 u, u64 v);
extern u64 lk_level_mk_param(LkRuntime *rt, u64 name);
extern u32 lk_level_eq(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u32 lk_level_normalizes_to_zero(LkRuntime *rt, u64 u);
extern u64 lk_level_get_undef_param(LkRuntime *rt, BiPool *pool, u64 l, u64 lparams);
extern u64 lk_level_lparams_to_levels(LkRuntime *rt, u64 lparams);
extern u32 lk_expr_binder_info(u64 e);
extern u64 lk_lit_mk_nat(LkRuntime *rt, u64 n);
extern u64 lk_lit_mk_str(LkRuntime *rt, u64 s);
extern u64 lk_lit_type(LkRuntime *rt, u64 lit);
extern u64 lk_expr_mk_bvar(LkRuntime *rt, u64 idx);
extern u64 lk_expr_mk_fvar(LkRuntime *rt, u64 nm);
extern u64 lk_expr_mk_sort(LkRuntime *rt, u64 u);
extern u64 lk_expr_mk_const(LkRuntime *rt, u64 nm, u64 us);
extern u64 lk_expr_mk_app(LkRuntime *rt, u64 f, u64 a);
extern u64 lk_expr_mk_lam(LkRuntime *rt, u64 bn, u64 ty, u64 body, u32 bi);
extern u64 lk_expr_mk_forall(LkRuntime *rt, u64 bn, u64 ty, u64 body, u32 bi);
extern u64 lk_expr_mk_arrow(LkRuntime *rt, u64 dom, u64 body);
extern u32 lk_expr_is_atomic(u64 e);
extern u64 lk_expr_get_app_fn(u64 e);
extern u64 lk_expr_get_app_num_args(u64 e);
extern u64 lk_expr_consume_type_annotations(u64 e);
extern u32 lk_expr_eqv(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u32 lk_is_likely_unshared(u64 o);
extern void lk_rep_cache_init(LkReplaceCache *c);
extern u64 lk_rep_cache_lookup(LkReplaceCache *c, u64 key, u32 off);
extern u64 lk_rep_cache_insert(LkRuntime *rt, LkReplaceCache *c, u64 key, u32 off, u64 val);
extern void lk_rep_cache_destroy(LkRuntime *rt, LkReplaceCache *c);
extern u64 lk_expr_update_sort(LkRuntime *rt, u64 orig, u64 nu);
extern u64 lk_expr_update_const(LkRuntime *rt, u64 orig, u64 nus);
extern u64 lk_expr_update_binding_bi(LkRuntime *rt, u64 orig, u64 nty, u64 nbody, u32 bi);
extern u32 lk_expr_has_loose_bvar(LkRuntime *rt, u64 e, u64 idx);
extern u32 lk_expr_is_arrow(LkRuntime *rt, u64 e);
extern u64 lk_expr_infer_implicit(LkRuntime *rt, u64 e, u32 strict);
extern u64 lk_expr_instantiate_from(LkRuntime *rt, u64 e, u64 start, u64 n, u64 *subst, u32 rev);
extern u64 lk_expr_cheap_beta_reduce(LkRuntime *rt, u64 e);
extern u64 lk_expr_apply_beta(LkRuntime *rt, u64 e, u64 n, u64 *rev_args, u32 pdata, u32 zeta);
extern u64 lk_expr_instantiate_lparams_checked(LkRuntime *rt, BiPool *pool, u64 e, u64 ps, u64 vs);
extern u64 lk_expr_abstract_range(LkRuntime *rt, BiPool *pool, u64 e, u64 n_nat, u64 subst_arr);
extern u64 lk_expr_count_nodes(LkRuntime *rt, u64 e);
extern u64 lk_expr_count_nodes_no_partial(LkRuntime *rt, u64 e);
extern u64 lk_expr_find_const(LkRuntime *rt, BiPool *pool, u64 e, u64 target_name);
extern u64 lk_expr_find_loose_bvar(LkRuntime *rt, u64 e, u64 target);
extern void lk_expr_map_init(LkExprMap *m);
extern void lk_expr_map_destroy(LkRuntime *rt, LkExprMap *m);
extern u64 lk_expr_map_find(LkRuntime *rt, BiPool *pool, LkExprMap *m, u64 key);
extern u32 lk_expr_map_insert(LkRuntime *rt, BiPool *pool, LkExprMap *m, u64 key, u64 val);
extern void lk_expr_pset_init(LkExprPairSet *s);
extern void lk_expr_pset_destroy(LkRuntime *rt, LkExprPairSet *s);
extern u32 lk_expr_pset_contains(LkRuntime *rt, BiPool *pool, LkExprPairSet *s, u64 t, u64 u);
extern u32 lk_expr_pset_insert(LkRuntime *rt, BiPool *pool, LkExprPairSet *s, u64 t, u64 u);

u64 mk_ascii_str(LkRuntime *rt, u64 len, u8 c0, u8 c1, u8 c2, u8 c3) {
  u64 s = lk_alloc_string(rt, len + 1ULL, len + 1ULL, len);
  if (s == 0ULL) return 0ULL;
  u8 *d = (u8 *)(s + 32ULL);
  if (len > 0ULL) d[0ULL] = c0;
  if (len > 1ULL) d[1ULL] = c1;
  if (len > 2ULL) d[2ULL] = c2;
  if (len > 3ULL) d[3ULL] = c3;
  return s;
}

/* Test 1: P1 DAG `lk_expr_has_loose_bvar` (depth 40 = 2^40 paths) + `lk_is_likely_unshared` MT. */
u64 lk2b_p0_test_dag_and_unshared(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 2048ULL, arena_len - 2048ULL) == 0ULL) return 101ULL;
  /* MT-unique `rc == 0xFFFFFFFF` + ST `rc == 1` + shared `rc == 2` + persistent `rc == 0` */
  u64 b0 = lk_expr_mk_bvar(rt, lk_box(0ULL));
  if (lk_is_likely_unshared(b0) != 1u) return 102ULL;
  if (lk_is_likely_unshared(lk_box(5ULL)) != 0u) return 103ULL;
  u64 hdr_orig = *(u64 *)b0;
  *(u64 *)b0 = (hdr_orig & 0xFFFFFFFF00000000ULL) | 0xFFFFFFFFULL;
  if (lk_is_likely_unshared(b0) != 1u) return 104ULL;
  *(u64 *)b0 = (hdr_orig & 0xFFFFFFFF00000000ULL) | 2ULL;
  if (lk_is_likely_unshared(b0) != 0u) return 105ULL;
  *(u64 *)b0 = (hdr_orig & 0xFFFFFFFF00000000ULL) | 0ULL;
  if (lk_is_likely_unshared(b0) != 0u) return 106ULL;
  *(u64 *)b0 = hdr_orig;
  /* Build depth-40 shared DAG: dag_0 = bvar 0, dag_{k+1} = app dag_k dag_k (2^40 paths!) */
  u64 dag = b0;
  u64 k = 0ULL;
  while (k < 40ULL) {
    lk_inc(dag);
    dag = lk_expr_mk_app(rt, dag, dag);
    if (dag == 0ULL) return 107ULL;
    k = k + 1ULL;
  }
  if (lk_expr_has_loose_bvar(rt, dag, 0ULL) != 1u) return 108ULL;
  if (lk_expr_has_loose_bvar(rt, dag, 99ULL) != 0u) return 109ULL;
  /* Also test `Core/ForEach` on depth-40 DAG: `partial_apps=true` visits 40 shared Apps + 2 leaf
     bvars = 42 (O(|V|), not 2^40!), and curried `((f a) b) c` skips intermediate Apps for false. */
  u64 cnt = lk_expr_count_nodes(rt, dag);
  if (cnt != 42ULL) return 110ULL;
  u64 cnt_np = lk_expr_count_nodes_no_partial(rt, dag);
  if (cnt_np != 120ULL) return 111ULL;
  u64 f0 = lk_expr_mk_bvar(rt, lk_box(1ULL));
  u64 a1 = lk_expr_mk_bvar(rt, lk_box(2ULL));
  u64 a2 = lk_expr_mk_bvar(rt, lk_box(3ULL));
  u64 a3 = lk_expr_mk_bvar(rt, lk_box(4ULL));
  u64 curried = lk_expr_mk_app(rt, lk_expr_mk_app(rt, lk_expr_mk_app(rt, f0, a1), a2), a3);
  if (lk_expr_count_nodes(rt, curried) != 7ULL) return 115ULL;
  if (lk_expr_count_nodes_no_partial(rt, curried) != 5ULL) return 116ULL;
  (void)lk_dec(rt, curried);
  if (lk_expr_find_loose_bvar(rt, dag, 0ULL) != b0) return 112ULL;
  if (lk_expr_find_loose_bvar(rt, dag, 99ULL) != 0ULL) return 113ULL;
  (void)lk_dec(rt, dag);
  if (rt->live_objs != 0ULL) return 114ULL;
  lk_rt_destroy(rt);
  return 0ULL;
}

/* Test 2: New `Name`, `Level`, `Expr`, `Replace`, `Instantiate`, `Abstract` upstream helpers. */
u64 lk2b_p0_test_helpers(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  BiPool *pool = (BiPool *)0ULL;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 2048ULL, arena_len - 2048ULL) == 0ULL) return 201ULL;
  /* Name helpers */
  u64 sFoo = mk_ascii_str(rt, 3ULL, (u8)70u, (u8)111u, (u8)111u, (u8)0u);
  u64 sBar = mk_ascii_str(rt, 3ULL, (u8)66u, (u8)97u, (u8)114u, (u8)0u);
  u64 nFoo = lk_name_mk_str(rt, lk_name_anon(), sFoo);
  lk_inc(nFoo);
  u64 nFooBar = lk_name_mk_str(rt, nFoo, sBar);
  if (lk_name_eq(pool, lk_name_get_root(nFooBar), nFoo) != 1u) return 202ULL;
  if (lk_name_is_prefix_of(pool, nFoo, nFooBar) != 1u) return 203ULL;
  if (lk_name_is_prefix_of(pool, nFooBar, nFoo) != 0u) return 204ULL;
  u64 sSuf = mk_ascii_str(rt, 2ULL, (u8)95u, (u8)49u, (u8)0u, (u8)0u);
  u64 nFoo1 = lk_name_append_after(rt, nFoo, sSuf);
  u64 nFoo1b = lk_name_append_index_after(rt, nFoo, 1ULL);
  if (lk_name_eq(pool, nFoo1, nFoo1b) != 1u) return 205ULL;
  (void)lk_dec(rt, sSuf);
  (void)lk_dec(rt, nFoo1);
  (void)lk_dec(rt, nFoo1b);
  /* Level helpers */
  u64 l1 = lk_level_mk_one(rt);
  if (lk_level_is_one(l1) != 1u || lk_level_is_one(lk_level_zero()) != 0u) return 206ULL;
  if (lk_level_normalizes_to_zero(rt, lk_level_zero()) != 1u) return 207ULL;
  if (lk_level_normalizes_to_zero(rt, l1) != 0u) return 208ULL;
  lk_inc(nFoo);
  u64 lparams = lk_list_cons(rt, nFoo, lk_list_nil());
  if (lk_list_len(lparams) != 1ULL) return 209ULL;
  u64 ls = lk_level_lparams_to_levels(rt, lparams);
  if (lk_list_len(ls) != 1ULL) return 210ULL;
  u64 lParamFoo = lk_ctor_get(ls, 0u);
  if (lk_level_get_undef_param(rt, pool, lParamFoo, lparams) != 0ULL) return 211ULL;
  lk_inc(nFooBar);
  u64 lParamBar = lk_level_mk_param(rt, nFooBar);
  lk_inc(lParamFoo);
  lk_inc(lParamBar);
  u64 lMax = lk_level_mk_max_raw(rt, lParamFoo, lParamBar);
  u64 undef = lk_level_get_undef_param(rt, pool, lMax, lparams);
  if (undef == 0ULL || lk_name_eq(pool, undef, nFooBar) != 1u) return 212ULL;
  (void)lk_dec(rt, lMax);
  (void)lk_dec(rt, lParamBar);
  (void)lk_dec(rt, ls);
  (void)lk_dec(rt, lparams);
  /* Expr helpers: lit_type, mk_arrow, is_arrow, is_atomic, get_app_fn/num_args, consume_ann */
  u64 litN = lk_lit_mk_nat(rt, lk_box(42ULL));
  u64 tyN = lk_lit_type(rt, litN);
  if (lk_obj_tag(tyN) != LK_EXPR_CONST || lk_expr_is_atomic(tyN) != 1u) return 213ULL;
  (void)lk_dec(rt, litN);
  u64 s0 = lk_expr_mk_sort(rt, lk_level_zero());
  lk_inc(s0);
  lk_inc(s0);
  u64 arr = lk_expr_mk_arrow(rt, s0, s0);
  if (lk_expr_is_arrow(rt, arr) != 1u || lk_expr_is_atomic(arr) != 0u) return 214ULL;
  /* `forallE (x : Prop), bvar 0` is NOT an arrow */
  lk_inc(s0);
  u64 dep = lk_expr_mk_forall(rt, lk_name_anon(), s0, lk_expr_mk_bvar(rt, lk_box(0ULL)),
                              LK_BI_DEFAULT);
  if (lk_expr_is_arrow(rt, dep) != 0u) return 215ULL;
  /* `infer_implicit`: `forall (a : Prop) (b : bvar 0), bvar 1` -> `a` becomes implicit! */
  lk_inc(s0);
  u64 piInner = lk_expr_mk_forall(rt, lk_name_anon(), lk_expr_mk_bvar(rt, lk_box(0ULL)),
                                  lk_expr_mk_bvar(rt, lk_box(1ULL)), LK_BI_DEFAULT);
  u64 piOuter = lk_expr_mk_forall(rt, lk_name_anon(), s0, piInner, LK_BI_DEFAULT);
  u64 piInf = lk_expr_infer_implicit(rt, piOuter, 1u);
  if (lk_expr_binder_info(piInf) != LK_BI_IMPLICIT) return 216ULL;
  if (lk_expr_binder_info(lk_ctor_get(piInf, 2u)) != LK_BI_DEFAULT) return 217ULL;
  (void)lk_dec(rt, piInf);
  (void)lk_dec(rt, piOuter);
  /* `update_sort`, `update_const`, `update_binding_bi` */
  u64 s0u = lk_expr_update_sort(rt, s0, lk_level_zero());
  if (s0u != s0) return 218ULL;
  (void)lk_dec(rt, s0u);
  lk_inc(l1);
  u64 s1 = lk_expr_update_sort(rt, s0, l1);
  if (s1 == s0) return 219ULL;
  lk_inc(s0);
  u64 depImp = lk_expr_update_binding_bi(rt, dep,
    s0, lk_expr_mk_bvar(rt, lk_box(0ULL)), LK_BI_IMPLICIT);
  if (lk_expr_binder_info(depImp) != LK_BI_IMPLICIT) return 220ULL;
  (void)lk_dec(rt, depImp);
  /* `consume_type_annotations`: outParam (s0) -> s0 */
  u64 sOut = lk_alloc_string(rt, 9ULL, 9ULL, 8ULL);
  u8 *od = (u8 *)(sOut + 32ULL);
  od[0ULL] = 111u; od[1ULL] = 117u; od[2ULL] = 116u; od[3ULL] = 80u;
  od[4ULL] = 97u;  od[5ULL] = 114u; od[6ULL] = 97u;  od[7ULL] = 109u;
  u64 nOut = lk_name_mk_str(rt, lk_name_anon(), sOut);
  u64 cOut = lk_expr_mk_const(rt, nOut, lk_list_nil());
  lk_inc(s0);
  u64 ann = lk_expr_mk_app(rt, cOut, s0);
  if (lk_expr_consume_type_annotations(ann) != s0) return 221ULL;
  if (lk_expr_get_app_num_args(ann) != 1ULL) return 222ULL;
  if (lk_expr_get_app_fn(ann) != lk_ctor_get(ann, 0u)) return 223ULL;
  /* `cheap_beta_reduce`: `(fun _ _ => bvar 1) tyN s1` -> `tyN` */
  lk_inc(s0);
  lk_inc(s0);
  u64 lam2 = lk_expr_mk_lam(rt, lk_name_anon(), s0,
    lk_expr_mk_lam(rt, lk_name_anon(), s0, lk_expr_mk_bvar(rt, lk_box(1ULL)), LK_BI_DEFAULT),
    LK_BI_DEFAULT);
  lk_inc(tyN);
  lk_inc(s1);
  u64 redex = lk_expr_mk_app(rt, lk_expr_mk_app(rt, lam2, tyN), s1);
  u64 red = lk_expr_cheap_beta_reduce(rt, redex);
  if (lk_expr_eqv(rt, pool, red, tyN) != 1u) return 224ULL;
  (void)lk_dec(rt, red);
  (void)lk_dec(rt, redex);
  /* `find_const` via `Core/ForEach` */
  u64 found = lk_expr_find_const(rt, pool, ann, lk_ctor_get(lk_ctor_get(ann, 0u), 0u));
  if (found != lk_ctor_get(ann, 0u)) return 225ULL;
  /* `instantiate_lparams_checked` length mismatch returns 0 */
  lk_inc(nFoo);
  u64 ps1 = lk_list_cons(rt, nFoo, lk_list_nil());
  if (lk_expr_instantiate_lparams_checked(rt, pool, s1, ps1, lk_list_nil()) != 0ULL) return 226ULL;
  (void)lk_dec(rt, ps1);
  (void)lk_dec(rt, ann);
  (void)lk_dec(rt, s1);
  (void)lk_dec(rt, dep);
  (void)lk_dec(rt, arr);
  (void)lk_dec(rt, s0);
  (void)lk_dec(rt, tyN);
  (void)lk_dec(rt, l1);
  (void)lk_dec(rt, nFooBar);
  (void)lk_dec(rt, nFoo);
  if (rt->live_objs != 0ULL) return 227ULL;
  lk_rt_destroy(rt);
  return 0ULL;
}

/* Test 3: RC-owned structural `LkExprMap` & symmetric `LkExprPairSet` (0 ABA, 0 leaks). */
u64 lk2b_p0_test_expr_map_and_pset(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  BiPool *pool = (BiPool *)0ULL;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 2048ULL, arena_len - 2048ULL) == 0ULL) return 301ULL;
  LkExprMap *m = (LkExprMap *)(arena + 512ULL);
  LkExprPairSet *ps = (LkExprPairSet *)(arena + 640ULL);
  lk_expr_map_init(m);
  lk_expr_pset_init(ps);
  /* Distinct heap pointers `k1` and `k2` that are structurally `lk_expr_eqv` */
  u64 k1 = lk_expr_mk_app(rt, lk_expr_mk_sort(rt, lk_level_zero()),
                          lk_expr_mk_bvar(rt, lk_box(2ULL)));
  u64 k2 = lk_expr_mk_app(rt, lk_expr_mk_sort(rt, lk_level_zero()),
                          lk_expr_mk_bvar(rt, lk_box(2ULL)));
  if (k1 == k2) return 302ULL;
  u64 v1 = lk_expr_mk_bvar(rt, lk_box(77ULL));
  u64 v2 = lk_expr_mk_bvar(rt, lk_box(88ULL));
  if (lk_expr_map_insert(rt, pool, m, k1, v1) != 1u) return 303ULL;
  /* Drop caller's `k1` and `v1` — map MUST keep them alive via RC! */
  (void)lk_dec(rt, k1);
  (void)lk_dec(rt, v1);
  u64 got = lk_expr_map_find(rt, pool, m, k2);
  if (got == 0ULL || lk_expr_eqv(rt, pool, got, v2) != 0u) return 304ULL;
  if (lk_ctor_get(got, 0u) != lk_box(77ULL)) return 305ULL;
  /* Overwrite via structurally equal key `k2 -> v2` (must dec old `v1`, return 0u updated) */
  if (lk_expr_map_insert(rt, pool, m, k2, v2) != 0u) return 306ULL;
  u64 got2 = lk_expr_map_find(rt, pool, m, k2);
  if (got2 != v2) return 307ULL;
  /* Grow past initial cap=16 by inserting 20 distinct bvars */
  u64 i = 0ULL;
  while (i < 20ULL) {
    u64 ki = lk_expr_mk_bvar(rt, lk_box(100ULL + i));
    u64 vi = lk_expr_mk_bvar(rt, lk_box(200ULL + i));
    if (lk_expr_map_insert(rt, pool, m, ki, vi) != 1u) return 308ULL;
    (void)lk_dec(rt, ki);
    (void)lk_dec(rt, vi);
    i = i + 1ULL;
  }
  if (m->len != 21ULL) return 309ULL;
  /* Symmetric `LkExprPairSet`: insert `(k2, v2)`, query `(v2, k2)` and distinct copy `(v2, k3)` */
  u64 k3 = lk_expr_mk_app(rt, lk_expr_mk_sort(rt, lk_level_zero()),
                          lk_expr_mk_bvar(rt, lk_box(2ULL)));
  if (lk_expr_pset_insert(rt, pool, ps, k2, v2) != 1u) return 310ULL;
  if (lk_expr_pset_contains(rt, pool, ps, k2, v2) != 1u) return 311ULL;
  if (lk_expr_pset_contains(rt, pool, ps, v2, k2) != 1u) return 312ULL;
  if (lk_expr_pset_contains(rt, pool, ps, v2, k3) != 1u) return 313ULL;
  /* Duplicate symmetric insert returns 0u */
  if (lk_expr_pset_insert(rt, pool, ps, v2, k3) != 0u) return 314ULL;
  (void)lk_dec(rt, k3);
  (void)lk_dec(rt, k2);
  (void)lk_dec(rt, v2);
  lk_expr_pset_destroy(rt, ps);
  lk_expr_map_destroy(rt, m);
  if (rt->live_objs != 0ULL) return 315ULL;
  lk_rt_destroy(rt);
  return 0ULL;
}

/* Test 4 (P1-2): `lk_rep_cache_insert` duplicate `(key, off)` keeps first value & 0 RC leak. */
u64 lk2b_p0_test_rep_cache_keep_first(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 4096ULL, arena_len - 4096ULL) == 0ULL) return 351ULL;
  LkReplaceCache *c = (LkReplaceCache *)(arena + 2048ULL);
  lk_rep_cache_init(c);
  u64 k = lk_expr_mk_bvar(rt, lk_box(1ULL));
  u64 v1 = lk_expr_mk_bvar(rt, lk_box(11ULL));
  u64 v2 = lk_expr_mk_bvar(rt, lk_box(22ULL));
  if (k == 0ULL || v1 == 0ULL || v2 == 0ULL || v1 == v2) return 352ULL;
  if (lk_rep_cache_insert(rt, c, k, 0u, v1) != 1ULL) return 353ULL;
  if (lk_rep_cache_lookup(c, k, 0u) != v1 || c->len != 1ULL) return 354ULL;
  /* Duplicate `(k, 0u)` with `v2` MUST keep `v1` (upstream `replace_fn.h:85-86`). */
  if (lk_rep_cache_insert(rt, c, k, 0u, v2) != 1ULL) return 355ULL;
  if (lk_rep_cache_lookup(c, k, 0u) != v1 || c->len != 1ULL) return 356ULL;
  /* Distinct offset `(k, 1u)` inserts `v2` independently without affecting `(k, 0u)`. */
  if (lk_rep_cache_insert(rt, c, k, 1u, v2) != 1ULL) return 357ULL;
  if (lk_rep_cache_lookup(c, k, 0u) != v1 || lk_rep_cache_lookup(c, k, 1u) != v2) return 358ULL;
  if (c->len != 2ULL) return 359ULL;
  lk_rep_cache_destroy(rt, c);
  (void)lk_dec(rt, v2);
  (void)lk_dec(rt, v1);
  (void)lk_dec(rt, k);
  if (rt->live_objs != 0ULL) return 360ULL;
  lk_rt_destroy(rt);
  return 0ULL;
}
"

private def lk2bP0Mod : LeanQbe.T.Module :=
  { fns := lkCoreFullMod.fns ++ lkForEach_fns ++ lkExprMap_fns ++ lk2bP0Drv_fns
    externs := []
    exits := [] }

#guard lk2bP0Mod.checkAcyclic == true
#guard lk2bP0Mod.fns.all Fn.noStackAlloc == true
#guard (PrintC.ppTModule lk2bP0Mod).isOk
#guard (PrintC.ppTHeader lk2bP0Mod).isOk

private def lk2bP0EntryNames : List Sym :=
  [ "lk2b_p0_test_dag_and_unshared"
  , "lk2b_p0_test_helpers"
  , "lk2b_p0_test_expr_map_and_pset"
  , "lk2b_p0_test_rep_cache_keep_first" ]

-- 3.1 `FlatInterp` parity
#eval show IO Unit from do
  let m0 := zeroMemRegion 4096#64 131072
  for fn in lk2bP0EntryNames do
    let ((rc, ()), _) ← runFlatOn lk2bP0Mod fn [i64, i64] [i64] (4096#64, 131072#64, ()) m0
    assertEqIO rc 0#64 s!"FlatInterp {fn}"

-- 3.2 Unfused & Fused `FastInterp.RB64` parity
private def runLk2bP0Fast (fused : Bool) : IO Unit := do
  let prog ← match FastInterp.RB64.compileModuleOpt lk2bP0Mod fused fused true with
    | .ok p => pure p
    | .error _ => throw (IO.userError s!"FastInterp RB64 compile failed (fused={fused})")
  let m0 := zeroMemRegion 4096#64 131072
  for fn in lk2bP0EntryNames do
    match FastInterp.AVM.run prog 8000000 (FastInterp.AVM.init prog fn [4096, 131072] m0) with
    | .done [r] _ => assertEqIO r 0 s!"FastInterp(fused={fused}) {fn}"
    | .done _ _ => throw (IO.userError s!"FastInterp(fused={fused}) {fn}: bad arity")
    | .outOfFuel => throw (IO.userError s!"FastInterp(fused={fused}) {fn}: outOfFuel")
    | .trap => throw (IO.userError s!"FastInterp(fused={fused}) {fn}: trap")

#eval runLk2bP0Fast false
#eval runLk2bP0Fast true

-- 3.3 `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
private def lk2bP0AsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include \"lk2b_p0_test.h\"\n" ++
  "static uint64_t arena[32768];\n" ++
  "int main(void) {\n" ++
  "  uint64_t r;\n" ++
  "  r = lk2b_p0_test_dag_and_unshared((uint64_t)(uintptr_t)arena, sizeof(arena));\n" ++
  "  if (r != 0ULL) { fprintf(stderr, \"FAIL dag %llu\\n\", (unsigned long long)r);\n" ++
  "    return 1; }\n" ++
  "  r = lk2b_p0_test_helpers((uint64_t)(uintptr_t)arena, sizeof(arena));\n" ++
  "  if (r != 0ULL) { fprintf(stderr, \"FAIL helpers %llu\\n\", (unsigned long long)r);\n" ++
  "    return 1; }\n" ++
  "  r = lk2b_p0_test_expr_map_and_pset((uint64_t)(uintptr_t)arena, sizeof(arena));\n" ++
  "  if (r != 0ULL) { fprintf(stderr, \"FAIL emap %llu\\n\", (unsigned long long)r);\n" ++
  "    return 1; }\n" ++
  "  r = lk2b_p0_test_rep_cache_keep_first((uint64_t)(uintptr_t)arena, sizeof(arena));\n" ++
  "  if (r != 0ULL) { fprintf(stderr, \"FAIL repcache %llu\\n\", (unsigned long long)r);\n" ++
  "    return 1; }\n" ++
  "  printf(\"LK2B_P0_ASAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let cSrc ← match PrintC.ppTModule lk2bP0Mod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let hSrc ← match PrintC.ppTHeader lk2bP0Mod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let dir := System.FilePath.mk s!"/tmp/lk2b_p0_asan_{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "lk2b_p0_test.h") hSrc
    IO.FS.writeFile (dir / "lk2b_p0_mod.c") cSrc
    IO.FS.writeFile (dir / "driver.c") lk2bP0AsanDriver
    let cc ← IO.Process.output {
      cmd := "gcc"
      args := #["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror",
                "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                "-I", dir.toString, "-I", "LeanQbe/T/Runtime",
                (dir / "lk2b_p0_mod.c").toString,
                (dir / "driver.c").toString, "-o", (dir / "run_p0").toString]
    }
    if cc.exitCode != 0 then
      throw (IO.userError s!"gcc ASan compile failed:\n{cc.stderr}")
    let run ← IO.Process.output { cmd := (dir / "run_p0").toString }
    if run.exitCode != 0 then
      throw (IO.userError s!"ASan run failed:\n{run.stderr}\n{run.stdout}")
    if !run.stdout.trimAscii.toString.endsWith "LK2B_P0_ASAN_OK" then
      throw (IO.userError s!"unexpected ASan output: {run.stdout}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 4. C++0 `replace_tpl<Fn, Skip>` Template Verification -/

cpp0_decl! (wf := true) lk2bP0ReplaceTplDrv "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_replace.h\"
#include \"lk_replace_cpp.hpp\"

extern \"C\" {
  void lk_rt_init(LkRuntime *rt);
  u64 lk_rt_add_region(LkRuntime *rt, u64 base, u64 len);
  void lk_rt_destroy(LkRuntime *rt);
  u64 lk_box(u64 n);
  u32 lk_obj_tag(u64 o);
  u64 lk_ctor_get(u64 o, u32 i);
  void lk_inc(u64 o);
  u32 lk_dec(LkRuntime *rt, u64 o);
  u64 lk_expr_mk_bvar(LkRuntime *rt, u64 idx);
  u64 lk_expr_mk_app(LkRuntime *rt, u64 f, u64 a);
  u32 lk_expr_eqv(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
}

extern \"C\" u64 lk2b_p0_test_replace_tpl(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  BiPool *pool = (BiPool *)0ULL;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 2048ULL, arena_len - 2048ULL) == 0ULL) return 401ULL;
  u64 b0 = lk_expr_mk_bvar(rt, lk_box(0ULL));
  u64 b7 = lk_expr_mk_bvar(rt, lk_box(7ULL));
  lk_inc(b0);
  u64 e = lk_expr_mk_app(rt, b0, b0);
  u64 *calls_p = (u64 *)(arena + 512ULL);
  *calls_p = 0ULL;
  u64 res = lean::replace_tpl_all(rt, e, [calls_p, b7](u64 cur, u64 off) -> u64 {
    *calls_p = *calls_p + 1ULL;
    if (off == 0ULL && lk_obj_tag(cur) == LK_EXPR_BVAR && lk_ctor_get(cur, 0u) == lk_box(0ULL)) {
      lk_inc(b7);
      return b7;
    }
    return 0ULL;
  }, true);
  lk_inc(b7);
  lk_inc(b7);
  u64 exp = lk_expr_mk_app(rt, b7, b7);
  if (res == 0ULL || lk_expr_eqv(rt, pool, res, exp) != 1u) return 402ULL;
  if (*calls_p == 0ULL) return 403ULL;
  u32 _d1 = lk_dec(rt, exp);
  u32 _d2 = lk_dec(rt, res);
  u32 _d3 = lk_dec(rt, e);
  u32 _d4 = lk_dec(rt, b7);
  if (_d1 + _d2 + _d3 + _d4 != 0u) {}
  if (rt->live_objs != 0ULL) return 404ULL;
  lk_rt_destroy(rt);
  return 0ULL;
}
"

private def lk2bP0ReplaceTplMod : LeanQbe.T.Module :=
  { fns := lkCoreFullMod.fns ++ lk2bP0ReplaceTplDrv_fns
    externs := []
    exits := [] }

#guard lk2bP0ReplaceTplMod.checkAcyclic == true
#guard lk2bP0ReplaceTplMod.fns.all Fn.noStackAlloc == true

#eval show IO Unit from do
  let m0 := zeroMemRegion 4096#64 65536
  let ((rc, ()), _) ← runFlatOn lk2bP0ReplaceTplMod "lk2b_p0_test_replace_tpl"
    [i64, i64] [i64] (4096#64, 65536#64, ()) m0
  assertEqIO rc 0#64 "FlatInterp lk2b_p0_test_replace_tpl"

/-! ## 5. `<= std3` Axiom Audit Gate -/

#assert_std3 lkForEachMod_checkAcyclic
#assert_std3 lkExprMapMod_checkAcyclic
#assert_std3 lkCoreCertMod_moduleOk
#assert_std3 lkExpr_realizes_monoOn
#assert_std3 lkLevel_realizes_monoOn
#assert_std3 lkName_realizes_monoOn
#assert_std3 replaceCacheInv_monoOn
#assert_std3 lkHeapMonoOn_erase_outside
#assert_std3 lk_rep_cache_grow_sound
#assert_std3 lk_rep_cache_insert_sound
#assert_std3 lk_rep_cache_destroy_sound
#assert_std3 lk_name_eq_sound
#assert_std3 lk_name_quick_cmp_sound
#assert_std3 lk_level_is_never_zero_sound
#assert_std3 lk_level_is_always_zero_sound
#assert_std3 lk_level_eq_sound
#assert_std3 lk_level_list_eq_sound
#assert_std3 lk_level_subsumes_sound

end LeanQbeTest.T.Lk2bCoreP0Test
